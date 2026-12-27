import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2474016 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407546245323) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3178801) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455803985946) (lf 105565196386356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62127843434569)) (node (node (lf 9961593105864873607174) (lf 16040943823) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 3490139) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356211759) (lf 131956025983066) (lf 35738356211759) (lf 35738356211759)) (lf 122060287819926)) (node (node (lf 100615582834835) (lf 141304224768237) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 10201636888) (lf 16040452263) (lf 16040452263)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 6241394717) (lf 3260675) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 1106046) (lf 101717107859607) (lf 101717107859607)) (lf 12175328519691929477186) (lf 106390194929469984315408416))) (node (node (node (lf 873787397950718084) (lf 59930565189677) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 3522875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132506252353741)) (node (node (lf 1187977) (lf 141303419363565) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 3539301) (lf 129204227498147) (lf 129204227498147)) (node (lf 864796144299327662) (lf 136355146301546) (lf 864796144299327662) (lf 864796144299327662)) (lf 14564368537)) (node (node (lf 84628054252200188107210772) (lf 8523735135) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 14630821978) (lf 106114751783081) (lf 106114751783081)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 1302559) (lf 3260685) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 14228267092) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 9445746397716005191888))) (node (node (node (lf 1368199) (lf 132507057873069) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 3227973) (lf 1368103) (lf 1368103)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (lf 48933972254741)) (node (node (lf 12013756563) (lf 1728691) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 3252619) (lf 4094009381) (lf 4094009381)) (lf 106115691421881) (lf 136903761928345)) (node (node (lf 7969822190145161576584) (lf 70926889590897) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550856883) (lf 1187975) (lf 12550856883) (lf 12550856883)) (lf 13893165251) (lf 9298154428528259072156)) (node (node (lf 12819095703) (lf 3326231) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719541) (lf 1187966) (lf 106115288719541) (lf 106115288719541)) (lf 14027432133) (lf 15839568068))) (node (node (node (lf 1286289) (lf 9298240007368015970476) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 3342667) (lf 26940786663461) (lf 26940786663461)) (node (lf 139101174472885) (lf 128656283091016) (lf 139101174472885) (lf 139101174472885)) (lf 8117540287063797563540)) (node (node (lf 99516339626131) (lf 16980599019) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 3539325) (lf 3288719403) (lf 3288719403)) (lf 9445602264933327044768) (lf 138003542139035)) (node (node (lf 120409073885339) (lf 141304224555201) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 14228185172) (lf 103916265447589) (lf 103916265447589)) (lf 110514274869385) (lf 14967070927)) (node (node (lf 106113677910169) (lf 3178789) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288604825) (lf 98967321215016) (lf 106115288604825) (lf 106115288604825)) (lf 7449862223) (lf 57731139051561)))) (node (node (node (node (lf 548883) (lf 1126030764565946570) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3391797) (lf 12013854883) (lf 12013854883)) (node (lf 138001528627387) (lf 123157382692916) (lf 138001528627387) (lf 138001528627387)) (lf 62128917192781)) (node (node (lf 1302663) (lf 62129856946281) (lf 1302663) (lf 1302663)) (node (lf 828759099802173576) (lf 3375457) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 69823350956063) (lf 125359358771296) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769429)) (node (node (lf 12282175639) (lf 139105067180221) (lf 12282175639) (lf 12282175639)) (node (lf 35737416622121) (lf 12080685108) (lf 35737416622121) (lf 35737416622121)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 11275477032) (lf 105015642742935) (lf 105015642742935)) (lf 120410282221763) (lf 123710025212065))) (node (node (node (lf 303109) (lf 62129722662989) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3350935) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026781) (lf 136351656640566) (lf 35738222026781) (lf 35738222026781)) (lf 8855446076609906966672)) (node (node (lf 1204243) (lf 141303419363505) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 3441003) (lf 129205167055019) (lf 129205167055019)) (node (lf 860289795624386718) (lf 138554572243056) (lf 860289795624386718) (lf 860289795624386718)) (lf 16711885001)) (node (node (lf 101715094462613) (lf 14093889002892771967038) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 15301910628) (lf 132503030833321) (lf 132503030833321)) (lf 8412670170696942895236) (lf 139103053766813)) (node (node (lf 2080595991) (lf 3211535) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 15033573472) (lf 66524279136281) (lf 66524279136281)) (lf 7315497035) (lf 9445746397715736690848))) (node (node (node (lf 79790579942186610048679940) (lf 139104127639757) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3227975) (lf 96218610196643) (lf 96218610196643)) (node (lf 95509714816837451367415836) (lf 119859653066816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1531272257522401300)) (node (node (lf 46730922074131) (lf 1040439) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 3449251) (lf 11879686315) (lf 11879686315)) (lf 141300197744817) (lf 52233044189211)) (node (node (lf 32437539397651) (lf 70926889525313) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 11275395112) (lf 12550824083) (lf 12550824083)) (lf 1646665) (lf 69825498701915)) (node (node (lf 1318945) (lf 3473689) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 102264782405656) (lf 106115288719529) (lf 106115288719529)) (lf 15906480325) (lf 129757741613220))) (node (node (node (lf 1417349) (lf 69826572574827) (lf 1417349) (lf 1417349)) (node (lf 57727649128457) (lf 3178833) (lf 57727649128457) (lf 57727649128457)) (node (lf 139100905971869) (lf 13422805064) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573102740)) (node (node (lf 117108525703317) (lf 16846250171) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 3441023) (lf 3154468903) (lf 3154468903)) (lf 5033730115) (lf 8191345281055680184474)) (node (node (lf 120409073868947) (lf 141303419248833) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 15033491552) (lf 846777897163571364) (lf 846777897163571364)) (lf 972891882211819716) (lf 53332690051153)) (node (node (lf 123705863938201) (lf 3260711) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084382990303170461848) (lf 109962437656616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966989007) (lf 66527500509225)))) (node (node (node (node (lf 1335429) (lf 1126030764498567338) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3522869) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 136351522422836) (lf 105015911276699) (lf 105015911276699)) (lf 101553901350691461298487312)) (node (node (lf 1695903) (lf 62129856913457) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3490145) (lf 58827831877675) (lf 58827831877675)) (node (lf 96111964126363120197550110) (lf 138553498501216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66526426865689)) (node (node (lf 12282224791) (lf 141304224522429) (lf 12282224791) (lf 12282224791)) (node (lf 62125695672361) (lf 12483338298) (lf 62125695672361) (lf 62125695672361)) (lf 97926681115943859833552900) (lf 68725718556749)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 12215001142) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206509461699) (lf 123710025113761))) (node (node (node (lf 1351813) (lf 68726792429645) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3473729) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (lf 14295916739)) (node (node (lf 1234000593027235859) (lf 1153054011731837136) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1053944579064430763) (lf 3285391) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 70922862567457) (lf 16912466044) (lf 70922862567457) (lf 70922862567457)) (lf 136904298930389)) (node (node (lf 119309428007063) (lf 70927023841377) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 16107217008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 43435608825923) (lf 139103322218701)) (node (node (lf 6375858207) (lf 3326223) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 15704662122) (lf 31339638497305) (lf 31339638497305)) (lf 6241755205) (lf 57731139018789))) (node (node (node (lf 6198790635083801870468) (lf 132507057823917) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 3408201) (lf 11745435815) (lf 11745435815)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (lf 121510330785989)) (node (node (lf 46731190542357) (lf 8658034745) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 3187075) (lf 11879686309) (lf 11879686309)) (lf 106115557105825) (lf 1558297154291458074)) (node (node (lf 50031738707987) (lf 70926620958785) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387141674337476644) (lf 12214919222) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 99135754527527676485877828) (lf 69825364451407)) (node (node (lf 35736342732825) (lf 3195163) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 119856968712216) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 1622182))) (node (node (node (lf 1679533) (lf 69826572574767) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3391829) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298023808194401632412) (lf 128657088397396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14967054487)) (node (node (lf 7822122132367603810436) (lf 70926889492541) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 3309953) (lf 11879702699) (lf 11879702699)) (lf 13624713411) (lf 9224371956382669815962)) (node (node (lf 981886983818403986) (lf 1157563658807279808) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163456660) (lf 15704580202) (lf 846777897163456660) (lf 846777897163456660)) (lf 972891882211819656) (lf 53332555800609)) (node (node (lf 8264866511433774596240) (lf 3457321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405299277976) (lf 125355600674856) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040714443) (lf 61030211084331)))) (node (node (node (node (lf 1597575) (lf 62129722712141) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3359035) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224227824150620029098) (lf 105565330604086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132505178595529)) (node (node (lf 139273) (lf 111225344864161882050265136) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3391845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691372719) (lf 136354743648356) (lf 106115691372719) (lf 106115691372719)) (lf 66526426767385)) (node (node (lf 48930482233367) (lf 1153060609606779068) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 13422862408) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 12684861589) (lf 3227913) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 12886089792) (lf 31339772813353) (lf 31339772813353)) (lf 1053955576194228418) (lf 141302345474257))) (node (node (node (lf 319495) (lf 110016824881924623227781164) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 3391811) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221977629) (lf 125356808634426) (lf 35738221977629) (lf 35738221977629)) (lf 1728659)) (node (node (lf 14161191059) (lf 1153054011731607728) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 3457393) (lf 7315234859) (lf 7315234859)) (lf 96718788228421268288241696) (lf 136903762026649)) (node (node (lf 6789122479188201341064) (lf 70927023808577) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282405043) (lf 16912523388) (lf 12282405043) (lf 12282405043)) (lf 13490512067) (lf 9298167940976811344076)) (node (node (lf 14966595743) (lf 3162391) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023593) (lf 16644186232) (lf 66524816023593) (lf 66524816023593)) (lf 14027432139) (lf 1603338648727093284))) (node (node (node (lf 368657) (lf 139104127590573) (lf 368657) (lf 368657)) (node (lf 12282290339) (lf 3539273) (lf 12282290339) (lf 12282290339)) (node (lf 139100906021037) (lf 116561655005256) (lf 139100906021037) (lf 139100906021037)) (lf 121510599237781)) (node (node (lf 83418980840616371454885892) (lf 17181909176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 3416479) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 122610379350219)) (node (node (lf 102815008792731) (lf 141304224751841) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 12886007872) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527527676485877768) (lf 123710025195727)) (node (node (lf 87045020344130017658339344) (lf 3211553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184565) (lf 131951596797976) (lf 136902151184565) (lf 136902151184565)) (lf 6375989323) (lf 62129454227529))) (node (node (node (lf 647185) (lf 132507192090831) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 3539285) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356244535) (lf 14228111444) (lf 35738356244535) (lf 35738356244535)) (lf 14966907031)) (node (node (lf 1237015) (lf 1711438235534327868) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 139269) (lf 11745452199) (lf 11745452199)) (lf 945866985711370435) (lf 68725987057755)) (node (node (lf 1946378261) (lf 3195139) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957927) (lf 16644104312) (lf 101717107957927) (lf 101717107957927)) (lf 58829979639883) (lf 106389051217826615441096736)) (node (node (lf 1335331) (lf 3195179) (lf 1335331) (lf 1335331)) (node (lf 33539064422427) (lf 138549740404776) (lf 33539064422427) (lf 33539064422427)) (lf 8781650092566125297862) (lf 1630363545496281130))))) (node (node (node (node (node (lf 286725) (lf 131407546245291) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 3211569) (lf 11476967587) (lf 11476967587)) (node (lf 1414163272302936090) (lf 109963242962996) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62128917192783)) (node (node (lf 1302673) (lf 16040943791) (lf 1302673) (lf 1302673)) (node (lf 828759099802173604) (lf 3277149) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 35738356211743) (lf 136354072559706) (lf 35738356211743) (lf 35738356211743)) (lf 122059885166742)) (node (node (lf 10268893331) (lf 141304224768221) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 11274616837) (lf 16040583343) (lf 16040583343)) (lf 55530505150531) (lf 68725718605901)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841255) (lf 10200743953) (lf 105015642841255) (lf 105015642841255)) (lf 113813212455107) (lf 123710025212121))) (node (node (node (lf 1089541) (lf 68726792478797) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 3277117) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548349) (lf 125356540198966) (lf 1548349) (lf 1548349)) (lf 132506252353737)) (node (node (lf 1319057) (lf 132507192107217) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 3178857) (lf 129205167038635) (lf 129205167038635)) (node (lf 864796144299327646) (lf 138554169589866) (lf 864796144299327646) (lf 864796144299327646)) (lf 15101272265)) (node (node (lf 84628054252196339615170568) (lf 8523735103) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 15033171973) (lf 132503030849705) (lf 132503030849705)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 2214846491) (lf 3293453) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 14630469649) (lf 66524816023607) (lf 66524816023607)) (lf 5436448843) (lf 8302034753247350751392))) (node (node (node (lf 1630343) (lf 139104127639781) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 3342661) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 68723570810909) (lf 12483280954) (lf 68723570810909) (lf 68723570810909)) (lf 51132995510293)) (node (node (lf 7748434236364146507923) (lf 16778936498) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 3375481) (lf 7315234853) (lf 7315234853)) (lf 106115691421857) (lf 9150593986187708924056)) (node (node (lf 7969822190145161560200) (lf 70926889590881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282388643) (lf 10200743943) (lf 12282388643) (lf 12282388643)) (lf 13893165251) (lf 9298167940976408625308)) (node (node (lf 14966579351) (lf 3375385) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 92369177608216) (lf 101717107974313) (lf 101717107974313)) (lf 14832771277) (lf 15839568036))) (node (node (node (lf 1417361) (lf 9298226494919463764140) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 3490125) (lf 57727649128487) (lf 57727649128487)) (node (lf 139101174472877) (lf 131954818023496) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573217428)) (node (node (lf 117108525670547) (lf 16980599003) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 3359103) (lf 3288719399) (lf 3288719399)) (lf 9445602263833815416992) (lf 122610245066907)) (node (node (lf 102815008776339) (lf 141303956250849) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 14630469639) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013063) (lf 14967070879)) (node (node (lf 123705863954585) (lf 3309861) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184553) (lf 100066832859176) (lf 136902151184553) (lf 136902151184553)) (lf 100949364644900102929465414) (lf 66528037642313)))) (node (node (node (node (lf 548899) (lf 1126030764565946538) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3424565) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648939) (lf 125356405981236) (lf 103916399648939) (lf 103916399648939)) (lf 62128917192777)) (node (node (lf 1433735) (lf 70926084202605) (lf 1433735) (lf 1433735)) (node (lf 828759099802157192) (lf 3408225) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 69823216705591) (lf 128657893703776) (lf 69823216705591) (lf 69823216705591)) (lf 53332287332377)) (node (node (lf 100615985488019) (lf 139105067049149) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 12214255621) (lf 62125695688745) (lf 62125695688745)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530086) (lf 12080021521) (lf 855785096552530086) (lf 855785096552530086)) (lf 129206375243971) (lf 123710025179345))) (node (node (node (lf 565253) (lf 62129722662957) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3375425) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (lf 8855446076609772716176)) (node (node (lf 1543675923) (lf 132507191877809) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 3457387) (lf 129205167022243) (lf 129205167022243)) (node (lf 1581121) (lf 16107159664) (lf 1581121) (lf 1581121)) (lf 14564270233)) (node (node (lf 101715631349911) (lf 2105473) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607917) (lf 15704342533) (lf 132504104607917) (lf 132504104607917)) (lf 8412670172895966150788) (lf 123709890928845)) (node (node (lf 4228112411) (lf 3244303) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 15301640209) (lf 35737953542185) (lf 35737953542185)) (lf 5436448837) (lf 9445746396616225063072))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639725) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 3260743) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (lf 1531274456545656852)) (node (node (lf 46731190509587) (lf 2039929) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 3473785) (lf 11611234469) (lf 11611234469)) (lf 106115557171377) (lf 51133398212635)) (node (node (lf 50029725442067) (lf 70926889394241) (lf 50029725442067) (lf 50029725442067)) (node (lf 6863008549520194945170) (lf 12080021511) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 48933703852101) (lf 53332690034719)) (node (node (lf 35736342749209) (lf 3490073) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 105563317338136) (lf 106115288719513) (lf 106115288719513)) (lf 15906611405) (lf 16040648871))) (node (node (node (lf 1679493) (lf 62129856929871) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 3211601) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7084401006900703232156) (lf 119860995244116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14564352199)) (node (node (lf 117110136316053) (lf 16846119099) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 3473791) (lf 4228243499) (lf 4228243499)) (lf 5033746499) (lf 9224371956933029675162)) (node (node (lf 837756402579759250) (lf 1157563659344281824) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 15301640199) (lf 846777897163571348) (lf 846777897163571348)) (lf 7969930299079227113608) (lf 70925010329681)) (node (node (lf 123708011454621) (lf 3309863) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405433594008) (lf 116559507521576) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040730831) (lf 13282196226605859799080)))) (node (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3359031) (lf 55528088969251) (lf 55528088969251)) (node (lf 138001528610971) (lf 138550545711156) (lf 138001528610971) (lf 138001528610971)) (lf 114912858317001)) (node (node (lf 1695919) (lf 62129454063665) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3514795) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405495) (lf 15033417824) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769417)) (node (node (lf 6715326495144419672198) (lf 139104127525053) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446957) (lf 12885426181) (lf 62126769446957) (lf 62126769446957)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 855784546461073558) (lf 12482723857) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314800843) (lf 141302345490593))) (node (node (node (lf 1613957) (lf 68726792429613) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3506497) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860077) (lf 116560715481146) (lf 68723570860077) (lf 68723570860077)) (lf 14295916691)) (node (node (lf 10134659219) (lf 1153054011731837104) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 3375473) (lf 1417261) (lf 1417261)) (lf 70922862469153) (lf 123709622493337)) (node (node (lf 101715631349909) (lf 70927023841345) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 16643981317) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1468213065706651654) (lf 139103322218653)) (node (node (lf 10805829787) (lf 3391763) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119913) (lf 16107044881) (lf 66524279119913) (lf 66524279119913)) (lf 7315497029) (lf 59930162274341))) (node (node (node (lf 7379382255801213173892) (lf 139104396091597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282306727) (lf 3424585) (lf 12282306727) (lf 12282306727)) (node (lf 103916399665325) (lf 136352327729216) (lf 103916399665325) (lf 103916399665325)) (lf 121510330785941)) (node (node (lf 46732801155093) (lf 13872528070709319761976) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 3219847) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 12765570287955624935450)) (node (node (lf 10404224882845128286226) (lf 70926084087873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674337476628) (lf 12482723847) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 99135164195684672269221896) (lf 69825364451359)) (node (node (lf 53328528777241) (lf 3244315) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297241) (lf 123155503644696) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 15973531814))) (node (node (node (lf 918828892453732484) (lf 69826438324303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3424597) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9298010295745849426076) (lf 131955623329876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564253847)) (node (node (lf 7822230218758660702340) (lf 68726792364093) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 57349) (lf 11879702695) (lf 11879702695)) (lf 14161584323) (lf 1810525)) (node (node (lf 981886983952621714) (lf 1157561459784024256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1499191) (lf 16107044871) (lf 1499191) (lf 1499191)) (lf 972891882211803272) (lf 70925010313297)) (node (node (lf 8265006124671624773776) (lf 3506473) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1531963) (lf 128654135607336) (lf 1531963) (lf 1531963)) (lf 14966972615) (lf 59930564976683)))) (node (node (node (node (lf 1335443) (lf 62129722712109) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3391803) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227824150620029082) (lf 109963377180726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506252353743)) (node (node (lf 270353) (lf 111225898279995991998988336) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 3424613) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691372703) (lf 138553766936676) (lf 106115691372703) (lf 106115691372703)) (lf 15101272277)) (node (node (lf 48932092846103) (lf 1139548160517701820) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645491191824) (lf 14227767301) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 14832345237) (lf 3178765) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 13422362641) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398221003) (lf 123709890896033))) (node (node (node (lf 581639) (lf 132507057873125) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 3424579) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311925) (lf 128655343566906) (lf 68723839311925) (lf 68723839311925)) (lf 14698569923)) (node (node (lf 10403111059) (lf 1153054011597390000) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 3482023) (lf 3288703013) (lf 3288703013)) (lf 96718788228421268288176160) (lf 136904298930377)) (node (node (lf 7969714099905612644488) (lf 70927023743073) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 1032197) (lf 12550840499) (lf 12550840499)) (lf 13893181639) (lf 8265136760400524181660)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023577) (lf 16912449553) (lf 66524816023577) (lf 66524816023577)) (lf 13758980293) (lf 1603340847750348836))) (node (node (node (lf 630801) (lf 9298240007368016167116) (lf 630801) (lf 630801)) (node (lf 12282355879) (lf 3162443) (lf 12282355879) (lf 12282355879)) (node (lf 139100906021021) (lf 119860189937736) (lf 139100906021021) (lf 139100906021021)) (lf 119311307415701)) (node (node (lf 86321931657363) (lf 140754200232120) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 3441021) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595545776) (lf 138003676373211)) (node (node (lf 120407194837147) (lf 141304224751809) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740197) (lf 13422362631) (lf 101716973740197) (lf 101716973740197)) (lf 99135754527527676485861384) (lf 123710025195679)) (node (node (lf 87046201075363972919820304) (lf 3277089) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 101716973658265) (lf 136349643374616) (lf 101716973658265) (lf 101716973658265)) (lf 7449731147) (lf 62129454227497))) (node (node (node (lf 385055) (lf 132507192090799) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 3359067) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356244527) (lf 123159932829786) (lf 35738356244527) (lf 35738356244527)) (lf 122060287918278)) (node (node (lf 17044108140563) (lf 14020102025498287898684) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819226795) (lf 1187845) (lf 12819226795) (lf 12819226795)) (lf 1613893) (lf 53332555816989)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (node (lf 101717107957911) (lf 16912449543) (lf 101717107957911) (lf 101717107957911)) (lf 58829979607107) (lf 106390194929471084095537184)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 11275321384) (lf 34638576050203) (lf 34638576050203)) (lf 1712209) (lf 1630362445917274154))))) (node (node (node (node (node (lf 548869) (lf 138004616011947) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 3309873) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371814563866) (lf 116560312827956) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53331750395977)) (node (node (lf 1433745) (lf 1080995317913600174) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 3277151) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 69823350956087) (lf 138553095848026) (lf 69823350956087) (lf 69823350956087)) (lf 1777753)) (node (node (lf 100615985504407) (lf 141304224768189) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 11275378728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 6241361941) (lf 3293443) (lf 6241361941) (lf 6241361941)) (node (lf 105015642841239) (lf 10201735192) (lf 105015642841239) (lf 105015642841239)) (lf 120410416455883) (lf 123710025212113))) (node (node (node (lf 73733) (lf 68726792478765) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3309885) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222026805) (lf 128655075131446) (lf 35738222026805) (lf 35738222026805)) (lf 8265082710607389065360)) (node (node (lf 1450129) (lf 132507192107185) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 3359083) (lf 102816082649251) (lf 102816082649251)) (node (lf 864796144299262110) (lf 15704506474) (lf 864796144299262110) (lf 864796144299262110)) (lf 16711950553)) (node (node (lf 84628054252200188107210760) (lf 8523604031) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 15033475168) (lf 132504104607919) (lf 132504104607919)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 2214846487) (lf 3326221) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 14630920282) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 9445746397716005191840))) (node (node (node (lf 1122313) (lf 130307900350669) (lf 1122313) (lf 1122313)) (node (lf 10846928731713944436742) (lf 3162439) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 95507501207548606221221916) (lf 109964048269376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1531274456747122756)) (node (node (lf 1220629) (lf 1040505) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 3408249) (lf 7315365933) (lf 7315365933)) (lf 141300197744829) (lf 1794139)) (node (node (lf 1269787) (lf 70926889590849) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 10201653272) (lf 12282388627) (lf 12282388627)) (lf 1630403) (lf 1826911)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974297) (lf 98966247473176) (lf 101717107974297) (lf 101717107974297)) (lf 15906513101) (lf 15369535652))) (node (node (node (lf 1679505) (lf 9298240007367613317292) (lf 1679505) (lf 1679505)) (node (lf 57728185999399) (lf 3440975) (lf 57728185999399) (lf 57728185999399)) (node (lf 139101174472861) (lf 136352864600136) (lf 139101174472861) (lf 139101174472861)) (lf 972894631594852500)) (node (node (lf 117110136283283) (lf 16980598971) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 3383707) (lf 4228259887) (lf 4228259887)) (lf 1597507) (lf 120410684874907)) (node (node (lf 120407194820755) (lf 141303956250817) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 14630838362) (lf 101716973625493) (lf 101716973625493)) (lf 119311039013061) (lf 1008928926708908190)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184537) (lf 102265856147496) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 66528037642281)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071986469458493610) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 801734203301724323) (lf 3473717) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916399648923) (lf 128654940913716) (lf 103916399648923) (lf 103916399648923)) (lf 101553310987325458780586000)) (node (node (lf 1695879) (lf 62129856946257) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 3440993) (lf 1400875) (lf 1400875)) (node (lf 69823216705583) (lf 131956428636256) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865737)) (node (node (lf 10671546515) (lf 141304224653533) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 12214902838) (lf 62126769446959) (lf 62126769446959)) (lf 55531042086981) (lf 68725987057741)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530070) (lf 12080783412) (lf 855785096552530070) (lf 855785096552530070)) (lf 129207314784459) (lf 141302345490649))) (node (node (node (lf 1122437) (lf 68727060930637) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3408193) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504365) (lf 12214845494) (lf 33539064504365) (lf 33539064504365)) (lf 1745107)) (node (node (lf 1812111379) (lf 141303419347153) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 3309933) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 35738356260913) (lf 138555109113976) (lf 35738356260913) (lf 35738356260913)) (lf 16711884953)) (node (node (lf 119307817394327) (lf 70927023841401) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 15704563818) (lf 132504104607913) (lf 132504104607913)) (lf 8412670172896167501956) (lf 139103322218709)) (node (node (lf 4228112407) (lf 3260687) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542169) (lf 15302008932) (lf 35737953542169) (lf 35737953542169)) (lf 6241787981) (lf 1876069))) (node (node (node (lf 79791760605864921497911300) (lf 139104396091621) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766243) (lf 3342663) (lf 11342766243) (lf 11342766243)) (node (lf 106115557187757) (lf 125357211287616) (lf 106115557187757) (lf 106115557187757)) (lf 12544200349672429617172)) (node (node (lf 46732801122323) (lf 8658034793) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 3506553) (lf 12684992683) (lf 12684992683)) (lf 106115557171361) (lf 52232909840411)) (node (node (lf 50031738724379) (lf 70926621089889) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 12080701492) (lf 1482805) (lf 1482805)) (lf 44535120437257) (lf 69825498701903)) (node (node (lf 53328528793625) (lf 3522841) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 109961363914776) (lf 136902151184567) (lf 136902151184567)) (lf 8707854109071898132676) (lf 1949894))) (node (node (node (lf 1417373) (lf 62129856929839) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3342673) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9298023808194401697964) (lf 123159530176596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14564352151)) (node (node (lf 117110136348821) (lf 1135045110511911098) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 3506559) (lf 4228243495) (lf 4228243495)) (lf 1450199766641705027) (lf 9224371956933029609626)) (node (node (lf 981871590655615122) (lf 1157563659344281792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 15301927012) (lf 828761849185206420) (lf 828761849185206420)) (lf 936859236700815496) (lf 53332689952801)) (node (node (lf 123708011454617) (lf 3408169) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150418326558640242840) (lf 119858042454056) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 13893198023) (lf 1925227)))) (node (node (node (node (lf 1204359) (lf 62129722712165) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3424567) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 12080627764) (lf 102816351084699) (lf 102816351084699)) (lf 123709085573325)) (node (node (lf 927837191354318982) (lf 111225898279995991999184976) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 3539297) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691405487) (lf 128658162139236) (lf 106115691405487) (lf 106115691405487)) (lf 53332287234073)) (node (node (lf 1253401) (lf 1153060609606910172) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 12885991488) (lf 62126769446953) (lf 62126769446953)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 12483436602) (lf 1515577) (lf 1515577)) (lf 129207314768067) (lf 123709890961617))) (node (node (node (lf 73735) (lf 110016382146554406048989228) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 3522881) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860061) (lf 119859250413626) (lf 68723570860061) (lf 68723570860061)) (lf 1794259)) (node (node (lf 10403094675) (lf 1085498367919390896) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 3408241) (lf 3288703019) (lf 3288703019)) (lf 96716463925156082222497824) (lf 136903762026697)) (node (node (lf 101715094446217) (lf 70927023808625) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 16644087928) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1468216364241534982) (lf 139103053717709)) (node (node (lf 10805829783) (lf 3227925) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 16107315312) (lf 66524279119897) (lf 66524279119897)) (lf 7315628109) (lf 1603340847951945796))) (node (node (node (lf 7379454313395251101828) (lf 139104396091565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 3457353) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665309) (lf 138551351017536) (lf 103916399665309) (lf 103916399665309)) (lf 117112149942421)) (node (node (lf 46732801187861) (lf 141303956054201) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 3375485) (lf 15906250925) (lf 15906250925)) (lf 141300197728417) (lf 1558296054712582170)) (node (node (lf 10404368998033204142098) (lf 116061638510497148122693696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387139475112755220) (lf 12483354682) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135754491495030974873608) (lf 12913288357382577569822)) (node (node (lf 53330676293661) (lf 3277083) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703145) (lf 125354526933016) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 15973531814))) (node (node (node (lf 253969) (lf 69826438324271) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3473749) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9298023808193998979228) (lf 136353669906516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967005383)) (node (node (lf 7822230220957683957892) (lf 1711438235534458972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 1105925) (lf 12819243183) (lf 12819243183)) (lf 13624729795) (lf 53332555817045)) (node (node (lf 1286173) (lf 3162371) (lf 1286173) (lf 1286173)) (node (lf 3691307031) (lf 16107233392) (lf 3691307031) (lf 3691307031)) (lf 1663051) (lf 53332555735073)) (node (node (lf 8265006124671624741008) (lf 3522857) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638710399019) (lf 131952670539816) (lf 34638710399019) (lf 34638710399019)) (lf 16040714439) (lf 61030076604459)))) (node (node (node (node (lf 1597587) (lf 68726792478821) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3440955) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150619963546) (lf 116560447045686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 123709085556937)) (node (node (lf 401425) (lf 111225898279995991730552880) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 3457381) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 15301853284) (lf 105015911309487) (lf 105015911309487)) (lf 14564368585)) (node (node (lf 48930482233365) (lf 1153060608667254972) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751783085) (lf 14228168788) (lf 106114751783085) (lf 106114751783085)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 14832607389) (lf 3195149) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 13422960712) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173263995074) (lf 141302345441489))) (node (node (node (lf 1122439) (lf 139104396091627) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 3490115) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311917) (lf 131953878499386) (lf 68723839311917) (lf 68723839311917)) (lf 14698569875)) (node (node (lf 12013723795) (lf 2056403) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 3506545) (lf 4094042157) (lf 4094042157)) (lf 96718788228421268019740704) (lf 123709622395033)) (node (node (lf 7969822190145161576596) (lf 70927023743041) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 1089662) (lf 12148170915) (lf 12148170915)) (lf 13893181639) (lf 9298167940976811344028)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (node (lf 66524279021593) (lf 16912621692) (lf 66524279021593) (lf 66524279021593)) (lf 14832738507) (lf 13134568226422339960868))) (node (node (node (lf 237573) (lf 9298240007368016167084) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 3195211) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557138605) (lf 123158724870216) (lf 106115557138605) (lf 106115557138605)) (lf 121510330671253)) (node (node (lf 99516071190675) (lf 16711876792) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 3473789) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545760) (lf 122610379350171)) (node (node (lf 102814874558611) (lf 141304224686305) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 13422878792) (lf 103915996995749) (lf 103915996995749)) (lf 114912455614661) (lf 15101321423)) (node (node (lf 106113677910173) (lf 3293473) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614280873) (lf 138548666662936) (lf 136901614280873) (lf 136901614280873)) (lf 6375989319) (lf 66527500738633))) (node (node (node (lf 647199) (lf 16175194319) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 3391835) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356244511) (lf 125358956118106) (lf 35738356244511) (lf 35738356244511)) (lf 122060287918230)) (node (node (lf 10256632915856606773254) (lf 1711436585126035516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040452267) (lf 1187973) (lf 16040452267) (lf 16040452267)) (lf 46734143692867) (lf 51133398294605)) (node (node (lf 6241361947) (lf 3227907) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091751) (lf 16912539772) (lf 105015777091751) (lf 105015777091751)) (lf 12175256455500821782594) (lf 106390194929471084095471648)) (node (node (lf 2885984291) (lf 3457325) (lf 2885984291) (lf 2885984291)) (node (lf 1414164371881812010) (lf 100067638165556) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53331750412365) (lf 1630363545428901930))))) (node (node (node (node (node (lf 286739) (lf 130307900137643) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3375413) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 119858847760436) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185)) (node (node (lf 1695889) (lf 1974385) (lf 1695889) (lf 1695889)) (node (lf 828755251310133384) (lf 3318163) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 69823350956079) (lf 14630764634) (lf 69823350956079) (lf 69823350956079)) (lf 53332287332425)) (node (node (lf 10671562903) (lf 139105067180253) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 12080021509) (lf 1450033) (lf 1450033)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 6241624093) (lf 3326211) (lf 6241624093) (lf 6241624093)) (node (lf 100617327796375) (lf 11274616849) (lf 100617327796375) (lf 100617327796375)) (lf 129206509478091) (lf 141302345490653))) (node (node (node (lf 172037) (lf 68727060930661) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3277119) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026797) (lf 131953610063926) (lf 35738222026797) (lf 35738222026797)) (lf 8855378520966094717072)) (node (node (lf 1712273) (lf 141303419363537) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 3391851) (lf 129204361715875) (lf 129204361715875)) (node (lf 864796144030826654) (lf 136355548954736) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101272217)) (node (node (lf 84628054252200188107194376) (lf 69826438225983) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 15301640197) (lf 106114751766697) (lf 106114751766697)) (lf 8412634141899923931268) (lf 139103053766861)) (node (node (lf 6375612447) (lf 3162383) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 15033171985) (lf 66524279136297) (lf 66524279136297)) (lf 6241755211) (lf 9445746397716005126304))) (node (node (node (lf 40134926082057) (lf 130307900350637) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928735012479320070) (lf 3211591) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 95509714830349899919622172) (lf 116561118134336) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1531274456747122708)) (node (node (lf 29138736029715) (lf 991287) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 3424633) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197744825) (lf 52233044189259)) (node (node (lf 50029859676187) (lf 70926889525345) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 11274616839) (lf 12550824099) (lf 12550824099)) (lf 1695943) (lf 53332690034767)) (node (node (lf 8191210140627843104918) (lf 3424537) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 100065759117336) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 129757741613220))) (node (node (node (lf 1286277) (lf 1957999) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 3539279) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100905971885) (lf 138551887888456) (lf 139100905971885) (lf 139100905971885)) (lf 990909030104334484)) (node (node (lf 99516339658901) (lf 16846250203) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 3408255) (lf 7449485359) (lf 7449485359)) (lf 4765294659) (lf 9224371956933029675210)) (node (node (lf 120409073901723) (lf 141303956119745) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 15033171975) (lf 103915996881045) (lf 103915996881045)) (lf 119310502109321) (lf 1843297)) (node (node (lf 106113677893785) (lf 3211559) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614182553) (lf 105564391079976) (lf 136901614182553) (lf 136901614182553)) (lf 14027448519) (lf 62129453998121)))) (node (node (node (node (lf 1204357) (lf 1126029664986939562) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3506485) (lf 1351717) (lf 1351717)) (node (lf 105015911276715) (lf 131953475846196) (lf 105015911276715) (lf 105015911276715)) (lf 101553901283135817486237712)) (node (node (lf 1433759) (lf 62129856946225) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 3473761) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216705567) (lf 136354475212896) (lf 69823216705567) (lf 69823216705567)) (lf 48933972287513)) (node (node (lf 12282159251) (lf 141304224653501) (lf 12282159251) (lf 12282159251)) (node (lf 35737416605737) (lf 12482723845) (lf 35737416605737) (lf 35737416605737)) (lf 97926681079912863791333380) (lf 68725987057693)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 828762948696850582) (lf 12214255633) (lf 828762948696850582) (lf 828762948696850582)) (lf 120410416439491) (lf 141302345490641))) (node (node (node (lf 1220741) (lf 68727060930605) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3440961) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (lf 14698586323)) (node (node (lf 1812127763) (lf 132507057660081) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 3342701) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35738221944865) (lf 16644030584) (lf 35738221944865) (lf 35738221944865)) (lf 123709622493385)) (node (node (lf 101715094462601) (lf 70927023841393) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 16107044869) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1630279) (lf 123709890928797)) (node (node (lf 6375596055) (lf 3293455) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023605) (lf 15704342545) (lf 66524816023605) (lf 66524816023605)) (lf 7315529805) (lf 59930430971973))) (node (node (node (lf 110512261243017) (lf 132507057823949) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 3375433) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187741) (lf 128655746220096) (lf 106115557187741) (lf 106115557187741)) (lf 119311307530437)) (node (node (lf 29139004497941) (lf 8658034777) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 3539321) (lf 15906218155) (lf 15906218155)) (lf 141300197728441) (lf 1558297154291458122)) (node (node (lf 50031738740763) (lf 70926621089857) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 12214255623) (lf 33538661720085) (lf 33538661720085)) (lf 57729796874249) (lf 69825498701855)) (node (node (lf 53330676293663) (lf 3162395) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 116558433779736) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 1949862))) (node (node (node (lf 1679517) (lf 69826572574799) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3375445) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9298023808194401697948) (lf 125358553464916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14967054535)) (node (node (lf 6641530511650192507012) (lf 2072701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 3539327) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 9224362949183415074970)) (node (node (lf 981886983952629915) (lf 1157563659344150720) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846776247694688404) (lf 15704342535) (lf 846776247694688404) (lf 846776247694688404)) (lf 972888033719779464) (lf 70925010329633)) (node (node (lf 7084274890716363292816) (lf 3424553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433495704) (lf 123156577386536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14966972619) (lf 61030211084363)))) (node (node (node (node (lf 1335431) (lf 68727060930667) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3277113) (lf 29140078370853) (lf 29140078370853)) (node (lf 7010609527555859234970) (lf 102266795671606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 123709085573321)) (node (node (lf 1187857) (lf 111225898279995991999184944) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3375461) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691405471) (lf 131956697071716) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769369)) (node (node (lf 31338296188951) (lf 1153060609606910140) (lf 31338296188951) (lf 31338296188951)) (node (lf 91880723694654925561987088) (lf 13422362629) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 117111747289283) (lf 105181121517887267174711324)) (node (node (lf 14832378013) (lf 3211529) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 12885426193) (lf 35737953558581) (lf 35737953558581)) (lf 981897982156300482) (lf 141302345474265))) (node (node (node (lf 188423) (lf 110016824868412175078228012) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 3547567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221977645) (lf 123157785346106) (lf 35738221977645) (lf 35738221977645)) (lf 1728707)) (node (node (lf 12013707411) (lf 9445818464107209818288) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 3441009) (lf 3020251173) (lf 3020251173)) (lf 96718788228421268288241712) (lf 119311307448473)) (node (node (lf 119309428007061) (lf 70927023808609) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827363070096) (lf 16912449541) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13490512067) (lf 139103053717661)) (node (node (lf 12819112095) (lf 3277077) (lf 12819112095) (lf 12819112095)) (node (lf 35737953443865) (lf 16643981329) (lf 35737953443865) (lf 35737953443865)) (lf 100344827939109294114947140) (lf 1603340847951945764))) (node (node (node (lf 237585) (lf 139104127590605) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 3490121) (lf 11745419427) (lf 11745419427)) (node (lf 139100906021045) (lf 12885934144) (lf 139100906021045) (lf 139100906021045)) (lf 121510599237829)) (node (node (lf 83418980732527781374738436) (lf 17181909208) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 3391869) (lf 12684992677) (lf 12684992677)) (lf 141300197695649) (lf 1558297154224209946)) (node (node (lf 87421711769747) (lf 141304224751857) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387141674136010772) (lf 12885426183) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135754527523827993837576) (lf 15101321435)) (node (node (lf 53330676293657) (lf 3490077) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 128653061865496) (lf 106115288703129) (lf 106115288703129)) (lf 5302214727) (lf 66528037642341))) (node (node (node (lf 385041) (lf 16175194347) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 3490133) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (lf 14161600663)) (node (node (lf 7822230220957885309060) (lf 1711438235534458940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 1106053) (lf 16040468655) (lf 16040468655)) (lf 14161600707) (lf 53332555817037)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 16643981319) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979623499) (lf 106390194929471084095537232)) (node (node (lf 8265006124671490523280) (lf 3162411) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 34638710399003) (lf 136350717116456) (lf 34638710399003) (lf 34638710399003)) (lf 16040845519) (lf 1630363545496281162)))) (node (node (node (node (lf 1597603) (lf 59930565189709) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3506491) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 119858981978166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 132505178579145)) (node (node (lf 663569) (lf 111225898279994892218925104) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 3506533) (lf 102815948431523) (lf 102815948431523)) (node (lf 105015911309471) (lf 131957099724906) (lf 105015911309471) (lf 105015911309471)) (lf 16711885013)) (node (node (lf 84628054144109948558278664) (lf 8658083951) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849709) (lf 14630469637) (lf 132503030849709) (lf 132503030849709)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 8117414157133615939732) (lf 3244301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 14227767313) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398212802) (lf 123709622460577))) (node (node (node (lf 1237127) (lf 132507057873101) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 3178821) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723839311901) (lf 136351925076026) (lf 68723839311901) (lf 68723839311901)) (lf 1744981)) (node (node (lf 14161207443) (lf 2056371) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 3539313) (lf 7315267629) (lf 7315267629)) (lf 96718788228420168508112928) (lf 136904298930329)) (node (node (lf 7969822186296669536392) (lf 70927023611969) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 1187847) (lf 12148170899) (lf 12148170899)) (lf 1646791) (lf 9298167940976811278492)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (node (lf 94300641436780481776779288) (lf 1032209) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906480331) (lf 130307497435301))) (node (node (node (lf 9887797121271134814212) (lf 8855504637150434525356) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3293515) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 125357748158536) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573217476)) (node (node (lf 117108257235091) (lf 140754200232120) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 3506557) (lf 1433647) (lf 1433647)) (lf 9445602264933595480224) (lf 121510733373595)) (node (node (lf 120407060603027) (lf 141304224686273) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 14227767303) (lf 99517816152213) (lf 99517816152213)) (lf 119310502125765) (lf 15101321375)) (node (node (lf 123705863954589) (lf 3391779) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614280857) (lf 10201579544) (lf 136901614280857) (lf 136901614280857)) (lf 7449731143) (lf 66527500738601))) (node (node (node (lf 647215) (lf 16175194287) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 3440987) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823350956091) (lf 128657491050586) (lf 69823350956091) (lf 69823350956091)) (lf 118761350283414)) (node (node (lf 87421443301523) (lf 14020102025498287898684) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 10200743941) (lf 12819226791) (lf 12819226791)) (lf 55530236715075) (lf 68725718605909)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 1032199) (lf 105015777091735) (lf 105015777091735)) (lf 12175328513094859710530) (lf 106390194929471083827036192)) (node (node (lf 1306066984232058915) (lf 3522861) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414164371881811994) (lf 102266661453876) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 53331750412361) (lf 138004750246123))))))
set_option maxRecDepth 524288 in
private def p2474016 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x37bc4e242e99bba2ccc663868505d2236c1e68d3885d3000402e81a915e637741b980fd137625ec4e88cc701f22ccc0aa86c505d234e66db8b12998f2ccc02e81a900022bcc6ee837301fa26ec4bd89d102aa054c4de897f1356001407c8cc71a720e546f288d89bf30bfc04a4df794e61e046fac98d1519379669c8af915e624ac6f2896712b625945918b3716762cbc3a486f90ef62a244ca8ae3125221bc43880809bcb2c4c1db8de39b422c0a69cc02b004e009409389c5138e262c4c68a0914e228bc5468d51160e34d46e582ff1a72377c352869f16462c6c37a864c9a7324ac69c896712b62cec5918b370e921be43bd4d3992560fcc58984b908562cdc4ac8b3b094a2c8c0e287491a461dec37a8b1a998f2ccc02e81a900022bcc6ee837301fa26ec4bd89d102aa1b140a9800501f21a1408d8cc7079a236c174c3cd12ce37946f18b17163634e429b8d230be60ba43b2849b0719331e3428b33198e235a6efc3c711b5331e589868507e624ac6638b071aa210945058ddf0971331e57a80231a6a372c17f8259094a331c0e2867c9be737bc5164df187b2236a6f7cad91411356601480271ab137b63ab867c9bd7294454ccad9153137a642a80729bcf2b344e5ca931395378e348868b1bc5379634a86991bc72c8c4b38b329a9f1a543458d4e9bc3263456349cf95a2273a6efcac9145d37766958b0a9bb7238c48c4dd995a627426ebc34108a2106a6eac461078213726e9c457083537461a0838c9b9f0d9c3e349f193e212dc4c78a309b9b148c0394dcb86720f1c1c64dc9885623e26e3ca0d04e237164c789f09b871d842c986f09b83145c32f4dbf90b201ca6dec3e311b136ee384864c9b73080c1574db7967606a402e800115e611fc242815301fa274456989ba9b6b36345994db384a636c61e483909b5f15143414dad8e6a24526d5cad915ad369e4c58ad711f136763528d9b92ce235a002cd8d1666001408c8117035203e402e8029004e00045798d2b161603f44dd897b13a2054c6d08b031a662c4c1e68d9d160e0d54507899114ee368c6cd4d9d9b2e36744b28b2f11ba1f9c3548b169b430f446d34d3387e600a401380250956075c5918da1160e0d54504898b13da34cc1354da18d4a2bd401183391a6a0f1c1c6825b04b236826d4c69f11b5369e129838f05d236962a28cbe9b4700ac01386489b4312946cfccc70ebe19f26cec02b0052009c012827113da262c53886491b372c6c6ccc69f11b9365e1ec88d89b2b18b433f4d9391c61baa6c8c7450cf9363e19c83c1071936364628b3a9b171d8c3414d89865a138a6c3c8670f9d361634d867c9b0318bc6c04d838b2a1bc26c0c7190dd528464c98a109aff0f8c1bac32d051109162318072800b00140d4800300022bcc1ba80fd137e260c4f482449afb2b646bdca0906a935e63248d77932229da6bac95b11b535ce3248d71953a2aec53a4d6f86aa35b653b8d6b9526283a6b4ca511acf2b645384d659abe293a6b1c3dd11b9358667d8a0c9abf2b945714d3b95922ada50cc6f911f10ba657a802300ff0d141a18020800b00141748241022e06a407c805d15f200045798d3b16660dd458580fd1a6a26ec4de89bf160e25ec4bf898313a226ac4f481531aa2281c4ca8a1900fe020417683fd0862109459b8b131abb256c6adc3cd11b101fe0018af300fe091a6accd4711b1355e4ca8a189aa70d046a983929aab2bec57a83cd0722126c24c80949aa72bec57a849f093a0252525c3c1071d001608c8117035203e40008af306ea03f44df898313d2292c0024d518052009c1aa4a57879a236a002c02b0052009c012800500062bcc123807f05c614d413a89ed13e6262c4c88a7114ae19242ab8d4f96362c5c6a6c53f1a71352e29085729a9335144f94d4787b20d545834d459322295a6a1c84311c2245a6a0c6b511ad0ba60d482e9000600045798375048e27a44c189bf01f934fe1ec8d3d92ca236269dc7e91a5a2c5a524c9ab1582292269cc62d0d3a19fa69bc46109c534d619c83c7071d34ce0eb831516462cbc698c6a51a5f258c46b4d2d8a7e1f42695c8c9167534a621883509a4f171c0394d258a161ee2684c5bd1a11348e316869f0cf9348617082969a3f296c5688a3e9a3b1f143e185c910a201ca68dc7c50f8617242924d0d8bea343268cc2ab1021345e40a87f89a2b21dc4084d13903a1fda688c81d1a161fdc687cad5154b2b945524d0d86060252685c43b126623da684c5bf1229341e5e980d318113346668800c9a0b03143234d0386a2083c3e34d01818a0d5267fc19d083533f60b486ea99f7263c54e4cf98d0a19ea67bc98b14e2191a670c00d043a338267ac72700e533ce22d8cde99e30d1c1a4802099df202c40882db0b7e01ca676c2ff041933ae107820c935326a4674c05f133b25ec4ce4ce792ee03344bac975001933962ca880e99c70034670c05f12ea2b444cd4a1395ca284a66fc84b109201ca66ec33b0896106a66dc82719b310ec47b4cd78a7e19ea66ac50b18b9334e2c784f899a302044bc8ad31351333e4d48080999b23d4665c98d15b533262788808998f18dc31c8020998b09343e84cc3821219fa660c53f197f094c3e84cbd845a0cfc1af80210a36199265dc22506d932e61d78c18996f306465ac3b917c532ce1ce83a31801) (ReplayFast.packedGroup 6 0x191a73ac7dd1ce7142c3da4e7188760d4a737c477083139b63ec80d312ef35cc3da497592ee25d2735cbb91cd323145e04e67925a2f02732c43b128a23e2731c0d306a5370e47386351b85398614882950da21b3c0a681510af615dc6714e5f8436396472ecd610f6d396e49e847f12513966069821b07620d5252dcad114b511be27885bb0a5511b6237806d08d9395e31786ea9b5b257c72a824510a636b272ac919122e1cdc6db4de58c423792729c0bd022539461e48e4f84a60a22122c465048939362e285c10f81392e31a862d0e81392643f8e4784ae1f3a722c3c9071538fe71f8e438e62215c48a4e3f9b7e38fa720c1eb0e661e9271fc915122e1ccc1224e3d9a12165a6f1c5471bc538ee2e580730e66218a71cc15b0dd138de2e385249c6b18dc2a28e330f9a1a0c43f887d02220252719c01f0a8a1f343e8887f04b938c63528c889c5f1aa43528c5c9c5b171c2954e119c2238ac5f487db18bd38ae3f387d917e138a643f88b89c4f028c0538ba90d4a1ea2712cc690fc23272708ce11192d386e70b885710b2386a711cbb512762f02710c03100662c643f08e1f8f8a2ca270ece1710aa214c70dccf500e6386623289189c2f245448b846319e938561d88047024d384e34f8c789c23318c3f08bf49c1f238c6578749190533d63948cf49c1b24ec6574e0b88c20daa704c53d0f9936563508d949c0f1d743d04d799af2283a6f4c1970b9637a2702c32d09b537f6193828a9bef092c1c74a55957629526f6c75d0a761a026f1c87d0f99377640987c09bb709043ea4dd1931629c43244dbb84b20e3a6dacd671589368e16b80729b430f7c46c4d8984820e3a6bdc7c1121a197a6aacd7d14a12a765998d550002289c57f498f953a263c6acca0d06a935560008aff07a637726a9c3df11b5351e18a82749a670f7c513c6ad11b912460408491135a2ac45134001967600044628b329a570f546c44b038056009c6dd4af58676112c1b449b187aa0cb426c4989810226244d8499588620ffa08cc60b0efd045e31a8dec8003046407c8001022e2654579c39511b128261ca88da932b0014352869f0d522c8c58d8b17132a28245894995925600ac013895b12ca2652504c3a1076e378c5854995966e2cbc384860b130737dc326402394e22b645454005872a2372000c119000a03e400089830d4a1a7c5918b1b004628245898995167528265048da2932b11dc0148027004a075c2428127161627146e5898b1af62c1a011c6a516461a7c58d8023162600ac01389950c9a282653b8991141e35624cac029004e1bcc38486f5166e2c7c4718919084611842288b07161e0d6450583ff131a2872011c023127e2cea4c1c00111ad008e0158027004a075c09389c5138e262c4c68a71145e193425c86f30e121bd42118b371bb62c7a000c11901f200ac01380251256008c00086a50d3e1aa446a8b2316362c5c4c18b1312b6259459b8b3b132a2cba4c1c477167611fc2428b0f1ba22c2a000c11901f200ac01380011626259c4ad8b23166e260c58d87090c9a29dc4c88a0f11ba00a40138d4693072594597895b166e259c591892b15f62bd401580250c5a348c33f87450a5e17cc4c18b170c16154c529898d151a1ddc37c8b1f0ec602546958b0b04b635524c1c62d0005008e495811901f200ac013802500462c4c4b3895b12ca2c8c59b8b3b165e260c34f86a916362c5c4cac7090c161934538898b14a22a2c2a987770a5e1d143a48dfd0d05260e0158027004a260c58b860b132a2c6c384864d14e2262c5288a8b0aa61ddc29787450d012656305802b0052009c012862d1a4619fc3a2852f0aa6293c5288a53132a262c4c68ae314122a344948777119221a437c835516162cac58f8b0713d30ce44dfc8e71185260e0158029004e353458d87090c9a29dc4c88a0f1a8e2372011c92b023203e40158027004a0004352869f0d522c8c58d8b1703ae049c4e289c71392262c4c6898f14e22a3452a864d0e121bd459b8b1f12ae18d4597860b0efe154c3a2852f0d05000659d811900022c6c01480271b4629dc4c88a0f1b69000e29f867e8003046407c8afb15ea009c012800300022bcc3168d230cfe17cc7028127034a075c591875f012a0b7c4648b0b01fa368401189bf1606354c4c18b0f13d2091c6994e058052009c4e2898b141236d64648355161623741e38b069b3f05a42104d4f909e01ca57cc461123127d64fa8ace823304646da49f584e227be4c989f4937b20ec45a41198d0a03e408c8b13137a295c6ee49bd92ce353c59141198232046a011cafb15ea008c12d82591b3d25fe56489ee835b357c54b411b8d0a235a08ccd2b1616046c08c80f900022bcc70281ad01fa26f44bf89ab16761a1457d8af515f2008c579848708fe020458785cf1aa6353c12d82591646367e6cf80949c0b24ac01480271c0a2c1c1aa8a091b42353c4c58b03164628b44b184bd062a2cba702c6851c070f1c46e4e019b1a23e26ffcd731a4937f631a8b1e9bf714843e04de5909e22ea6dbc8531bd136366658a0a998f332c53949d1892637424bdc2530f9d0fde3dc82e9953227b202ec53f0f9900166c6805d035200045798ddd06e603f44dd897b13a2054c00280f91666331c23b83f71b962c1c1748db70762378a6dbc029004e00940938d3986b2)) (q (ReplayFast.packedGroup 6 0x2a6a7b9c3650f893a9e57e8b411d4d26f605380a510ee26f26a5c6b51a953dc6413850b1edf23d47b6ccc70c8929ce5648a7299e322546788ab49ed70d044614ea199961eda713cac915352b5e1bd898b01062d0431a8e6917722b5c4718ea10d5a389c34188c31ca63d661c387d09c4f262c1bd86351c4d3a861bd8635131619ec713cad711c63a7c71388c2938f2b244e34e279eb201fc27a86f095af39a45dc898b177a2b5c4958ea11c4d3da64b288d69ecf25946f84ad79d3e39a45dc837b0c6a262c3798ad70ece1c643528e27174219f478789671dd62e145cc8bbd00c6018479c8b8d078e0ce41b584711ecb23ac4614f398876034c1d68e791e8d2b5e7348bb906f618d44c5806100ca1bcc3a1869f1a4619ec0878f6317822ef434f8f0f170a2ea45cc81d7173218d4042808315fa2d042a2807f0042230c12c88eb172a12946e4842b08fe0e2c56b839515b23ce27b1c69f1ec30f3446e4f5f91ce2ec27aec55915b6294e5648a529e7b1a7479e4f5b818205aa03fcafd168201fa7acc08300c20d041a2816a9eaf00742a281130d053d5619c88c29e93142c3264ecf95fa2d0475388c299e32b647a4437b9316029c051806100ca3b3c1bd873b0e8233c4735437b86f639aa7a9cf4514613b5e73087f89d6b029405184771d6a3b5c2704eb5814a028c75a437b86f63b3c4c5806115fa01943168d2311ba19ec78085450a4e199405981291e4e0f1c0774f51814e0294409881d116a21dc5d84cbd849a1f3a1bdcecf197a0184032873f06f61d027a7c8e911853d3644287ce86f718b44c580a701461ea44958bbd010a021c379867d178223144648bb91722258c4b38f0f1dbe2e645c288dd17120edc1e3838106f62e343e788c31e8e22143ff8adb11d21f0c5648b95041e282c6944f4b8d32234a7a4cad711e93d1e21d88f8997b32f47354d4b814e02846a54f4595762ae2678c9590f5132f66788ecf00c6018457e8b4100ca237446b8903121a256439d87c10ca21f3c3e188c304f2082465e82369e830cec4614cf19d9e0214031806115fa2d0404380651d8e39a45dc8f451e8e23843e087c311ae3d044ac873b0a3619442cb88c3101e33c41564f47810a021c4424f45810a021c42188849b6b36d43224f43867e230a7a0c08700ca007c1018597101d3b1e42680a7014a22ec7638bc09e7f18b433d4ecf93163b3c3b387971c4e39aa6b5c2330f8929de53b8d6b06a534de05280a307b234da4d5c9ab01013b3e03080650e763b3c5e04ac783ae25443bd8ac711a52a465498a909e7b18b466b4f3b902e23d279cca2d097128d600e816914693cde40a87b69a1f343c3fc4f359182165467284150de13cce28d87c09e63028c05083df0d723c32797c36f1e5b083c3db4f2b90261f0a794c43111f13c9e0418b41025202cc0894f2591f2086c791cae114220d42571cae315ca2aca790c33b08353c6e7808b9c9e1b03ac0a1498b9e1a2f044c587450de623144648bb917221a7c7808b9d1e1e2e1478d8f1f8f0e235a78ec9ef04e93c6e5de8bc1175224c434a8f1111ae23744b283c717322e3478cc1d71e2f10ec78ac77b11f23c4e6d58a8a9e23235c46e83cd12e13c3e05180a102120f4c0a04f0d9316021c04187230e5a1d92785c94d0c161a4c3bb4f0986821062774c0c51dd126464c88a909e0f04246ca4ee989f61992538c21b0f6d262e7748ba11782262c5388bb49e0b1ab45c24ef384361ee2538c0a7014a23144648bb91722255c78088d711b222ec76f8b9d0d5a0f1c409884d17122e145c68bad0fc2397a4c5c06500c23bcc39d86db0c6a2ea45e08ba10e8a1bcc74e8b9113162e747808ec4931724ec3438ef51516262c53888c51772191427d850b175a230c76f87c5067237d2781c8130f69292652480809e03029c0508eff8a7e1aa42b84efd8d52237277dc68b1df3075c3bd4ef781a60d5277ac6870c161dda779c7830f0e39a446b8bb8942b2b2450a4ef184360d446b08d249ddf04241e581409ddb04240a04eeb80c22bf4084810f01e13ba603280610e861d5c3a049919d76264455e4df580c62bf41028236826304dc09880c2958f37d45634ee7862a09ca772c0c501a60dac5c64ee3862a225a770c50b0c893b7e05280a11dbb0f447274edb8e461b9a0d6c1ad0f6d3b66206816a9daf0f345c84ed587a20e3a4c6c98d14e6191a769c3dd11b13b460e6877e9d9f1a7c7624ecd84b21f52765c2590fa13b26471871d12313b1e4ab8ec5918a2ee251ac5990de1264e4c98a349d87075c02383b7024d3b063058947113d332e6658a9a9d7f0f1c19c83689d7b182c44a4ebb92a6182c44f4eb991922e4275bc8c717220e541dc8b89014a028412982809d6b11dc24584df08a22e52759c261096d3ac64ae891c9d5f1c2c3234ead8de613ec3334eab903a23da754c3391cfd3a9e19e833f00413a9640f850d0f693a8e4ab88d89d4324c45e04d3b9a76271a74fcb911d3b23245e04e9b91ca106274cc8150fae1ed24bccad312f13a5e29f856c9d2b075c25f4e93890a2f02748c1d5135326a40404e8f85820aec25f4e8d839e120c25e4e8b87ba0a2a744c0cf06a53a1e21284b89d0b0ebc21283509d071bd43224e8184a60e4a4cdc99b00bd39fe4638b909cfb2f044348bb49cf723e473ccadb131a282c1a94e7781a6) (ReplayFast.packedGroup 6 0x387256cc94919b50086598802095772c7455d4ab1962a2ac2549cb0d15252a1e59c8a8695032c945404a7d966a29f253dcb3d14f5299e5968a6694cb2c645324a639612298a52fcb0114bd29765948a5c947b2c1451e4a3b962228ea51ccb2114712b4e4728dd295a3124c6eb409595fa0252514cafd145100f6016803c959300c47f54ac185e240d202ac02d00a90146016805080a700b4029404b8132012a024c0990091013604c804c809700d40254049806a0122026c0350099025657b80948033006404a4017802e025200ac015012900865ba802095772d840104ab196b20082549cb5100412a1e5be802095032da40104a7d96f2008253dcb810041299e5b8802094cb2d740104a63969a008252fcb45004129765b68020947b2d240104a3b96aa008251ccb65004128a65a080208117022c010408981120082021c043004101060208020807b00f4010408d811a008201fc03f0041017e514805e801b28a400649c194522702040ca87010126165438984946f2a1c52f49dd950e27724d0cab11341261e558898693032ac44c0497d958225f24dacac113692666560899894432b4c52e49f995a627e24fbcad113ed279656889e493732b444dc49af959226ba276cad909d907fe56c81fe81632b640584a1b95b229f24ffcad9143527f65728a7a858f28dc16349df946e28824e6ca37139916de54985b6935b2a4c4d64189952606224ebca931501269655d89a48bc7299c2f149b394ca178a2dbca630b6d13b651c84ec935f28ec27649ad947a13b2163c9ff058d26964fe82c683ff277c0ff418993ae0622058c9b3016102064d78080934326b4040405f934a017a4cfc99f00bd261e4d0805e801b261c0064985930a00324c0c981001925f64be800c9a3323a468c4d4f91d2353a778c7e11de138d600c8e349c6700647194de9814637a27abc0191ead28d631e8a349c3b257c70e4f3591ce3cd27d7c0431f5d3ee61a18fb89f430f2c7d04dd38676374a720c9611c81375e4728dd68637027418d4319813a0c620ecc09b03b1076e04d81da81af009c06b40d9804e0362110c0290441087e014821e81fb00dc07e42438072090a123c039048d14d601d85348a6700ec299450f8056143a288c02b0a21183604f860c809700940254049804a0122308c09f0c21183e04f860e809b00940264feb85963faa81dc95b1fdd40e61ec8af4a06b029481a4fdb87aa3f6a69bc95b1a6d3e660538f989e1f1ab47874e37806638da716c0331c5938364a68e0c9ca700fc7294529806614a202ac03d00a918ae053862a8c4b029c3124629814e18a2313c0a70c4d03be01780ee81e700bc07940f1805e03c207ac02f01e90cc60528330865f02941974335814a0cd219bc0a5066d07be05181ee83eb028c0fa4051807a01420fbc0a303ed014e01e80529a430ad469041f1814607c2686c0431a19044e01f811284bb010412e45258066149207bc02f01ed0cce0528332847f00c411f41f3814607ca672c8e719c914ae019852a8a4f00cc293452d806614b211ec031047908e60188238847700c411d4237806208da7ebc0a31fad3fb60178fec9f0316ec7c050379f3e321a237c03308dd40d61648332a067075c1d684b8a06306743a1902f80e211d2816c04f028140ae2a387d4a05320f448b50278bee17a445c5025916617ac45d4fef91ca3fba811c59311022022810c4ef0fa12aae55d8aaaa03f14543e2501d809e050a80dc2410a5e1f4280cc2310515405e40187c2a02b0d44505cac914152a9e56c8aa6a027062c26e501191923072807c845101216ec3e0500d837e106a805c6210f4d37a648b8de91231402641f884100e5401e1518418a00b151c2fc49a7934e0202801c2cf055d40060e487809fff15642ad84e70a213ff6387844311f13fee067844306a5268e02f8a8713453fe640b88f69fef1be46354ff58f3e22ea55ccab915762a3a7e2cfc511293fce0f584de92f325e40064317862e267602f899d140529065608a409fe303141a94fef88a2245a7f6c0b5031a03d27f5c20304793fa6104820708313f9e37c88f49fcb30744648c789fc722f433e4fe1822e19f431c816c9fbf0aac20c4fdd8a6e19fa7edc23315e93f6631a88c29faf06cc0c581f09fab1bcc79d4fd389f617ec2b54fd186823ef27e7c5410cf53f362c884f89f9725a431188b89f9318642b64fc7912e3f1647b8fc39b562ad27e0c51f0f81353e2108419031e33ba42ec8511a9d216e42d807110b929165688a449f7f239c4054fbd84a60e2a7ddc7db1dc53ee612c83929f6f01bc036885e9f6b1b9c16d818f1a1201ca251c1c1038a348a250c4a3011e12827d9cadb151a1c3c47c817f0ef53ec618a847f096d3ebe24f8d0c9f5b106c20b88e905fa0aba7d5c7370e6a01ca7d4c7310e6601ca7d3c06f00e211aa7d2c1c509493e8e1b68369033203c27d0c49b020a0e327cfc8eb18853e7661d842b189d346e68d8f9b80661f127ccc5c50c493e5e4a58f469f2b089c3e14f938c8a3e466b485569bf301046fc4f8f805e00cc3324f8d8d0e3b827c5c6a911ad3e26169846a9f0f18b434f86629f0b070434149a795a2269a7c1cd6106a13e0627885989eff320c35a8c5a9efb00bc01986669ef719146b887b89ef335a43224f77903a23d27bac315113d33363da8a9b999a))) (q (q (ReplayFast.packedGroup 6 0x1f1c8eacb21101d474e59087c2a3a318f41a288c2a39f182c8e051cd909a1f0a8e1c6fb2385472e23f91c9884a40ca8e3c607103222528e2c3431185470e0a686d0a3831f9c88d51bf808e155a8dec1bf018546ee8d786eea37306fc37749db83b226844ed51b78efe16b43bd51b584b61f528d9c0f9024546c62ba8808a35f063405a80eea35b27fc51650f1808e1564878855aa13f00ec01a909f16b546ae421891aa35314bc2ac51a784220d528d2c8430f8d3a262178e88a3470a347df51a1886623dc15c83fca33f21c4856519d88fe46528cdc5b90c49466631a914ea32f13f432251958856464e0eb84b8a3232e3400a8019002e298a7fbc7091fed463e1e590d0a31b0ffc1a98a0b14391c5638a89871505462e00b8a7ca3132b7c548877aa1bb1c3486e51838d42460a8c3c32b117546162ff877ea30704241c68d9507220d0c1a2865f09de0102000c027004a00040915181821204fa8bfca0f1396048a8bec5210cbd45ee1088ce2a2f3146c32f5177939e266a8bac0d506ad45ce31a86ad21c945c606686468a03269c2808ccea2df30344348c0ea2db0344093516b8de6108c48c516991c6246448b885919e914064cd850112f1459e64688691915459688590f6a2c702bc07e4775941e272c6bb8a0d14aa034c34580470a163b8470a87750ab5458627d87c4a2bf1f348aec5451a35456e4d38ccf135625f44cd910b0a01456610382ac9b2303e46c84e199c32337c70b5157884a44c28aacc5708f230b28a9ca770c8d45461a1834514f5453e0848002a29b18d48a582590d061d8489140038d56000a8a5c2590a8e448a8a4c099013a09d28a3c1450dd545164d38ccf1336442c286864c8a031404322514389f61f1a70bc8e31c2d45065458ef4a27f2e447878b84a27b142c3de4b2d9652210c4268b2d10d22cc289dcc9710d2325289ccc4f10d2314289bc3e5079a2f1a70cc8e30e52386289acb01221f0f948874267912a099c44d51338d82235a898c0d3206644be6f98352a25b0a847df512b884a073c25c5129885e449e06a8352a24b06e426f51238032005402051218ff216a43fe511f90761f0a88ec8470f8d446e023855aa233086c3de4fb591c6246448a8fb50dd5445e66f8916a22b17bc7c0511385ae08da888c8770f99443e35688daa21b13ec324510b8e161c1c674510994aa2722883cd6d0c9944162858a730c89440e0698d6f21ed440638390dca1ff1f8469250fd9dea2f6287dc60b0d2a1dda87cc109027943de3458e76a1eb034c5e150f390263aea878c4e70a6943be3058869112943b634f88d6a1d72a646f787b91dd20d52874c0c50cc9439e31686a121cb042433e50e3818a43862128352a1bf1a8432f50dd8c0a1dda86dcf3d1a9a01742fb81c30ec9436627d90d78f8a1f0416c8236a1ab393431250d3862a12da868c109071910b621690cf842e0d42866c27504e607ec12350cb862a2ce271ec8e1108638f47d58914a16b432430590b5184d432662283cd1835431e64f860b18c138f642c88e1122e0b5c16687c71016203c28d85f11c7943163bb90c380461912860ca1d14fe39841fe50bf89f642f610787c4a177264c57750b98bfe26a285bc315075612da85ac3cd18a142ce18a8ebaa16318c428d84f8a15f179c31250ad86162272855c48f091a26a2854c99d0635269610c8427061e0a444d250a78d7242961e988daa147054467150a18d72426284fc60b0ab1427604f809b0efd426e47090930e6e1cd466f8245122d2e965d28019002a005c51c509987ca236a76bc9fd154a3b5a84bc1a5015e05dc0a949a59042269284ac3d311b1424e47089151232119466f50919a1213e42e485c71229423e0ec898713b54236383850d0c89422e37a8646a11329cc53f5087884a2d52707ce0f191d421633284ef0cfd420e64786f9190542062f485f30ae141fe23c842b096d41f61558d4ea0f7182430189a8a0f3159445a507781da117c1b55075984a20746115073877a011c13a507199261be4643506f993a1f7c5fd506d837207c2835c85d00e641a629187c6a0cf0bf4180820ca0cb095c3ea5063855640244055061a012202282fc81116820ab282ec5f30bde13e282dc043007e19fa82cc8c9178d415e0eb877ca0ab322c37c8c7ea0a711fc2458c18a0a34134827cca5103a3272826c7b51939412e4648c1694bb1ed452e4feb9fd6327c40e8c969f3700c47cd50498c16011c2ac50478c62230a822d045208e1a4c34c8bd2a08f317434b8bcca08b323c5ed869518c9410e28e856aa083144c2b5503f8fb61f9464c503d867a230a02ac0a100a940d681a8be307422f0a81ac3b7073e2f1a7f5c817104e32527abcc2316ca2ff271fc01f0416165c4084e1d8cca066c32f4dd7867e18cc46146d993161c8436c4dd3821e0e3266dc2c910152a0651c86f915012e06278851716d92df679488f5104e302a5bcc431104e2d946c688f696eb0d2c01f804107212dc602180410fa92db64048b4110c92c861018b2096d32f141e98bfc96cb086c6944b6198460f4c5ea46d98db21c945a0807296bb0db41b582d704712d66293865e96ab0eac5a8c21b06a12d3623c839f096d2d262ca84f8968b1ad446e4b4190120b3c4084b3983ae0edc25f4b21859608da57ec9611c7d2bde31b8f56946b23ac51a4ae591c6) (ReplayFast.packedGroup 6 0x2c6497c8b25260a23549848a3d0eeb086c3ba8354a61301a40168031260f0a1c14582f306654c1696d8b1d001e00440098b11150e29744ac8b250d16034c4ad8b1503ae24ac4ab8021075a45ac58c860b13061bcc97c88bf1b222a7c507835308463c0c48d4d919182272c54881211b221dfa97cc0130022003c5888a8714ba255c01089591f362ca43ec8a6522d71aa49774a5d801e00440098b11150e4b6c58e88bf1f36235c46c8b290d0a1aa435686a5072a2c6452f8b250a16034c8b592f9160a0f8c1e88b15161a075c52e8b3d090a24fc898842312321bcc326898314f2153c4e6812694bb236496d8b1d1f362ca446b86850d520e54009800f00221ab452f80d316222a1c58c850b22d64be458283d1161a0f8c58a86a5164a22fc59e8485127e44c4211891710262972981c6f30c8d4c0649d8b3ca2d722fc54f8aa11aee28441a9916b0c994bfe35692fd87ce236a97dc93d16794bd69608a3c9f07086c7c19118a30300bc016918096234b6c58e834d002600440078f9b16524bd41ca88dd11b21a1435486ad0d4a24ac58c8a5f164a142c1cd83ad01a61c245498ab10c9a0d044b28a731622008456d8b7ca5eb00cc01692f525ef1aa429f856ea5eb3e6c59492db163a2c6428592f5141a283c67d8d7725ee4bec58292fd11ba1a14352864d0e122c9297ed2db163a22fc46080130022003c1f383d114be1a3c32686f30dfe1c2451c8b250eae1bac35292a50cf94bee7cd8b2925b62c7497ccb190a16086c71087b8a5ef2c647cd8b2925b62c740098011001e034c58086ad11ba0f941f38b15147a10ec77852f59f362ca496d8b1d0026004400792f501a62c0435688dd07ca0f9c58a8a3d08762d4297acf9b16524b6c58e850b005a004c008800f00620d4c1aa843b04362ac45828d9d07c60a2c5928307065a1c2434380210c9a209c3ec8a751e8a3b028bfd17f06a92d3618a8b4ca5e7142c4bb52f1828604fc0da81f2a5df00cc016806b0ade477c2b952ed83ae39dc975c0230ef54ba610d8f7aa5cf142c7bd52e5956a36ac47f52e38a1a141467152e1961a232459e52df9102417a96ec5ef0ddd4b6e460869f1f1d4b6609c81b903e54b5e34d9244a5ab08743db52d3908e211403952d187be4b3e075836a90c701bc0368862a59b119c23480729a4f245c48a846708d2349a6d1c917122a1f0c0ce8da2a5971bd487b4a7794ee1922964c41b059a1082963c66518f1400e790841f05f6400a962c2330f854b0e18a87e511394b0610d9248a57f23a446180b7068e010a95ec7db10d21ed495dcfbb25732a6455a52b7887e074425f52b5927a396c5718fbaa56706e40f752b18466211c422836906da06640394ce1842a3382957c441106623da956c3c70715177601d8ce90bb94aae21886ff22a54aa66b68646a54f0f5c57a52a58376044a2eec5dd254706c466752a184a60f44143529f818e0d4a94ec43b075a405294dc9651ab537363318665033a373282fc8bf20bd4a6600b8019007d4a5e0f68142a52b14943e4529390ee1f3a948c20f1a514a3e01780330cd1381e30d8e06a51b1ac452b528b8a461f02944c09f0132156c5cd528789f6482a942c6210f554a0e2778524a50302cc077527f865622da93ec1fd056e0a6293dc7d717e149e610787c2a4ef083c7954a9d92ce4282012c027004a2a746a8917f15fd49d64b38a56a4e7209c44a50f983da43e2938cad513fa1b3a4efc9df15c149be0a8814d01ad15566a48554a1f30f2c87c526d875a398a935c95911ad49a62778526a4cf18bc38c8662a4bf1f6c92f52658e662462931c7a524c31eac2f48626a4bf086c79b525d87623bda92dc6bb11ad48fe8498733247d49663af875d2245495e01a803916d6495610d8270a4a7034c70a5251813e027444e4dbf90ae36fa927d14904362eaa926c1a503b5492e0c987aaa493389c3db5237a46e210c01880330f8d48f691e80a3014e262c3d552478e5a49163168662a48707b43538eeea4832ad444a523fa126445c2318fa8a47b028c05387a8a22f238488b523b91c6386a91cc27504e20b8c18d51758dae1b3c0a8814d0dfa338a894c42f22e9339e216912906aa339c4cd523791c2350c2328afca46b22f4331523387660eac62952318c5a45f2917c8131235335e3518cd6a45b0edc8ce50f18d2a43c2915c70f086a23e28f0c60b0d2a43ec86e877f0e1e4782914c5111482267a913c311113d48965468fb321ba266a911c433244320bc47b521f876e075c25e51d391c2210c8e9880aa43b197c90dc4f10b76149a8c9c47f23254866789877ca42f3c4c3c05215a3123ca2909c5210f8948464c98a94a41f083c8a1520d83aa06143bd520b818a199a904c62d0d3a197a903c99f14823ffa902c6a10cc5480e31787230cc546ae47091aaa40320b444a51ff9b1a3ca28fec3b11cc547ee2908664a3f30c444178896a3ef1f9c2ac51db9a463e1c05991daa3eb1a542a851f39e523c4c3bb507b813e41ea8f8c3ad22ad47b602391eca3df1b0446e51eda236156427e8534a3d70d141a18ab0a3d31aa466b51e793fa2a228f2c3b11d1210b467451e388fe42de21290b6a3c307344d451df8bce18a28eec6b522f9476e34f862f1f0e197c8d780ef09de395c374806f11ce17b42cc51b9a3721b9a8ecc83b0f8126d64da80d6a3af)) (q (ReplayFast.packedGroup 6 0x3c9cc8b3526fe28f43ed92c0a7331f5c4694a679f362ca497080130022003c413881d1662299c43b897b267a0fc26bec0130022003c03392e115620f349864b0592be245a134cf9b1652019c98592e100260044007826915620f341e48a7d147a1f7c540c8d3158a37bc72c426981a63e6c594930b160a086c6b780d304d2192251cc50b1ae64cd2134d30b01a63e6c5948b05043635f451689c50956019c1a6811504be0fc40098011001e142c5328355141a33ec73b86f327321aec46a8b251502075c37a8a87024e28e44718919122a108c40984bf04d21eda9ccc0d31f362ca49858b05043612ac033834d022a097c1f88013001e00442858a651afa2ad44f68033005a15cc2fd93991662188c5928f7d26b62a1a9cccf9b1652086c98583150fb62274136939790ce09043e752f7806600b497b539592b2496a582cb050026004400792e100ce0f44986538b886e08741ac538582224e063b1867c9ccb004c008800f0de61cb473252db861e0864136516b82220e4a04aca650d3a3e3a033cb3d00260044007806726fe4b6a033d38b1f362ca49c2809526164b8452e8069002600440078a3d272a00844628b352702298c5bc8a3b092627441c5825b0662019c4b3916aa72b4e1404a80130022003c96d86a9266d4e2e04a80130022003c5438b3d27064b6a9c2d38b1632025498580130022003c096929726d34cf455d5297964a3e6c5948011001e004c9c08a630a164dfc51e821b252e2a7c5508d771422191437986f50e1228e454388e312b64da448c52979f364cd4594412d9f362ca4008800f00264e045318b1925c24a5c4b38a5f251a2c7428580d31ae6004c00780112702298c9708967251a2c747cd8b29266a4e12033c06711be13840da812ca72713fc3dc539181f236229c3c61b11614bd60eb8120812b004c008800f261a004c008800f012a2c9497a8a872613256446c52f5812a2c94008800f00264e045318b151f362ca49c3896300424c2497a87db14794e1e04a8b250d4a237a97acf9b1652004c008800f104e2b6456d937f25e9025659e88d9002600440079391150e255c010938114c64b849c68b1d162a4c2c52e938714be034c0eb8095151a2a544e38993024203e41c68477097a0c549c24095962a004c0078011270e297c0eb9391150e255c0108033005a4e5404a93930efd025652e92e1001e00440099391150e4e3458e86f5147218d447186f3162a4e1c52f81d72702298c069895726161d143b48d930dce4e5c4e48a310242472c07c8a3b071a1a0c0b3849d01294e5e009800f00224e1c52f80211f362ca452a88dd0d522c64984850b0fb2446c51e5395806600b40098011001e1e049c9c5fb0c1629943548572a723004400780132702298c9c68b1d162a4c2c9c38f7d14bd4e3e7898f46a71b4cf49c5c011001e004c9865389891226a2732ce65150d4c2e1ca80130022003c9858b352702298c9c48a5f07624e129c4d30b166a0e549c3d2e10d5a46029c2d37f16094e0e4ad88d8a7032974017803106d94dfe970802d00624a829bec6e70bee20229bdc7cb0d054de617a8332a6ef0f2c08489d0a6eb04243538116825b04b435281f0a6e70c5421d8fc6a6e312dc9b7c8f726db36ac516536b879607b426c536988460d429b3cd0b16794d9617682e3096d174e2e98610a6c713f4671536188ae0dba9afc93f16794d7637f88f8a6b7255c46b53598dfe191a9abc3150c162272867c437219d4d5621b835105770aec25b535392961c247945351855210829a7cce913753ace1cb8adb15c2282c50a899306a23acc1bb534d945a36ac7a3534b8606129a9a4c8e111854d1e21d8933096d45ee10b917aa24f10e4893534591ca246a9a1c1c902753a1e1cb84791d0d4d0658a893916794cfe0fd8ce29efb10ec06987090d16454a540cb25002600440078f7d15014cf634f8f8ea677239448c4f498d1e3d2299cc21b1cba0d523bac0d30ee94a3e0338033005e01ac332928f0c5e1cfa94bc6bf252d4cde4b288dea66b086c87f4e799cf223da999c8691a2d4cc612e87cea65f21cc4d3522188824882996c033005a188c3518572a65718bc3334a23930e288a702c95f1c094be6019802d25f238827c7c62d1f1d4a5e1f29296a6531c4447a5297805e00b494b53278d7e4a5a7bec0130022003c3848f7d0c5e2aea992c36d09820dba991c4e90af911164c38a2308894c8606992aaa63f2974017803108c20dba98ec44b08314c6e17b8330812b17b404a512b88fa44aa98cc4bd02fe12da98bc40b05594c564b08918a627093c24c8390a62324d459e530f8552202a7bec0130022003c37987091efa2aea52ec0130022003c52e930d94fa4c2e4628b3ca60b21dc02e4e1f805a00c470f52f98c4615ca977c1c5037e107296dc8c514f9387e196828a9b231a94596c9671be12c466a28a3294bb2974584833925c1297652e8b010d5a2c3659e88dd07a623245864a5da5b62c7470f8a5d0d522c647cd850b16512976007801100262c445438a5d12b2255c59692ef14c92cb670f800f0022004c5888a8714ba256459292db163a1a2c4ad8b1503ae034c1d692f9167a255c010892b0062142c3058b291b221f0c55e8813165a225270fc0330062387c96d8b1d001e00440098b11150e29744ab895912b62c541d680d322d6) (q (ReplayFast.packedGroup 6 0x33364138ccc9edf205c7b753b78dfe23d29dad36d09714ece3848f3a9ce71f6473953b18c16142c44a92b90f694ebe56e88f4a75b1a9491e53ab887639e29d4c0eb0cc536e64228519101217d427c4cdd89260f0403693a7031a064c66e841709b223a41788db906d14e9e1e0836aa74b0cec19c8c19274710ac60b53a1865a22ca9cfc465166939763f0821b1cba421a9cec3d111b14e6e22b833b08314e6640a87f6a71b264c25b537f833638dc9b4c01d01e14d9e8d683fca6bf23a4155880ea63f0db41b48199263d4d0619d8369267b114c22a8072a65b0cf41b683690f861f140cc85c9263f0b6c0394ced90020b646768d4ea62f0d1c1a48a92a62323d447c882d086a266a987c3dd07be0142986c9491f8d39ce40a8e72a60318b4980530b8c7a1d8c0b286eaa6031a7c32f52fb8b96067403952f986764b3a97bc94716f100f65c8853f0d46188c97b857100ba378c3e8887f251e1d7c3408107021a0144126803ca5ef007c31b87cd0cf61f4443f909aa5c34b4c47287331c3633cc96ec459122d4b4e4728919122a116c67952cd91c22cd42348918a57f246448e88bd117e199c3df836ea563389c3dc52a385261ff294cc2510f9d4a5e86e87770ef617fc0bf89a8a51f2e4400b801500322a4a946cf3d1a9a070c0894b0d867a0cfc5865259a47e315449c8cb0a47f24b44a28c56a4770cfc19e8b710676417c8ffc4f50f99460e31189690f55460601580290f7945a63e787cd0a720964021516580be2abc41a4ddb90ce376a72bc62f25ba395a8a6c0230c8d07560ea870b0ef5452e05c80f2a26b0664077512386da02e46be4d27862626a2007c00f1a4d445e00792cca137003c92c5093801e4a626dfc00f1b7d41f600792d2a0d7003c88b5063801e426a830c00f2561368e0078da29b9b003c6e6505b801e4afa7dac00f1f69402600791689fa3003c8c14e19801e386270bc00f1c2d3eae007914a9f53003c8914fa3801e45327cdc00f20d53e3e00790929c7b003c71e4e6f801e418a732c00f20f9022e007808a9cab003c83046d9801e1b62044c00f011100fe007803e96eb003c5ba408d801e0232020c00f008138ee007905a8087003c0214b71801e2dc26f4c00f1bd1387e0078faa90bb003c42e4e1b801e3ea26a7c00f1a9d36de007923a9b5b003c8044d7d801e3e8a68ec00f1ca933d60078e3a99e7003c6db4cef801e36b2671c00f1c352bf60078afc848b003c1224ae5801e2b92670c00f19e9337e0078d1c80e7003c0394b3d801e33ba59ac00f19bd2cc60078cf2809b034c0eb938b024e45944cb804c931722fc46086ef13161bc2594c19d03221072592c00f0082010c3e84b1d8b92149a586c00f11822c3258cc5bb0b2d2c561669316961b1a7c82d4b09831e05aa580c72d1577257448a4ab185960ab2543c8bf06d529f60cb81f094cf06440b64a6583260daa531c5d52545297652e8a7d118a29ea52fc36b06de0f7411c4a5d801e29ec01f80411a6a23245494033801e00ca51ec3c3047123fe21d88fe825b14342828ce08067258491f40318432084c671402d8792124c7e84021842a0d52009c0d31471004635d9336801f00b40098011001e00845928031150e24c459e403180422c94016803126be2c52018c00f002600440108b25005a00c453e8937167900c6008800f00264c7c531803116620084019802d12564b8499e83cd163a3e2c89a8e1f16324a5c1d88a3c80630084592930100590086008800f00264b84016892b025a008452e8b350d4a295c0188b1494bb4c440164a3b82220e32096c013001e00449868013001e00449708a3b156200cc99683cd025928ee016892b167a24e459a856b8d4a235a019c02d25c2004c008800f0d0a00cc580856b14fa46041e593408ad700cc5808685161900ce342802d12564b840098011001e28ec58e868f0d221a2c5328b35164a4cb40188a57156100c60098011001e008497d802c805f259c946402d80621a149708033005e00b40098011001e297452f8a7d0d1a1a443448a6516022c94084813b0a7e1a043c8856a94bf00c434288dd14ba00c497080130022003c1e98a5f0d1e4bdc5324a5d801e0044009938d157528ee3428f8e80cf47fc6944031a5c2004c008800f00ce00c458083d32619174e4748883261d00c603392e100622c240098011001e0f1c986426994d60256023911b0ba6155a035c833087a23da018c00f002600441348abb1f362ca498580311bc201ac53e88d30fba0252035c00f002600449b440319afa00c40078013002209a455d811514ce2a1c52e88e100d318b44614031801e004c0088269157635f49478423084a28ec99e800f0022004c08a82691576299c54388e515b628bc255834d00ce3e6c034806b14fa0fc47328b2503ae00c442f8973122d00c6970825326162974034802d002200c41428307064612f41578e6e9ccb3e6c034806b1cca246c48c895d10bd4a3e0078013002209a455d8d7d267a2b6c517800f002600441348abb022a12ac1a692e100ce4c2c017802d006229f41f88253050a0c1c25f81d7164a399496b4e2191461e9a533c4ab069a019c5338e2115b64d9a710c067069a12ac53380130022003c9cc8b31261a23bc7cd8b2900260044007937f147a4b0471086b525f24a3a9cccde126163e6c59480130022) (ReplayFast.packedGroup 6 0x34c1cb8b8517220e1c09c54379d160f9ca1ac6ad27e93a2e5ac8bad014a0284745543381d60f6c1b64f2388763c8a75cc07f1d7117765e085dd118a2ee476f8eb89d1708cc745542d886223da9decf870166348a922c6b91a970f9c46e45dd96b22eb45c485dd1a962ee43f48b9d0a7e4ef26a5cb890bba2d645d68d4b173a1f9c5da8e9d17221a7c46e83d3248917762ee8e6aa7bb082412e4e3f818a272c09345dd8d3e23741ca82ef17522d645d68d4b173a2e2471f8b850d2a011c04b8afb248a2ed44a3860b27ba2e640eb83151eea2adc55e8abf12fe294c548899304e609d488d85590f021dfc25f84bd256e0bb416085b10bb94f761e68e9ea48b49147b48b98a48b2f0492293dd171949165c282ef1752075c1ca8b59175a352c5ce86951712011c56b8d0b15b6271c0938f31818a3e1a71fcad7010a020c0438f310d724644a168bb5178250c45cc8d0b08760eac56d8a0b1c7e4912a18c965213150b6043808501063cc48c886b916b22eb46a58b9d05de2ea4305942d173250be1f288dca85b0bbc5d489471eea2ad46d58cd896b32d645e0542b89ea417a7c1c3991f0550a610182389447115c48d444994461122a13c2ab1015509621d92c128472b6c47b54219ace1912a0fc24b0715507600d80f4a83312e425f82e506314fee00d82011af93c9e31c863714513c6e285870919993c061778ba9012e2bec386870f1d8b261c4db80d896b32d6476244a9895213625accf011e362e849fd8b99283250745ac4eef8cd2198c318852696b301943d68ad716b2028c05080611f0e03bc7778f26931f0e644c7541da7f62e64a0c941b87b22372a0ccf1b0d3e2e825acc01d0c662d627a8c01d01dd3c6e1778ba928322ef44988f510e1223d456d8a731e360bbc7c68ba8a8334fec5cc80850106021c4ad8d371b7a46445c488d928321f8478d541985de2ea41ca83e5170a1dd478d54178e1223d2a0ac7e1008e0edc0eb83150c161dfc5468a8f12fe294c7a2827522361ecc75d541393ce091aa08c6b911b9503615f82c5097d50162da85af0f0146163a69184a7f73ae49fd940517723b7c7808b890fc22e72a02c7df0fba2e246608b9ca7f73ae41b982ef175224fc25580850106021c4628bb915ae44fc76f8f0103ae2e245ce83b70d2a502ca0284a5281a2e341e3940f17424feca008635151a2e9453986f51dc14fee0428083010e230c9fd940311d6102456d8bbd174a3b945399358a81f0f1c6cc540d85de2ea434a804704361dd45d0862d1f0e1a7c87580c5138a049aa05cf0f05de2ea449f8085010601840438341068a0ce45ca919101de11fc8f88f87174150161778ba91d720dcc89f8f01173a1a5476f8b89008e0edc0eb893f0f5a018ca0580f9024a27144e38dab145e2a34a0093fb172a50148e59193070209645c6842304720da2a05c04705de2ea40428083010e372c1c991910482086c3ba8271174227b4316869f21d5502611f820ca8030bbc5d4893f227e075ca005407875a3df29fdd4031ed64fec5de540585de2ea449f84ab010a020c5ca84a523962e34956c3392559500e4728f6aa8030bbc5d480850106021c31a862d174a2e843a4868b0dea1dea9ffc6351ed53d464138f5117694ff640e8eab0f6e108c1078368a7f70bbc5d480850106021c47488eb17622e9437c8f76a7d7080411c53cd9056266a9e4c63911854eb641e89149e4f2b5c03293010c5a1a7c7c3852709de19fc79388dc85df0bbc733cb9d1cd23c045dc42ef85de39aa71fc0c506a603ac5c6437b933a0c62177cbc11d7238fc5ca93fb27922f0423f80a306f6029c9d68ba10d621e8c3a28963176a4f345de842b1cce0dcc76f913f17124fac02387e7062a12dc5178a2d145625fc4ff8d5f04e609d449482ef10d243341fe89e713f249f271fce3f17814fae9f583a1172138fe9d68ba1118a2ee431693c912c62ed435893cd177a38fc9fd8e6711922e447b58edf11d22e245d887e7102e4dcc7018b8c9cfb3fc47c34e3fa79238fc4748e7ca7c733a49f14e3fa79238fc73ecbb11cd22ee44b18e7c9c7f4f2471f8bc112c63b1271fd3fb0956219c9e493ad17424f344b686b101460dec05387a3275a2e8431687571c7e230a9fdd3c91732259c7354e3f91d20dec9d68ba1279a021c0328e3f0692197c5148b818a362e0291ec01b02d5399e9d68ba1279a2ef4495923d0d62399a1bdd3ad17421c641bd53f9887e1c4c47c53f78e22141c32253ad97823b145e093ad022a232489f53f5814602840308143028202cc07a53f387a623729f8c8e91e41349e1868d26a7df20bc18988969ccf399c5dc53ed939a048a9f5c3b71dbe2e229f4c0d306b14f9e1e48fbca7cb18f40b488eb0dd54f8e59f8097090e122466753e1845a0dba9efc7e727af011c1db8d46a75b2e149e68bbd014e028c0428083010e2b5c7348bb90d4a4eb43d1892b12ce1d5c5e08b99174a4f5c3478f1aa7af4f5c5c688dd27bb0f1c75c53db95d22b9c5398dab0c8a23d49ecc4fb1bb94f5e37f80d327ab3d1c9e9ccc726b14f4621588f6a79f230431c80f106dd17562ea85e111294f369e489591cd54f2e2ca86e6a7934eb473553c789e6230a9e2c36d016635f29e1c1cd0ef54f0615f84b6a77f1c8c1bd53bd814e0284290856ca77720743db53b9826e03da307ca6b0c1d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a42173ce6b05ce019469b8549010a021c4428b850c5a018c03282e710c235945e0890116b22eb4711cd370a363ae44614d6585ce019469b8549010a021c44290ed170b1494207c4ef0f9901fe69b854900c60194735840f0a4a01fc2ee82e710c212a64ad90ec80ff39ac05380a500fe259445d407f9a6e01942a4840f0a4a2f047358ad709f60bbc5d480850106021c5da8e230c1601fc5d8886901462ef44ad8eb51cfe238c6de90a1174a2e245c287490fce1a544948d652235028e40b80a080ff34dc0328549081e14945ac8bad1cd61f0c25480a315ae22fc03f8e7f92b62452254cb59175a2b5c0308a29045a1a7c7c388dd07ca03ba051c2ef1a6e01942a4840f0a4a39ac56b8083010e18cc46188e70eca4ef203fc0a501460214041806300c23a9c03f8205046e28a41f1834908e612a2207cb59175a39ac69b80a501460214031801f09e239fc7498e9f12ca256c45f8bb5177a028440b8bb1101e0ab458a833b081e1f0c11b83e309b139fe69b84ef010a021c2ee82e71cfd3a7e1778ba916b22eb469b851b17421a1c2798bc11cd613ec0428083010e3a4c495896512b62ed45de860b01421c2440b8bb11186239c5d290c31be93a4e00f8b59175a39ac03188d90f860f646de82369cff22143e64df58e921be43bb4d379cd634dc6fa8edf1d3d37d65ac8bad0f82177417387c5010a021c86b82011e9934de031806516b22eb43e085dd05ce21845da88130f8a083c1778ba91ad634dc5c48b990fce0c5475d8ab712fe371c6998b849bc30f7c46e4dc7808e0edc13a42e796b22eb4409884305cd2e7619c8109078a0e3a59fc01b01dd17765ac8bad10262134173439d808e371c77b42e7977a02866f0839d1bea0bbc5d485dd17421c245ac8bad167e028c05080971cd22ee474583d917123bf45ce86871cfe0db41168f271d2650dc56d8add15be294c7a28a911a7e2ed43f3860b1d823bd43c0889506220b9c3a285d5034e333c7598047170a1ab40a14eb385de2ea4343809715f615642ad852f0a0e33a433d81d31e093a5e3f390ee9cff17745d082ef17522d645d68e6917720e746f083d91dfa2e743438709018a39fca1b8adb14e645843264e7f818a17745d082ef17522d645d68e6917720e746f083d91dfa2e743438e8b171237d405280a3010a020c043822d06ce3c9c27188c312562594a1b8bc1176a2b6c56e87e70c1629cc7a2889526b221a47af8ba49bc30e742ee8ba105de2ea43848b59175a029c0508b99129639fca1b8adb14e637847598bb90d12234c32284fb1ad62e243f48e9717393acea1b8ae113262b7c5488adb138e29cc73f82ef17522e644a5839d1bea17745d0870911de2d645d68eb3045a3a745c883c71d162e245cc82ef1752018c0308f271dfa44fc4618b9d0d16075c0238127024a3b9407c84710812372a759ce8b17122e645d082ef17522cfc04b806300c22bec759842308e23adc4618eeb06da0f7c5c2868b03ae2ce432386450f021dec25c8309061e03442d58ce914c53bae5d082ef1752018406283630172191c078868723de2e7275bc409178223245c883c71b963bac1b64eb397420bbc5d4836906de0f7c0628b850d16191a73fc39d17322d645d68e7f17720ee45c482331d6d39fe5cc8e8b17120edc1cf913e873b4fd404380850106464405280a11cfe2ee41d9839d075e2e245c88e51173139fe0438085010646442ee8ba105de2ea43848eb3170a43dc1d6839b14e62e645c88adb1cfd3ace0438085010646447598b9907560e5c5c48edf17214fd60438085010646442ee8ba105de2ea43848e69177250e487b8b85286e2b6c5058eb3173210ec1a8820f28764fd41e98e9ea8772d645d68685287550de2ee8ba105de2ea43849436a87317745d082ef17521c245398adb286f2f04754c93111e939fe2ee8ba105de2ea4384929b1c4623d26facdf5177239fc0438085010637d45dc8ea9232250dc5c285dd17420bbc5d4868912861c244778b59175a018c03083f3086250b42398adb14e6282ca1c8351041e50ee8b08644a873021c04280832322029405180a100c20e541ce83af17222e641a284d901ea0e1409c5437a86e3aa45c654378bba2e841778ba912860ed406991071cff2e541a08e7ea20f10c473c4df58bba2e841778ba90e12021404180871bea006c00e80b7069202f419f8345172a46445c8843111fa2b6c5059107170a50d6069839b06a5441e5ac8bad01460284031813902760f9c36082371a3537d66fa83391d3d2d362158b4c9d270bbc5d4892b1296365c5cc4df5a86e0bbc5d485dd17421c245ac8bad010a020c04391911bea3a4c5c2868b01a61f1427d9107286e37d45ac8bad17123a4c5c285dd1742021c042808323221f148fe8431172a0d1c1a08a2904ba4082787ca7321ed3ace1f294349d27177403080f5286e021c042808323222e245d082ef17521c2405180a11e1e50d41f28b99129610ec47f8e930d5a04ea749cb9101f23a4c75954378bba2e841778ba90e12018405280a1010a020c0438e8b232203d4a1c8b9907c636f4145892b041e23d456d8a0b287650dc5c2543b81a63bdc1ab839b08622e441a08b94a873021c04280831d1646442ee8ba105de2ea44a5843b19b22b6c5059439072a0f9c7be8b84a873029405180a105160a24107835706a2) (ReplayFast.packedGroup 6 0x17cc2fb8ecca89b239c404544b978233a2a24c0611c3e2182a23c5c90b96199aa22c06104664b143e285c9263d510e3d287a90b86189aa20c639022550fe4b18f8aa67b018499e543d85b60b641b8543b9c1250e69b693d0a01f238480754378e123ddaa0bc0610ada15a43608050a817018459a880a9c43228471054019262505a75bc061071e1f4475b87cea20344046fc53f5a7de19f4316863901e14fbe0598112a01b071480653e38fa21f34180825ca79f198c33386af0a4d4efe030872b0e5e01ca9d8c80f10120bf4156539b80c24b3448a5391a4b232b29b9cc2f127230fa99dc0610a4245f43e087c51c3a172c16c8072a6270f8c99b52f58bda13d42cb52ed803e164415752d580c21634039871f02b61baa961c10f07254af611390669ebf06ec7af52a58f4a22b43d15247832607ba916c74f199d47b60b0841ea3970a8c405519d9822231460a519b8a7619ea4f0c9e513c1465621e8313096d464e1838288a3231e2426f516380c222cc458832b0c42386c122891ca2bf043404451598382030a89fccc711e944069b68dc8a1df17948cd50cf97fa232460a50c585920cba850c8c917f94216030879103d636b445b5073839e41ea7c8c0471f21408e49787d919993a9612682868edb1a9433d418984b61f3a065c9470e123ddc56e8aab1a2e344c56a89fd1e8a2b6c7138adf103a333475287b7112a225c28281fd056e180c170907b199e27e451089791a4215f40a880cb238610d43b68188a04316f42cc4ff79872086c5f24f579eae2f8a7ecc39707562f8a7e8c06d0e853ea661e882718713df606991069ebf02ec0b54f2798022ff45e28bff1e370e8423c8df89e0b018400a90929e03086c0504eeb9fee31b437f8c7a9dcb11bc37886e70322171c3a14edf820e19f276cc68b25d93b3e127838a9d8f034c1d692f483eb07cc0fa8193009e04fa75cc19908e914ae2b785710b8214aa75bc1c11a193ad6027828a9d670c042ee4ea7822219f22eec0610bb939fe4a38e7e8eeb0ec43ba4e69902a39a274fc62d279d2b1e34b8ac69d3b208496a4dd3868a374a39ec061031a01ca39cc73900de1cf2749c68f23d93a463ec93b09d17209c9864e7f8fb23c6a3bac7e10ee900c601480309cd725249b9412d805204b2734c93d257936e62c18db89ccf24fc9164e23927e464a704c94b233937e64a5919493b7026c4ed4db580ba457a6b2c63121092b1e1dd8ac6969b25245a64d3792924fba5e0c3ab219d2ef6427928a9773253c9614bb58c5a3f425d8c93f23952eb6343910097531fa483946d98db61b625d2c87f2531298e04f8a62974324cc7a34b9991ca4e6a5cac8e720452e461e49312971b1a6c92341a98352458a58ac2f922b1082e1058b149563080c5584b8981764a925accf7118352bee7048ad780c2005400c801716e128a61298bf6937b01846fc45dd802e3ea220acdb511a50bbe11b87c680c301847334263939a29e2053c3d323dd028e228933a810f1c2488140859bde0d42041c423018a0daa03fc8e31fb1019600d822d1af901865ac8bad05de2ea40428083010e01fc5cc80610bba028c5de894b1cd22ee43e1820f1782019474e8b91014e2e3474583c706722e2446e868504c6075c1db8047082a28bc546919d172a50047b5869f11d62e947fb87490ef510564e3897f024a4e4413842639cd22ee474e913e814f39a45dc8e9d00fe2e6405383ad227d029e03f8b9901462ef421d8e9d172239a45dc80610bba2d645d687c3041e2b5c1778ba9227e1a540eb83511efa283c5d08edf13963e1c5c480c51c29029621d80a1872e0d4204bd0210a4901960518bbd1cd22ee403085dd178202940538b59175a22d443387c3041e2b5c1778ba900fe2e644a580a11a6e13ec2a48097010a020c57d808700ca23245c8913f05ce3b7c34a81d7281626f45c488c317620edc0238823104a28a45ca88eb174a1d2437c84150ef609041318a8d15162a2454a87d114a6286c6af89930a5e1b3c49492b70aa617449f14a2981462ef40508b59175a01847348bb90bba2f044de8bb1104a232489f8b911dbe2e24023807f17320edc1778ba903ae1a543e1820f129610ac8c98a2f145a271c5058dab024e049469488f901561c24780441592961d2437c877b151a2a2c544897f1b56357c13588f9095a24a2173c4f30c5a1492051cb59175a3b1c030ce69177201845ac8bad1a6e028c28d82e700fe0bbc0428083010e2b5c3e1841512e2238447188850eca1f3c10093bd1451105687680a280c724144b8406196b22eb469b80a30a360b9c03f806300c210549df891b0f8618b44618ecf040a11ac1a48a2893170d1c461441580fe0bbc4b88d37014639a420a8bb90c9e235a20acbc116b22eb471180a397820bbc5d4807f17322ed44a9860b1a6e2e84343841509f60bbc5d480850106021c6b28bbd01462ec4473898a9acb0bbc5d480850106021c471898b9aca2e9220acd3700ca152429284f109e600741778ba917421a1c5e082e700fe2e645da89530c1613ec0428083010e35945d284151762028c5de8e6b1186020c0308ed9131539ae56b891a882b020c042808705de2ea469b84fb176a182c03f8b9912a62f045d0868705ce01942a4852509e235945d284f3003e018c40782ad118610544c54d658e921bd48624b85839e)) (q (ReplayFast.packedGroup 6 0x14fc63480470a5e2dfc5df850b0aae294454c8d671cea3494322864910261bcc0c285b501922454018945f11c213b42bd8ca49b0b18b46c254f1937a0ce41e084991e0a0e3aa76c339196249644a083c10936126465594ed0a8e53be00b94d8a9db2994341838f0c7218dc74cc25914f529961c494eb0fa91e7e46283390f3e299474c88c3021e538e31b8ecb14f53a667dc86831a8f18e431b8a7a94cb0ce42a28a651f724f2453d4a65867219dc461479f918a10545ef94db17f60ef419c88bd0f3e538c5328e990a8e151429f87cb18d20e4c961838b0fd2011c7a594eb1e0a29ec1e08acb1956419c62b8dc5041e351a74cc6830cf6043c3428e9907021f42a74c88311023c1274ccbdf29b62fec1de94eb19561f944698ac515320ce41c582411d66096404688810be2329427c84fb1d32327428a90b118d24f1410789f494cb2f7c3cf88bd0672232c49594e90d0619ec08794eb1956253c4a08e0d18ae32c464983c114c953ae43e887f1e0953a619c85470f960e4c1c58f05078221fca73cc57129e32aaa71c8c5082a1f3c5ef879f04b63eac3e64a6588c2382c34d8a6501e11e7e45e94db17f60ce404781111b1e0e4c7dc8fe30d06315c120852f0a8a14fc3e58a7b18d2538c495925912a2253c6498cab29ca1e543cf8621038e445c0ab8cf31239539645c88b105aa0cbaa71c0470fd21a1462b83bd119627d47a5820f1596371452a82730ab2155c18383150bf613ec65588b90f8a22d464e89010a1625bc34d8c78a9c3217445a54df8b2a4ec2a6ec315271b4e3457054db86720f0c7de530d862a4c32a6cc5450a8e005402154d7832a07baa6ac3390786529aa69c25b1f561a0aa68c0ab01f9533e37c8f14a28f37241ff86f3228d52362158df9291a28b2a66c19b01e1532e0288570a9930a2414382d10665531e03985230cbd530e0378193298553160ca819d2987189c3d154c19afa03c403682389bcf0ef402388d31bce048aa5fc9cd15c127d61de804713ea234aa5ec7cf04b62beaa5dc2d1066152e635993bf0cc552de116836ca96b01540a054b39ace422a20ac415078a0ce48688b9d0212096c1298259295e010431c80dd229e030c02a81bd02723e8c25294b183ce05baa57c1090a8a18dc34181c5137a4b662fb87cc882b0f1419c88c521a22e74084825b04a60964249849f137a3e8c7d594af17f6315c6438d9518f24b6453d8637229e19fc3418c690d0a1a9c82e87e9192613ec4a886f508294b665ce83c50672434424f825b1f56124c12981090c7203748a7867f0d06030c02a86a702ba4b62a57c39517f643441dc849318ad52b65fd8c151ad6327296ac75b25a952ae1048205050952a619f833d14f52ca61798330920f172c483895b1652137c26d819707ca01cc167841d08323f5c0d983490e3a05b2594c5cb120e0b5403981911652106c1788347066220f4157532f90ea4cba6eac3cb13a1299645f8dd507822992a53c253071d1b5637f86d488bb117c22e8072a6cb3e1c98081990b9201ca4f0c0e900e5098637586e702c21634039424388764d9425b835126aa098412189e1043d529645e881116822c52a51c4b7294337cc1a8549f92ca3e2aa4ec3d307a20142a4dc69f1e7d401e4748459200d526635a948587a223721d4c3a917960e8c5e343a987760ea460c52b38f564acc3d04d1d9a3a5214a4bc917122a1cd488b549591ca230aa49c2cd0561522e4a9948aa923089c3e2548f92b6418aa46cdab1431522e18a921ea91308941b4548792322454a42c853222d520e4098ebc854f0a9c00b5481918208a4a3fc46706dd41a6a3f846708d241a2a3fc8c1117a0dbca3c865328fb36fc48d547b883e06f40b65479918203b41b75477889e1134039547588b6116403954739232245422d8dbea8e315dc4d4506980e636fc83452e192ba4b82687ceab103a343aa37c49307154f0616293c085770b0415d546d82da01cc0de8459053e1062a35c6230d4619fc2b8810300a14e7e64786f519050186030939e99db018467652fb80c24bea987c061261d4c7e030931ea68301849a052cd80c24b32970c06125c14b4e03092d2a65b0184996403380c200ca007c061001d445e0309116a137018484d509380c2424a6dfc0611b7d41f6030907ca0d70184835506380c2418a91bc061246d418603090609b4701846d14dcd80c237327dac0611f69402603090089c33018470c4e1780c2385a7d5c0611f553e8e0308fa29f3701847cd4f8f80c23e3a71ec0611c7939be0308e6e9ccb01847324e5580c2395200bc061002d005603080148033018400c4e1f80c2387a42ec06110b93ebe0308fae9c37018470d4d4f80c2353a6dbc0611b6d36b60308dac9c6b018471a4d1d80c2347267ac06119e933ce0308cf299df01846774ce380c2338a57ec06115f90916030824495cb01845724ce180c2338266fc06119bd0146030805080a701840294d0d80c23432039c06100e52cf60308b3c966b018459a4b3180c22cc2533c41f083206f4533546990fa14f43e94eed879e3bb2a33c7870e71519603087250e4201caa31c62d0d421992a30c0eb032a065c96788c10cc5517e4718c86a8bb231c123545b85ae08f2a2cc06f01e1515e03082811a5a014aa2ac3ad253d514e0309117122e514616c836ea317018400c918aa89f) (ReplayFast.packedGroup 6 0xfdc13844ed918a453c02a84ed0c230f2c1c6838f295e3a62276c92b18ae49644a789511956324c353867d0cfe04ec3ae875f0a8a07a43c88a7b19e63ee400b8413082b0bd445b439d84be231400d80c3073a453c02a841518ae254464986a726ea19f433f813b037e53640f4825b02de12749614415879618441c7439d8036097c46281a9082a0e7496181bd093253649639496873b23140d4825f003610545ef801d11a2233c4668c150482184427686830cfa534c29f87cb02ae31a43218d8518f2034c1ce8a3913cb083c330cd1b1939190e49588cb19261b0c4a68943195632c467988b30656132c70f891c89db096c0df84ed0029184612d838d037a26f4a6984ed9f564b6220ac8cb18ae0fc44a8838d071e324c0de825b2136534a0d4c8c5067210545ef81a90e8a13b46a389e50a5e151c33786790a8a14fc71d94d518d22fec34c87e9008e0ef471f8477038a292c4de94d918ae0e3c24e864319261d5c308892b129e4964655866101862e340b78c790322063c73a891d109a3272330c8c50a7e31a43f4869901ca0d940708c7919e639d43e18c9c8c2323146438c43077a011c3f4869901522dfc5df8b3b118e3d2c5628acb159a2b3c4ff8a1b1b8a29544e589930aae156415d85ab0cc2030c06280e51bce049c63c81d109fa1842330c5ab028a05bc20286d702ea13a42e8899b14b625d414a857e8c871a644a881d7158e3d2c3798acb159a29544e58557024e13ec06286430cc231e271fc67929aa2fec1de853f18d2011c3f486990a8a351c3378e3b06720e4c6c7825b2136315c7d58c9312a2075c0df8f4b018638fc56649e5918a13b46a381a90e8a10545ef8339069a5174a6d8bfb13ca29ec08792c30cfe363c120825b21361a1462b8c9312a2075c7628d4d18f253cc00a81bf0ec6030c64380c50dea4bac32349e5918a51740d4841517be231ca7881c329ee31a44f292d91e092796a6d8bfb008e1fa434c80f9077a2efc59d833905be096c1c587d50782219ca7594e918ae32ac6528315129e3d2c5658acd1e8a37144e591c7112e4334092881b13ca07444cd54f7835253c40e194f3003253d612d87d0a9e717dc02e54f1918a13b46a3945d29b62fec0d48745082a2f7c19c834d072619fc6c7824104b61a1462b909b192625440eb87cd0bee00643b18c871d8a353463c86f5158e1dec8378a8b0a2a286c27c85750d9d3b165ef8c9303ae254434283bd18d21fa40238f4b13ea2b3456789cb1326049c0928e8f01563b12a76c763190d517646281a909da4d3e8b687cca58f45b43e94ec598d22f7c7a58acd1522272c3428bbf1676232c64986c303ae2b1c31f8127236e0614762516d838a17dc18189eb802a006453d44ed8352096427694d529b619e43cfc4130fa913b64628259035210545ef833917f60eec2768c690d32011c765852f0a8e19bc33c867507260e3c0e2801705f60834107822d06ca32743cf8a9f1a8a155c27d850b258d1e7e3dc8d2509f64b1a276c53f1d9512be95d87b6882717dc0e28303002d0eee3f48ecb0a7e31a20d4c8c5082a1e7ca7685470a7e31a4209916d17f61fa446294ed0a7e31a420a8bdf0f3e151c209916d17f6011c12c81f91496315c1dd86990a5e13b423b8bbf16760ce446388d3158a2b2c56789ff1b8a29544c984af0aae156415d80f90b564cfc0d0849f188627ac106828d080a0ff40d4817b269d27ae34c88d31596371402381f9118a2dfc5df820f045a27d413a8c9d05c6517428589eb18f202046c285ff19254cfe68687cea2db09641e194d5044a070478282f528ad12be1dd869911a62b3c4c98acd13962b2c52a8dc516fe2efc59d834d008e379c2ab8559024a031427d85ab03a2075c64982bb1336261c4db84af019231e4316869b0cc912be4ba84fd01b10aee15d830f04e9104e462841517be1e7ca7685471496315c1dd853f18d21a642a2852f09da11dc5bf8bbf16760ce446388cb14f602a4087863929aa19f45fd87e9008e234c5628acb159a2b3c4ff8dc514aa272c54889930aae156427d85ab29e231e436184fd0ece3d544dc86111bce049406280c3028a06f420994d918860b7c1ff8427095e266c4f290cc937307448b64611808e184425b82731b8e0b0499f4611862a0c3c4cd805f137229b407e807d0c2153c6023863916fe2efc59d869b01ca324c33381d7243e17fc3798125024e1dec25c830f061206bc0c189a8a9db1e7c46294971d9629ec31b868307121f42a4bc10f0c721a0a276c79f118a0ce42768bfb078636261298eb689db23143cf94ed11a2233c466892b082a2f7c19c84ed292e14bc2a385450a7e31a40238a4b18ae25444a78c93195621343e087c309f6083c11682350aae29ec70d8a59021e24744f783611b1209c2a4bc339292d13b6462879f067213b4a4bd49729c718e4a7154978d060dfc7dac3891d6d13b64628c9d0f3e53b446788cd125610545ef85471cea31e4276872d1926254462b8a4b893653c2276c8c5082a2f7c49588cd119e1e7ca768c9d1cea31e4316853f18d2011c2a2852f08ee2dfc5df8fb5190e292c27d8b1d0aae247452894970812238462184ed1949292e2a283390cbe199c339869b01ca324c53d895104b2292c62b44ed93fe2a643dc87b51026207c48e842307fe0ff40a681510fe613b40184e75918a))) (q (q (ReplayFast.packedGroup 6 0x37bc9ac91fd190e10c43ab90370dd507fe46281a9125607fc1fb84c1195625344a78c9318ae1986330801b021e0d1446689dd01ee01b40c98199119e0cc426f849b002a53643ae9496919f0d1412d84992585198607980f50212453c35381ed00de066c930867c89830fdc0ff88cf125623140d484c1196249644a18c930cc203cc07a914f079607b4921819909c60cb402a4661818a006c00e810f068a233407b806d13ba198429f946a93bb0f24a53466198d231e460a8bfb046e28e433048d18926106a466c345021e453c1e59243294e0152260c8c507ee31e40ff80c511a2233c0d48c1509821bcc0cd864701ea03dc53c801d021e0d148a78a1106aa083c68d8c9d04362fec1e794a6898323141fb8c7903fe031446888cf119a24ac0d48c1509822fec532891d084606641a980f501ee2834507801b229e33ec6bb8c69266a19243cfd0d91939130646283f703fe24ac0d482531b4a45441bc8a7b11464b0c1e783c901ee315c0c9819912a2247464987cf22da38821fbc1ff018a2344466892b0352231460a83f718ae49644a789511956324c34d872d25c2197c62184fb084a0d4c5068cfb09822fec129879f123a2556409884d20991e7e0cc846b05a60b5c14282831a5a04d402944c1982a031462b8c43084a0d4c5068cfb14ca24740cc846b05ae1f0c7798c9c87ef07fc06288d1119a24ac0d488c5182a1e7c649894d128632ac6588cef117e25045fd895507960fdc4ee8a65123a44d426092c294cb204c4269339193927760cd865901de006c08792c30cfe126c24c94d887ef33bc45f895507962f7c4a08bfb15ca418c0628c15048209644ee83811a9a31a402383f701c633cc532891d0cb2387c33e832b20da137a532c423048a0d4c5de8a0d193a371492a43f797be35346348047182a03bc53d806f0a8a0fdc34184f920ba166a4aac95513ba43446e9913501de064c26e49dd84b6126c6f185dc92ab0e3c1c58111093229942a38f049283094c1e48ace8f3f23143cf8109229e36541e592430a8a01548a894a68f3f231434d81ff125606a43cf825307920e748a888a327ce0e3c00d81c1093203bc00b819303361d743d248a3a2a20e3c0878a7a8f3f23140d481ff11a2233c4668941110e2fec495879f18d22f7c8d7869b018a30546f18d730fa21f3c297895510ee32c445189dd0cbe435c3e2822b277d277664e904f2671228e43b8047018a13ec32e855714a2296454c8def139a41441aa8e15041e07243e188a30f5525560238767095623bc3968ad112aa197c6218af109f627742ab8a5114b237bc4e68e891c2a36de92681229ae7096c12c85dd21363a9a4a0c8c517be06a449581ff0f3e31a45fd80470d36031446888cf119a305465589411962418c396865f09f635cc120825b04b20fdc84d8a7b1b0b043c33e4d738fa21f3c29785470a8a155c442915114b212644e688f1a3660e4a3cfc53f1a9a3cf4088875d29ea3c120ffc8c503fe2fec129879f11e235cc65889431282324c655869b065a394487c8d2d00a535ce47883c904a62e34649894d195633bc45f8acf9d6e4f9a478cc5724b225445c68c928f3f23140ff8bfb04a623440d48c1518f236948a8837914f6043c06192c3294e051423b83cf07922f7c62b925901a6253c4a88cab19264b84621842523190de6462915118f2094c6968379193a12c61138d1a86f323141298d2d18d22344467892b03523054285879f01f204240888bdf01a6192453c89cd142204841a981c9084612c462b83c927ce138c24c832d1e0a32ac2a383790fa91e7e46288d1119e06a460a94a71f720f3c1e48bdf18ae034c3248a7914223b2c4bd83531f5e1094621439d8a8a1f421bcc50b02120444a748bdf194a034c6b98e7283ff234446788cd0352231460a825f06f203e40848111021e2f7c028839d04820e241c0825b04b217747d58a7b03fe32742598c7901a623c43cf4ac7928232aa478c4fb0a2a19246348a79008e4fb23cfc25f0352435a259c51b21ad07fe2728b7f177e2cec10d84b3153237bc3dc87b706a20d5427d85b311e20b140c180c709f2266c658859112ea32940ff9403052a310a259c92b138a27b4138826d008e0c1c634864318f2034c09081c90966138462b46439e7a1a742f49040873b23141bc8111073a32aca7587ce873b23141bc810917be044407c88cf119a06a460a894d129e25046498c5719622e3463c80d3073a327451c838318d2329429f94e90fa90e7649588c516fe2efc0d48c15167636dca018c8718860e74276cd2d18d10e7606988d1119e011c09189c51ace37bc32386491d1210b48d386fd09fa266c4ba815101610e0e40a8e5e86f323141ce91510a8a1a0c3e891510a8a0d0c45f892b06f20e0c12d909b192625444a6894318ae32ac6589091048a37a426e439d84be23140d488cb073a13b43218c5707e225441c78c9304b6096484d8daf14f5190e32182591f72126c24c80170a8e1e7c3414643918a097c1ce84ed17be23440d48c1514f61514341867f0c860e4c120825b2136324c4a68cab158e353463c8de300321d8c64386f52206083c10d901f19392b1e4628c93128632c44a68cab0a8a2f7c46888cd1256232c63486c3008e33bc83188e307ee417427c86670b7a166a1fbc4fb0a360fda321c8c50a8a4d3a1fbcc9d0436) (ReplayFast.packedGroup 6 0x1e7c34283af118a0b0463487e9008e234c6f38acd01a6272c63c81250d36075c64942c18d0a0ebc4628f3d0d4631e464980d31d8e0b044e241a58d0a06a44628c150162315c1d781ff034a32741fb8c690d5635345ef8c79197e2fec8378a8087ef23140d28c9d0d0a0fdc3cfccbf17f5181e209916c87ef06a44628c150162315c1d781ff0fba234c5628def1532232c12f821b210e1e7c6928c43048231e41a08d9507e20e3a0d2c8c50d061d1434281a9182a02c462b83af03fe2dfc5df8b3b0f5a32fc5fd81a5229e36543538c6918f2324c3f488d3158a2b2c5618acd1ace36ac6f78a1b1e8a2a445e09127175a266c4d18aad07ee32ac6f191110f9a32944338607106f3acc3e8460796762efc4d18aad1336273c3a28b7f03421d8c64386f51e8e45c436888391dae054a1fbcbad0fd20c543058f0b1d762ee43bf8709106e21ac43681cf134d06964628683035202c446587d11d961f3412d8253213645b41f88dd314f6435c28a851b0d8502c60ff81a9118a305446580b1034a0fdc120825b04a609645fd83b30c0e378c88887cd0bba230c7d0811109362f7c33f8683071a1a1484d81bf0ec6324c45190d7119a1b0c28d865b018629ea466cc87182a353428a8c7914f61bd406191032772083c03681990f863eb442688ec914706a44628c1517f60ecc64e906f0f3e234c6348ac51a9a37bc72c8c788f3f06a44628c1504360ecc46989f5158a2f7c54c81091b2a349463c4607918a0fdc129825904b607fc05881a5035222fc1a09151070e310c33f86830d0a426c6498de30c0e53b42ee4607918a2fec303906f0fd2435c28a8c688c0f231460a8bfb0766234c5628a991ace37bc3038c9d21ae13ec28d8e8318f1181e10d87b716ca0d444098cb108462c121fbc1ff016206943e841db8222126c1c941a5918a151c2a2915103b24f9c5fd81a507264b0c08890931c9229ea0ecc54703b10696462853f18d21fa40d48c15076615148a8852f0482096c7d58fa117be1a647a5804713ea2b2c107821b14aa32748b08556816307fc0d488c5182a32ac05881a50036043c1a288cf1a9a27746348bfb0fc60ecc0ed852f29b23e8424d8bdf07261a647a5804704822b2c4fa8a5504361e7c2ab41db8352231460a8bfb076632ac0878d4d18d21f8c31f81ff177e2ceca4b8d950cfe1d145ef86850d363d2c0238c93158a2b2c566860b1bde2954548855b0efe1ddc27d81d30de616c4303920b06a90696058863f118a32ac0ff8bbf0352305459d81a517be0ed40ed834122a2310c2a288a3119a353433f868307ee31a4342869b0e8a094c3f18f4b19262fec5628acb159a182c02389f51bde2954548855b1d121ddc2d88606919b23148a885451eb1228e46281db22a2151412087d08cc3011c7ff46118a3643a21fbc8c503b60e748a841db8352231460a80b1034a2f7c1da863f195607fc5bf8bbf1676076c1fb8d4d0cfe1a0c4ee8c690d0a1a6c3a28bfb0fc63d2c0238c93158a2b2c566860b1bde371452a8a91223615643bf877709ce074c2d8860713ea0d441aa8ba904820af4063839313364b1c0fc89748c0f085c10d920687ef076c0d488c5182a02c40d28bdf076a32ac0ff8b7f177e2cec07c811107ee29ec27287d10482096c12985dd17f601442e786430fca31a434c8de71e96011c4fa80cf018e2b2c108821712ea25e452a899b148e181c29a855887ef3b2c0edc1a9118a305405881a517be0ed465581ff0a5e151c2a2853f14f631a412c86990fc6234c5658a5503b239141c98bfb01f219cc0238de71dd2155a0ecc49b0932343456b41a5821236541e581d88163231465581ff0352305463c80b107ee06948a8854503b62f7c084914f079619fc3418c690d0a1a9c3a286610fc6324c5fd80550c160ecc09c88d303922b34548877e83b7231463c81ff035230541da80d30d22076c5fd87e511a62b14160cd671bde192472c8ef709f642f464e41db918a36948a841a5895623140ed810917be06944a08bfa834b1f940d241db895623144ee8bfb0fca06943088bde834b06a44628c1507662efc59d80d30d22234c5628acd1ace37bc4e586470c9247f472c8ef70b62061c160899f19d229044ec88a318d2379c70a81a5119a076a451c5490a7e143c76584e514f50fde0ff88c516fe2efc0d48c15167602a4087834513ba2fec1d987e507ee2f7c02880d30d22234c5628d671bde191c3248a3923fa3bdc8d385b1030e13ec64982c1133625d427e8c690a7e1a8c2b743f7821e0d144ee88cf0186007400d914f079637547d08055114604e47d194b08163231463c8cab03fe06a460a80c507ee324c34480b1021e0d144ee8bfb07661f944698ac51ace28e632388cd8e121bd4658807f190d02c606288c518f207fc0d480f301ea04248a783cb02ea31a43f1860b01621a0c0ecc54522a236ec53d40b1918a04246ea8c43022a1a242558b7f177e06a460a8b3b0e8a19845fd83b311a62b145668d671bde2a443238649234e10b45d6877f221613f44cd89d912ea07640d281a3016119861e5810904a6529c6d8834322a245b4260c5450fa90fde4628cab03fe06a4330896119620fdc0798109229e1a9c921867d0cfe01543ae875f172253ba1fbcfed018a31e460a810f068a23344ee8bdf01ee2fec1da869103361f944698ac51ace)) (q (ReplayFast.packedGroup 6 0x548661c8dc91899547e22e836a882b0c0c20a551d92e2377aa8dd51b192224fc62a551b926624c4625551992b6295aa8bc95b221d54561959390aa274cf41b754af8c6a52baa79c8eb19fa53cc37353ff91d64ffaa88cf870d3e02cc33f5265987e32846568ca724ca3042a87c8f90e1231c47fc8c72aa1b1a0c33d86ad1711542e6218cb1182a53dca165509910a2b5a563cac7196232b449a8ca8a2df45bc60a55078b7613c429255059ebe1ba2a81c45d06dd54061ff8c3ea0e741cc903894918ad53fe07080c2a9fb0ce49e2838e8003000457f54fb9876205c61e54f99622155aa7bcca5102e32aaa7ac42507fd53ce7c084f1011953c64638c3f18a6323c5ed91ad87fe46b471154ef834a19faa76c33906d93fde7fb8bfe9bd737ac88d54e38c5e1ba48c68662a9630f045ae54af8ec25364782867ea92f30fc8838c10a8d739745fd4cb987b60daa659ccb318520e5c6294cb3996632e2a2ec93719194fb619c8e0a929b32ac649894d195d4f2e31d863d01194ee664e8c7918d232c46558e7f19254e464af88b6958f2b1c657892f194d463605a918ca6c318ec31e808aa69f42446588ca91276324299ccfeb11ed11c6037807108e14c2e6588ca9127a3152963ce270f694aee626843b18152b1e4968ac6a51f49346575285862a3132932c817285947b67f591ed193549864648c22a4b3379c92ac8c7249b2324614523f868e0bfc905c2a50419481e4979072a3db328c40a8ca8a3b739a462951b392d222da376c1c5037a1ba637488bd0dd9469e45f820ca3370d0c89a80ed045201ca8c6c18d02d545d68ed949a928742f4657894319613e0e2188f82a2db18d433d40f5827e05040c980f4a2c330f46288c0f191a47c45ec5151848a246a89ac45d21d30f041b449439286324a828d05118dd42f687490bd195943a6496893719210f5e1eb92cea1c736549c850bd9262323a851c3dd2911424e1ee8368a12342446558931191942464978947192541ce655893318a141be31788c2a0bb246c48a845112e541463848c88a09b231c656504999b223d462387091895407e2b290098b8214927d6c33b235d3db699e91ec9eb307040dd84209e970bfc2534f378e4a3e1a785c06f00e211ca737c8e91cdd3bce10d83ab04e13ba6473863b279533f631e8cfc9d8b08cc1ea837095fb25849328afc9d3307343bd81af02493a163af875d13d7005c4f54e7592d24a1272bc49909c139162338855122d38fe19d93609bd318bc72b8f810ddd379e4638cae9b4b1c8c3179009122a210c6df818f0332395c3778f810ccd365691f8c53126632ba6b9c2251d492ee6357933a9753230c19e833f00852e4631c810d0d052bc627d8d6a95cb0cfc19e81a4959b3d1452a889527b21542549c6350a8e1514947930b207a2a4a565c6a127512b163508a8101d6198c2e38e1f222e2b0e1178370950303aca314a65a0e612f251cc14d214527d629f87d2918f2314058c8c7016230b24f2c2ff04b927762858f6c929f0d141a18b2491a7205c73548cfa4be205495d48cd97ba32a48248c9091470d1400a825b25851e7e1a180888d2704241e583908d1b1a748cd460783ae10ec56c941889db199470e80ee87ef093c1c843bb8a7232fa1d7d3bf0cc6530c077437986420a020ffc105072106a60698c2f255631520d2c545008504c6348868d179902c60d488c5167630545df8b7f0162230431686350c6e351c63c8c8703f20964098838f07260e5423b81a50a7e07641608c6918ae310c346842503fe2fec1bc83cf17be034c1a98a07141e37bc6ab89fd1aee28b41fe83ff0c8e192425b82b50d921b2c27e917483ff06a44628c150162351c12c88c102620e4c0d281d918ae0b0462184250a7e31a41c783950c5a31e431b88bd07763bc464e81ff1256253c92c8cab109a368c7d3891683ff31e4634868d11a62b146f7837b1d09069646294e3016104c646280b11a8e096433b87d0816304c40d281110162096c7d585dd25b219ea058c8c509da0694462810f02122f7c08881a9182a02c462b83af03fe232c34c83f70fa2151c2a28f0522a229ec1c583f1174a32ac3f188d3158a2a643e794e920ce4af4652820f1e6e32721fbc38506fe3ada0d2c131118a19fc33e854522a206941c986070f9d074621d84b8834b2314098867f0a7e31a42a291510cfa06a460a80b118ae0ebc0ff88cb04b6094c12c8fab21362fec53d81c5037e324c3f4838d01861a4c46983f1018a2b1406f8d67147231e2098c1a9118a30540588c57075e07fc4658685034a151429f867322a231a40e88bfb0fd2234c5628def0f3e096c12c8fab14f6228c1c683f10d4204c40b183f6914715148a882c1037a310c87180c28f3f1a1460a8c57075e14fc6348bfb0fd2234c5628def0a8a454433988cb071e0e4c1f882c10d420fde621908713ca3a121bdc20f1a35074646281a50a7e31a42a291510ce61a140d48c150162315c1d781ff177e2cec12f8253294e0e4c1e7847717be0b04621842507ee12dc8e484b91926074434d8c7901a60d4c5038a0f1bde355c6bb8ac507fa192446982b505c2141c3f1837a87ef10941d788c5145e28b450589ff1d0a0d4c1ff83fd041e03140a2828d0186083453d42c18a8e3ebc24e849f15ad06960d488c5182a02c462b81ff034a03e4084867117be) (q (ReplayFast.packedGroup 6 0x18bc32f4e0588ee11fc2458c531c0a30a2b3ac09f01361e02702c24507923812a0fc343283d3a7674e8ccb255d59ce386883111e959c61e18c28acdf114c117833b06d159b66068431187510ce419843311ed59ae47a942d2b5555ceb179573002d537e473801f29bd55ce43d9572acd330dc7948c08accf088c15082dcaccb0f840f684e2acc716545a05159986237246224cfd869233f48ac8014acc3239c7b6858d101d3db619d8f6d00e5597e1db8e22acbb18d44738169069233f46e184210ec60aa400a4e65868e3992b2dc34919f94e262439388a317127c24e918a8097012c13a565586764cf4b2a56598136027425e461f8c3e1732b2bd117123559564739654a10b21ec1928495210a137ab2ac41b08320584a14c2a300e54fe61659428a7134fe49c456538a1a20c43da53238bb24c8a9feca991b564ff2b28c4511239062e0d9818b03dd1a6610d93ba826304c45e7869918b1292e525838cac9f593c11a8ce12355593e16b8843045a445c2c693b0ac9b2324613564b8e261c444cd56498de2064483e530d88564c32080c101007d590e0738370ac6318bc0769630835f06bcb21564788620ff2b22c3b3077a2f12b21c1a702495906a3b88d0ac7f1134167841891a30d0446855f7abee32bab1ecc672c7731643848c5cac7310442c786f0ac6f11646705635893e127400b5633944608d46705631a8ca199a67ec16919fa4b2420d86f128ca54f40ce85bd0e85462e00a918aa62f0d0498b553d8e3654f2b17c59310f25132b02c4952c0958b69649464ac57269c500831a9fa301c47e856299e42107c17d82aeac4f0b5c23a56258c7600640b386f0ac47314c21d8c10ac43414c8aa561f98da182c62c561d994a30345d08c4eac37010c01f8680ac3332443058c66abbb2fc462f95dd19115176a3b841c9c2f256c70b494d929a24d4a2e561799964eeab0ad2c115b52c260b5918d161201b452f560bac16304aafed1ed2bfa32a2b09c3d906d158463b087630031583e2fb8884ac1b1d643ad8018ac17319c63b8bf9193632443ba8bdcac1330843848c1cabfb328c6338c77193657f464855e1abc2322ab03c41905e2136ab02c32509bd580e473937cac03546c6588c931296315aa9fcc5f18de1a3c5ea54e7917e0f0c1b54951865a0f2426c4939927232bc653893d18a524e6a9f94e6926f24dc6578c53127e323a49bc951127224dc62549519926254462b55ff902a57f64348e90abf70be417e87d4abf3301410d8beaabef30a42428c52996f32dc1d183a717cd57d64648c24a6fb18ec8dc937d2b1600627efc3471fbd579e1a395e6abe7059c210520b868e482caf8c257002d57be14f820cabdb0d1c04555eb925e3292aacd55917f1022e045808d01125422ae3d5c718e557a621d8ff8abcf0aac21055e58676112c1eb55e3989a207462755e18e1231c2aefc1670eb61ba2905d20b002d577674b8c94abb72fbc6258e6919153d6e45f8f5aabb3096c1c555d7a7d611c41b455d5984e2f8c85b8c18aba718bcab78de91f025746048918ca9c7189c04885e929c5573ea82867cab9b1afc5964f83904e3e0aae5cccb0f69572618a8e8aab8f32a43848c8caa770dbc1b483df01e13d6e46086ef23723d6aa81d53b2a055716460953aab8723e4a918c4317fe2e8461755c191f2548c61b8bff1f2e30baadfd5232b2a2ffaadec1051e093e7647c88f51f3a205c61e8dc918a156ee31a87570dcd56e64a788c2ab6f0e2c0948392ab6b30c423f8c44ab67205c44b55b1a48e1e92ad7c0bb007d56b66a28abca2ab45546214d8b8c6a362aad5cc41186e1c2461955a9859a0832ad3cc431962315ca7b93d0ab4b062c7ad55a3886242829bec8e726f956860748662a97303a4a5c537d8b264df2acfc33907860da2acec8e70b261d64373559b913a0afc44a5599979e2fac8658c46ab2f100c1ff82eb0531565621d8c2ea027063c8095593a13a2e9aac7d58f18394a169428bf0a0cb2b5c8328b70ab2302cc01f558f88f2311aac6c3d506d9562e40482fd101d5626124820cab0f088c1065585987a3ca4607416582ca02223cfc3450f3d560e413942cab0308bc1b4557f8be23e02abec8bf04520834166836ea3b732648ed8bf6aaf730bc2428c16aaf307948c155778862100aabac67f016638eaab9c2a71f7d55c6150880eaadb056c0b2956d00e555be373956b0ddd55b68968088aad706fc8c6556990fe0c948d9556784b60e4aab2cc8f17b61a2c63a5563919230aaab0c6e90f4606cca71555f987211fc626555d988211fc62a555b987611fc62755598436304aaabd52111f23ddc7ce4f279e4e3022aaacef51889554e1ec836aaaa33dac92c554f8546203aaa6c8c306920d1c71d55138676544aaa5c1c11e0955266128817184d551e61f8f2918215516461903d067e0222671c95b19c5550eaa19545191a24f46255545927624fc6285543992632ac4a98c56aa83324c63c8c1518ae3b645ef553f927224d4628553d8e3e01caa7dd53729f623d2a9dc33d067e38ea985d073261554e617a8280aa6f3ca4a9acc0f1e763032a99c9bd0fa954c60cd819d06dd54be1e194ecaa5b11747625135867244d2a95cc7318da254c623552997ee329c60888d318a5549e1e294eca9630ce4a585525838206f404483450185548e218842b1801) (ReplayFast.packedGroup 6 0x282c026577d861a225ab1bc8eb122a58dc48b577b8b2a5892bbccfd12dad5dde475808f02ce1bac37885bd20623f443a1841f033633f4bbb8599003e0ababbbc59505560222bbac6bb11b95dce7898ef4aee3075c8c4576f84824ab21fbc3cf07ed5db61f188deaed732744218ca49feb0f8c7fa9312aed3315c9368bdeaecf31349368bd4aecb22e47cccf9911655d8e8c488f4a66f0f943609336aec32f4c49f8bdeaebf1094936908717855d7616988b6aeb7255c97f5759803a007c1a5569d8b8a18a2b2dcc47129631b2b01c6bd03c61e92af6c47d29e93abe06a8eaeabd332b4ba28c98a71324cc9c446079296181a988d223262133f64758cfca8db006ca3654158d2a5052a57c3492bd94e6e4a495e8a0771d8ca574907920e40ea676c34719d9478e49e91e2a6cb24cc0354ac591d6596a1edc3db15894b0e2ca9602a52f4bec9b24e4591c24e6a71ec3452585337622a8cdc9b4b369471e4e4392ba391470d948695fb258457e8e43048901361d6804ca13b427494b4607875a181a8f0c94723c13fd64b48ff4a5cb25249724cfd82d233f2a46c94b291944c61d69130ab4f4c2cad355cf8c6a573aa36d46d02e14176472905ca87724c4a1d541592a65052b15c6b124d558a604e962aac0f1254b0354c3867658a2489c19b29850e0e3ed8382920f244c4834e9792763a5aa29c07128a533b61558ceca0070cec80146dd89365a7236dc6db0db9593e473964eac4b23acb1255d38cba574a009c68f00255d5e00f84b08c8714ec321426191d20982562c62d15894b5647392d4a32b25248ca4ec78d163b1abaac01f27c537d64988df4a2c725a48b14fa384b63e8ab51c8e72d45553e474954e9edb23ac7b655118c665442a8ac8552a29428e19e90a2a6cb0b6c9b253ad91c24eb2346c62d0d1943e635390f8a893172ca24540b91c2502a66ec33919b93eae12d8faaac430fccb10571d89565c72b3fc95f2cfd59de3919676a64716949914ce391c6338a7efc8e91fbd579e47495e699670d3465953ed87824fb26d2c8e31b4952de19e94b6a5db024c9764a2391ca288a9bfc65d26fd48de4b09236ab4b06ccad24b1989e22c6297dc2db25f53ad61f08eb4aea7026c04e84beaea3210c3e1574f839e1deaba6c31909755d2e0569596a45b442c9165749ab6a31746228c0323e22f32ba3cc5d188a300c5d88bccae8b210cb8ac7c12e2a1f0aba1c42501415d0647188432c9e1f0ab9fcc4b189e3a44622516188fe4582b9ecbdf182a47c462b573bac9a32aab9ccc97181e2f64631877517e95bbeb778c9c9d2320547485737927e3b62b9ac8bb204a1892b99cc09180224fc60a56f1ade2303a8abcc1d17fa30848ab8bc6ae6324c4621572f98da24c463c572d9b924db470456fbadf631e2269c4d305155bee62b8c152df632c2b95c5bf0f815ca6119959ea65b08b49965727846651143e2851529515c962e387c0ae471afc97e57218d7e4fcab8fc20f01415c76b8383a117895c6e16888baae3327bc55f5717845a346ab8ad5072e27562c558880eae230f7c8f7570fa0f61e02b86c3e723dd5c2e4b390998d7e4262b84d5cb27a1516e1e388d89feb0cb4144828b0402516c11e84e305b23fd2b83c39707362f2ab82cc6f180a31cc5bc8beaae072b844c98f1aadeb311cac796f518395c0662b96f918295abeb7e836b06da11c4b5756ff85ae01cab7ec0b5031a03c2b7dcc932df3501c5ef56f787622f7ab7ac3a11bf15bce2e585c311755bc66008953181145868b08c72addf30546348bfb0eea2f7ab76cc4d1872302c64e8c6f19122f5423f91f0add7182c06981d7130538664ad8e18895f205425756e9a5721edab73d04b18855b9664996e391923082ab0c8e312ae39146709486a9c7538cab056e1844a35f2b6fc39907622f1ab6ed5ad0ab15b6e6208c77196232445ee8c5518265b66aae91f0adaf172c43256d5a4c23272b69c62f0e321ac432f56d18b72189a032c33d00c95b3e2858c68ad9b0b44169836ead9725249e856c9841e0314a7656c787563bc2852c6bf214937fe285836b06d203141078dfead8b080402056c383ae049ab60c20f27755afe2128ef0ad7b007408956bb85a20b5c26f52e588564b94771412d81aa04b2b5cc85904561f1ab5bcc4718023bdc5e556b58be21662b59cc8b03ae2f5ab58c2332a5d05ae048801d0b1e05ac37856af85ae5ab60c78072ad57308460e8bfd21ee2f1ab54c22f2b3d5a9e2fa85f109f20232b52c2cb19c959262ca8ee92c92537ab51c59316815a86a9088f511f23ea4413842b18a15a7e1ea822506e1547e1ea951ead3b0f243cf838aad370c9c26c565b8c7a596ab17c5bd0de158b66d6962ea34710ac6d589ff27a20ff440991a28dbb1b74b165699abc2328ab4bd5572b564144af0881d27a2311ca1b8c4aad2b07ac3d3563daa4623da9bec59526f958c60369630a2b3319cb1e9158ad271decb474b498c762d22b48c103007d5a3e6258dc9186d04b6066812ca65755bc995568d9662246234bc42312391a4634b869118d90de60b4808c849309241bc568b85560832b44c193032a0daab43cbc9179637245ee53a98d6e4ea2af7c3472bdd5a161a3841ead071ee46b080a0a24b0714892568185f6106ab3fc85508c62472b3ec52f0cfd59eea3b849509bd59e600d80f0acef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cfc21057f991d6262ca84565d834a605aa84d6392a125fe4c0b933f2cba0692bfcc76300814aee47c882725755426b1c98212a12023c78f933f1b3e0692a84d63900821d8ca845787af0e1082bfac2f705e61f3abf1c78b0f1e235abbbcc9d1ce631a278fc2f905fa1f3a3c1c7831e3d58e602092d98be64b62b17c2592bdd010631a962f008152be64b8bd917ea004c6314b6db03631ca130c5470ed9010602088eb04c24f2cc0a86f102d22db21bcccab17f63eec64e4261808223ac13094af06f2007c724801702ce18d4810437984c258940208379295f23ac43b8ec90c6a5fe2764c2a31082202a130c6352c5e098267ed3bb3051098613094af008209841bcc37916db06943b64ac598c621a46304a35a2763272130c2610c6a58ba208c55d0f4509860208ec911d6589413097f91e8201b4208808f2bbe60240448cfd038203dc3568116882323ac99f8ac5304a2c9442385950032220c5b6437991d605a451a93e4808310446f1837900821044bec83472fc540be037902e86f3104447596252c7221f4c0a87cd0de2150c1bc563988225f64020933f092e07040b388eb2eee1bc41a4808909ea362a208c635082258be1a38f64a06317c42f68ecc99a70a7c20f4411882260540208411279640c4b1788eb0dce1bc47e8816102d201cc0468cd30a32150c27c562f91d6164cc075031a79623ac5b894952c72023251ad62f146910460209031068e1044bf1d33f092e18d4bbb57cf98ae434c5fd577791d63d04bbb5031808240c4b1bc497267d52be31d863d011540c62088041267e40c4c1094af2c4b18ec31e8b24a95f059c4758f412fea1bc427a94aea063059caef80890c7a40c299fd817137a4cfa818c8eb1e821bac37890310b7a16543a18b2503360d249b0d68119f910460208411068e01fa79ac303110910462088b718c7a0d24a4a441191d62c9431d949526c2104439486f11e6a60b2020c8eb2f9e18d46f1898b00822594bec8ac516e22c9431d93611fa25f8cc0b80190a720c9443f976480835f6456288eb16e22c9431d9361008213d4b1286f110fe05843e7874305e6172c2e188b4a6c323ac37386eb02ce605c27a804296e32b144759637304a21dc6d68ad716e205849b08d8280835f647e888eb0fa21f34020887f1d6618ec15781671e8240c420e58358a7a505a669d3cb01163b942a18cd2b067256c6de5831a86a2f4ac17d6092d5560b627a98208147256c05157e98032005cbf4582b834a6082c14d13d18c1609e63c8c69182a2fec5ef80131939609656296370ba60064c11c01700864192c10c7d10f9a0c04442581f84a21f42832c83720c9607629c9754ae735ce4646581b90d231c28b3d167192557ce47587cf04ae081caf98ad6b0335cfc6234f35966a3cd2c0bc7d11d661f32be7c8eb0c6a4ffc4c588c306925fa40d287d10f9a5f3cbaa82510be216544424b498a7214545a458158be217b43e658138f9e17d43e85811ad8a1f42c07c6f10822230ac06c9632e45602e1e88ece84c301c438d82609b3f23ac6cf579faf225e7ac04c75b2c6d367e1a48d9e9feb258c7fa972300a5601e63b8c9b18ce304c5fc801317b9601619782c905a61062c01c2d90479600618e967aafff0a8c83e880eaffb014c14557fbafee1f042df8072aff354f413057f78f8a0b643e0577b872e39eab1bd5df02ce2b14af38088abbf023c048977a9d9323ac4ac871d1d9258dc051845b28ea171468487a70f42577c35f81eeafeb0244bbb57f396fa5612bf8c0d306ad5fbe5958b6f175e26a2bf6cb2716d62eac4d457eb8b962182bf4c043007e1a0abf3c39b1ded5f961f18d3cafc723ac048808f02ce0224b1282af0b7a5172483c95b120e028abcdc10907a65e6c86857e18646093c14456938e125a1c0eb9692af9b1c24be65681ad02107a6d3c4231b4d5f7e2e197dd917622c417b832eafb7232460d57d992ae58dc969872919e55f5e40e8c0cafab04447824fdd9c76044c7ee57d397fa501c5e357d191f223dcb4c881d20a15f3e31a950d0de15f36b0e9437189a23d45d0961d103a302abe5c95727395f26be48c590d162f32be4c6870d2a2f3abe3c68b03ae1dfc44984bcaf8b15c42b785c10c515f0e621915518f25cf464957c1986e31b46258bd31812109493657bf9c462f12bdec3e7144d5eee6238bcf07423072ba4d74918615ecebd98c4eaf7332246468c5d1ce6322a895c4250d0e28bc546912b096e2eb40ea8d26af6f30c49ab8be4af6b1774a6456ef98f25bbc64950218de24084375404d8d160132bd9cc8b2d66431c3bf57b19916327c6308bd7282a2fca81dc7610ec6005c81d4ecf8682127476757af902a3eeabd6c397073e2f82b9fcc512e7e3132bd5cc23184a205461357a984621f22bd3c72919c236fcbd2c2310f855e8eb7c8c56af430bdc144579f85b611d26fbc1091bed5e762e4852caf3726f41c7579987ca47babcbc233212535c66b88646af2b558c6585793909e3f02bc8c06f00da2182bc7c33b045a5a2abc6c06d046a337abc5c3dd28895e2619d933d26820dac11a80e700e53db64228f6cac6723ac42196330f855e1e96482aeadf35be465857858876432a186c481061a12f2bc1c60b1a4e227290bcc69014e30b247fd21711fd5e060e9877aaeff073c3bf4ed586823b52026ca73138e) (ReplayFast.packedGroup 6 0x37481681e103ce005c29c804283cf079c027853d0ae2184c039822f064e3ad200bc2250492005a4a6c94d194e38346474d738b961cea0f3c3e101ce079c80e40ff8d560f8402798db01fe3c1429e85710bd6017207fc3e1009e35cc35580ff03820784044901d0a72039c2b8856f0b821174b4d8072b1b709441908288958711745618072a43f22fc6c4cd891f7911ee184847b243d52a6a5486b50a42484c70e822d31c552a6076806d18d2636c5ef98dd18ae52a434f8e03185a0e84c70836f2f2e08b45fd804731ca1bcc70f93bf0322324cc6f869503ae638c70e851b0f7e29ec46b80c312e203e409289c7151a1dec3c087450bf619ec08694eb29b25fd445a58e38c62638ac72c6690cc6146cc71c63314f56386076819d1f0d637e076806d00de24acb0091171c3e4afac6ec3d920ee52a646094a90a361a7c70e58dba48a0154a30c0ed07be1ae4a308142b1b30cbc17882f508316356c6b87c101260bdcc6a88b0b1af1f0481288bb31ab159486a58d188c2256c48b57c38c8a31e2b68c959122e24543989116a62319f4083931094272374090c3e707c60f441ee98d100825f0c1e883e331a201048aa8c5707ba30546168c7907ce2f7c621842524da281c6ab94f5028a18d450789cb1aee284c06983950eae045c1308cd701f231a41bb868f0482191c32481210de613ecb6781c90dd2235c3e787a30f822284b6858d187ba305463c83d1185a0f9c5ef80d307c6315c1ca8c8731a2324c9358cb108761bfcbbd98d39256235ac68d8cf11ad5f0ebe196fb26b6550ac67c92b182a315c5ef8c7916fe2cec3b381d7280e1bd4965868b196255048818a791ace255c3a58a1113262a2c6559127061a3a3cb87572787ba5c9ac66ce1311b9632e19d836b268203b4c64c2d900e5631e6439037008218bc7a0534d88760c544a4934d096d63164a584ab069a570ac61c8bf0d3e4c0490d9844b18330d4a168c06b17f305ca168bfcb17b082445f88c130261f3c44188012372005ac5dd07d0f8e08d411693b10b7a01caae9c8e32ba55a96b5294deb1731d843379820b16f0a5c3fd58b58ec214fcc1056cf98f25b3c64e58b3a28e31d2c58cc41187a252461758afa7a24c3456d8bf317e22fa4c56ce271ce562ae1d08bda99b7210466d88b2b15308d43e158a78e3e54f4c52c23119bd4ca64169328b14708b43e15523aa462ffac50cc332f76019c6025705ae0a30cac4fd5312a750dde23c839706ed627663b8c7318de587c62c87d919e1626e0698e7aae075c0c6e4469190a222d2344c691179e1a245e957e99fa2592eb6b94deab1f563c8e45311802a5fa2911d2232c964c42c4cc20704b947266368c47180a47245e7589798ce3a4464d5319845a5892532d31914c9625616582ae86270c4c40d8896b127109423d829326ce42da856c86d21596246c488c3ab0cb075c5e6527b849a604a4d4c50713511f7e3ee8ca70fbe325a3eed03f24f62fda3ebc7d7194e325c3ee8c628faf1f5cc328c64a28f31942858c9899ab31b466a8c888fc710ac8a347d78fae1f8ac48cc311ce630e265accdf046201ca1d1c3a31969471e8e39782b11f109c674404b862a012ac46c4db09c251dc22e82db032a11cac45c7092b814ae695c8ebab113497c626588799163224604925f17dd587eb0f8c72af735ee4636588584960e4ac3fd87f0de1620e5c5924f170d1f7e3ef8bf49d2b30dc5e48e95185d514697d9450b10302dc592587f8bda13d4810502d87c240b2c3ecca9181e10c461e46db86761b6a2d8d657222e51422d5c5b10b561ddac3dc53909f161e67d3891aad8730845e396c3183155b677486e70dd616340ad8dad2ad9447611a911cb0ef435445a5875a4464db48ca5873833261b280cc327203161c6194822f051561be11587c2ab4b569409c586d9b7e01cc48d986b85ae1f0ac34d4d90f99619ec0a8f810f825e44bfd47e38fc6317ac32c7d9193142e630290b8b0c74c6c26c5861868e2c92c2fc51b30bb262c46183491649616e6508c99103a32b2c2cc2510fa5615e6448c5f21f62f52c2ac2532991614e62a8bf919363104609831530a3086cc27c425294561361d58bc2b09710ecbbd584983e6064c0cb8662b08f1f6c66657b58cae5fdabd0d7b51d665e82c22c62f3089378635c8de0b08b55bc33158418c5215a2793cadb15c2282c4c998411e4d610e90d8810b08310ec1a852419532182c920529991064a62c1fcd1b21ae08dc03885249b0b1a946c2583d84a60f4475b8fbc91a730bc61e8be5187631044698bfeb07730c461e87e717c960e6c0a84f5302d5306a608b5cb06f23643c688dcb05b204c3e091ecb053220c40858258de21b9c0c8816ab0375ec4627580f988e2fac62c8c6f282a2f3ac04cc6d2b3231cab3dcbd3179a57fc5eb565da77257f44648c1d1842309c60d96399cfe308aaf9cef119395426047808906925e1a6cfce49002d1e463c8967a8a5b171c2964b7185920aba371d3f9083d010602086e325b22dc47248763002d2dc6020876325b24cfc5b88b25002a3c7c6cf4b71a5b20074b2e46e3808223acb1c8b71068e230c3719809011e0714af388852be52dc6a84963900821d8c5b857f9995632743ec8c6896e32dc4b2e5509ac72010447597f911821b8ca849809011e071421095e7040e3d32c04c017054a)) (q (ReplayFast.packedGroup 6 0x30843a48c1e9acb1a7c3168e83018a198c37995c1133b642c570406b8d3e18b403586630cca171c293801d09de35940898607838619ea035c69f0c5a01ac3a2949b1a4602cc27680ef09de01bc293406ba1da24ac34f88dd07c60e5413e93bd00d632c46488bdd1856304c62a81d7090a3a1c25c406b9ce2282c56d8a0f152209f434f88dd072a0f8c876892b277a181c59d8b7f177e315c6498c9d18d22f7c60a8c2d08761a540eb903321ba1dfc3bd8483090217fc38789a700d6266a303d0ed12561a7c46e83e304be42849308f4d255e23246858f4716162e3c5e38c2110621c3c4ce86069ce309f434f88dd072a0f8c0628e711e9a09f434f88dd072a0f8c0628e7121423a1c1a953bd818a28bc5058e71214203145178a0b1ce20d4c7438f4d91923062743c43b2ac539c662b8c151ce232c2741d909145e23245058bfd1832438460b427d8d3e43b44ac88dd2f7a358c1e8827d1e9a3a0c39a872312061a7c31688c31d0e4b643b281c30cfe15142938665016e13b2743c69f0c5a526c6918545017a149c2764e839e9a5ef4876869f11ba0f444ac827d1ac6256c4958f010c5a4c047c384fb279a13bc293806f01de4ef405b874511865254470990d18ae324c64e8bdf182a30b46528c4303ae3a1c7418a2eb21b641c577990b932664264649900b20f57d44648c271832305c4348e5aa79b18b433f867b03864f32c82c06f00e203bc00d823c9e9b5ef4876869f11ba0f444ac827d00a6358c4ad8f010c5a6414291851b320e3e1c7a68d230cfe17ccc848231044e01cc0718e3ab213146c31697510f8644546df8859120246ec07188c30eca38eca55808f0665641e70f890d2f493d36ac893ef044e49ec126808f2ea23d32c82d0ed2602387c48697a8b20710948978e86b20330845fe8bc718322ec460b58ff8de64c02669c34719a563f6ac08072a377480c39188e323754f369f781130cc6007439a85269e03255c8764e83995620544638caf07a21eb471387b52ff2350435a895904fb4a346a68f3d016604349018765210217dc13e89f4808b01146f3404990524f32022c5492d9e31e464e8a731e0201140248c9331fa086c74158fd94e6327463c85492d9e3c0402280491926389c6928e251d072fec4cbc6490c8a034c3848bdf2eb632c2024c0450a920d34c7e8c571fea5c2cc1340459e021524b678c9d1c4e32acbfc804519263a0c65888270f6901167138c791ce63294529860b0ab634940228e27041e086c10e8bfb254230b43da8a0b14e62efc59d8813104e32c432288e10de6442c48d8997084650d40244e839c4e31e464e8e73194a25640198c571d0663fcb4dc6bf11ad3c062a48e2732023c04bfc969b19613c0663c868f17be1a1c6498685193a282c4ac8f01221e3a0c62b590198f21a3c5ef8687192663f4b858c56ad3731e43478bdf0d0a1524b678c9d1956209c88c92fd9a962fea780c959214a443c97e8c2d18ae3c045fd4e83993a31e44638caf0a925b3c7138423087610946588c4311ca3a0c65597f91ce63294917868719262564b4d97d99232212c70d522f884629cc71386490c8a0d3c379922f22793a0e2128c43087632c42a496cf18f229ccc7e97d91926321c3438e82b1fb63f42a48c79193a12ac71398ff301a2fec10d8e251a4963fe5059768b1fb10ec2128cb125c2310ac7dc10901e934e66a588ef0ece22f462b89712676237402a83d31a721bcc331865f01be03a4291851b14f663de42e977bb0de01ca69ccc2d087622f4bbd8f97018a2b6c33186651416146c050820f19be065c09d8103020e378c6cf8a7a8363148cc7b8c15117a083c039869f11ae237449581b107a60f940748c2d18ae198c21d86f311f2363405041b18d3e23741ca88d71256148c03998f7182a148463488ef0ece083c5ef8d390de6019c62188e90361355631f8e129a7314846348c930d2a32c445e852331ee3054107851b09f6198c46b88dd018a038c1ca8a7b044e2fec0238d5512ca315c0eb843b1a7238526aac395192632ac30587e71aaa156ac7cc8bd0a4601ccc7b8c15041e1484634851b0d624efc33188d711ba0314071896712c60e5453d8c571956089c21d8bfb06b21f9c18a8a0d1b8a371ac7bd4a931eb08d403958f392ae6354b9a891d11b20b4413f84cb065d63c64268dfab0c30d24c3051698cca15cc31988a722d163be29086b50cd203143e2820f06b163b610d87db104e4922c74ca0b24da31e20d8c395192623bc4958bbf16fe2cec34a98e918ae25c40eb843b1f2e221c56d8adf15c2271c5058a9113261e043bd9033097e18142ff81b105ca333c4d38a0131d62feca0c83d11d1e028461658eb9c2a0c3c0678ce8b1d31a54652892b12ca0f8c65594f717f6182c79d80470fce2b6c6788a5331cf219c2ac852f0f995e0637d9780a73f4e7c63a58e598de31f437a8c88b1c33bac6428c910dea31dac6fd7c918ba1a3c5e958dd981631f464496c98dea3b62816c8e520595a6e4728959205b245c48a84591c3540764ba843913353ad628e86689c735b243244ad78abe149432d92d694bb1ba445e8e3902be2b5c12b8b248c2760542cc424992f632fc24d8d0c83cf14e428a856c83c301cc6df8fc0802f1aac00b40ff918213e2021c0dd14b9005e00b81e701fe40b40f09816802f03fc02783e1027e) (ReplayFast.packedGroup 6 0x331cc9045dd9a7e297427588dd11b224ac6cc86850bba315c69986a917be5b3c7c9c1d72379369e6218041190d177669f8a5d1a6213ac46e8ea311b224ac88286851b4e359c5398a8b15b61dec3bb8ea911f217ec40985af22b25484aab8d33222221dcb4996870a8a151c33588b50f9e5fd42ee88c92a8a4e8c90f8f9317cd456669f8a5d1a6213ac46e8ea311b224ac6cc910514e62b6c47c82c50d0a359c545959314de27f46af80411a6651a4c8991590d9e15e47bb87ef16d62c9c6269389125151a688888e90cd63d028acd6b3189d369e69f8a5d1a6213ac46e8ea311b224ac6cc91050d0a34cc354864522b20cec02094690a1631345ea8da718f951a66228bcd18b6369e0eb93590ef603145458da706d54566a34850b188a2f34bb89158a8d331345ea97712a4144163428c9118aa326c69986a917ba319c0eb877b20e34414546476ba8d23c12275c4eb1c061a7c3b54ec397ba2fe46488c551d86319a7d1d07119611dae2758e030d5a34c427583c71d46638419c8e030ed619c43b18fa3071d1dae69886f309d6380c1e383391d4663840208d3f2d5e18d43b58a5d0dd61ba447398152ac20e3c12c94c1003a184c03895d6aac30ce41e38a5d1c76367c12c81c1255938ee5ae80b329811dae90f94a70ce21baa275cd3114ba34fc27583dd1da6358c751892b2f7a1a7cc7086e30c6a0104ad5876b1c765a5c9add1110a8a5c0a71dcae113262324b7a8c928ed734c427583dd1d46358c34f99250dc7582461544eb8de613ac371876b2f292c363178e3a8ed71bcc275876b32461be446e83df14ba38cc5868f870c5a4c0407280ed1c764a34461921b1bc6367ca7f88eb0ec6573a3b5c69f09d51b8e52e8d3f1d464d6c4ab86b5290e22f4371846706c6242488b97dd0b82199a371c957290e22fc45e891d10aa33cc42980ed0cce297c00f852689d7648c8d895611fca1bd4a7f42bba3624d6c35486851d460e5452e86e32ac234cc6988d3f323a5b94c8d8fe503ae0aec49f8b7f177e2fec64e8c871c4a31a4b6780470c8a29bc53a8a7913fa33ec52a89cd2236155c09389b90ed6181406486cf09d600c469242bb857653fe64390b99192307a15dc1d722aa0aec3a4877b151a29cc32288c924c2142c60d42bb96762dfc5df8bfb1886389463496cf008e191453a8a791ace371452a89cd13262a2c88d89b908f60aec74c90b8a36334cc0288d3114ba34fcb00992329fe6384bca91b118ae31e45ef868b03ae649c6e488f51886204c82788e910ee3d0440582ab1a8d649e63c8adb15be29cc54886450f025b3c2fd8efea36334fc8d88f4c9f2714bc29f8c45008e1f842858f92a36334cc82c8d33206a34c4c708a5d2e5a075c4648c1d1ce2307c60b868b0ef62a2c6d58a1b11ea1b3c40991b1322953fec918d3f1a6234cc02099272f2a53fcb73592b9192310ab81d11111ce2ea2a7fd60129fe315c616970317bd53fe7a69601206a2324a7f5929988e2f3c63c97bb2e5a30cac93cd3f00824554c918d312c02297469995ab2f2a1c24b7a8c47145a10ac6d597d110ee468ac92c8c919615bd638496f5179d648e69896e4b24331b466a98df0c8946c643b88e92361647e6378f7718e1647660c88c918ad1b8e19d895711ca4b4c22b891719e654c40c886e2b2372f1c4648bdea74730649d18c2ab233107c20c81bd269555ee3f0850b2b9545568aa96212af5645e61789331881645683a8c2aa09f413c658591398fa321440e8c7eb2234d64324990f98ce142c64d497798fa31ac5f68c5b0a161f844bb5595983e12146244a5dab2a1f3452e801f045a1f0c450990ba1da3e2c68d5595ab2a297411687c5003e235c2af90ed1a35565652e822d0f86337c19e9531114236d40768f8694bb2974aca98c78a8a1f32acad8c714ba2284aca58c794ba3b4ca2d8e32acbf315437f8c46a9c35fd471453bd97ba2fe462a965f188146f6861877aa203024c1974b918f9a21f4c0b4a5d964a0cfc6f186391e8646f45c89817002a4cfc759853f2fea3c7c9de884d10ba20ec42780e10c2634c4bb2892b14ba2354339836b031e030a52ecd3101c23acc7d58d33067e34fc46e839529c22e2433c845511da297437994ff1192440247dc42b11f544066588c571f3e324c5ef9155220153fe6108c19185a30ac5e3972d182d115622a8416a9c318e4061867d02be1d929dec8b51166258c86a4b918c72378c19f978b2f1a34fc047810d065e2e44c3b94ff00ba4354a7051bd964a18e469f87cf0fa2219c43f853f29b2043469a987729fe21749de91bca9ff0cfc0ab94feb0ef1d7c352867ca37b1f0429f8de31a660cfcbc5978d1a7e4354bee895730ee46f446e5877821a0cfc34f88d50cde149403781f7038e058cb5753bd821a18e47a18d33067e5e2c23b84a1094607140de88e5008219f406186850d4a58049de98771192324ac3bc0c507e623246348cb118ae631c63c8bfb17be011c0eb903526b257161318126a77b638460e8c2d185639c49ed8928972304343e5825d277a2e42acac7c110fe21f496284ef00321f4412e8e3502224ef60e28dcaa593193c32d9524a37b57143e18de3045a0d9459290dd302e005429f887f2fea61da86ec639021a46f433e4a3f947e290c4d3805f0bbe566a75cd1072b2a39e2743d2c91d72106a741c8c91ce3))) (q (q (ReplayFast.packedGroup 6 0x33cc0768b8caaaf5f142f58570a9ff31e43848cb0a9cb0ce4a224ec3aeca3b0ca725227820e040c6cf803ea28324ac4e04f99a9c25fd443f8f98a11b19e40e198169ae331a44e090952fb527066348c03188a18fc3b38bcd2e92010462d86f5028f1d2476c40fd808e182c37a90fb0d9e1b445468a8f0aee15e44e38a531e8a3a4c5238a4d1382288467481d3029603440a38127023e0e9407e4a219036489a0e6c6f51b423e2cbe48ed3110e38440e68b271756317c64e8bd517e2182c49d8749008e43ec5468a8b151e29cc5298a1b1e8a446c2ac86cf0a0e13f42eb8535148e28842bf8e97103633a40688646839b1bd46d08f8b2f92073428594ff0c8a2f7c6b3893b0e9245020e6c8871f16384437a8da12f922f346348b1716b62fa449d8749211a1dec3bb9781039a075c62283d91192306caeb847703b235c45748ae714e636ac32380c52aad35c619c893b1252219c438888d1d9a41ec5ae8219018a35c43db55d786720f649568d8f2a23096471d508d92762d6c5cd86f5151a2a2c54a8a7312fe36ac4c986450c8e423428280c501a203240189511188a0f64bed955786724fb41b58c672a43108c9ae5511862a0edc464948b04da306c23b976ea9ff1a2c37a8e2b0a16182c3228a751ace2954545911b17f653ae49d87491de951a62ee84eb078e0aea6f5c50b0fc21a2c3058deb1ce5181e19c833d1ca60694303544d8c161f6ca0a911b14b2294c4c98ab72916249c9ab5439a77a53faa11cc6b18f639fc64253bd867260f29c4c53f1dfe01742f59820a0ff50e483f535b80a215ca95ec00300ba041ca754e3d997e1514129981312f638f459283431f724af4bea4b0588c22134582528d8b8e0dbca98865d0e75464e4b386bb2ed94566318851b0cce4bec3e346d5801202b436a86d10bb215fa882c8f519964462838d2492845416e3e6854500ba36d41008279307d3a8e35892668db734c436d8ea319253b0e3128071065d3a8e7518ec30e8a1b6c47785dd07ba0f1c1ca84eb14ba34fc8d88c57193a2fec31681d71c661a7c79e8f3f1a4631a4712852f01f21a540238125138a27246d58a551b923ddc2ab8c43194a13ec82d86649d871b6c47785dd261e0f741e384eb14ba34fc75191b118ae327431681d71d862a2c6d58dc91eee310c83a8ca49d871dec3be86950bf63bfc6344ea38db617741ef8bde91f701b439f46db9d8617741ee83c711de46c447d86b511ae4c3c1ef83951a6234fc3168eff1e7a14fc6a6928d0c32229c3e981c32a2226f43b286db1d453b0e2ee83c71a625b8a47dc5dd078e34c4b718d3f14ba13ac2ee83c707ba23bc8d888fb1d860f7c698910511d241c2882c62d1e8141d64748f40a0e341644648c191ce2306c83a81d70d2a5d8a761c62f11d63d0247dc5dd07ba0f1c47791b107be0e546988d3f11f618bcb718ea39d863a8c8254ec389d6297469f88f52aae204c88888772e0613d4a264ea395c2264c82c91551bf23d3247dc5dd078e34fc1ef839509d634c4b7190591d461a5447d874918925cb461a4ea3988a5cb461848fb91f62b7c548877b1192075c60c48fb91de23e446493a28bbb13ac6988a5d1a7e237446c8ea30d0a24ac6cc85dd220a456447d91bd1a661aa40298ec30e922f44624946918693b0e62b8bdf1886075cc938dc891f734fc52e8d3109d623747518d99220a456446c892b1a661aa4029938926b63b0c8278c57193a32c45ef8c692d9e310c47d8adb15c2389c53989930f763d2478d820f018a53b46164ec3a6b634fc2758ea311b224ac6cc8a5d220a34c446e85dd22b234cc3548053271218d43a2874f0e9a548462a8c9b17ba319cc878ca32aba075c49095d71d86464c53c907113264ef28c9c6851dc141c653c8993119212ec8c98c2a9d875abc6208c6716f62eec342842320e2333c149836b018a19345378a79154a273446487fd1d8630ac2ba921f0de1575e75183392ac541c66208c55084e10a45ee81d7166e2eec3428ce90c0a41c43c055618852623aa90cea3220a4d6c69f84eb11b224ac6cc8a5d1a6223748ac8d330d52014c9c486852aae2b6c5399521189a3b84622552194ba3a8c6cc8d3f09d62364495910526b6555c56d8a731a6223748ac8d330d52014c9c486852a4230c47708c38a6b718d49ad55219d46441469f8a5d1a6213ac46e8d9922b223644958d330d52014c9c486851b922b6c539946917aa3b845e6546994ba3a8c6cc88d9125613ac6e48ae113262b6c539842b08fe34fc8828d3111ba456469986a900a64e2434281d71cce3c6c25d830728d2308c7708c1aa8d3393c5f48ee117e14e266238c7918ee30ccc948bcf1b9211fc215972d03ae2b841db899317d612ec8c9c2532325456646c892b19225a3c56d8a731a661aa4c9051058bba366446c892b1d4623742758d3114ba0cec0208d330d5251a48829159192144163429105237a23d456d8e2714e64e243a48e132d9e19129c4cc6b18b631f45e88f490a1603143dd820f06d946f665887491909441682787493225177652e8ea31b32236449588dd0d0a13ac6988d3f0bba31b46238c771a662f3c0eb877b151636ac6e4991f28d230ca2eeca5d1d46236449588dd0d0a13ac6988d3f220a17746448e2f0d5245644ee968ea2b334cc6988a5d1912366446c892b11ba13aca348c8b1eee) (ReplayFast.packedGroup 6 0xcb4141556f81ca18cc333543d80c209dc2e485bf10c7218c59244d387aa134c6cb4dfd91ce55ba431c631287909de1ea907708ba63f2030c3d5067a0cfc59280612b1a09dc28d85c910c62b0c075835f1bf909deac68061067e0cf459288c107aa35ac42d832d04ee16fc2e5987b0cce03ac1af97fc84ef56340308d6b10b60cb4431833f067a2c9446083d508ba2b0c03980eb30e2014c29c987b0f9a60e44508276ab1b018419f833d164a22fc46083d519de610c6b58fb72b1a217c56182d901d6632aac6c5bf2b19632e42f832705160a0c02982510a7261ec3e698151109610e1ea851b0b923edc42f8ac305b203ac6fe558d867e0cf4a96c8c1288f2c94a1ec1a509f109de27181b731190186030835f067a230407680eb01ca0f545928dfd04ee01cc193828b00a614e4c3d923b90021f326fec5c90a2601cc0298dfc84ef4a6446085bf247613e4c3d87cb00a60a1a030c27725320184a2381dc84ef230431986312b1a089459241dd87aa50f4a96951f10ca21dc91d406187aa50f44708843166a01844248e1f1c160dc4b4f98cb11820cfc5928ab10cce144c27798430fa2220413b8eb303ba067c0de84d8b2c718b4333596191ea32c2cafd2f5222165762dc88089cab21dc0378071107e22d42dc8e54aadb239cab64e559caa6554406595b8de623d2cacc83f0c4222c2cabd477092e137acaacb152525654e1299292b2a3086c1cc8ef71ac24cd2ca7c6bf1a5d653663a86ff19055b5e43f962d90fa00526e1d09b0d052e566e1859311ce1d8431a86e7032222045ca8b412c5a2cd4b6b45ad8b5a3dd272ac8e91ca9652e63e87db17d9652664d87db17f1651e37c8f1685930b241984fadaade3eb43775945917a3b7aca1c3c521a1650607680728207378c45e8f3f0cfa040c0838d9f034964fe96c908ca497492c95941ef917e5a240f7593d909a4b12c9dc20104b95abe07586b32d5d59be1e1966f1c3e288ac9ccb1510213bb64fe8ad483eb013c87281091dda06e40fa593792f638f41298cbf1a1a07041c785450f3d64d665f983d32670d141a181a4a6575194995589f9182146c27657678c16251c37c8cf0ac3723948168dbf0e66116c48c501b8fce371452a8ee72036155a7b9cb450a42350498785730f323dcc33455818f861f0413c86570b8e025aa9dc84311c224543e094c38b8e368aa40cbf307a23092445c88b111e12faa29c6a524d54f1e936943518314d6e47089190e6641aa97cc34d084a0d4497c975f2bf14be6bb38c6e8ca7387c32994809e970f646ba4a678b92197a27bc093094d0b2e2858bcc8113022419d8639292902361e3836a811302344ab80890676115c47282cb1446299c7a592f906d603c4b7e8fb7083e200c1558b25118613dc3e652f9811a3d2c53380410596288c4ab895b01120cec22b88e507ba0f1c97c836f2a765bf47db841f2d02200c1559330a5f30cec22b88e505b24fe411c8b99083e6464a3d801f037a01bc7db84a71022024c2cb4f4b9e960b2c51188591086115c19d8a6701122394b7e841f2986007c11682071a5a346a7a5c33b11ca38fc1168eefb2662c92533c2cb1446023422b8a671b7e215c07698cb1c7e23543df866894cf299c1658a23011a255c19d84571e964f1c77792f900e6217c07682ab14bd4be604485c90b8a59dcac0935a9ddf023451189571dde4be442f4eef966a21240768eeea78f02344ab895b1582022419d845711aa1ad41b498cb00a6080c9fc8849055e0be41444f4b811a0b2c511895b08ae23945cc8f4b31964be62e493009e970cec20f81bd078e64647a587ce94cf0b2c511833b00da0b3ca3d862f29290b2e04680890676115c472890d2c36299c97c8e1f05960dbc3299494a5f3627c10182cb164a514c97c93c70f81514e07880732e4a297a046c45711ca2464a29808d2c371c8c020545388ae239448b89190b96649c19d801b25f241ac0399003016a514a97cc06d0336297a046c45711ca245c48c85cb324e0cec53382cf1c3e01ccc4f819b0406297a044c33b08ae23941ef92f906d20dac02080e701ba51ec16580730112245c2e5891881130cec22b83df06d603741b492f90082039ca3d820311ca256419d83df06d6037497c80410d5a64d404680892c3564d619d99338c6e230aa3dc33b08ae2394a3d593188ee24a2c97c0231de951eea3d8b98ab030cec22b88e507ba428cac0836b319603940768849200605b404781bd055e2e62c96c69f0a7e3cf4840d0812f8964a637a90fb0047008c7c659278676115c47289171232350c6df8859032254c411694c2b24730947398c22b1a32384c68591f928e209c7f3520f9b8e483c88d591b83ae1a543c0588f88ce245ac11cc5f102a3182becc5ab0c894c5e24993170725475e42191d6ae075c0c816577185920a12bb7cb3512355d8e37a9102ae072cc4bec4fd399e23f4c6664019951a29cc965401580320054c1156f58d6a3da2821c61d20855abe3968662ac371d94b0d517d8d5e1cb48be540b80da0a8ca05502992be40a28e5c847239546c68d8922d87ba177215ed185090a12e425e82bd061a182c3bf922d0f013c1633d867f0ec61d845c48f051ca65a02b49c6650b8e3e1ab47c6a30a7e1a0220ec41d117e105a564cac915820a02279c53f0a56007c27987cd0fa2335c180909aad0f)) (q (ReplayFast.packedGroup 6 0x3c3c186914121ee2f2c89897c9332e5cde322970f89f61f02898c6a9290a44c28a0c92b1ace2a2c77a91410d5252147a6913191925cda787cc57190e32ac5ef83ad2596633c6b38c2d15160f444528efd22810c36495874919022f44069874918920eb40eb868b16c62c7c3a78f0f18b61aa4a428e712b2a44c421c84370c8e29e46b3899315160c34b874f0f914a3c3c546580b98c63e3464b57cbaf7a010439c895518f2255ccc688c9183a5d861e8980b1dfa014cc2a5541883e10640de84a6a6f716f497a4955b31a010439c808911ca1bcc9bd998f0ef35f2c7f288d70d0a23641ca92ff1f165f2cb72991d2e6e5504b999761127e034c0eb8c8718d24b2c53a8a791ace33ec4e68a111516049ca1a87790a9a153c2118955122d5cde5fe8bc72e6e30b2cc7d37b331a010439c80890de6663ccc992ff332a23641e88c2718322ff45e389531db1665eaa198dd332e2702c6ecbd531ba3132ccbd9973332303cc948c06b333142cccb92eb189264a46285997b25e2f62975c0d303ae4bac3265995b3264e746105555a1ee359c5458ed92aa9664e020873911b20f9c9bd998d01121bccaa1954191925502cc8cc07189231ec76c8bd0b31f23641e88fe495732ae43bb537b80824dec6368c6b0e9231e2452c95311495bc66078bc518125bc460088a518054dee3a2998d00821ce404488e5331e321c6498c1525fe2f7c965827b9ace2a2c53c8a11139a324c62b8f8b18d21bcc5ef80531d8e03e46a397cb185a5f9ca1a820f084609ec48b4d479926315caa18cab114b182cc8d427b9f1623646f188a504f60934bb28d4726f5229614288a50f9d663e020939d1d05663602098330e71662e54890faac7f106cb1f819100e5662635894c70cc645e4cc3c0e316493a6e2288e9a89231b3449481ab05d612429f2cee927ca2c92cc2d8e915b5660e63c8c6d18d6587c6fa5981a7a64edacbfc339263f1f143e185c9263d07c6b4481f0a6c71a3c9ac864527ee034406493629b0718ec6c1568591d20aacb4257718df249c47f3569592d25a52a6bcfbf25ea2032261c4c329ad561ea64808f2f4152463198631164a1484a48422384465dc4ac3597d8a72144c2b4597b802a095c1538883060965e612b90670f9d65de2a299758cf665ce3ae9970882f01c414f933d082d65c633f908d0cf5077606e868503ba2ef4bc6807332e24ceca819044b2e318b406e54c7a77e531acb7c0152dc31d7c7f19619836a1e8aa23c5ef0b35077606e86850c5a4cec82281dd117e540cab2907d28a20394a2354518cc65144a2455658f861f0411a852300e5540e076872f0cc5511e34280dd03ba22fc99d9045288e2c94116932d0f8a148ca2c87cd0f9e151c12c824d04ae005431383ef0ebe540c0f2865d0f455166833960f110a17d433d5447803e146cc6541dd9186375c0ee543d97be21a45eb40dda87a037431c8637164a3b2c92c543d81ba1a14a1cc67f0cf6070c89146898d12559291dc2d90471448e96c98168c0f1a1406e867f0cf6070ca7487cc83bb181ca1e41319182448a06ec53f017304c45ed8c750d1e319200bc01729de01841ea80dd21463bbc82f81dd11d23d0419d8fdb15ea0dac16c80b928b2219282fc5bf25ea48ea0eec01701ba428c77783d511ba1a146cb892b12ce53bc03081dd0b92417c460833f288d41862a284f8a0bf211403890a31026297cc1e80c51fca63843238a7315b6658447a956283bb005c06e90a31dde365c4958967253253bc03083d503ba417c1b4906105b2219282fc0c531c22374342929910260ce419f905f06be2c94078886700da21946b5851509f6014c14583072872193453a8a731e8a2b6ccb0964d2c32226c62d860b18f55866b2693b72c32226aa1cc68518e631ac63b8e132c3e31b46fa8ab911353bbe94c94ef00c2010447396251e86230c59282770b2a46e42e594cd03b9037600b94ef00c20f54409845f08ba4bec225907d0b7e03744738f5b118618f4b70962481bb365c26294db08460f5446e86851256259cc7086a900a6134c10780dd31fa50e4cb58eef1c2665b63a48c6cb2d731743a48c68b1fb3274644874918f93bbe285864514ea29cc67d8adb227a23dc3ec8ca881bb03746558bdf190e31e46348c933252327206ed8e120b2037447b8adb15be29cc54888c91846306cc9087771dc2587a06ecca918ce326c6428c773252324200bd7bd01ba108c030801729de63f483e8ac71ddd54b68c08b269ddf413440987d711ee2b6c71388c7193262cc3da40dd87aa54b406e8eef164a0cf4a44579dac3e1dda777c5451dde551644087cc9ddf1f34a968061002e53bcc7e907d2f3a1ffc4008883002a0f547778369118203fcaa25969849a0832777c0dd044a0d7c7775967892e1062cb2c8812d3f220c00a552d87aa53bcc7e8ac30b7e41f403080172f3a0f54a96833f06d554b61ea969f2a5a0daac7ec06f00da117c0738ec510c9632e0d287cd2d4e6082ab7c7cf30262212a77d4ef06722502a77d87124b150f6460833d29dd4b7e60f86f518413e16341867d0a7e1b0a431c1c51f0909de00a983925bd022e19e833f011501861ea806104ee17242df85cb2ade50f42308369044a218ac38c95b1b2d610e4348ca6a87b018413b85c90b9655bc6b583d5287a0934112820d2b1a216c40187ceab1b) (q (ReplayFast.packedGroup 6 0x245c48a99c325c21164a3a830d2fbd670e42689571f4e368ac6ad8d533830b4419759bfb27a213469f895711ae5e34c5d98d731aa0cbacded99b1ed566ee19e99b9867e2c92946c0e7251962ee4ae8e1b2fba24743109116a51b0f141b54d43a51a246a007d92711c2210c7228d43001e0674c5d40e181c22c92cdbc8593151402672697dc8abb157480453578fce4d5ac7cc3df31c71afc46e58cd89de4f8a4f8c92f0fce0edc18a842b08fe27c49eb4f41b3363d02c4fc1e70a7218a42f587ccb0e71f9cc39911aa76322fc19d833f276213c4592587394aa2a3ccc1586b89ba138c17a8330aef723844218d43122a0674c358072aed75bdc470804128ea165c8d585f1061a2c8440556f791c2203cb898b2128ea0c348d551d791c25d14ba88843011251d43e0891b2a0e0c348ea484991c2212448a8d090b8e475a78dc9d7143d07fe1e781fe942b1ac46974243a6da12fa077c63f07a2633205bc62d2ef631a462187ad0fda18fc46b892b04862fec05b88132ed620ec83e8847196232ac70e8431285a1f9c27d8adb1416294c0778663277e324c4b8860b142a2f7c53dc695223503be06280e92dee0d4a05bc243069a1f0429180b719622384ab98723240661cc8d540b78f86083c1218bfb11ae24ac3168c430c7e02dc5ef8a1518ae0eac03386f30cc603a406f8a7a816f310c21888ef0f86083c1218bfb11ae24ac316977b18d20ec41a88067141a282c3798dc515b6198c47b80ef00da29ec05b81b1137e3e8a0d8c96312ce32ac9ef8c5681df1f0c3e0834d046e06c4c7c80ef2ae5090e46b892b0c5a310c31f9485185a3c6c3e087c30a46146c1078231044e01cc59280e30cc61bcc39b8cb100ce090cc4f4f1b91ae24ac62187ad0fda204cbb58847196250b456d8ae113263c6ac4fc39b17bd5dee35a933a9e37282c658863f248a63345ef8c4308620e541e883e306a630b462b80c51e363e1c9df8c92aae71f043e19713164221e658c85f110150d261a687ed193a0d2443c862f31c63604327976b1961193e1a688790c5e638c6c0884505562304474839510f60f34a3b977b1fbe659c3278495002a1f14c9d98129b030aac3e099a716324d7a43dcc570876204c41d907d195641cc66c8ae113265f3c23b8fdf031e579a1a4c8e9069a327431f92450c5a262c7a78349164a384cc4f487991d2262c7a790d70692146c592473db0be435a06cc125024e02ac06c4715803e006cb6287c28cab21e443d801481df204c00f801b0caa196c37986c5336e1c54038806d30de149c0778c9d104e32acab9862303c61d6c3d147158cb619543628813336e239c3798715193a209c655957325aa46e238ac65b0caa1b1440999b711ce1d9c2da801b0de618fc5df8b3b0a4629ec39e81751b021c543ad882f2ae632aacdbc7670b6a204c477863f177e2cec652904f104a61bc38a8175298d06c647988130de623bc6498fa3336e239c827986f0f8606c46f359b79026324c32a865b018a23bccdd99bd337206340cc80e9336e2f7c1a98def145a231c65788c3238a081461687c31e36327462b88271ed232aacdec8ef3376195432d8395337a1bbccdf80e917be0ed446e8caeb37f1634409801b0caa196c53d8073193a44b44138877195566f647799bb1026006c32a865b031a29ec64e8827195655cc0df88772ad966ee409904f1bd2148cc37873cb373204c00d86550cb629ec64e8827195655cc8dc858d00e621dc89659b798863e7cb428de8b36b256485259b391c2475acd8d99b118566be0db81b5072549c693888f4b35b1aec4b844f7812213da281c9790a0633a2cd5c33b083d66a663d8931190d669e45e99a5901617c4407502b910240aa81cd03911d20ceccd288c30c5a666cb4282ab2dfa0dac1e3999eb34b23a419d80930552106418188c3334718dc31a99a1901620442df8596b33f23a4aa0503991d20cec81c844b07b24fe41b5841932ce107c24a8015016a06345ca816cb33b004c636599b8c7218dc59253e988764fa2bbdc8d711ba131c2678fdea6a323a424e9350a85f0c543ed826c9a73151c96c949a942b31e41bbc6b9285d090e63c86b9285e1ae4a548c1511ae24ac70e8521185a1cbc649819703361eb462b8d3908760e5c7a38adb15c2282c50a8993014249145fd8055042204ec07c985f18864554121837694f7197c8bc852320fa5dec53d599987ca35d2bd0c8870ece315caa19356a8bf1bd46438c150de6517c31a888707ba358cbce93bd00a65e846c9950d332b15145d457a18ec21d8c33797a130b20052cc9c09101261292cc6cc15110e1d9ccc68c692f3a663eb8895578d5214fc02895570f99663660a8d330d0e182c2a4863f110e1d9caa18c5700a62f7c4528a8d15162a3c4bf8a531e8a6634b679420b31b305462b8887241e2fec96283dd04662164983520f862a1f9c7ba8813241d5f2e37a8c86af3b5e7413e8c78af3b18fcbb0cefd0d520482a11c3dd1df94f2646a8120a2835e746364083951a2a2c5398dab3222020c9ae513186924f22787cc81284631f2186c0410e7202241868c1511922ff44aac34130790c36020873912aa255ccc6830d19265ef4464976118410c36be580410e7225544ab892b331a022437997bd1e1e0c348988c511db22f62898c0410de61ce4044998d12aa255c48697cb2f7a) (ReplayFast.packedGroup 6 0x15e4a3853cd97921a5461b5089a1121b3a9c8c731048944de19293909aa71afc6a9501fb2da31aa6b6c67b0cfe4f340e193ef0cc9255e5fe8be3183a2f1c0098c1a8ef351ac60f410b92ae235c34f810a84ff63ac667410b92ae235c3568957203e255c08588d70d4a35b434288d911ca238c13f87792abe265e4cb83cd226d521eca8821b2ec63172a35cc7d18b62fb46038bd132a231aa4cbcd7125a6265c63d8c5b17da301c3ba8bd0a5a730146238c6d17d630cc5e78f01a10e37cc5d84997932e2fbc62e8bd3002630224cbc3e906e666fcb6487490dea1f8428586451ef6359c10d8a8b28f62f123bcc8d70d0a23641ca8dbd273a45544cb8c151886315c21287789adb255c7c5410b92ae235c354810a8b87086cbb1410b92ae35b42e18cf302162464232948725a6204c13f8f01182a32746218c5728d631a2aafc27f0d4a5bba780cf0112ae23641ca88d71ada170c679810b12321194211948725a6204c13f955f0d4a635435683e906e65b24cee99bf2b6a2f2c6008775188d56d6cdf87e12ebe56d4602575f927e142c3da8aa11422264c8ab90332ebe2f22b64cc59219224fcba455b59cba30caaafcf0112ae235c6b685c319e6042c48c818f08ca521c9698853107a204c13f9155212a1a94aaf95b531aa66fcb6494c30c6a1bbc37585ef0b321d8cc1c56c9ad925d6e5e58c010026311ab64c74908fe24fc5ff8c332d922f22a61cc4908fe30d28abcc0917fe5efc6004e8381862c926b6c95711ae1a944ab88d70d52170c67989570216246423292d3273a455446b868511b20e54bad9487084609fc7808779132f232460c8c21182e24fc8ab4779982a324c63c96cf2ed235b44cb427bb20230b2085c5c310aa387c670827f107a33d4379895711b2235c34294c302165d6c1e897e50d521de43a28e83182a324c63c96cf04f6265a6b8cc8931fa31bc626893f31b9042e2e192fb19e606444ab88d92fbe678484a8d5b29860e546b888d6807f042c01f4d7190aa387c670827f107a33d4379881312ae35c2cf0c3410836677e24f837d31af5b5c3e74d718d525bbc34298d51ae2635cceecc4d127e5bb2c6bd6ef31ae66fe5f38be117ca2f0c5f5847f127e47c26b8cc4518b224fc6b858d7b1ae301c6028bc50e92142c861947ab1af1f8410d87b7153e2a846bb8a112d6e4be47c68c32b1ab1aa46048bef18ba38c46258e5d186d5f7ea61895711b2235c2e188551c3e09fc41e8cf52fbe0fa43549137a26e2324c13513797fa308c5f18c21226e306c3ba8c1cafbf1ab446b54c392ae170c42a8e1f203f3b4ca344b5197fa308c5a88be28b87255c48a8917033a235c2e1807305a622ec3ca86a92e69170e4ab88d9033a01c4b7987310e6a170c26597dd061a3b4c235427f92ae09fc46b4565a986245213fd01f0aca21343e182d10f82255ccdf88d904fe08dcb99801f0996247432b86a91c6d407e2b2884d0f860b443e089570d62386c48e99bf11b209fc26582372fba007c80f4565909a255c45d87c1337e235c2b298d70d621e54bef588786020bcc4595733b1ae63543e1547b98123004b998ef8a6471aa429f91e90bee65c22ecc8150fb624f47718ab71c4e1edc1078ab5154e4e6473485a511922acc6af89290bb2345c463918113fe36ac46786c50ea61b1c3a486cd1eee4c8c14983ff0846621ccee8ebf17162d2ca3d59dd976e2ddca3d5887971e2d3ca3dd561199d4c8e40a87db127a3b8c55b8e270f6e083c4648ab5154e345c14688c7095e4c8ca3d8c3f182e30dc35289591bbd51ee19d845711ca38fc20f80b5031a51ea991ccad185632448b9c6a51c0512be3ed88151dc62ad45538d17051a2adc4638abf1326389c46787ad18222ffc8b98477090a12bc603932309f639a2257c8cf17fe45cc243848916962e2c3ed88151dc62ad45538d17273215e466789f9095e08641098296a6472ff41a087ed062a097c02088eb2da61064c43842316722f145b490d0a2e71f6c40a8ee3156e231c4678c11156a2a9c9cc8575157a2a445598d5f1b56389c255888704be24a43a288c917fa4c8c60380410c6a23ac8b986e70e323cf437996f0a6471fb43d686c70e923ddcc439453182528de2ec829713f628dc04087532645676e211938d26b967664648be2b3af07b44b484e2937f18d44df563f828a1072a5acbf3103a2fc29c5c5cb25f658fa80ec1ed230652d272bc3251cad0086010938b203a0d62165c2cb179d67567d284a50f4602443134eb18e5a3ac2bb7c8e12edd26464c888a4a7630cf49d859d3b336500ace8c4612ef7258448e4d73923235cc48b56d19c8a4d6c97d96d0a01f403c8eb484990925deace7c97128b567365c498672a7a1ba2983c3dd04664b1414582d5260d672e4bf8a531e8a483ac12c8dd11b21a944b84eef87b2010469980532e2e666c11992c51ad65e2cc6d8eef1a3636d4a8388bf2c1e609444254419cca666a983c233260d420684097c50cf61a040489440b3931aa477f853f00ba17acbe25717803e5c5ace3c5190f8d6196c328c44b38b146403959c3ae26605458c564384664b146df890f2c8563ce4709744afbf5f7cce1895711ae21343e188e5123a3e9c69898f2b387255c46c88d7109a1f046ad8d311b7a635c71984cb1c6e2472befc957109a245448b97df2e4a0912befc84d12ae))))) (q (q (q (ReplayFast.packedGroup 6 0x312c6498bd318da31ec62e8c8d01a6637c24b8c9115922fbc3f38315002635c41ad91671a36083c9eb89ed12fe359c55b864927b2225a564cf19035218d431681c92a86312c6368c7b19262f4c06998df092e32446468c5d00a6666c460800131ca33543ec864914ea232467d8c210f720f44125820f1592083278cc1a90c6a18b40e49543189631b463d8c9317a6034cc6f84971922323462e999b1182191c9548a7519f63c644648001184235c466a97b904961f643dc82ab19d53c6631681a918da637c5e980d30c8e29d46e281c91896323462e863717de53143f3837b27ad125e77593d4839306a4316914b333607e431a8637118222f408598e1092e580483281c918962f4c6368c7b19223d1c06998df27a507260fc810b20ca5804c7097c90392311c5e78c79203e3c6463b41c983f2042c832960131c25e8c0e48c5517ba46f476c49d3998e43da0e4c1f9021641940e4874912fb3124a038bd08393042cb0084f12f9207e483298e133220724a399131259645c43228eaf16063d1c2588d1b168613f456a8adf2e3a083c4be89fd1522019c4e986d10ef6073c0a941c98216580439c98e114de359c53989fd15162b6c36786d10ef6570482488f90aea05140e4881308464d7c0cf841f2f9a080c66f5065ac0263845c58b4b160e30045e28c07181230146018c1518261a2c3a4947b151a2a2c5398dab26c610f447c44978c7218dc4b28f690cd6125cc08990a932f324c63c8c872ec62f7a24bc9651ab6125a3bccc33179230c45f280131871125e31697e5304e428431a97e50c5a06a47b4868512ca125cc13899711b1125e31a97e50c5a1de40d4810b2c16609c7b4866b31c218e431b999b118222f46f1911120ca1f4424b82071fd210842118145298a24c43a497d11ddb3bb436854c597a631745f7999d191144c6be490f70c8a0b2c5ea41a99b3a06a433a875f22450ccebcf87c28353548c352862d0c6a18e4ccd88c1117a44c4698945311ae23741ca83e92eae09343e793c906663cd44428f1f32f2083ca62841903510cceccd95230d4a23741f4824d0c5a235c9e488c100a6088cbab839528a634c431c91310c6a4a641998285041e080ca62999f035306a498596f72ac5531681794c52c4d5bde80890b90dfe5cecae198a115b65bdc7138a0b2e56498460187d9104e44f2ba2d853195144c60489130a88706dca215523ae7e5c74ccd82590d4a18b431a8637117a34c4a298ecb30261f3c33b88671f7211dc99f82c106063cd40db81a92e8a548c5ec8bcf17a22f145e186ff2699548eb8e847703525d1498597bb304e5c1470895230876034c73d8eb924da1bfc7d48def19022fb4ae4ca2d23c5548e607952317c2572460557bb88ee5d1498581f91a3655cc1078813108a6754379995b15b62b845398a0b13265964bdd8b4b160e303c6038c05180646549b157bba7d2019c6195745a61632a46098bf930a6310418a8d1b084a5d0e10794a2ae7f2304c1e4cf793721c0467b89c4ae5710ec936571dae0e2f2cc268bc4ae0f5c1c1d883ad17cd5c1e60083b717c15bde5e88bc517925b2637f80668353311c5e58c450d1e06a2954cc4b17a630dc21280d3255249b2b5bce9118f9563e789935ca8e7311c62590f71795030e0618c8a8353311c5e58c0103523122050c43b1e8e2b6c5398a0b01425aaa8ebcca917ba304c648955518ed4756ccd88bd054e668a793d00f2e7e3c9c6548ca3312e3242793cf271f3944c62a381130d01030e0618c7093835f2c63c44f1938231621adc84311c20004a29975109e23f7434f862d11ba4d241ad82053102618490195729fbb210c3e0975111c25d14a83808923a913c642187c12ea2238428d851909e25d1404496f68a6f18dc00f801d1dfa1aa429b83d10cf619fc0e18fdca0435c74b838c00861b2394a3940c397ae31fc9658c0c800309f400080c3061a2c94bab8e13849a34b2186c00111ca09f4a29830d2f7a042c31b85450f9a4c8c7b5981f15ee475c42185191c9a5cac2e64af7ac1e22140488af6800360ccbde945304fa042c00087d10f9a607c65f8cc533364c8c02998f3260e6474b07867b0d0640845928d1b017a083c13c807f11b2550c8aa96c91ace37bcbe08e132f7e5eec807502195ee0244c1040c391ca44c2000c0c30a8e1f3cbde853f00a6042cac383d128a65b94085827d28a65ef429f85451a36083c11980c30a8e1f3c0299587072a0f44807902100025adcac78ef717fe2ff423c88c92e79563e5e38bc52e862f22810c10b28a6550a000d91d0a7e5f2450789cb000237bc5168a910216403c8108c3d17262d4c6188c171792075c15e8c42a043042c810900e8a031d1c28050219bde28b48aa99092e79403e6238c052a5630cc21294a12b1d030e29f827d0a8a346c119820f2eae666c59285472f7a514c12982510f9609e4a6c88d927062374086892b0cde403c81088bf11c623944809155323a1f04b6485251ace37bc4ff806f2f8203dc709975f01865efc0a294f518094086495810b118644c4060915520426474b648d671bde5f0470997bf203e6432bdfd7bf17a2301cbf38c1eaf7f1bd446496aaaebf30d46198bc925962ffa709ce132e7a310ab64ca2d04f65c744648c87319e324aadac339067e06949f1555f91d25532a38cc55188e312cb00988aa8d7) (ReplayFast.packedGroup 6 0x238c592962523721b9c2a291229fb35fd41424f1982163a4c4718f191f6e246c0c786350ddd3e3e0378fb72cad3c665868e9300823b567ad807e99770f7465d4e9382162c34746858911c63a4c48d80411c2e3e9c045807e9d27042c2df8e8d9d1a47fc3094e8d8be22214b5a808f30712c363918b0d260135c60cc82d706ce11aa586cb0d0e46574c7c34d19abea3292586c69f11c61c8c317865f1bd2059c0b4898b29e62c342779122993f1f9c18a88152572497a31cc30d1c3e216496e4501910e22f4ccd86370c7218d431680190d5a12c407a95170a012f0606293428a0324ac3b381f912e2327c46e8d1b1fba0e54b6287cf30261f4443388850a5e0b7c68c8cab182a27045fd8c2d18f2321c6348b3b16fe2efc62b87e7062a1a1c3058acd14ea28345188a8f1d5e45c45e08e8d0a023bd268cd91d2022593468d96c50f9e219cbed90b90e921bd477a8a8f1e8a4d5ccec4c9f993e404464f8d19188a31246288c4d0dea1d24c974d19993e38443b38d190de61bd4c728c8118b6301c5f695950d0e142c7ec821b062a528c211922f12362adc8794d19ac9a1d9c4648c1b1ce264bc6114ce784361a1c9734c9f9c2230544e08bfb18f231a4b678c9d0d0e4ba2583c8c91836309cb1c8c2a95ff32ac6588c69193a1a1c7b844b18032666c46083d315fe37dc02a40f580325ef407a94530032015457f80f50962433c00c805515fe2c1c597cbe311922fea583c01900aa2bfc31686350c7218dcccd88c1117a653cb9d8b07183a306460f8c2b0dfe0eac526934d184611dc8aa8b2f1a36589c101818f08412c1e00c805515fe653cb9d88c9160d02be3f3850b015d2cbe68d96c5040664643e74b078c5a18d431b930b18f2321c62b8cb10dfe10ec5268f47193a2b6c68d8a0b2e3d2bfe356862d0c720f4cc7d40f58032015407a83d32dc903d600c86ad0c5a18e407a81092dc9293656c98ed15b512c600c817787ca289a057c8272209006631686350c7218dcccd88c1117a06a400c80af17a631b463d8c5d1812034cc6f8ac917de0ec40098c891a365b1410187d10cd6235c46e895b099e131c6488419255630da057c019039206a4316999b0c6a18dc25880af02ee24ac15ecbdf1b7a2fec526982682ef18b40578c79333618dc31a81c90962321c5ef92cb14e62b6c6348cab138200640d482bd02ee329479d8e9119623274c198bfb149b346c1d8820f132d26a618589a922350af6433862d015e31e4ccd86370c6a07242588c8717be4b2c5398adb138232ac00c8177194a3cec658895b11ae19ac3e641778c5a5f240578c79333618dc31a81c90962321c5ef92cb1ace2a2c4e08c691956182c3bb8a7315b605dc8de99611ee23ca44098c9d1b02310a0bbc0190c5a256c1ad8dbd304d02beccd86370c6a18b40e484b12f9200640d488c1117a02bc639893b02ee219c5b682bd0de663844c0c95b1f1d0af6635901f22822a2c50d86cf0aea3464a5287ce82ef31cc49d901f2c3e3164be4817722822a246af8929119211dc60e83cd04b20e2a0bbcc7312761bccc70895b12322454122881310ae31bc6de90490fb25ba444a40afb33618dc31a862d039212c4be48019035222f40578c8117a2316c49d81770de663844ad8f8f1232245463f824510d2215cb5b41778c6a316c640817715922fb20bbc93b0c1643dc6b38a8b0f02074c3bb874d0e9e29d452a8f4517462d8c58f87e72236141c0bb8a4d1d2505de02f898910e2566a057d99b0c6e18d431681c909625f2400c84ab035207e446086f50e922b2458382bd269e24ec1ad8c63165e2dcc5d98bd917ea327c06992cb0762011c5378a7913fa273450886cf0da23854091857b0aee05dc057898122f6339c4ea9096857b1d2437a97c903f235c476a8b4317062bfc5ec8bc31dea182c5468a8b151e29cc50d8f451d5e19148b886cf09fa141c006897514c20af44cd4ed58e921bd406992cb14f2359c4e68a8b0eee3bd45fa83b1008e048c07c88c9184e42d46dd4d718dea1d245838bcd17d20ec41bd9102960f44c453c8d6714222a2ca57893b1dea615c5e68e5917d12b261f1897db336331433588dc89635f240fc8b8b16962c1c6078bc5180e30146018c150c161bd43a4893b21f664a45468a8b151e302c5398a1b1e8a191432386cf09fa141c06880c9001a25d4530899b057a12c45f042bd8fce2884acd886f0afd00660e481a90c5a666c0fc86352a8600646008c0f178a301c6048c0518063054832860b0d161bd48a588a500022a3454799cb17c100660e481a92a8618b431a999b15925f24278801912fa35c495482bd11925cfc60e42bdaa86452c2858c81163e2d8c5d18c4917a2182c1d681d701a6192453c8d67139a264c5458ec717620af43bf80f9186a39c41258ed492fb18d431681a903922b24aa184f112fa000478c401998f2321c5ef89c10032351a4bec97d2f4631e24bed8e12f92550c9c791d70e9225f48de51d7a3ae4f545e5955518a14f5676c8f472ee62f629c7d8e1188e407c63b938f22814aa6aa184f12f92609c6b892a9188e2f3c80f8beb282a31ca954d14b17a2004c5f6514b8dea1d24ccb5049abf2086c5e18bf517da1d24c944f198c5a18dc1ad8d1b039218e431b999b2d8a1f443e798130cd619dc79a88dd1f720fa2564c1c90352550c31686350c6e)) (q (ReplayFast.packedGroup 6 0xd0c2a288dd07a6380c27683d117ea3f946318bd9008e0f346288395181e235c07c81110cf253a4a2c90f304560ebc64689710d2a075ca4a8125229730f44e38a2f176143ce2938071047d3f967f28caaa12718b405950658df2408621d8f97201f36345aa4fe5918e329c4648c271eb714fc7658f53b33602ca793d7bd1e4e0d346398cab0ece2f640698f53270632a49a795c71eb6014c7f28c81008261f4ac28adb1cf6282c1cd97f1184e083c9504fe5869a4b2c5398adb2b0a23240168c269eb73c9c77e4f5398e62f64345834d19561d9c6288e17280e01046548c8100023bf48a54f2787a25cea772c27d19c53a3640b8cf09cdb03ac9784d85954e36ac40e93fd1eee1fdc19d86f30aea3d6a6bec69f1ac53586495934f26161ac4bb64d198e321ac43ab97bd1ac645d2671c69f21da237465dc3e312e12c366528c9d19625fe4b0b8eaa8993393c26494da961313c434f86e095f35b5c3e9423db00608f4038973481e30f440784af7a0422f1c5fe83ad1831297e62b8c15209e3362370c4f10c5e02cc370499d8942071a370c4f111ba0f446b1924500d61d5c38c91748c7718d43568107270113c6bde808a81674c8c02e408b81665f94020808b0c6a043405980bb1a625804b7d96db133a5a5a086c3d1243e3bf48e2805301e34a8472782d104790306285868f1cd902ce07880c1016618f400e801b0176022c02084f10d4a1d5c66b8117142609846c28053021a005412897f5050a083c11e807100da1664ae786f32ac6570cc5088c915b6309c6128c23315a306a278c0bb23da01044b88e172df65bb4b6d8f8b2d2e2b6c56e8e271e8a5ee4278860b0fb222545b6916f287a501c89c411392ce36f2078c3e31b7a259c06080b301e23bf405d965c81e30d14c1e40c1817624ac6de930a816702cc00f81a5318e607c3e8825315ed02ce592927b049a33143e7888505ee023c059853f01764d3c93d824d0f9e221417b8867011601049dc80532bfa52ac1448285307a0e541f1820f201e3c9c70b96ed1ac25782059cb25049a1a94696811700a6044c1e88288811748b46b198b90166030405d922d1da60cfc4b886e10dd25334045801f0c761bc445f951f0b8e632a060d22d1d1a030403780f101151b86059922d2dfa022c06080b32dfa022c31d801f067e48b405d8a5f0dc23b94c65408ba45a022c65d8b2494bf02cc9168041003e18ec37388bf16120244c15433f8d4a358a060c5891d1902ce6b186a5017648b41ee80b31dfa4ee2059c0c100360cfc57c8a5f016653544648ed312560f749168efd1ea52be605d922d1da625c449583dd098a536c77e965c81830f746b18ed3245a010405d8071045e030419f909308ba0b4c4b8828b15871aec02940c1845e01b40388d7d01e23a345618f5b0f2e25c205dcb0d0176338468c80c115f2119c671822f07ba424c1b8833f29993d0ecc68c9299c7030457c807f02d70cf4ada40c19a3202ec393871d0e5233840858b0d0082238c42c87c130de5e9cb1280511186030496c9821339213bc71b40c1ac4a0304277816b30410306b128613164a03043784af999c6346405d871d0de62c3457c8f430216010470b9543142631e462b8c9317be5e746348c152d9e1a14b754f4395f2338c05d871d1a32042caa18b0d00825bb470b87271e8630ec61990651ac13d0e7a18af919c602ec38e8d190216550c58680412dda385c39386f31fca41948798d6118b2587c5e78c6d23924844c8d4d6190d25d247488e731ac25f02879cc8b17ae31c48f88c0ca0cb18d429b91e90a7e1aa4716876130813d0e0858b0d19c602ec38e954322723d0cc0c4fe5aa8611dc8aa955b08fe0f447de886923d60eecc0c4e17aa863144655916118792be667180bb0e3a34640859543161a0104b7690651e324b4c57c973899c7346405d87270e3a33840858b0d19c6385c4ad824505aa36f453e83cd07b23e2c4ab8f1894fb138c26d81b714f9346668c8a269ea743cc6124d1981761c748328115161a0104085839507ca0f9c1e983df2a86455435688d7121a34646528c571956310c5fd8c151fca0c5421297430f8534664648c27184a305c6108b6918362f8c60c88692baa3d4c9ab40bb817634648ebc9592d35346605d8d1922830f4c5134d1981764194586804111c618d4bde8d19118634ccbac91059a360814c1f4d19961a02eca8b810b2f7a419468c973b1fcb44148a08fe4a20b3844aa18a99156a5b5440a91052167315c6498bfb216631a28a0d5432eee441646490f3984630746138c212bfe306a832c10b1e8718d4c5a91e89d27517ccc640bb91c63a4c7a180baa093309cc918c1a9e3331e46528f19195502ee749863d11c602ec37780c111852be6969974931be59ec28595db337e5134bad40bb95f22c340208e930c7a007447190490b3217bc2f68d9301761a0a824c5bf30f13d0e31e8f429e33324c5ef8c69193a37ac5fd4af9961a238c6718e1712b636f448c8af900a2091468485c51ab656ec77f89572ddd3b56639893b18d9255e464895718453a4e0858b0d1d26010478c8ce31c2e3edc76a4f19961a3a4c02088e31e3241246df8f5b30da246c3e188c326323e9a824ce9311c6412496c86350dcd41260858b0d1d263c64824801f0002014403790650c5201fc77f82051a35419647195baa093) (ReplayFast.packedGroup 6 0x67244df83cd13ba34a48e2961f16ea099c43398c6a6c31c2487b5343a69e5e547be88c9268662fa7becc4318f22f7c5fd8c1507623df2995c8131086201c31e883b269e1b74423917111ce41f494c801502b64cac31a89bf0ec659243758d1b0f3e1bcc107979511ea2b6c5059361270231e45ef97e718294e0647a934395b629cc9a15361982e2ff45e38c1d08625fc29a1c8c9305d4cae41d88430c7a1aa498cc8dd1976235a978cc37181232445e98c6d01a6441c1ca83b107362fbcc9b8c208dbb231c421883b0c7a2d2436e8c93191e4b9e464914118412d265a492dda2664666bcc89709693466492c46dd8dba231c421883b0c7a4d3c403881325ba32b46538caf187e304463a8bf718ca1c243f3868716914b7636e880711ce211c31d9171267e005478f97f5305265ec2ca983ea2e3239c2c988813272604a5a4c60b19e224848f946dd918e210c96e86dd2f7a32b236ec6dd2f7a32ba36ec63d0dba5ef464746dd8dba5ef463a46dd9026210c403863d10764d3cb358adf15222b546ab8add1e8a2b6c539825f022a1b1483e81752f7a329c5bb8bb7187e37646328b49009e232461483cf14524a6495086dd2991376638486870c163bd48b887810e9e1d346ec8871091a226c17096469bb3333c4ed8dd908fe0554a7a52ddaf7a304296ac8812f894ae6c099586a5534f346184dd39ba6507c592415f82be2c92806d32d1c8f03841b54801844e5622372c62f11ce165428d932a8c7b211ca9e88e720fa1b9431e815f0eae1baa372c8472a7a239c3728b251dd21654b068f1f30511b9640088472a7a201c473907d02b662f446186e51c8e2204a529812900318d44004e47802a0a9cc144801908e54f447386ef2b3a4b544008e470029360e05b8c14900f201c8068040900f360c3ab884310762b1c6c18745100e41f40b088e7108a204c954900d118e329c6478c11195e31d4a00870915be2a4477a8c6524b25904629940723322f6a806d07d02c2239c423900ca553210c826500d8c5e51947b6c6ef0b2a36e6c308f4e9b0741f40b088e71b065a140ce86350dd5360e473907d02c2360cc30884710864f946dc8b2525f6066c31e9360900f41f40b088e7108e3db4403900d0c6a1bc2806d07d02c2211499e968511ce0cecb40900d255200527b6cf6d2cc14aa619d93cb1e9d36e69f288eb2796164c378819102d201cc6dc8b24a54300544408afaa4f71a8c6f6522f85ea52ea030c0612589484602a9326a3ff03a43928662a3d718c445e87351c3e212cab882a1334e165a8f4c0eb2a4d45864748f6a9703486c5c08b1d10113c961cf8f24a297246439b906aa1e737ec290890d1b7e03a433450dd8d7202ec391920301d25dba792c43b1e49380670083509fcb0d6c05d4f23808223ac69c954d1c2f1514cb84dd1803e35e62a293e291473c8c7a343af918e018e6538cab1192309c8a08062868b374c1d74063868a32ac4648c271fca231c6538063114600644ee8bf50222127cc3b8e1697eb4cfcc0992d917e927760ec849b0fa2448c5fa48a39956232461380631146126c0ec88c7194e0f1c1a28c731fca318c5ec868f13ba01943e8912333362fd61c494d293bb231c6538cab1b22232461393bd06720f1c1a28c731fca318c64b8e111bfe108c2308ca9269e571c4ee8bf4914732ac4648c2700c635e4451825b06061f3a6bcccab1192309c4639173194d2fd665588c9184e0ce41a28c7326ba4ce44df8c80914732ac4648c27118e329c9de8bf517b231441db8fe518c6011c19c8063068a31cc3478c8d03ae228c25281111a6a0964ccd88630a8a5494a2d88c3018a25c409388e3138a52cc64048a39956232461388c7194e0f1c044852992e22362031c34518e63f946318bd90d1e32ac4648c27118e329c29488a30d4a32346bc83c706724ef46e592ad1ba64f14aec8bf501f219b40888259164a52ec023801503e2530446187cd046a5a9ca2d84fb0a3201cc7938c5100c60edc0eb836b024a03146e889c49e4f117c26c4d799956231c65388a30d4a3234294834518e63f946318bd90d1e23246138c0f003243740698f270f9a2fd476587d1008e0ec486b825b09f6192453c89cd1422048c70a91fd01f2075c3418c512c1e0f344e8835b30f9228e2948cab1192309c7f288c7194e380c00c94388a5332ac4648c27118e329c4518e0311462f64294834518e632ac7f288c7194e303c00c80d31af243764638ca719563f9400c8c0f068a31cc4648c27021a52ba6bccc0f1192309c4638ca71c7a237446b90d70f820e541e6892b238a204c4808c51275632a2451ccab0a8a0d1463988c9184e3f944638ca70d4a19cc6468fb91b96303c793983f295d14a66558545068a23246138fe5118e329c27d85291c7a346c10788a30ce63ee46e5983e91470d146398fe518c61a3c65588c9184e231c65388dd1c060e5460780d31af23bda276c21b076243ac4f68270875f069433c8fb8868b32ac31688c7194e1a7c4648c27075e043c33f8d230be60d1446e83d117ea3f9463183d317b2011c1e68c51072a380c60788d70826228c3af90dd191a25c4062869503ae52548a581268827071499f43af995618b44638ca70d3e23246138d3932e2069412c87cf075e348c2098fb8875f32ac4648c270c5a231c653869f1a7265c40d282590f9e))) (q (q (ReplayFast.packedGroup 6 0x314c1a696e1031a007405a936b167d3f4e94780d1194e30fc4728cad11d2328440b8caf10d223ac45e95cf1932353479e853f1982453c08880511fa61bcc841865f0cc61d7482184fb0a264d448c5801523b60a948cd9477235e1072ae7c8bd267556d634e88bd267656d2ae2c8bd0de61b1c32f8d1309f64b1c55454478d36151431890b11e7e1caca2349ab917a1a6c4d5875d0ebe0054ae2865f0cc6148ccc380b528ee01cc14e841cab8b1cac9df87870f1260024d5c69b117a19ec33e85472b5e56448af8663002a1cac9df829d28ee10724c2c8bd0d3619ec2a3867d130a197c3318523122601cc313822b2dc2482a4c2c72b277e51dc115829f083a06ec90540d1994e03444c244918fce38f45fb40d181a230fc4748ca111d6320c65788e5195a31d440b88bd24b212443a28749191e335cae98c6517b602e43f3998117ee031406996b11821124661f88eb190623a46508caf10d223946568817329a3cec56e8aab0fee15ec2bc85770ff2496446480d10f5a2b546af89fd1e8a2b6c5398c7516ee2edc45e86d1125206ac248847705d638f44d5898917ee290453687e7062a3194287889b229e191430687670d11034661f88e9194223ac6418caf11ca32b4ca68f3b15aa357c4fe8add15563d1440b886916ee2edc67895cf18ca180406886d10d9e2324494925908ee1fe471e95c481a330fc4728cad11d232846578869102e23acca68cf12b9e31943058c8f1e762b747a2889719062aac63a8b3316ee2edc45e87450ea649643fc87f7056a0b84a3595d317b602e40689980aba71a9c87255cf987e23ac6418caf117a573c3a2874919ae323aae7cc3f11d232844758c83195e2394656994d1e762b546af89fd15ba2aac7a2881710d22ddc5db86d10d9e23242bc92590ff23304ae2c4911dc62fda4c2cc3f11d2328465388eb190632bc4728cad329a3cec56a89fd15ba2aac7a28adb1c4e31d440b886916662ddc5db8c99266639cc6898c650aee15ecada87b70f6a225c0fe82b71a420b844fd8a37134626140a586d0ab6b329c65787dd8fba3304926559d84b2566e0b688c2ab2b571432355899922182c65449a98d1e26a2895c9532255471e4a991c6ab0f254cbc15585929262ba532c95314c9073631f81ccaaeb254cbe34cf781a233da97cc4ab25f13c1631a8f04a89b24eca26552792a65eda975c68b25d509de00f827691ff252c47f552392625cb22ecc8690bb1370eccd8dc2aa3f05b4cc4534d87564d32a84c39732050aee91682baa9e72524c3a4e0582163812917c16d245d3eb64608fac802f48b400b53e9875a4fa28ddc62f23754c5e1b993169bef0d0c6fb546982c654229abc95326ad4d46ccd9574a2e30cf48b851ff8c5e47fa8f5c63523d5105e1a38416a51b0ce494651798c6e65da22ac33b08a938669169468964b0d049a846338672650a318c63122f10eee1dd894e82e7386405d416d8c6205b2072c0e5164905760ae8b2482af055c592416382c62c92087c10f1649036e06d8b2481bf037c592416982d22c9205ec0bd164905b63198b24816b02d459240bf817e2c92054c0a91649007600e816c81e700740b9401b803603ca0b8c01b02e1533600d816ca993006c0b94ac9a2824ef456483cd326e04329ebcca917f231549eb8c66a98b597c62454c1990631d465693d3a7a64d72a59c53b0d561a02a52cefd096152565ec8bcb178642dc5e452638dea5d3a0c9c72f25ae064c931547b81d21cbc2908668a873321c6168c7918ae1bfc1cb88a2a7cb034ccc053d5990232144978c868c9f193c5ef50fd8692360a327cbcd17a62dd487e40b781c6321c4218cb11076204c9e68b450d6a193c05b53cd814e2f7c6588c790dfe4f349858c5711ea10eccc253cd879a3bf29e5c0d30d1e4d629d5c1eb24c54e3ebe498df18d9331e6639472a7033f0c7605343992231540eb8bdca6573af47718c44a47f03a435c813aa45f1cbccc451d188f2523281ad03517962f9c1d28c18a2e308b41064dd79bae411c59250d98f4623543d34f37867623a4155822d1fbe48fcaa04b7597a61d245e849d383622f7a403cc8117da321c5e88c35189227c462d434b89c648bc26e40e381c6201c423834a8dcb53fc649434b8c6a239c0d285952c921514b0895fb3051069647389bf207a66e2071c9d3034a18bc42388070dca1b74a3288e720fa230cc5e834b01c63cda4e9c1a50c5e211c40386e524b21b7647391d1238a2c920d2c843107618f49a788071026231c36e81a5195a30fc6478c1118ea2f6c218940701a639e462983b107362fdc6148267849238f20d2c6dd108620ec31e934f100e239c423881322e24cac9a191d104ce5b6c31a89bf13ba0f348e28b75034a59243b1981684cf204c41d8843100e18f436e934f25e2099cad58c3317fe2f244e988f484cf204c4038843107618f49a786dd26563df49788dd904ce2b6a6ecd42d28023012133ca731026201c421883b0c7a4d3c36e932b1efa0ebc02892f10d8a41f40ba8add15aa2b7c7a28d571522099c5e28b8316862f3c6ec99c91799099e5398813100e210c41d863d269e1b7499592f12686239c1338c050e121a2c31a8645238a4362133cae113262b747a28a0b14e620ec31e932b10864d3c1d788e71026201c36e92f126864744028843126c22facc0483b10c6a) (ReplayFast.packedGroup 6 0x3c0c61986f302ea1c3c37d8181030e06146208c350c5e05cc47180bb185e2cd4461937d129e66ec60b915517fe0e5c89784b888931f9c7ba4049809230bc8258f031ec630ca024cf031866012461884490aa22f94a4c904a8aa3221c12f8051325911267818c332c5e2d121a7c201046d01267818c3300921ae49f9904a809315447818c332b5630dc2a4888717924aa4772860b0a9224ec4438b0f17262d4c5f2983b2a4e3dd40238871069e2a5452c95870ab2012451f8ffe869f0edc023831503ae27344f78993024e4f7c59c940d069e23cc22445519e0630cc61b860b0a9224ec44386f3156e2af455f8a531522264c3b895fb1792075c3bf87450e9230d434f930122ea526c27d8d630a5e60ec2a847718a9212ac61b893b1e0630cc9548771248a2f948a08de1062a305c8aa97ad097956ae2a48887186e21bcad5983b2a4e2af454888c9182e590434293f3255159064648c17127646140eb9639a2822f22afdc8c92282305aad5c8871dc93c0e5878b9316a618fcafd87670dea1c1c38587092b5630d408580bb02e630f46219543185e589461886870c1663cc61c8f03153e2a645488ab50fb2561c024918510de075ca9397bd1791561e3a7977e80931f643058d272b0e227c43889a7009158be1e9904a9e3b3c7455056258c6a02cab0bc3bb307958464a7983cabf730dcafd86a51c065b9ab06d9bb1185406e1db80471b8a406c85f93deabff09cc2ab82410a5e1f52131c64904c6048aafdcc372bf61a94a29917901ea310c62086ff186a1d5c08b82611b3a412c469c94f021e044412c8d9f307a1f3cc1d886729d2234aafdc6bb24d6310437f8c352bb714fc31a87570cf5573e10793de83071a1c37a8ef5151a2a2c5398dab1436060a19ac20f2fcd0b7615082dd234e0bcc19a55c5ad3a37ea70bc94b12a6385a6b2c69f2f7a358cbf28af71a623592adac6c13331385e70b8c40ab631ae48ff83e711c602ec86e87232cee480cc228d7108d60b4cba8828b009e486a2f4c627012217a4ad854c198622ffc6208cd908764a3c61e860b0fb23f14433897b2dcd4a3e6188adb118e30fc53987670f5a530461a86f9251e3e349549245186553065848c4332a6412a947cadb118e30fc56f8a9114e61be47c68c33248a2f240eb928f0ef5511e0f683cb09c14f0e2a3867a9e0730d462086f3186230e43ec850b1e066244470937d188618d436e904aa6e766ec1b746d58fb220ac10c913c89e7666c5ce95d3049e426a0d5c6a91ac601447c58eff0a7e380c2b7908109e61e3c316876c83072c3c37a864711f2060c32288f50b662e4c162899b14b6273c36886cf015a13a40a986d50356068c3f7877b1512357c4948c428dab1b4436786d502a601f42bf528f8e92310a834d069045a05b2926c75f020e5a3a8edc259007d466e3a793c283eb0f3c35581f4a08703341aa4fd38956645c9b9893d1c2f042c61e4a378f6e1ed410a850293bf41f4ab249ab81d236fc3e085230a3617d62fa8072930b22f43e19565046a03b4331873728ca23b2040c081195d218e45f822732d11f764ef96468b931a7499d44918b92218215bc1e50f4d034607286668103329c04087dd0fad02062488ca701a22fdc3f38c65056e020242dc8bd0a7e181e3519974856f22f492c853f00ba453c3e88ecb0602014415b960f30421a0c2f581e7021d0ade29f87d100ba0c0476588bf117a4a843ff811110c61f0c3e08683071a0d9428a81bf1d05020663a8081117a304492c853f00ba453c3e88ecb06022f6c86b80d30a2a043c3418dc32246583c3448d8b11c253042188cac81a3034465f925481a3124404083f301a249544708cad11ce31d445e921f056e0f3c1e195bf17b6181c60880d32981034629f80d08beb61bc06f4491994e56d463287d701021244068d255194e31943f38bf70fae25ec0688e3d0bea3cd2248c7e717ee22fc47088e7195a320c24886850d36323c84187490c1647cc6089445119259c2248c7e717ee216c94c88bd130a19fc7f194d9038a12449264985930a53a4c344985917a024470b915e90b722fc113824d0f8620141064601838653a2222c03f05c3055c74142b78792487a15ac63101bd03463f38a290fa102060688c3f11d6320c4748ca1195e23946568ca7251e0ad4040869d0d3631942f38c8e856b329cada8c650fae1f9c4d54081994e30fc4728cad195e23a465088eb19063f4c63285e7191e4a3c068881710d22ddc5db88bd056a111464c885b11ea33c46668adb15ba2b5430084fb1c4e3d145558d5f0cbe4eec44b93331a261cac9df820f03fa0adc183828d05c2348451b82dd13f624a4a3b80810912314a222cca711ca32b44748ca1102e32bc43488eb288e261460889ab1cd6111462949ab91d22fdc5148e3d093a55ba4c2c8bd2a06531c03882352a2658bc07245e7902e21a4bb342b59fa64a3c0688c3f11ca32b447588e9194e22f437990830cbe198c15a94470a4611144b68193095a1e84959875d01be04248c58fb8895b189c2f3875d1e7d111647488eb288e124c4d58fb9130a513c33c9820856b22f4379865f09f6198c61f88e5195a23ac64187030e0a420c4748ca1102e32bc4348b33176e32643da95c5152e33ec54c8d5f154a2b7455a89290ff223dc44b889508ee0a3415a8423095a111418385fb083a)) (q (ReplayFast.packedGroup 6 0x27441c58be5083a0be4103989515e92f965f281bb29992f96ad781bb00392f2660e93b7183d2e1634d93c296a71ddc3bd85af17092c3e0d181528307171c29341479d6e0e2a08ec6a7198504369498cdb162903f621d935c8093060c08e8b0f028e3104024810d03e63ea447a8adb141664ac60b80fd014e2f2461986bb24b6259ca428e03185e2ffc7fb93e88307051c0f9992b182e060c07e414781fa4e540a396251869051e07e8c371dfa0474619992b182e03f40538bc90d8a04341ca83c707a22ffc7fb975f01a635ba086cb0f01fa64ac60b81f3023a30cc02480a7179204345a9895912b6310c61b8e47185e2ffc5f2814718692f96086992b182e02ec31a8f4896a73e2c07e4b0f81fa64ac60b892b24b6356c61b8e17185d0436c958c1703e604344958d5b31611de60698496821b03f4c958c1703e604340c1c6a91e21043662080fd3256305c0538bc9023a30cc02486bb2eea380c93a839517fe56fcc4d40fdb256305c0f98c3d023a30cc0248c31188645045e4868f01fa1a94a428be5021a367482594531c0630bc620901b15ba570a086cc3103e630f461c87d9023a30cc285992b182e03f435294851886012493a8c2f1fa6333462089591bbe1de207ed92b182e450407e81832e7e4ef40864183986203f461c8c3716a62f9207ec1f3187a310c61b893b18620474619992b182e45045e4868f00922c3c5c9993517ca60ec0c18c4131e630ec05d8c350e9203f48f38ef4830707ccc958c17326a60ec6188c3d186e182c621893b0092060c61a86351e9230ec4348e8c830707cc61e8c43127630c408e8c330e92060a825d92b182e24ac7e98d5b185d3d2607186dd2d4a1f0a723c0a7336e0ce41e394e503c24cb4028806f08d2627c7234779b256305c08e8bff22821de2781d83d2c2e5c841a1833900a603c274ad1410d5214fc02e805125a92d4e0f98c3d0fb664ac60b811d18660124285860b0d0e191453a8a55223658e2531c6a91f1614fc4b3908100a215461f188dc84ff3bf4ce483e300a107ce13f8551185e34bc0f98c431792232413f93f3182d15467b4827f8d521ab43528bc918621a140858c41186e5cc413f4309a0b61f3a13fc1f3185e0c2456d811d186634fc5ff80d312ca30dc0858c412cd6204c2a88a7514f233ec508827f187250dc61d887727424cd45f2427f9a7e2ffc08e8c33253609fc3e14551823a30cc024864d1e9213ec3e08c38861304746198d3f17fe034c0248a73141619347a484fb18724a6c3e2827f866a305a0f9cc370216310408e8c331c2e1b6ca038bfe823b01245878b9316a607cc5ff8f031792412c61783ad21e62f9408e810b188256fc50a8c371c2e075cc628adb15be2b844e38a9113263a54819830904fe1a1435a87810ef630c430298eb14c509fe8258c2f21e62f947818bc903e62ffc1d6811d142a30dc70b810b188256fc02498c515c2264c74a830920662b7c5488adb138e075c0288551161e2e4c5a98c4309124b4461892a932364614302827ea5a3235c2908dfb115a15ca08ec5511e062f240f98bff209630bc1d6804925a230dcb158c4318822e84adf8adb1416047429098ef2fee4efa08ed0f317ca412c6178c3d062a15449688c372c5662c47818bc903e62ffc1d68c412b7e01246218ba115c2264c25f8adb14162b74618901b023a0d4a968cc3d1e0643cc0288be50aa2412c6178bc900921d9ca078c3125524ae6452928fa0362a3a879d04b1e0643cc085992b182e5264129897b07a2014c95c50f3a09630bc7818bc903e62ffc0248c412b7e4a3c61b8e17318a2b844c990330d3e52148aa45518aa243cc947c6b1290a5b9a879d04b03e643cc62095bf0aa22ffc7818bc9185e012461b8e17318a2b844c99033251e52648aa528f988230e4a60928f1f5143ce13e855183e63fdc781805117ca15445708a9521e658ac0858c3d209630bc7818bc9009230dc452992d186143ce8258c2f03e62ffc0248c411742310a2a8c1f317fe3c0c5e4904b185e0eb45088551188256fc1a8455193de3c0c5e4904b185e042c61e93df18621ad49358550a09712a4879921320964df47818051281e3d8c968552789f6156aa07c6b50a4215bc2b9853d2b894df63588d9aa5a3484c8258c41188630c461e8c370c16251c78192a917922f94023983b03e60124316869f1ba234e4cb8852f0ab2294452a8dab151e53ec47a8df521f6204c61a87450f8626fc69182050179412e8258c3d24272594876504ba09643ce1f18d98a09730e46208be5209624bc621504b8fb607cc5ff8c41104e0124786d61511e93c0e8a096e69773380410792129673350435c90f2947f1ac41b282350f7e4efc33444d58f86559411a822d245d07cea0796e683030f1c5a28339248a1ae485380eb23d24b4402a813f05ae5184786810500e613540f9895908e101260248f0318661ac4b738e030301234ea74880c83033c0c61980490d625b9ca428be5005e30bc6978c3d0de62ffc0c08c41149a30e431693010c622ee42918d3932ea253c25688d311865b8499f87719f560e4a0c0cf03186658ac024d6e7186e012461e810b18821be461a84eb1e0630cc379869f228245d43b1903b2dae0622024cc371e0630cc3798c4312760604024870d0dee310461a862f11c602ecc958c172b72165434f98448303) (q (ReplayFast.packedGroup 6 0x352c6ce945311ae5c84985997522f2151c967833702561bcc3c393bf0cfa041cb48801530de08ac12b881324161f3c02488670f2664745979155269a5e523c9cc0318022f8460987e725c904aea2986a511ba45e43b380f532ea151c1ca97211b3a3e1c09580c501d2037c3af94c730de08ac409920b219e3ae4bca43378d4a23746a591790ece03d4cba8547259e561c46b94531b3a0154c1f8d1b164208ac1008205066e1f3c46194672dc24cfccbd88ed02561e4c33c813b283a3fb40cc841c82571a9433e812b21b1519e68d8205118608aca338e370cfa65143e0945532f65faaac3c6a50eae045c095812921b2499ca9e8e372fed552e03993bf0f42170432f54438122510aa2ac3032a954ed641396caa6c75d6c62252cf9c9a189a869c3b721a5212637f89491b91003e0078848a4935b7c5e283a517f9489e27790d6a33b1bfc9b151839da65c5c9f14fb197a2034c6354b7d9816303c41383f31f6246745be88c9317d3ec66058adb14e63ec434288c718221a7c35486a5180a300c60487091dc13ec68ce90a115c2264c1f98c0f17c2450478892752b7e3004b8e8fb09bb321c4437892123c12df68a08c0b104e0124b1e8b7d079a1bcc8078c090df237646038b4522ea1a7cc618761207630d4aec500f8d4a49d23eec7dd1e513d661a0916111d2174c0b6935f055640c4b1a80151eb23ee2172d21305c934464988c2c85cb0ee460c8d9905ca0fa450a8c2112961b6a551c745293523fe54c8dab0f6a23d4370c4fb31fd0b966cc83950dc230641dc8bc7169e2c2c5c78c251846221c0e4825f07ba2ff41728a1518410b9621d894b03ae3a7466c8adb15ba2b847138a0b24922aac4c987b528aa08548199419097e280450182e513ee25d451b84e91d1262da3f5c93318591b866cc8c1918460ee45e381c9072a403c1ee8bfd0dc2306c50a8b091842307c4a5869503ae1be47f388ff15b62b7c2a789c7152204943bd80f90e8a348a370c3b91846403c35a8c2d11ae07241ee8bfd1832342c57089931266152421d8bc7110e258c6109033090e122412f8b4f171e309461188cb0fd61b845518c1f265e269c2bc8d10a01f0fa45f187e118361ad446b892b0db50ee60e481151ece308c1dc9337185a3064a0883e707be2f8c5b4843b201e342a7f5c11507ce0f7c5f1942516d10ee67b38c23022a072460d941107ca0f9c1ef8c1917c62da43f0942512560ee27b3c3d328213a9e62f8be9188a50946014e17809223ac6f4468d8eba1a326b7c75f1d4d30ee1e292ce98734ed447c406b9afa5ef40354c378d3e3d9a619c969065a17b631188ba839323bc0e4922687731ae446b41f38be617b437341c991de413c0f988ef2b0e04447dc999b186e35bc2a2894f03e6561c088839304a63ee4ccd838d011e151c0e48c3b0a923fac477918322824aa41e69877186630e4af18e171d860ee40eb869511aa01249ff867d32261d14ca3558783e635bc2a2894f1fd63eac8258392986f24c44968e1730ee616a0f9cd6f11de151c61b8015093e07ca61bc8ef093a07ce7f58c371fd623bc463985b255207cc1dc8c38a9830e243ea54b58eba1d7c00a4c379c2e413c6988c36a70f3b34c63810f270d50de12987d29adf07243e64c37918a616a0e4c8ef186e3facb6b8111187615248a092a9039230cc61c98771c2e0ee40248341093e0e341c983cd0f96578c33f94070d3e35ba9f9c8ef1fd6258c61b53878fa6096c6e152d582c610728c1c8ef186d30ee61d8feb0a7e3b2c96a811123054b56477853f1d96666c33f86a9186d0dd60298374a2d722fc8b54c3d8ec61d8400a43b9a5aa4e1caf18c3d18663fac4b288ef077210c4827893121da35bc9e1c709313530f661e8feaa70f23bc82788c9322a4e1c6b79407228230ca9c3c8ef209e4b544649915077210c434f88dd07a630cc5d89523145e1bcc5058e7ca5ab3fac47783f3209e24c49c395e325aa644c278869f290a35929c3c8ef209e24c47f58813065a2594989910f117643b434285fb1ade022c38499130e9247ca96ad7bd25aa0eb461952d59fd623bc1f992d518765ef46198695264235bc876869f11ba24ac82783d11ac94b5637c843107e61aa496a95e3129639ec9c38d6f01a6352c61953879fd623bca4c8d65209d4b567f593372dea30cc6b7868b26414aa61e385dca44f6454464904ea1e725a4b6b938721e5460eb6b98c7021d43ceb6b8015064a22ca825c5451fef151c0888d9f021d391e1e78e469fa7331433f8fa98cf6041c8914cc5998a666a746c5450a8e489a723c109197e64cca534e179c2e322240ec825103a5fb270bc81d19150ee61dc8c36877b1af48c143b987720e542ee91ec87730ef4a5a83b9072a47b461c83b31a7a616a6b7cc71103a31ba61dcc61103a317a1dec3b9077a47b45fc8c3b18260eccc2d8c3d92ca443a61dc39523da177461bc8c730b530d624c849b0029292e19c8a4a87730e548f68c3717f231541dc83ab186930de1ca91ed296a30ec61b8c4c987752d41ca91ed103a313c61bc3b90756616c2ee8c38877b30dca5a8c33076e578c61b8c33296a0ef4c2d83951a7a47b261cd7d7181530de1ca91ed17f22f741d883bd186b304c2ee985a98672f5c40e8bd4986325a422e84dd09b607ac1958072985f18644584bff88960cec66e83c10926) (ReplayFast.packedGroup 6 0x3b8c625838313d231ec793c041009242a46048d0708620ec41a949e991ea2b6c5398c6d33021914c9080c51a0e13ec04687438f82117c83e43838d4a323434f801b11ea2b747a28e2f17de1f9c44b83071dc6312c8fc8adb14e6389c5b38b23174e1ab45e98c6d11de1aa434297b9070631eccc0919d1a0e07e419c8bff333623b44614383879a1a94356869f0c6a0104978816b265a2774cbf93631b9608d4bf58111021e1f040f885191e4e1d0a00dc8ef0d3e1a9435686a90de658ec3728eeb008201249a8801b269e571c94895e1102e21a496989e918da2f4c5f787e7261a312c9b18c0925e20e0c8285363879a4d8c048811114954d8e19c83cd03e24d8c61a95d900294d8e19c83cd008218d404987610a8e1a0c9e294bb26c653042f886e92dfa3d7c22f808ca6c70f3402095d71e4e619ca82529191de1a9434f8eeb0dca1bcc94884eb8c6a13ac4418c3d1dd21b72275c8e70c6a1f3cc6387cd04b219bc7d581650dd5006e352869f1dd618d4379801b252621dc88892d30cde19ccab694d280371a9434f8eeb09d61aa4356935100820124b1d801b0f9e631c96989e904b231b45e98bef181260fc1d884311de2414200dc69f0d4a1aa4356801b25a61a7c3528eeb039213ac9a8804113d24a6cc6a401ba6a23bac43f8c3d1c6a5b5c27580410c6a1bcc477983f1a36006c100820511864b4ccd7916b253606f4376846d2a0e067cbfd535191de1b94c9a92908117014c1ee922d1da625c4c6d8eef187a022c77499bb137d4b4e47786e525232324b0450a982d626fa4f4c8ef0d4a1a7c3728eeb0c6a1aa43569935215227a49548635326a516c4b889dd2bad27a6384869f0d5a1a947758635326a2fac354963b255231cc3f3961f12621bcc47789e931725784c338b6d102e1ba47e296fd22b3108c04650a98e122fac5e788ef0dca24c47758041009258ec60290a908620ec47a495e122b20ebcb0f8b6d0fce205c7e25159a536311c5d8943b145e204c50590e1a5221f0a854c70917d62f3c60283b111de6384020893120a25c1494d92d2a13b21dc4054e9981c23a0a743c86927313736230834b06d12c4e8d78e868f071a7c31688ef0f062c4c31895910cc51e0e34f862d0cfa19fc2f98dcd0a42146c291805311ae104c3c18663330e6204039897130ee0054ab390e08f071e0c4b84dcd8c5a1a7c33e865f1c3a1e0c39f85cb0f812c4e3168b130cca38747a895909627235c47789710a3614849df878326a2526a06bc0d7046a3734332836b0a3666ea06bc36d22b20dc2003c0d7000e5d2a276c55909f614bc70e92e50cc90b8e1a688c9183264d45f3821b22820144b8e8bcb16ae2c4c5cb8887021631549b1892b12c6312c0438c470d3e2374b178c450fc2011c87584ed138a27b4545824104ea4a4c1718c4f1d323a74387870d21513a6634a8e0108823a64b14874d213958be6a6853f0ae20e0445387d2a6c73e2c8769362ac2f23ac8378040abf740f46eb50c59e3e431445a55e3a1ae1f143e0820111421f3a046c339011945668ac99baab57387c23387371c3e36fc11a95ab06de66ecae2c51b0f8d56ae70f82350e6e36fc32e87c69a87239431c833b2b56387c391890d046a350c3e355ab91ca18e4511884d12e5561e5f18c1b26ae3062177c07110ae0bba991c05d264649627d4c0030d563ea2a33c6ad1a5e04aa91fcbbd247e63dc06f53f5808201229f9c22b00a623743e183e905aa52ac1268222a6a3014c8af810f21c32374a6c97f507d20944686c23105092b063168fed0d4a0b748768ac10f0e1cac3978d2329364a04934866495830b74876895912ce24ac3168fed00a61a9498092d7018a46bc9a884ef0a4e01bc0389905205e2cfcac88d2330ee1d14a6c8d0d290a4a641288af723da0a149bc8ac1083a01249f9990715d22b9c5058dab2c7a304c8708c54a7e732c48838c149a1b4c049a884ef25ae3fb416e852700de2cfcac8862d30ee5364876895931022c7490d89671a1a1e4c60a4d0da60213ec4ac8967125634346008c0f18162f846098b7d1cd201242e98c0c9a1b259cb8e8d230c5a61dc96b80c51a1a0fa4c1b4d0d92ce25644958fab072611dc24e8d0d05f65d14024880d27e6441a9a8c62d0d4a65cc3b647939962315c64e879319554b967a88b3f26a13e0e4978c96961b32c464e8c2d182a3e0c65542dd85ba43b220bd3ef2d7a149c33242dd8d4a18b47f682dd0eda19fc3ae875f0f0e005496b93ef078e0ce412d95d928aa1f5216ec6a511ba18b48bc854733760b7498092d70a4e0d9407285c132f265bc46142dd8d4a45e4cdd8d6311ba0e547018959125618b4a818b2d1fda1c643c3872b277e348c2938be50cca0d8c1b280e527ea230c25184170092455447682dd10262d847a6964d161a232461593a3271a4f425b0cb611955482e43495f49fdb34cc19b4feb99623274b678c871eaf1bfc6664b619962315c64e8c2d17f64ed49b68b4c961b0c54cec4793949a2fea19bd4532e425e5435281150ece03d40958d9d28a62374b90930b2f7a0cdc5b087931c222c344648feb18312c369858c57182a2fec21d821b165e2c325b0d1ed165f23a48bc954c866f0e5498583af022a01248aa97952b7e0cdcb1e88270f2732744648b60866f2b6c5708a0b13263d5c46497ce82571d9c07a83af0d4a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x522c5f94ddda87a37745b64e2f919252026eec8d70d0a372c89c893d017635b443486a51f16459c56287490dea64a489d800125722fca6e5c0bb1ada21a4433895b270661c46ad8dbd072a0f948b78c2517e650f42548b6d1b3a298c8b394872ec644ec1078db49adb32044348c7e9a3f2a646b38e390f712f5e37a980a961b1ae4c248a4981be04ea510cc690c1620545fd862d0d3e288460a925f193e2a7c62b8d452a2e2f7c6b680470d2a46a2510c69f0c5a31a43058bfb1bc22f7c6b680470d2a14bc2ac8a53156e3d2c85946ed8df23aa43a4998b15bd139e02389470c161be479d8adb15be294c54885592236427c87d967509ce1bb429a48d38d622cb23b6cc490df231522a5d3811e75036602383b7062a611c7bb85090a162b6c56e8ae11c4e271c7a2899327763dd495b82190a96261c67489b7199e072c06c46ed8e9629222ebc3df0d72518473645cd98d232c46528cab201e2b0463c8e730dfe33ec6438add0082569a294cb0917f602ec02096cf277201245868d9116c1143e47089592e05134e35286370eda19fc3af96bc84eb006c34f86a90d5a014c4778c7917be31a4a7b93b9185a23d456d8adf14162a446a3827507c6141c60a944504664b142698ec533765e449b44507886250d213ac6ad17be006c3428cab0d5231a4305869f29ee23d456f8a910f02074c87d81a715ba3d1456d8a5312fe23bc9dc8c2d194a31e45df8b3b16fe37441c18bfb1a36321c1d287e7008e28841078747135209d21c1c2cb00361ab4c5c86852c4a18d405d9867269e0e0c3e0982d2fee5fac47a86e915b62b74a868a531e8a0ebc29796e50a0e2f7c6348bfb0c16011c8fb4507919230945f18e9718350e0e1658dd100361ab4c5c96250c6a02ecc33934f008213ec71b86e90dce5bf445f83af0a0e0e0cb724507809223e47ce84232aa654da1c1c01b0d5a1a14b128adb15ba29cc5298f450a0e143a165c01b0d5a1a14b1280bb269e64d41c182cb09d62b6c56e8a7314a63d142948507075d0b2e00d80090d3e13ac56f8a9115ba3d1456d8a5314e6389c352838311de1ab43548685075e0b2cc5c80410f82619cbfb97912fd6173437490d71ebe3ee4376923c8b9b0f1c9b19824859759d447793b91c220724aee952d213e143c165919b0b9a2db4c4e45cd8a16318443480ca8a5313ec1d7850f8a1e14a43228c588a5314a43228bea8a53182c3f38e9722362f7a287cbf3218e31848e08bd68a0f23bc409881723da2fcc8638c6117ae011c3f395270f8113ae34f804100921a9447786ad0d5223e447a8423102613ac7ce953723da4d8c046937f0f8113ae34f80410c6a13aa004c01b0d3e00246358c810a1e3cec2838c7f151a14a2287c6a90012316c6438c810d3e31ac5f6838315ba2b7c7a28a910a5231fc40b8e968a0f1a140048c810d52316c5f687e70706182c3568bd1008e294c2ad84fb0d4a23bc34f8f0f0036234a004c38300361a7c35286ad0d521a14004874309f6141c5ef8b7505962f645e78ef517aa2a2c6d588d28a0f0ebc342869f0d521ab4352801b070600243a184fb0b9a31e4b6785070a16143c3a285d715b6234e6ee88f48baf2fec3f380470d3e31e430586ad0d0a29cc4bf8a5325964d642ac8c15018a14bc19c83c700ca02341b6999b041e1a0c9ef810f18ae13e422f97fa8a1f43ec5468a8b14e6294c6d58a1b11f223d479d82c50a1d173630587491bea2a345458a7314a636ac50d88f911ea3cecc8f82c5105a143e211802b0da21b3c0bd84e90a1e2e7c914450f8c164b2c9ac80c5011a2e2c5f0805f008e1f9c53085590bae15fa004c8ef0e72318ccb58c6917d231645e680090a1e2a345458a731b564b2c9ac88f9180603148ac450f86e61dec28781d72191002662c8c631ede0022287c77b03ae31143bb85fb17362c5c5ad84fb11a629cc96593591806031419c808d06da108c225845d041e4d740248ad513fa1b3c2ba85cd1026143c4348ed68a1f234c713850f0fb61eda469ca7f15b63cecc8f850e80131d0c5ad8c6332d62c5c5cd8c6918b22f343228a6f1ace29cc6af89fd15162b6c7d986d10d9e1ddc8cd88f911ea4ca42e8888d058a266c49489cf14b642ac2bf800902a51d0e3a18bcf2c3e31ccc398bea8e87191453a8d6714aa2a2c327874317f6473c65547438e9243ec1d7452980361ab435286a90c9e1a141c18bed1902316c3f3860b0a523de488d45298d4a1aa462d88ef0d3e3c3c27d801b0f82204c47a86850d521a9434f801b07062b6c5398adf1522660c356864f11a60f1c47786470c8a031427d808d0e8614a22d5cd4718d1143e3a486cf1bea43ec2d584e90ba2143c68f857e91a70ebc87b8c15180e300c3058df489d71a9434f84eb0dba3f447a4964a87071a9434f8c8d0706209c40b8e311916234c63d89e98c6a01047a448d38d4a32341c1881719162fbc3568bd30d3e31b4354868511a612c46048d0722c20ec4955804891a71a7c3528c8d0706205c64588271c62204c47786ad0d520f1c032999b22c20f1c19c931f0f82609411a950713ba4ab46e58b150222234a1c1c6a50d3e31b400d88ef0d5a1aa434288f515b6282c1c191671c5e31eccc089e9339e341a717cbef17a63c9c63643838d4a1a7c00d88f515ba3d1456d8a0b191a38bc5f787e70d5a2f4c63686a90d0a) (ReplayFast.packedGroup 6 0xf941e68a6307c60f640d380c326fa28d46348bdf18f230b460a995117f5082606c8efd0992366406c9383034e030c9dc41a781b205dc43380d904121f342978d9d00ba631c0e880c3034e43b46cc892b07b20f8c6528c6922ce32c45ef8bfb10da21ac34a860b0fce011c2738559190e29446d5950b30c2585a0d3c86701b208246ce805d0f5a0744061938f194a2dfc59d8bbf269e31a48b38cb10dca2f7c63c886d10d6182c79d8adb15ba2b7c5398f4515223bd43c081a703a6269c4d08a850eaa4b2c7b793f709f6266c18894ac84131f3c4ad938330e243b482d40d983a2030c43380d91b32082402e88dd144e1a143528441017600046438c5718f231a48b38bdf17f61bd495c444181b26092104c0d911ba1aa435686a503a2030c6528c5717be28d48b389270d5a1a9406c8d9903a2030c63c93b91e323a4c8b340d9911215542208867318e07440618cb117be288435280d921da18b402e8ac10f9a1f3c69c92cf0a52348c1c085cd24ce4b5c9df82090f0602f4a2884d484130824c37945127e517361c0959127de08040da87c50cba4362294c7870ebe3a1496b8fab04a2095c07283e881b3219c02e80c311120744220855517be2884352812117f631e465894f718ae4c2c43398c718d21a3c06c87cd1b6a406c3e7820115ba416cccd88f527a22ea437f903681b307440618441111215545ef8a210d4a04845fd8c690fce31e465894f718ae4c2c5df8b3b16fe21ac4368a350f26036437f85cd0a52321a510d30b196225c47c590ed0dca3cec78985aa91131554220839503a2030c433945300ba2a541e383dd18ae2f7c8b38c69111238ac51a8a211e312a5643380c30aaa0174a298441072a074460a8c5717be459c4448a35124f205463497f90d2a327c5fd8ee518f2222e06992f29113000402e87cd17f61f3c634852f04821a543f380470c161c0e2ac8d491dcd15562208867318e0744061914100ba0f9c1ef86ad0aaa02eca2988d722ce305462b8c6917f6140464f8c9d0f9a1f3c2a3905b0e06023c9ee993b118624043e147038eca005469182572d21155635683df07ce219c02e80c3182a1e4ca3384eb92e2235a220c0c319490e0eccd87cd0f9e151caf841d19956030e1d788691bba21a40618c8b03a245cc90541d183a22db443480c3191650f454a8ca32bd621bc438916f07061bfc63f8041009259b42208d9d2271110606983ad24da441c6f78a2d08810e0e0e88b6d287a45bc0698869152a328caf58383076213ac89c843b1cf513ae43480c31916259c46b886901861a94645438383a22db4a1e88690186322c54a8ca32bd60e0c79c91390993259c46c438390d238ba0e8c8690186322c35888dd1c5e21bc438886916de2ebc54a8ca32bd650f40618c8b26fa44e435888dd072a0e0c8b781d12c3a2b844c981cb1342275421d8adb14164a7c56a89fd04be0c549a691e307d24adcaad892702a60d04b0b86d11ad90e0e43480c319161ac41c188dc83a321a40618c8b0d6223740e88383878e57d20e8c6f310d2030c64586b111ba0e549be9139287a2a5465195eb175e2cac5b7886f10e245bc21d838315b62b845058993088213246b6870303961c14bf78ccf232a1214a259480839712240e581d089935b4c75180c5235e441c70b4441911e20b4417888b256e072cbf7438390d22a54651843b2bd6219c68593391026223444487cd1bf61f0429787cf0f862b1427d8279041e2fcc9ef80470aa9030ea1e8869152a328caf58767070645bc2208a8d151629cc5298dab0186132447a942d20aa012446493ff184913264348a951946219c40981c9111a22243e087cd1bf613ec29791f51589030e651969901860104a7d444190d22a54651838322de50f46e591390ece57ac437887109922db4b4c868b01a6466c6ec8ac9184a0e6c73d84eb0886110441697ee9bb3219c4348a95194657aca1e84c916da1a2c1c1916f0ece631c0698dcb22722fcc1d884eb039209fc6da87cf040260fa275d981220e4fd463f44c9870645bca1e876710d22a5465195eb09922fcc02884eb23da28d43ed821b20e211046ec992d18c137664348baf16562dbc6ec44eba2de21a45f983b1152a328c3b395eb175e2cac5b7886f10e2219c3e6940f0a5e1f3c56290c704821a543f380470ab2294452c8dab13de3ff4910827323c2223c3a788f50e1a5fba264c7671dc90e0e434943d1b9644e427580531b2e0f641c18bf3099257d2275cdcb22720f6477e438384be50f46e5913907b223743428869152a328c56290c70fce011c7188a5114aa36ac5478df518fe36641c143118fce0c444178ec087072b143b38869152a328caf58b6d2d3239fc27583832da938c643490c7158a50f46e5913907b2237434298e69b971d9c4348a95095625c46e5916f28b657d26e5c8691b962fcc54a8767095625c465195eb149a5e14a03913b145e28c45b688d71a8225fc5298f450d0a2b14863920e9b972a543b384ab12e221a412f8e2f11b12a5643488672bea25ec05d8dcb152a58ac8b38e311ada1d24028992d10d22fcca1e9167227224f456297b10d2a44ec94797b29c632a54434941107a657d254aca9510d237768a095f4952b02ec6b68b6d1b9644e449e8869287a37744ac91672d661d2437a868b0ef63b6454a916f13260224afa955b277a)) (q (ReplayFast.packedGroup 6 0x155446b843b072e324c085812b29fe3804107805d11421f0a095c12b0de63e8c31791dc825710ec1cb8bb882531b0446e853f2712608409792d9296503460688adb14e60de460a812b0176321c13a8c69272a324c09482bd259624ac5624275825602ec6438379182a034456e8f4515b629cc65580d906662fec3f38275192604a415e92cb2f4224ac8878bde866704acc19812b017609d4aa182bc84eb514c095c275194a32ac658881706f2034456e8f4501b204ac8498c6915820cdc0298d9d06662fec3f38a20866734643c1824d044e3f64ab7427f92ce496a095c2750d4a32946558cb1102e0de460a80d115c2264c56d8e2704fe321c0958c69150a2cac64e925b1a964f34bcc921712562feca1c8c5726462d3442d805d0a7e4934107999b00924d2c3e883331fd12cae3528cab24be4bf2542ccab1962205c60a925b2eea4f34bb0896707d104ae13f8c8718f230545398549008a04ac9e58bde84ff31e43528c1514160104aed804918d210c4022812b1b3a5da213acca5195632c440b8379182a034456e8f4515b629cc06c8c93269e09fc6348a850fce2fec98c8b2b18f21ab4c9a8bdf04ea4b2c6d34b2b84fe03640688add1e8a32946558cb1102e31a454287e71dca2fea13fc27f17f63b9413f976117f509fe1bc8c15194a32ac0688adb1c4e497c64e892718f2324c658827f18ae25c4a038ac5a2662f7a13fd79904fd249e6a0919914690de61bc8bfb01a22b747a28ca5195603644938c690fce2b145958c9330e25e82595c0d9194a034456e8f4506f22fec4938c6928a62b1665587e71962205c5108d91150b32ac649934f1d7928866558c5726163b8a493c3792e2221ae028938886f30de46b18ed31256249c05d86a510d5249e6b186a51da624ac15e83791da624ac6b1886b92e23f6c0248c93196264d413a437987ba034456d8e27194a32ac06c8c9d161220546438efd18d25fe47398c7904fa2b04658976719250af6510812881a32a1415e8c7901a21ac45968d63124e32c462b8cab10d632948398c9d102a0af463c80d917f60de43ed8a9591fe2ad2542c86b124e32c46528cab057a31e40688c152736315c4b3925b1581249e15e8c792c560342435c2bd18f20344358926b057a31e406886b1194a32ac658886b182a4e6c6cd8c5690d732946558cb1102e0af463c80d10d620364a548f7318d22cb462b90731ac62fec3f38ee311ba63e455b8abf2aca380c1ca8bdf12fe264c51f8c2d008e2d343e28ee70092146c291824110c2544caf780e481a30af463c8c9302524d3c4938bdf10d628d45428a9518d232ac5fd87e70c16011c34a80d9194a32c440b8ebd156e294c2ac852f0ab613ec63c98670f8a1f04bfb90b1045a5fac0b680d0952b0f7446c806112e12a1615e8c790252249c4358ca5195632c440b934f19263054a85942d11ea3f9c81b86f31f4618bcc33985f11863eb43334a359a822d144b883e300a2503a435c92717be329465582bd025232c440b934f192631e45df8b3b01b23274c8f8f77190e1bcc387870d0c5e2c245fd87db10d631a435a865f09f61ed454b8a99154a2ad46898d1723f256cc44a8fbb1346017c3018c5713f629842be800b1a420fcca0d950a90d71f6c317881710d63af455b8ab51c4e497c3da8c1509f60f64b188d84924f036465582bd025232c46528817124e2fec51a8c690fce2a141f283df18ae39ac60a4a85857a504463c4a35857a04a463c8d4106ee25c2493c2bd248a31e209ac5211b3204d4a31412998f202ec65280d909523b9409442f792f6393c17b985482532fec0948f6717be0144493486b90d6315a493cc57192632ac316992d18d221ae3f397a10b9b110455e412997f6550c62b8c93195643b46cc862d02520224699930f22aa2f7cc96948b18d2110451941298c5a366434f8bfb18ae30541f488cf0166327402a8dd11a721734b4881290cc62434c378e1e8b9b1a7c6918765037226ac09d42bd994a18fc43585cd124e288449595431ab636f46cb9383182a0f9451a82bc944318fc64989c1194a32ac06c8a21193a2a14634868700022a545fd8bdf2572315c4ad8d971aba305415ecdd105792a5663486870c7e5ef4a8b8d330d5a45045fd8c5711ae37449ab8501307e346c55b8205118629cc4809736950b5e74aab86c123de0174ce4853f025e60842fb8680946b56d46ae8a629443324c7488c692f3a2fec5108c1524be233c54f8c571aee56d487b8bde94430d34c388f42924f324c6558927196117364358c93194a32ac05d85cd124f4d3c9d9486b90d6514c658488b9fda2f7a444c68f111521ae4358d9d20e521ae6528cab102e23bc31f88f50dfe321c02095a71b22542a3aac3cd282e60d429c8c35129e57641c5838d23b60052381c54b0f9d173605d8cb08aab5c4460a454b8d6a4cec290816d04021f12294c8170a95139e40b8fe688830edc02387e703ae1a5430589cb1a8a2a44093911b114a08260628eac83a31f9c3e687cf0a5e090438141a78f8a080486b40d983a2030c06c81a704120e541e683e507b20f8c5318e11088214a4876869f1256256c2678ca5146a31a48b38cb117be30545fd91ed10da21ac47f869525ee182c02384e714a2012481b8c870ab214bc78245298882036410483e5079a298c0d383e301863c62220c0d90412) (ReplayFast.packedGroup 6 0x2143728cb1015631e45fd83cd253603449a78379182a06bc20bc00911b90de66588bdf069a0ec4069801922c20bb602481b1886239ea0d7d0a91c320de2055c119010a2fec055810b1962324c63c8e192e0102ae5ef8c57076e324c0eb8c7918d2011c34a8bbf16762dfc65580d10fce182c0d8835b193a5b3ca0a911b14a229645298a991ace27344f78993156e1b544dc8793024e06bc77393df29165e8405582ed042617848ad41b1862a1f9c649869519621b944c888272572327208ccbfb18d22f7c023808519261a5434f862d082e06c433f949b01f204443a28f6318ae075c3c989c7151a2e446498cab2a86046243dcf2918291e4e0eb83b7024906c620b81b109de253c27d852f0c5a1a7c5fd8c6917be021464986950a8e1e4c0858f692552315cb008c152096075c33e87451962324c209839304b640ec7d18f168f27253c634804719261a5465580d10fce1b74461855711c229547d18a8f1ec216aa0d8c52f082e18b434f8bfb18d22f7c023808519261a549808e1d0a8a253c3c98cab01a21b744618c8711c232c43f3873f13a6172c0d847938c5a1a7c33280c526021bcc20b8bfb18d22f7c023808519261a540859213255232c462b971d2c0230540eb8127297e3d1a20bc4170f5a1a7c04288d711ba1e4c068835b153a0f644b8479391ba297443d44178c5a1a7c20b8793293619fc0e193ef2d251e4e20b8bfb1c4a32745ef8c2d074a31a4023808519261a54297879313024c0439a87211962321c4e98cab2426315cb008f250db630524e9c60b1eba647a4c0c52f0c5a1a7c6498c6917be1a5427d85c70aae3e1c52c8a55018a27345478123024e03e40eb867d18ae1d147b48cab13a603423c9c52f0c5a1a7c6498c6917be1a5437993011f0e13ec90d84ef018a155c52c89cd024e075c62b8f6901a2557c6fe89811f45105e20b87930de649a498044178c5a1a7ca4d867f0386105a3c9cbfb1c4a2f7c61683a50c5a1a7c6348047010a324c34a852f0f2632ac068860b0ab2296452a89cd151e16ac2a285270cca031409180f90cfa1d144e9d0fb1256418c9a747938d3e1e4c6cc887b9ed20fa23c9c10b1962021461b96010db502de310887a810b02146988caa810b1a942b5896718ae221c0688793193a222c65880b718d22fec3f38085003e274c60a8ac51656204c4228525034e361c7354b2b958a021444380d10f26327405b8b2b26be541c3e04b2b958a274c042801f110e03443c98c9d016e1f043e18e372a0e149459082012e2620347269813110665ba562c88701a21e4c4e98a9d982a327487e88dc93a702143c98c9d153a628a042c88701a21e4c64e8085153a13544e9804111ce1f0c31a96a52c19274e643888701a21e4c64e888b010a32c463c86ff18f22a742b588870f26327405b8c6917f61f043e184fb041e3fb45ef89d30d1e50844f64a9d8ad6259c62b892b110e03443c98c9d111632c405b8c6917f6204c83e863d31f252a46438bdf18f21a3c37f901b275d02165fd856b12ce315c18a892b110e03443c98c9d111632c405b8c690fce305421d8085102641f4423922f307e435c7e384ef150b219c3e64085910e021405b8fec83631f0464e4085910e03443c98c9d111632c42b5896718ae305421d8bfb075602dc6348bdf150a1f1c10781b1010a27b2542cbdf110e03443c98c9d111632c42b5896718ae305421d892b016e31a45428a9d02da146c6dc4a9d98f20104069868f27a6321a542c88701a21e4c64e888b196215ac4b38c57182a10ec5fd83ab125602dc6348049150a31e4a8380d30d1e4aac73d8c870de6239cadd4a85910e03443c98d831939263e35888d68aab23a48b08341208e05b41558783334e1552445c959001d1e4e44380d1016e31a45fd87931962256428780330ac2012462b8c150436421c5068dc527be222a3c9c7ad016e221c3c990731b22263c56087ad304d263e5fd88870f2641cc6c88c1504361a9441380b718d21f9c02a8a9d07ca49d463c9327185a44f4062898e8f27209c3d68a850f26221c05b8fed016e5b3c63c804918d22fec3f38bdf1efa011c3478d9118ae0c54b65930d076e2b6c433897f14a657fa3c9c6b1150a012444388ef0f5a2b143c98b611c063052562c6b1150a01245fd8b2d24ea2a7460a96df16f12a1605b8c6917f61f9c47787ad150a31e40208fea950b221c3d680b7158128860f2995690f71cac959456191c25b4205bc6bb0ac202dc46b4561a87e1aec935856110f649d43c9487b8ac250fc35d926b0f265c2c5314561a87e30541a4d711035502de5fd943f1956259c62b83151256034435d926b196223741ca80b7182a380c61683491026211483f8049267a23a419d8f370666200c78f933086931f0c11680bf8a7e4f8a05bc96718ae24aca1f80d10d7649ac658843b017e029c05b8bdf1bf663a463c8adb26ba589464340bf8d7649ac658896718ae10ec46e839517f650fc6558315125630b405f804922aa41fc93b94a2817f50fc06886bb24d632c45fd8c2d07320d3492d892b12ce315c3c987ad11ba0d241f48c790082321ca1c86ff041e612c3e187c5018a21ec83e851527c607a46dc8561017e04ea3c1c80b101e17c42cb4555a05e0af2199c4193232550417f87ce857b106424f849d002909d63608d2f266e1b0462b810b2c02))) (q (q (ReplayFast.packedGroup 6 0x358c3cb85dd258a5e9c068801712e12d36bd3800f1bcd2d2630187470eed2cae46093e133352c6619c90e895ff247495f80ed1b7d28963a592629333278c10f444791d25a3448a404b9346267c51289990096111a562cfa311f232c254dc10907263ee412d8a9b00292ac6aec95bd07192a6e353999b1add297e06f866490f721ec6214991803e1e0a435c2d7033201ca3aac8e70f865a9434f85e18c5e230c1029881240613aa1a4c8370691158e4188a9b2ca514e661a95d681c30f64996899111ba03849f185390abe17843e040e193220f6498f82351b22237407087c10eaa158caa2969c81c30f64996851f0a2a117403980e1011920de7ad82e10c3b5e6453142e184ea02fc77e8f5b07d102fe05f827510d502fe13a8051339204ac1708275206a4c2c007861d22aa02fc11687c3102618f44648c27185630645f193a329ba2f2205fc12b05c202fa30ec27500a21aec30e812b05c223a499e8f371e81187630e851f0ae50b86a2d99ad1c0509d609581291f1625c402e853f249a220441b412b84ea589417088e50256249eba8884316421f0443cc879101d0b86b128085025704a40954275ae2204ae9ca9556810f457c170408591c25d4442197130f822c6428f851501262ac43c1400f810a003c043812b01a2249c3e087c30a3e145452f88e104ea5c440448235045a593c88b80512e26078407092f5011a1aa484042758256003c04380d114be238449387c30f82145428f808504ea5dacb12957294bf021c007812b01a2249c3e1820f0f82145428f808504ea2fec658934f0dca297c60a8b21158a2f7c1d88067009201044748782958b034413a8cb1269e1f0c10780a716925e64a1c4a5f801e5c44042800f010e04ac068827518f2324c5ef868b124e1f0428a851f0f8608d4039822d01c266ec65886e5269e13ec3228a7315b623e4211955313a725c47c54927810a003c043812b01a2210c96e955684eb249c4218dfa8257021c0958a5d182904ae007812b293e315a095c10b1962021c0078549010a324c21d812b0dca3e5c56d98e917be09d490b412b821632c4649894b13a604ac61649d3968a1ad4a4e92d0899f086c1d588a2810f2fec64e89d3182a0214649808718ae133c0858cb114be1b948104a5f93a630540438c57099e042c658843b010a58045fd83ab001e327410d86b5168a3504562904f14be2b6c7138a0b0f7602941ac84fb185a0314a4e9168958b003c98284cf801e424c0688cab13a630545fd808718ae0eac0078c9d0436021429f86a91d2a0174b1287d127c622044cb82411d6650bc08389ed0d0237bc20981bf210e579c0244087801e2fec64e89d3182a021404393372b6a0ddc6558cb1269e1b943ed88271e19021e5fd8c9d13a6305410d800f010a324c5ef83b1099e042cb7a8cb1010e31e2267cbfb13a630545ef83b1193a086c04280d1099e523c0b98996899f03446558bfb13a630541d88c9d001e0214658934f16f2012456286b5168a350426384cf1fbe05b406888e9001e021478893e3118614e4c304ac5904e1f6c72f8c7893a7003cb888f8b035624ac08586db1961264619c981d3375260631690748edf09049494743865e01c4a6b46e1904e086c54f87b68dab27cc326c62d0881074e02088e701c65c520d7c1af2c0102ae07580d6801f021400781d3228202aa0e9c92b03a6443c0d7c10b2a8502ae00780ab18f206bc6588bfb2a2e315c0858cab062a03446f08c15185a0e643568a9d043606e40248379a2aa613a0dcc8e10c5a1ab4aaf898b1af106be00780ab18f206bc1bb8c56835f015400780ab18f2378460a8c2d17f60e640428c93087606bc0dc8c9d1c4a086c81086e12d0506e6255915511de18b43568d9911ae37444b88d3932e23a340dc86f31f0e04cc91f41b988760bb45e08c38835f12ac4778c2d00aa003c0558c791bc2305431686ad010a235c6e889711a723c8caa699711f46040c746984b0eca03140dc813a815702ac31f837918ae2fec0078085228230b41cf81af03a61b946588dd11a66346c60a820f11450de60bb800e83a724ac8879600835f18fc04280ab0dca324c6348687001e2fec64e8e252d9e074c4958da1035d074e5fd8e250c7e021405586e52d9e32746498c690d0e003c8a08aff236206be9748c148233011456d40ab8c7e003c634808519262fec085951701a2315c8a08c2d073e02ac4e0804121520124c798c15084a57ca055c10b01a20d6c0858cab010a324c007951718d2327431f96cf17f61f9c34392e93319003e634808519262fec5ef8695023231e405581af021605cc4ad8cab01a2270400787e70c163274b678f8d1ad2446a0d7c11918f22fec6348bdf008e0214649869519621b941bc8c2d035e0d3406996ef0daa074c02485070862283c5058d7715b619349ec88fc83a732c48488c7917be034c61683a50dca324c5df8b3b07e60104643899725965654107821714de29e40e9876f223e27f44e686d10d9e329409190970aee45da36ac119035e0d340428379185a5bbc63c8bdf01a62fec1d286e51962324c1768041190e265c965820f14e62b6c79588f4835f02ac0428c151a7e4d3c08c8c15035e321c05583d906f202143728cb118f2324c6348bdf0d2a03443a18aff09f601946e887c102d61786422907d08ba0384aa943798232) (ReplayFast.packedGroup 6 0xbcc26486570d9204345048c890dc632349a78ff9285a322c40988e70f821f0c107971306ae541cbcc8d0694131c244988f288dc7259494d88d918420f94c18410d8cae13246d58af30dc625946d5865715e60434371c8ef2b8e4d3c794410d9bde0bcc6d587ad0cae1324086893111b25f941ca8b6517dd043621888ef07e650b4be8881310ee239c08646c98cae13241798dab086223bc1f9972f285a204c36487ad15e65f44639887711ce2594086c10d1f7d1b266d5843111f250b44098def18de1f0c10786c88caf3674264c2f3043e37bc6d5843111de0d341f99471188e13245798c5112c61a9446f839506a62d940698be70cae2f2a264cc471bde36ac21883f3189a13248398c51285a3fe44098c4f0f821f0c473820f2e260d44a8383952ee913264b188d9329e0e547318bca85e7087c6d588ef069a0fcc17994c528e23ca4698907285e7087c6d58d67086223bc26498e105e623f4794892b12625cbc84886e30f5a0724888853f221e6482264cdef0862259c556970b09920e541f183cd1a52083c5bc8a090f8a496c68d801f31992de621883531a520d345b290f52bf12bce4979582941336ac637935d14123e0a46dc6bf11b52ab64b38def2e1610c47d88af306a50bce47798e105e51b8e2188dab26ba24ac37f86e319123134504cdab26ba24ac6f7834d1412308c1e680111fea2fc48fe910f17a92826a1a8bd507ca4cdcc06805517e24c9c1cc8ff08dc736ac21888fd102637bc6b387c10f8613ec107864506a21a1450442f3b3523ca210fc9ff1b56342c23f8ba11026591c146821f0dc61eb417981c89333237433183951fe10bce23f8933095623bc1f988772526444440691a329ae01c472a85b905e622c4197896332a63594c70483591ce4272371c21f110e36ac5d089ff08fe26540be8d0b0b6a204c49991a104ea37bc3718d511a52268c1078aad106a1fb43e181c88dc7087c6d58ba109560d341ca83ab0dc626645f594112e3926666d58ba1043e1b8c1d68397072a289c5e38bcf125b1a7ca4246e3875a0e5c1ca8dab11de18fc9a9892d0dc62f1c5e9896327391b8ec068c89326e1b8a496c3ab09560d34b8e994f17dd087e6d58ba113fe11fc4ca817d1a1616d4b238933234209d46f78431125a009c05689a31336278c4fd89cf075e2b6410f86c986a20e5400d88dc843f07f410f8ba102fa11fc49983af273642dc93e8a2b00f621c46af81550d92396a496c35306ae0eac01481fd075e268c56c899884eb2efc4968b9704ea2e7c4638bb7013637bc6d584311266342c5d088130de62de45c38f87018a0d4ca8483ad171e2e0c35c948496f3421c1d590e1175524b613a8b9f118e2edc909892c969b4c4c1f1832d0d721ad4bfe492d925a03145d98b4d16c324bc5df4b4d84ea2e7c4638bb71b5610c447c86f31f0d24b613a8b9f118e2edc6f78dab08620d4c4968bb3146a2e3c1cc839b170e49145c14a35886200bc5d38947143250b447c8ff91746204c3798baf0c5e267647392c32b7124b61ca8d3c881f031493c835684eb36ac13a8f29081e21065db892d177d103e6d582751e52103c36ccba712622efa207cdab04ea2efc5d08b971bde10c4b858b8323fa141c5c38ac9171d09d66f7834d0e122e9c4638bb7081e034c5c186bf0db22eac46b8d2f1a96259c13a83368db31afc6f78dab069a195c5c38b65210e0e645cb9275171d195eb91980d2e1624ac1d788272c79103e2188353072a103c31ed8e31705103e21883b124da2e1c1cec113172d0aee4b0906283ef666c8a740b183ee02c438c8ee5001d02c60fb8cab001e02c464e8c7914260aec0b98cb10d4a324c73f86a918d10aee15d800f1426010462181f7073a1bcc8aa86a518ae2f7c63c8cab001e324caa1973d23e23b4ccc6897085775ef400741f7873a30b400786f303ee0aec50986ad182a042c6588041001e284c63c8bdf01a60e6c17697e50d4a58020fbc00f073a02c431794650e4a1c645848877175249144738841225a2d04b5186d92cc607dc94c88c31d921b7c00a80bd13390e76058800f1612239c00782532e7e0e74adc40b18de602c45a68cb11bce003c1e8939d290a1e5c20780d101c64b143e0865716f1103e007929b14ba3054bde800f069a03bcb7d40b1946a496400780b12a7a629c11880d10c7a1f0a058cc57001e5e9c6588b61182a10ec05886f3192658045e08bf317f631e450993c92e0238043608b79041e346c450840f0f892feea32872531492fce5b0800f2f4e32c446b92ff2e0231e4bda94649783324c5b0800f2f4e32c44b880d12632236497f80e32b025c0435a8c7896c3003cbd38b611da629744b84a35946a379c0079727175201847774b61aa7a1c7c11a87c301c621745b04a35946a49645d4d7e5001d28d65d48bc117e61c8ca328de7146a003c1f1805320312fce60a8ba917be2f0405886f318f2034c5e481731bcd2f266588de7269e01041764bc1918e32bc089800e97532ea400792589773174c00a4ba9af7a379a5b0c0d11bcd02c60588c1516c20e545d480e3118e32bc06888d92fca228462b897b072e30b25d4c0b1182a2d841ca86f30f8608c467094651962379c5bccc790f86083c60a804111b20124495843110f62b6c50597f12f7a2f7a5b0c00f17f60ecc65740b1872a02c4657800f11b2)) (q (ReplayFast.packedGroup 6 0x315c0eb81af2e0254246588c43021601044e085aa821b1a1432b8c2d11de1b9463c8c93021a0d34bde8bdf2e02034c1cd97e51792321c4cb9359041e29cc3e18adb1026658232bc8ef0dca31e4086868519260d341e88a27294a2f7c06986472f4629cc94d8adb01a2458443d410d821a24ac2b5410d91de04321dac6a32bb50dd642e88512971001e0f98de7118e1b240f983b5194e36ac1ba8d95285a204c00392592dae195c4bd8bf68d93001c6d581f306ea3654a16843111f216d44ff8c5308fe0b0c13a8029132a05f44c389d51bde06843648bdb075a4a7c936815518ea1b14841869b0c5a35bc92c46c9800e36ac0f983751b2a50b440988c90cae30a47238bf686eb001c10783b503e6231c65386c911de07cc2838943076a231c6538375000e083c12f821b1932496408490f90d4e0f2c80e819b19bd141e0f988c7000e083c6d5942d1026141c00381f3076a329c10786c886eb0ed41d788c71b5607cc4778375217a50b40038813041e195c364cbf70d831b2492c4657841e141e10d86e286eb001c10781f31bde10c44638bdb06ea086c1d891fd19320d4c63a80c525ae13263e1872f10b90dd60f988c706ea23bc1a683f317ee141c4b483c90991141e0f9925486eb231c003820f03e637bc2188bdb06ea31d406991fd0a0e0d4c5fb8c29072a0cb432b437583e62f6c30d809112d2001c1078def0eda30a41cd875d06ea32645b28bf7065a1b023b6c20f0d922fdc10d8c990eba0dd630d896906ea40943e4832b0a464efcb4a80728d930cb41e4865784a60a0a1bac85110ba4efcb4a400783e6231c657925503e610c46f7835106ae031400388c711de250c6ca837517ee0ec487c8bda827b04e409e86bd00a90dd60f984311bde0d4432b800711de250c6ca892b072a0d341f9832d06ea1324048861b0d835b5c45c44c9865a30d427084c903ca30cc00a80532fc10dd60f980071b2a195c19684311bde0d44477894312560e5436081ed33ae30d430d90251172409c97d8e20800f231c0f98caf24aa07cc6d58431285a37bc1ab80071026195c1a883950eda314c3648bdb01a60ec463a8bf7145237ec1ba476d83e610c46f7800706a20e541d5993717ed1b260f98caf1b5610c447c8def06ae1bcc32b80c506a20e5462990f9191e378c5048c35176a31d2360c32d12d2511a0c2c10f1d05001e6d5942d03921fb46f7843106ae23e40c285b50cae009c1a881f304ea27fc54c88c724b23264ca99305255e2fdc632898713460ec43f089b713f634940034657875e0ed60f9827513fe37bc6d5843111de221c563942d11f23fe491085b50d8218fc36486c50e0a1db41a88357004e03144c389a3136e27ec00383b50cae420a3b6cdab03e623bc4438ac7285a209c409820f118e1b8e3e18c988d9336ac21881f311de221c56388f90de650b4409834d07e62b1c46392591906499431a899c8d8336ac21881f311de221c56388f90de63fe413a89ff1bde0d341f986c9118e2ccc6578c8324ca31d450488e72446323c4fb92550c6a1d5c9ba86eb17b6051436097f08d9336ac21881f311de221c56388f90d8a231cca646c188620ffcabb82eb24f9195e37992d73299132626d8f0b3119122e63786ff18f9103e5bb8b3319a10a6663d8947190107ce20781f300f600146d5843111de327414c98d3285a2b144138a151955103e0f980051b5610c4207800f190e31e49ae892b0827048446f440f83e601ec0028d670d0a321c63c86a50dfe324c87b864517be1b04b6741f380f600146d5800f081e284c209863503e5104e64e84311956209c00d88fc83e7003c58488e7253202c443b911103e627ac337956c881f00140588def086218bc4cc8299800a355203dc07b0036001414c800f016201ec6f78dab086223bc47e8f29102624ac2078c7925fe36f4bb4440f92561ac435a862f081e3584b008667065a148cb9a429980f60014218829885e74b6420942999b5623bc00786a5158a043684897e52c0101ee6f78dab11ae23744958395285a49dc6944005821a01ec9be8299021a01ec3588def1b5610c483988f90de600142188e7c853301ec50a810c80f70bcc10f807b18962594876810c80f736ac498942d102601ec93c8431021a37bc264407b9b5610c449888f9285a16d47fe82f3110e087c13a89ff03921fb403d8c4d164e25948b291a10916356c611407b9b5624c4a1681c90fda10c447c85b51ffa2864179810d043e09d4957807b163e31244d1898712ca27ec4db8299041e086c5a68bec853318fc4ff8def08620d441ab800707360ec460f939d17d901ee6d58931285a072421888f90de60bcc0868def00f63cc41ab407b91ce36ac498942d102610c447c86f32586043431792af0fda16d47fe8a19043e09d44ff820f0052086c10a89a3130e27ec4ea95971192195c8e280a902aa01ec24782992c8d195e60c8b4d17c50bce6d582f315e60eba179cdab11de4d3ca168813086223e4086821f07e60bcc6258c51189a1db47fc8755189d0bce6d5843111de4d3c47c86f3285a204c08682f31432195c63e93390c5e4b0c36e92608caf04342188def1b5623bc9a7942d10261f0c10784c986a20e546cc42f39b5650b44098def086232243e187c106ee083c28d8bd306a20ec41cd8bef2c223082086cdef1b5610c4477834d07e6) (q (ReplayFast.packedGroup 6 0x4a4c120826b13da36ac43b88c7176e585c5d18601125624c44998ba7172e6564a3b460191ee4d744098f59173d12d643b8b8b0b862eec03c807700ea016c02b80590ffe5fb44458601096a1dbc13544b58846027404d89ed1b8a09d45188b9311d2353c59e8477089e2e5c1d584b49117016402d807500ee01e402b87ff2fda170c5dd88bf22224a4c68a84f5048261841358b93000e27b2300c05900b601d403b807900ae1ffcbf688771716170c5dd9293048209ac4f68275172623a420f8d15101636b40b0905e84d7086c04e809904d609bc1d583b307621f845cb8bb717064cdc5cd423b9716097c03c807700ea016c02b805916421804bf6823b047e080403882d911162ecc43b94d70fa5222e2e18bbb013a027c41387db0f9e219c44c8879a5822ada300c25f1642083c2e18bbb1716027404d8601172e10ec1d587ff20e6528425f47ff907617848ec460184be2c845c586010ffe47645d947ff9716097c59086010b862eec04e809f118e2edc86b87c1034e081440987cf3026219c44187ff001e0054497889b156a36ac0f988f71726108ccb34601841e170c5dd87bf0bc22ecc5b085c3177617844638bb704be21e43008395073223740048b8e90f3239c0228ce5101e21e431788372a0d21e636e86e591922e3a300cba310f22ecc474800f172634a403388c914161bfc5c78adb146a2e7a2f0c8771f7e20342dd995e8b87170c5d5953b0bc22e5c4ad80ee8bc312ac2f04085aea21804cdb88430f822384b8980850b76541c70f96568c0358ccb2745e184be170c5d580ef0abf210cba888e10216222c30089271642157c67285e105c23f72300c8430f825d4447080892e82670a2afc8432ea223844938b2110163394441855f327618d436e455f90861f043e8855f06b5170e3728bb30c02170c462cb9710f724f45df45c38c021b945d985c3176e1db649a8bbe8c0323844638bb70b862e5c3b6839507560e7c9848b8b171e0ce446186350c011db64638bb70b862e5c3728bb30fb6027404d876d01122e4c13984bd08fe2efa139c09d013228bc518897f1e8a09ca3b6c8c7176e170c5cb86e517661f6c3d688e104be027404f8b8b310627b46e2897f1bde28c455b90872ea6227c9288b930846204c433940b12361f344048ce126f5170e9c1948f006605ccc38839507ca2e7c5d38ba31716170c5c14273a4a24e5c13946e5821603ba371c87711c220f44058809116622c466d82f10b720cbc12290288d9314bc6ed46018c022e5c1db8657a2822e0a300c8e108c2523cc68895b27da35cc0cd92cc8bfb24ec5df45b79d7e2e3a2d5cba70d0e1a545cf8de11705120e1668e1a89032d8444f4413913234ec093423d822253a2090c8c9177d04662a287d50cf6180433f40ef976e23145df40d1a44e5d52060c339274d02960f2879b0caa46ca022cde7001f011400786bb01de424c007c045001e029406080d102324f244b189673049046602280a50d4a104a068c04512b2042ca9d80d081830294022800f01821a9409040c1814a011498480c119561a9411e40c18232030460a4119808a0cfc00740c1814a31e46348cb1193a209c08c80c117bd046600780a518d2011435f97232e16358c4958c57182a046466c44138826003a11ec045001e258c20940b18f821f0c2918227046248bc03940a5808a12044b38c5712b232c405880d119561ac40078d6311ba30540528ad921fa3272052c00f008a1ac446e83d1185a358c60a848112ce315c4ac8cb1016208f456d8a0b014a083c3e1804501622b02240c98f008908f611e87ad1582011211ec0450d62327405880d120fa52a454e40b1942a011600780b11dca0114077ca13001d02c6022800f1426003c922800f008a358c649800f008a4c4c62b8bdf03ae08f40d78c1501de02c4317865f0cc603148d786c91f3e37a2077c00f17be03bc616810b196201149898c5708760eb464981d7047a32940d7888704be2cec5bf8bbf190e3e8c37286e3158a30e470080cf15be2b842408483132618b425f8e8f0cca0c64a3584fb1402280c4d38ce90bfa208c2db423d801e011498981af18ae042c6588c930b563e8c372876d17be195c0eb8c15075a03bc21d8c3922aa18b411e86648edb491400746e5818a1b8e0858fa3001e011498981af18ae32c432b8c1501de612c61646579afa003a2d5c00f008a4c4c0d78c57192602c431788e70cc603142d58c43308a16342ca865717be075c3648d6318291b2600780ef2a1230b232bd313021637848ff80df08da36b403983292ccd16ae022800f0b56352c5ef45ab816201143178663001e011408a88e70162358c8d78f6c847b44442778db8808b3554022410d9c32022e4b88ed2808b1aa43568045001e60cc029800f008a31e4658808b021a5f9460a80d1002e4b12045ccb118d2324c0078c9d011639fc655408b87c625941968d7f1da60a2c100823c808b31e43428c93001e315c0d78045182a022c1ee8a8d151629cc6d586ad0b5632c43728dc911f2310c211833b00825e5c0418c868b5731e4007800102165b3c655945f2f8501163568c5718d231e4649800f0cae2a3402280012df1022e3568c1518d231e4649800f17be1b24058808b1c3232aca2f85aa8d93305464989c11c32351a32bc00f0cae64d4616465797be31e4069834d1926) (ReplayFast.packedGroup 6 0x42c5d942e981c2083c05f809d0132027c1748b9b118e2edc1b68bb301b21f9c209914904de0e5412088d911ba1f4449586850a5e5b7492842cd859a259c5cb4413813a027c4f9897f1a8a2adc44e88991256204c46b87c10d0a12021b6c8c7176e34c44638bb70826038410782e906d9104e52e8b8b072a0eac46c8965172d0db652e8b8b02162eec1218b9b01360db434282ad0d3e1ab45468b9f1706271c929436d94ba2e2c0858bbb1ed22e5c21d94a12ea5090e1b6824285d3038412f853f05d2104c0774479ad7608da209cb910fa2023c7ad993a85d3083c12f82e9176e1f442a5883685d32ecc3f2876d013a02643e887cd0482219c137971924a109d66a08703114237ea139c0f91d05038607080ee823701e403b807500b6015c02c97ed249e0ba492f40e180b201e402d807700ae01d405f97ef04ea2eec0858bb304e602fc13a8bbb021603645d980e11716027404c809b013e046c5d3895924d6496c984962b23ae1a145cd8395173e2e0c3f380d30825046e13a8bbb02162ecc2fe82751776042c5d980bf01c22e2c02c807900b601dc02b80752fde12d455b8e2714a6497c5d587c50f86215c085825f0236148441b411b89f6042c5d98b9b05ce1f9c46192891202046a13ac0bf01c22e2c02c807900b601dc02b80752fde026404d811f04162e5c1b6839908f22e9c13a8965221e43b47c58b83173e4e3c0698709024e52fc47a4275817e082c5cb836d00b201e402d807700ae01d4bf7809d013e2ecc06c889b156a36ac13a84e71726585c5d1447980b201e402d807700ae01d405f97ef023e082c6ce8b9687330e641d88657171d0db6495836d072a0ec446f8b830d7e1b621b6cb6117661b6411dc09901365c2ca1f8a1517062e6c5cf80d30d1e049c4e28d6704ea4d645c980411745082e21d83ab0c024dbcba9411f80f201dc03a805b00ae204c3e1881c81c302fc4638bb70b5603841b6836f072a0f641ef8423172e2e0cba9820b14622eec7a286db096a2eca070c8c7176e16ac11d8b83023e1a14105941b017e2eec36d8bb3096a2afc4c98b97076e5d4cb2c84231d7e0382105c8c7176e16ac05f810b0112170c5d98b93172e12d41db8abf1326596410584790b6d16ae2d58bb316c22eec46285c388c2584a2d5c10b1a6234fc5dd8ba712962e5a08fc8c7176e02fc08f84b51766042c36d8bba896b016403c805b00ee015c03a97ef110e036425a411f84762e0c06288c7176e026404d8ab7138e049c08f8395074a0edc07c8369171e2e5c6c784c511b112d604e809f113609ce40988150f862eaa11dc0bf118e2edc02c807900b601dc02b80752fde027404f83df23de03ac2ee836917362e7c5d980d908461f9c1398bbb08c22e5c11d889d156e389c739931f175508ee4958953047509ce04f88171f8a24ac4a3823b9aa62e9a105c42308c25d4c5cb40e1971e12145df40bf84be170c5dd820b047602fc13980ef013a027c1ec86db1b2223745d98685055a2a345478a531e8a227c4098827175603843e0848189f64a22156c685174e006cb3a4273817e082c1398bb71b220ab2139c7e50fd22ecc9828b9a817f03bc5cb85c3041608ec5dd809d00f201dc03a805b00ae027c02c80bf174e1b6c5d982ad04e65fb4413889f156a36ac9da991f17262e8c19d961684e702fc15685c31776082c11d86db17662e9c5cb825f09022e6c02a85ab096a2e7c4ef85d700de2e0c1db92b904e65d4cb2c86f9085611dc5d19655172512d612f85c31776082c11d80bf09022e6c2d586db17662e9c5cb870925722e0c4b88da089031b6ccc742ad8b862eec105823b0db62ecc12f87e7331e2e6a05fc20b172e097c6988bb3059a0ab43ed87e717562e6c05f86bb1ee50b361ca83b70c790ab61058d3117662efc5cb85c304762eec13997532cb2108c2158477090a2e4c7ef8b8f274a23a46eb808d2e425bf4790423b977608ec121cb9720e625144a58bb71a622e9a11dc92b1b2e2102105c5c31776027403c807700ea016c02b809f00b2082c5d9823b2fda209c3ed84810b862eec5c5820b1766016402d807500ee01e402b823b2fda1f6c41388788477082c11d85c317762e2c04e809b055a108c4638bb70ede1f0c25a82cd102641f43e78b15089e2e5c83988f70756090a156c2ad01de1dbe1058bb30476170c5dd8b8b013a027c3b787c310ce204c0718bbf174624bc44d8ab51b5633649db8fe7172e2e7c9be8ba68edf082c5d9823b1716170c5dd809d013e1f0c40980e320be20444748bbf172624bc0038ab5113e1f9c02e8b9a855b082c5d98b8b0b862eec12f809d013612d43e782ad172e41cc21d83ab097e09cc3f287e7176e2e6c38182e0896b08ec80b42ad9e3e08ec12f820704ba0ab447482a311a212d444088031d661f240b18159338912d63e684b520fa05740ac8543002912d647487c9101213bc2dd816925e90ab610382ad108e1f0a105c23b0416447c5d5420b841612d45c585c31776097c9498f1f0482081c12e826b11fa2e5c21d876e91fb170c5dd9293048209ac4f6827517260d04474849311a2231c5db9617079a25944e8888ba0262f923b7cdc514620eacba9860192662efa105c4b504762e2c03c807700ea016c02b8059223e5fb43008f1f04151806166825f25263c7c58a820704ba2efc2e18bbb0846))))) (q (q (q (ReplayFast.packedGroup 6 0x36640508b63008218d446e86a51e920b2c05d8b7a834f36640508b6300822dfc31a88dd0d4a2d9c5138b4316be236449580d311922d3cc9a8f49168e02ec1d88b7b0e120bb2050c8dd0d4a2d9c5138b431b322d7c3428efd16b600d401b80a1034e29d453c8a55139a0cd45a580d302460e6c1d88b4f326a2d1a19ac035007629745b987e70c162d1c5788552834f1bd49658645169613ec52e8d6b16e61f9c5a340a19b322d7c46e86a516ce1bd45138b430d0a3bf401c8035034e2d3c0508a5114b2359c4f792cb0c8a2d2c27d8d6b0f8a2d1c10783a504e102865af8b670dea236449588dd0d0a2d6c01a803b0aae427c27d8b730f8a042c69e85dd041e2dec5ab80a11695069e46e86a516ce1a1477e8b5b11b200d401d9935066a155c84f84fb16e61f042ee88a1034e1f3a19ad935168e36645af88dd0d4a2d9c37a86c5144e2d0c46c892b0d0a00d401b8a5114b2359c4e692cb0c8e1e4c5a580c516ae297419c8e0b00122dea17bc75d2ba50ab61e78df682f7146c4a740e180ae24c437c8fe711f21b3c36882c50b5205ec8b240bf8a7e01743e885690f8a08042f5999b32e1027e19c825329b60f0c75b409d85560a8c0b181590b1601ca04dc08f01220af4aa0407990ee01e204cc461122d01e64af883d27421b8a03bcc810216320a02cc059185501d603a94c515b2122a03ad2bb11e9016ec8f8c5e80b32d646114057918e2edc05f8b8700ae016402d8bbb0c020e7202dc05712562efc4638bb7017e2e1c0858dbd176624f45cb405980ae2efc05f8b87118e2edc5d381af12620f8c9c18bba80af2efc4638bb7017e2e1c02b8ba70d4a52143724057977e015c5dd80bf170e231c5db876700b22e5c1f18ac91b322e3c5cf805b055a1ab43548a8d15162e0c5cd8a0b1b56500440997e5176639fc5d592c50f860cd45c5405b918e2edc05f8b8700b215445cb4059977e015c5dd80bf170e231c5db809b00b252146b18b8f171612141cb80e1087628bc04f8c3914162e8c37987090c6a26645cf405989561d9c5dd88c7176e02fc5c386ad0d3e2e0c5cf810d280e2e2a02bcbbf017e2e1c4638bb7013a01e403b807500b6026c02b805902162ecc25a938311ba2e5c34282f7173e02645c58089172611fc0008efd277a5ef4bf68b9b171e2e0c28587d907424a2458884bc8133231c5db810b096a4e0c17b8b9f11ba2e5c04c83ad0d5a2e0a17bcbbf017e2e1c4638bb7248a2d1402988c905ee2e3a04cc4b5017e2e1c4638bb711ba1a140858bb3013201e403b807500b6026c02b805900023bf4bde97ed17362e0c28587d901a64a248848126896b2efc05f8b87118e2edc1e886e48903666c209c53f1f510ece42682451d610e9e38a999a87335bccb9a436d8e5639d2174d5ab0cce148c28d911726e50b36a48933a84cb05740394243a78a19ec112999a813f026c04f87490df2486447c423b90ae6742105d42b129d0486a19822502d9047e1a0946e82370ce423090e881df034c3478e1481c310ecba940d1878e65fa05fc07900ee01d402d805700b202fcbf7826502422e2c0778b97118e2edc068810b1776090c21d820b2ea6047c517820f2029034605f88c7176e03bc5cb81211716038445f805900f2016c03b805700ea5fbc12f8bb301b221ec46780d11756081486b82370f7e01c4036811b177602ec2b2986d12b21cec5df851b129e1b9208dc0bf01de2e5c0908b8b00b201e402d807700ae01d4bf78817041503464638bb7017e03645d980ef172e04845c5826501c222fc460805900f2016c03b805700ea5fbc12f88cf096a2eac55f89932ea610945c9898b1ed60344c3040ef81de04845c5826501c2230402c807900b601dc02b8075017e5fbc04e809f02ee2e0c166823b1766036408d8d9d01662e9c5cd84130d2a452410787c50f8613ec40992892b5a226211dc12117160994070825f02162eec121823b02162eec94d896511ae38ccc3082ad1726141c54542cd8242038412f82cd12ca4a6ca4f8b9b0fc22eac8768e3322090b3612f817700a22ecc3f387db17362eac13f940f106d0486070833902422e3a137c5130cbd09ae2a284d284cb03841358b8b06722e3c13283a517050996070826b17160ce45c7839f172e09945db83950bba2ecc05f805900f2016c03b805700ea5fbc8f78b9b1bc22e7c3f395cd174e443c04e892b12b62eec384852884d703841328399176d09961d983a717160ce45c740e181de02fc02c805b00ea01dc03c805705d25fb4070820f2fde099413587db0fc22ecc5cd810b177620747c5810b177624ac4b286db172e082c5c5426b80b201e402d807700ae01d4bf7809d013e45244f6897f15322adc9dd8bbb02162ecc06c8815113109961ca805900b601d403b807900ae0ba4bf680e1041e02fcbf788d911ba24ac1668685174e09944f689f315322a44ac9826b27762eec05d8ba30e922efa135c39504be1f6c3f08bb3173617744b291ef2e3909961ca805900b601d403b807900ae0ba4bf6826f0fb609945d9826b0bba2e2a137c0e1041e027404c826f04820e5446e868511b224ac02c805b00ea01dc03c805705d25fb4070820f017e5fbc12f8099013e1f443e798130a5e219c1b6855917362d148f78b8307620e941db8b8b171e14e45cb436d813a027c5288a5315322adc9dd889d1776) (ReplayFast.packedGroup 6 0x5194151954f05b64bba509c49f2f0d27ee0e488f493d761843178f6493b7610c6504975995a3aac64c48638c5e23ac28d8db91bd1021e45f88bd010d201645f88bd088a3eaa209c825104618f20bfccaf11ca30fc3b38e0f1906221c0408b3313fe2a9c20987f922421ff4632881b0af220145758aed1e8a2a440bf86fb0d9621ec202417f8c1643ec3be817f029e05344ba89a082ff100c202817f10f5104e5538d171932359c20988130ff1104e3b388bd1bf61f0463a939f09f619142098688900b2a9c50d8929091e12343fe91c3133d055e2a3854502ae03944fd822d0f89055e2a3854502ae4cfc45f88bd22be06f474141578a8e22fc45e822d296e27ac1b782e9264a023c0e081c5094610242388fe313b61a84a98866702ae218c8b8825907dd055e45f953100da0ac440292c5118e055c5ed49fb81ca196c4f581c1038a3f8a4f5c015137a0bec8b849db80e608d445f836f05b655920abc5230a8e151408a88bd00da03b4331867302ae08b4a5b951307de0df48b882fb056220143e14157917e22f47418157267d273611692a69383259c1f281ed2cca122a4d4c3d9232600441a449a78fca18f2207c76f0c79015e02b840e9347015c8b249a180ae423a025c057009500d601a805716a5267e02b803528d5266e02b80351351265e02b8035146d265602b95608a07015c01a85028043015c01a8020931f015c01a917a931300d402b919c930f00d402b92e292f300d45324975806a015c8e3494b806a015c895431780ae0c5a026c0570099251601a80571a4d04b602b8035025924d601a8057147123f601a8057265d032e02b80350195237e01a80571dad00c601a80570061236e02b922491ab00d402b91e0918b015c885489f80ae479244cc057006a451243dc057006a42aa43cc03513b5210601a907a801b00d4006481d806a25e23f4c057006a43023f2c03512e91ea601a8057199d1dbe02b8035134d1db601a805713111c0e01a805713411b9602b89868dc7015c4d1405f80ae017a36cc057133d195e02b8ce88c7b015c4cd4601806a015c73045fd90ce24a22f5c99322ad175e02481732c4215440858bfd04f656c4aea45c392c6236a2dbd3bb193631dcc8787b88b5720342de94d6882b22dc20a832e8ad34efcca093ce8aaf4efc96b4553835e24da2a8cc211832254c4a58c27021630aa2a5d44120e914e6815969e8a53112c9f84507892a1072271d6910cf9134e0e29944896b11846e6986b091622fcc4742c985e20b22245c4e305aa61aa1decbeb21162fb21cec1ed07790e6e89287a8866b66ec806421fae6a24741958e1e834f1c543e840a1adae52f201ac035118e2dda01dc53f198a335a01cc53f0d563f4a01bc3df1b4263e452e964312e100d601c8035006e00ec0508b6b034e3e2c5ad83351686087c5ab839b168e1f841db839d16be1a3c285855714b227344f787931dce2d9c6988b72873b069c876439b843e0cd45a181a71f162d6c0508b6b006a00dc7699935169643b457b8b5f0d1e142c1cbc0d304c5087e0d38dbd066a2d0c0d38f8b16b602845b5803500762d1c3f0821f0d0a1a9434f8b6716be142c3ba8557169629441ec85dd15322dcc7398b6f215207345b1421f834e3e2c5ad80a116d61f8419a8b431be22d2c00c83b124ae27b454c821f169e0f346d4933516bd087e05081a71f162d6c5b587e1066a2d0c1d8925713da086cca890eb16bd069e5bf81a7043e042c5b980a116d60e6c5b1962516b61f644ad8b57072e2d9c01a803716861a540eb909f14b227343c98125168e0e84c9a8b4e87372dfc1cd8b5b11923d6c5a7439b96fe0e6c5a181a7a282069a1cdc21f16fe0e5c5b3874912b62d5c0858b73125602845b5941532522d1c13e8b5e843f0e5c5b380a116d6087c34f86ad0d522d0c5ad8b7b16be24ac73f8b7312ca1b6c5ab94071695087e5bd839d16e62dfc10f839b168d087e5bf896516ae24ac0508b6b0db62d2c2458b63043e1f84b128b5a843f2dfc4b28b57125602845b586db1696122c5b18635007200d4779942513da072410f887711ce0124c63954c89170e5c5b3892b01422dac01c80350df21d245d088c915b62b7c5a7897f15224504a428b4300a22d1c82b8ef30bf61f8477f8b5a873b0e5c443839d168e122c5ad8cbb1df9122e5bd839716ce02845b588871cfe338c5af439d910e0e5c0508b6b0fb60e745ab8b7f074a122c5a18335a2820cd2245cb5b16f602845b58827110e0e5c5b3892b0dda1a545b1909f14a2294c6d58ab711ea500475e86f316be219c06c930111ce2e021d2d7991e22298a1cec887072e12ac4b8439792c625644b386a516fe2dcc5bd8b5707360e5c5a3439ba90a069a1cbc0a116d629345a58e03034d028605083351eb664d41e383cd16b612c45a38b4b16ae0e5c46a839b16ce258c4ac8d6f22f265d45b98b7b17ea3eac4a787e70f9e0e4c43394e91cd6205c5b7439b81420e5c46a8335079a2d5c1e38b4b22822d0cc9a8b471eb612c45ad8035006e1a543c989c5139236ac80d8b731bc6042ccb88b7b0a8a3e5c0f9894f0df20124b0b8b62872f028419a83cd16ae0f1c5a59141168664d45a38f5b16b600dc46b90ed0d0a1a945af8b671d8e272480d940716e6042c5bd4335969e23245bf40a196fe02840d3c8c9169d02860d38b4b14ba)) (q (ReplayFast.packedGroup 6 0x2a56316898a91ff105c63583d9168a15be62d800f0302321420b8c6b04e631f4413893b0922652c5f68b1f1bc22f4447f856e8bbf21bc3d4456f8d2a011c305893b14a22a2c55a85591d7a0c448cf852f0bbe2a8c46a429984e631f4413893b0922652c443876717da2a5414c4181910e105c635818112b6523c63f80d90ade1a7c6f8456f801e24ec20b8c6b09222fb41398c7d180e2e9c6a08c5a8303003c49d82730922105c6358c49131a307c2b7818107e602245d58341011223947ac959b1096096415594089757221c2488bed04e631f463f80d9095d1b5618a86d51b8d15be2488bed076e0eac5e88de1180d06064c68c1f001e530c024849117da312418a893b04e631f40c09851180d060620b8c6b09222fb40c083c717a22d14a458c5b0c9a28ca20bc00f082e42e20cbc8e10216256c1ec8461096a39140cb8d72882f2eac642800f126215bc1e68d3d190a124420b456f8ece18fc5d58c8522822f44345800f12626384248856f180e2ede1e385dd001254725d5c00f175634cc1e3810b119601dc5db938318912ede5e8849117da09cc63e8bb50356316a5dac68b0a1651325d5cc0717563d6c62d4bab89222fb41398c7d0eea2ea68a08bd096c30f44b9f921f238a2d825bacc1f131b2324007492d8c5a1a7c9808e1d0e7d218628590c31149201e06991528adf034c624898d15b62e84007427384e612460079935217109ce5d48273189225944ad8c85001e24ac4648c1f079a105a145c3d91dfa25944ad82332f7a014c14583271ad64b1400b84908aab5fdc3e085730aaa393443045558f8215cc2b7884523bd00de983803700a509ce00782731192450460f4273a1722ea45ba827312c632042aa8c6b190a24b45f68bd1106e316c347901b15ba2eac4098d0b100d2eae5d48b7504e6258c640855518d632144968bed17a220dc62d868f203628343e1820f27d2201e8b98c068aab2ea41398963190224b45ba8c8509561ac446e8bb50f8637ec26a820f07d2201c5d58555102e31fa5dac81321722eae13986b111ba24b45f68ba912c6320418a8b75190a0f1c6038d0b15ba2b847a2899323c601243168c81175224ac99d916118b631fc06c87e72b6509ce4968bed17a20edc5ba8c8509562ea463d897103ae2eac52e8275180e578c62d90b90a36011c34a862d129e56e45d78813107621744508d0b11da1f3c56d8259138e661c0ae827302492ebe31695b914ba1f0c59087ff11da2ebc12c8d3914ca58d48b54baf94ba1f0c590823705ae299424f92d497572f4463d84ab17522dd44b88c6b190a501c70c8c06925b12ac5d5892d175e301c5da80531c324c1a5dacbaf180e12ac01b4bafaf7a24b46358b75190a12ac5d48bd1280e232463d8c1f12c60f44c12492d925a42e25d5d0b92846301cb868bd116ea32141e894992eea31aca038c7a96eb12ac5d58089298601245d489590216232c03b800117da2ebc62d8b7506b603625bacc7b26ae2acc55f88c91abe264c60f8e5b291645045ba4baf8002042c170862d2b5647725d5cba912b231ec46580770956301c0008bed17562ed462d9357157e264c8f1804911ca2eba5dac001021604d41704baf80022eac5f68c071752256463d88cb00ee316c280935711862afc4c991e30092500c6e898609757042c06c88e1124d2ea600788c9183e516c60f909517a24e745d78c8502162eac0078ba91892232c03b893d180e0064a01945321da0124a618c7b23e231aa5d7cc1f273a003c5d48c4912662ebc00488d6975f4254a2d8bd1180e2ebc5d9cd3118f52ebe5d48c49280e43b4635429998fe31ec640829901b21f9c40b8ebc9757350441b4ba9801e23246ad8c1e974f1f9c40a924124bd03fe07f986097470cec98e421fb1e2087a5cfd1c323ce5e025cdc2452ef52e5e02e8f3d1a9a21f484643b3ad0e3ac210fc84d12be2ef412283b3043d2e4e429891c9723075c1db879329a2049a5c7c2930522267a55cc94715712e2e1e8921e970f31ec2ec8c8a84a334e41268251213600548af8d2297074f5c5ee4b81802a12748d78771330e0664152841c8ee322fc97292810ee1290e02f8a4296ff4bbc3b2413584fa042c9ca940f026a01425bdd587184d194e329816c96f318b49024b778c5a3d5247dc07111f52dce112952e96df0ce461d4b6b81ca198a055c0eb015652dc0b64b6791022042486c90d2b422cd255cc60b15723af25b1cc0b181e30045e28be11806301c3a4941496c303c4a4c805296bf18b4adc4b5b88c24c525accedd2fea61525abc51b30c12d4e024847f1762525259ecb3d17cd04d609a940e8c3f1cd4429851d0c3d04864608120969f33cc48e8e1f065629f25a6cc8f0e8a1d247078edb19052d2e2a290b0968f5f74b9a91010c492d0e33e891325012cf662287e718a12cee62e8bef0fce3232593cbe118061f9c6074b1185aa3432578c94f07023a0a348c06d0d220b4466f40d78c5a03ac1e286a101ad2b161e194e4955b63d489a4a9d9ae21f1a532cde32dae062400a4a398386394a51bc2d9003e08e251ac51d241114462d2851089af1c6451a85990bca02443d087a309ae491a51ac71929c5276e06c89da943351e407682e894270d04509801493d723ac047816713d628643178c3d30fe526a50cc62f11d655424f5c9eb0c5e23acaef85952372) (ReplayFast.packedGroup 6 0x394cc397f52b360bcc3b883e90462094414240bf9b32348cbca83d1078e12cc08740a78d52029c316933a814f029c77e8cb1106e0f44ab140a78d5223fc62a8f8b12563bf46988c912f2a029c1e38bdd182609d463b80bf09f65894c7091bd25d502fe35480be920f0104b6c804891ff09fc469cf6907490be617c989891173bf498799c88f27011c3c9484f97f2304caac83b104e10cf619e93e08f07213cb92475580e611740cd8a868e7b262c39e4619ae7e1b722e1d7e91dd1169e7e894de8ae327e43d445558a421ad42aa45678466358c98387c50ace00da2b0c0cd01aa269a071c0e30ea915069958ebd17d1143e3058ebd2b5a156a248d5b924b111b6316948f11c21a8492c846d2b7111d647082a32a9e1e0c97a859116fe3cfa236d2590a8a330a20ac5411f990c2e79e853f0ec6448a14cc3c90776094c56742898e6a387c39188e528ea51b466942738e6a387c39188e10542264207fd23519dd028e29e86190ae101de14382d10511004600588c71905002e0058c8101fe2eca005c00b009203fc63d800f1192307c3528011180e0c2c6429519053210946244011801e232460f914117a203fc63d86a5110e0044005804909222fb41398d911bbe3afc0d58c4912b2083c62d89f11909004607f8c7b0146364403b8c8501fe31ec051896709222fb41398c7d180e0c2c6408011141a33ec20a8c6b266a496c62d441581fe285463d401180ee32141858c81001601242488bed04e631f410d80a3084603fc63d8d2906ae0e541d880c5002248445e8430b80160124007849117da09cc63e994b0303209cb0a8af280ef028c21180ff18f612445f6827318fa232c03b84610066301c63f821b24be2a845088351072a0ec46ba86bf17a1028e00790b90846002c2488273053211b40c080a3255a0b5c9f542998016003ca618c49009203fc63d849117da09cc63e88cb00ee042c4ac99b5062a24f45e883b7096e28bc5188a0b1e8a421c603856118fe0364bd741818016664c6248423009203fc63d849104e611b42388339078e028c9fc8d7105ae2d749f5801f1a6a165ca2a818112c61a946ef418184e631f4642849117da3204432994b104e203406c930c81470f1c624800f190a24cc00594c301fe31ec2488bed04e631f4a768d31190215bc1db8bd101d60c2a005c0ff18f6003c2488bed04e631f40518c8500160a64603850f0b86312485c8933149a32044b18181284a204c23a849f093a195400a861b2eba105223ac0a3190a003c2e18c491266002c2488bed04e631f407f8c7b0532301c5268c8112c60604a1288130a1e42e42d3834111d20b4cc028475031e2c922e1c50f084612445f6827318fa0a64603821b014632142e18c8127aa652c41390708b87143ca3b80ff18f60a64603800b1116132c248801118b62fb41398c7d0b864df45e8801318d5222e41f89670b4d143e2878b748afb46cc30d862114420052287c0ff18f615f40c0896309222fb41398c7d0532301c10d800b11d2028c642800f0a1e312449983ab08765094409888b08ee127c24e8655002a186c45b8307096e28bc852929d17a1222e1a0896311d2106415198d90b4f21dc459457d8532301c00588e90146321407f8c7b09222fb41398c7d19022934624896716ea143e1e689d10926222c4684299801e0a64287456f904e0c549b8450f81fe31ec35288dc861703fc63d84911aa6258c1a48fec8017028c07f8c7b092209ccc89800b180e0cec1858c4907b2112c4698b2d06d626a434280c512ed0c2e0058c07067609cc63e8c7f0146644c64280ff18f6003c2488bed126634c464080d932963eec55a93fd05330f1c85c400b814609ccc898c7f190a03fc63d800f09222fb463e800b1902060434c8cfb15ba0a646858c48853309cc63e80a3190a12445f680ff18f6002c64081810d322a84508849117da09cc63e821b142a31acb85925d17a106062488bed04e631f43f0943f18b5002e1398c7d014632141f9800f09222fb458f994b125e21a492f8e9d152e33ec54c8aa515ba2ad468b8e871e763fe4ad992730b4e110c18585d10c7a27dc52d8297001615f2051c3f301fe31ec007849117da09cc63e88cb00ee042c4ac80892c5640b42878c0718d631fc10d925f154228440c08c49014611444838e1b09260b5460f89c12fce2f420c0c93d175503fe007849117da09cc63e82990092060460380ff189242e47808ba885330a6407fc41718d603fc9098c8086ef24c4b394299801e232c07f8077190a24c41398c7d1902105c635849117da31240c08c0704360eac21d90b9053231fcc898f671d5650940288adb0fc2389c5058c5b1efe1eec1ac88d709f603148b44299919603fc03b8181001e320420b8c6b260a12445f68c49180e09cc63e8c851262316c3f0942510263d620c0c8cb01fe01dc6428c81001e24c436d40ff882e31ac3b3849117da09cc63e88870302321407f8c4912e229346a0856f180d03fe1398c7d03023214413800f12761244ca58bed11fe301c07f9615318103fe0c08887082e31ac3b380ff0d6a0e9207fc49117da09cc63e88ff180e003c0c08c853296105c635876718b6182c14c88e9154605b4acd8db906ee2f4437080470d2a35142ac911b0a5e13ec07f858b12590dde20b837718d52a8e007841718d60604642829911d2))) (q (q (ReplayFast.packedGroup 6 0x456447b4567821a323430c96e482ef04340bb8c8c821b043424b8d3f1811125e007810d092e4a6cb714497991a2f4c0868c5d001e23246108ac917de004c30c8c88821b18fc4778c4b021a30243bc938f1a0e580424b80412f82283c6bb856719aa192224bc63f092e002a2b3c5670ef34b9c0074567821a18fc9c78bd31812312c31f88ef2c02159c02087790015159e47796011812312c5e983ad1a0e18fc02497c1220e283c4098d77074b44343e0410d9896317431f88ef021a29742b38c8d17de05dc0058041001e25c40248da1074a2f4c8ae820f13e1043631f8cd51912312c477800f1c3204346468bef02ee39a400590a9191505de64986c50c7e24bc0bb8c4b109e30249738bd3271e1de2427c8ef110e05dc4b888d9078e5b8a0bbc6ff0c7e23c44278adb14e605dcc9086192dc523c60bb8c09125e1bfc62e863f17a64e3c6838f710c8e66046448a7914e6204c40b8a1115b61f0464587c32cd2541c107935f2a9e5f9c11b89551841213e49786ff11ea209c6448f3b1916204c47c84230d8a221c62e863f258a0f645f78b3b109e2f4c03288dd0f8262a400484fb27624f8caa9852f119b03143b8484f87b2289a30cc619326a2fba30ccc5d0c7e4e3c5e9888704be1f94625901b15ba1864477897111ae516c004801b008257023f2c619079a237400489e9059518664958d5b20e517a65e18bcd12a612ac443934d292a0084518835b1e8a03649ab45c39ea22c722dbd24b0b8217a2284d453004112ce00788c9201e30721d2d45b230509de2bd85770522269a053c3a513a5008665895631eb60082011c16308350086bca914100425e5405380530046601c078d83d068603c2011cc67004231dc5ee868f04ee5e54053990f19360ce41e392a9307a008c70884b3041e403c5c18d1f13d913c606487e489675e5419c983d17f2029c9548e1119360084633827700460f1c63b8bdd321e3afca7694fd278a03140cc967904b61dc42978dc284ef5e54633802118ee029c64d84b3182609dc5fc95590fc213c465185b7154228448a0925d17b913c60538c9b18ce0084bca827717f21f842599559008201246098c77321e32c42788c552aba109484392b1141a28745178cfb07fa478c88c828d1952204c41a44f189e2259c05380212f2a09dc25990a5300d13c601080a72f2a09dc25991412c1509de02083d109e2186412988d932a660f478192990b8609dc4b881c305e636c2259d795014e12cc78184b300425e549548ca9014e31dcc878c9b19622fe46c890a918aa39a465144b3af2a0ce401092a9014e32c49a795fd307a42a2011cca9269e31dc64898e1004625da010c8cd0a1201440538c9b17f200843f08c6709661ad4bca8d412c5e2d123c9c8fd0c79142625988cd014e48b45b09794804312cc50a8c91119a2f740538c9b166e097c028992518564a6c9548c552686304cb8395590d3e18b48768d992c5e319c34a879327261ee427d85090cca38740628f51167e385405489c51bde00823c9c8cd17ba12cc50a8c91324a30ac34f8d9904be0144876962f18ce1a54023862d2552304c0538c9b19624a6c62a8f0118820d0454f8aa1139627bc3c9884f01f2090433e82f3072512ce05384b319c61b568498ac08967233402884b310021b54bca4801b25a3cf4bf18efe8dab315465480a732922fe434f88cd17ba326c6338ac1192225c436a8ddf2ab11e7e81e80e48be7017c53640bf8be60e3c0e289bc814f32c405f80a72536558a053c0a7017e2974466801917ba304c6988c912c021e7c400869f2f2a4e14532480198aa32c44838c768f3f02fc698960118aa23345ee8a5d182632448de879f18ee638476c479f814e02fc52e88cd0032378c400869f2f2a65c453285450222128c3cf95b9175e3ee41c9885d330e2012466ccb12282558a31dd1411ba21ab47b48de314ba015469886350c7665c46cf8e8d161a60fa05fc0bf100364d4bca40bf900202fc3568a2711ae0f944b840bf9952029c6338bf90fce02fc63b880119221a1cac4934f17ba011c4788f4514aa23342ad852f09f61f343e08867290523c665480bf10022fe45ee88f1269e029c6338a8f12ee18d40209925185627747a4899130ce1bcc4ac4991951e029c6338ca9017e20049a78977008218d453a8bf917ba23c463b8c910d0e27747a4986712b23f44bf5973692ef324463b98e1237a3bd24acc3cd11ba18d47a498b90dce1ba445f8fd7071a19cc7af87cd00da063cc3148f1814e319c63b8c910d0e32c462a901b257228c4c70948b00825572400c0bf18ee32a40538c6719623fb43528bdd0d1e367462a880117f2406c4e488f11c06558a478cbdd014e319c3528d9d22f2346c4008bf9008e23741ca8c770d1e304c00c983f07d2034c6b7820504022fd4478480199625214ab147718d1e3e4432440bf817e12ce6cc83cd2f2902fe34f84eb014e3fb49858c550c5a1a7c6548cb11b3243b405f801f2f2a35bc1e883c7238a2fe460984b30f0e1d747c38b810092557421290b7145e282c4cc44b3868618b46cc83c70d3e35bc7f68d23070212ca167c22b30de0b3c8d344b38c5a2e143e78b4329d25164115855684eb3664029875d0ebe005478f97f504ae45c41f494ab100102fe0538fed21da3664029869f017e1e1c3ae875f1f0e18c4a8f80153102) (ReplayFast.packedGroup 6 0x4e32165cc0f001e030c60695351f8656ca13fc0091a62403c4779825072a1a94b9086ff021a18fc1d7827f01a60bb473d83411e9e10ec6278c45102e1a3ccc0427f979610ec8bc837b1c0109e613c810d001223bc13f8d9d1a623fb41f4982484ff00248078d310c7e23bc08681d330ce002431a97210d4a045c3ab916d22f26094130915d021e4b3c115953d0dd2062c86c42798c7e04340e9800911de044c31a8d3130ce15ac13c948517161e5c3c686e684f3003c464863f008201245fe95492f7a09fc6c6963c825f1f3c3e6827922b90436004810d076a002a086c8ef00121aec09788ff1a5e18fc1658837075e003c903970d0d8a1bfc29b83492b8623d479d88132c3a04346dc43498012003c477863f025e1aec697883711fe5214165970d051f428456d8a0b04ff232460c8bc708764f1a097c28f001209fc004863f076a002c35d82cb025e012400792072b7e4d74570899306920f4c4648f5b20a657521e9c12f0692002431f83b500161aec16595bf001e481c9ae8adb14161aec0078039290a4f1c82c4349801218fc47786bb059604bc007920700922df4a4290a08597358c1a4412f825e0a3ea1f8008825f002409786bb0a7e45e442d8cc530b904be31f800904660a3c35d853f04fe3d6c77e917930420fa4295812f1bd90a3e31f8009046614fc13f8f5b1dfa01743e883e91102493475942338d76358ca1f834882ab00ac013864a821b3604ccd40e18ba2176c678403180621eda053c709128e563c77a4009846603840868709001e029c004929b126218fc8a0971d1eb60a3c0aa87450e9238d420b8d1b0082083c02495c12b7e019c2f58ae0851f029c8a080e1021a1c240078009253624c431f84b12f920a3c56d8a730c8e44c430c8ee118150a3eae0916113f505560539141001208cc070810d0e12003c94d89310c7e29946f18f5b011e0444be493db02aa13ec3228a6f14e627f456d8ea911f2570440984230082127c3e1800b164258fc3684155abc6435c7618fb910ce64c2070c0a725520022041c7e119cd016e6af89288013029c07083c706720434007893111de18fc38493bd22820f4c9c78155051e002c00484971bbe016c04189710eee575c23b84c5125202341d7888d018a6602147c0a7228218fc47783d3271e4ef4086800f12621c2485480d904ba27ec70881c915ba2b7c1d78ab91e8a2a44aee8b17179a31848cd80ca82ab029c8a0863f11de0f4c9c780e1277a043400789310e121d2420b90a904ba27ec56d8a7302a90976165849682ab2c0c31f93bd21520104024874f0e9a1d2449887090c8e031404684232a1e2b546ab892507fa0ffc0bc80ad02aa27544e7870305260a3c63093f70c790386053810d001e24c4384863f11de08cc12e8adb15be29cc548914107a64e3c070804100920ebc32386191dea24942f48b7d0fca5bc22f4c0a7228218fc47783d3271e043438486472262034c2f487e51795186660180d317990386070800e84bb08cc053810d001e24c4477863f0e120f4c258825d0012125c4fd91612fe6012224bc8ef0fca13aa12ec63f00820124a7d81d32fe508cec9a80a681c3002c1d7864f0e924b2c77a8c02814f043400789310c7e1c24053825d01c2105c0e988c9183630943438497075e0364aa4860b27663dbc6788adb09f61f9c53987c517c608ccbde96aa892f003c464863f021a038420b80410092097405387091c322ff45048adb14e65aacbde863a81c303845748a73092d038608680a704ba038424b4567815a05e40a9449784ba04340078749014e24c4384863f1192306c343864509f61f044098fe715be2a4477a8c271c325aacbde86ad2bc6235a070c00f0e921eb4498863f0e1229bc6b38a7313fa2a2c56d86cf0da23aa447c81451026108c4648b0b18363bd43e18c2701c238643f783e32b4624a4bf2804908ee2c8420e425d821a003c24b80a70e12159c12e8adb14e623242d3cc1b1f1a308a12ec96512623aa44fd88132fca21dc94988b1310e43bc12e82071019159e00788ef160d016e3848ae915ce2bb45398dab15222f5c77a805a802f42a447380410c6a005c46199bb0b4e4b0a24bc0a7001e159c24b92608acf5f6c0074497821a1c240078931014e159c20b849715b629cc7c64567801e1c2493097db1f1a29cc56d800f0c7e1c24c8f88c9184e38641f144978c7e23e402095bf1c325a821f1cbfd1f2e3062053c8ef014e1aa4469428b840e6682053c28b0c7e029c41b8f8b0a7e01749f187d111421c52053c28b021a003c31f88ef0d52029cb128e19001623245fe8be31846419460c428b8d5218fc1f1834d092e043400789310e1223bc01c80a7260a0a2cbf28cc72f990f8e2b383e31df9159e00788ef21423b4c4b8863f1c31125e007970d092e5f942b38a5d2141159e086800f1e9a0a2e1a688c92fa50436145810d092f23bc1e9c6a9014d0a2e0869625021a1aa4477949f051652145f78efd078e30241e98d0717a65274b008c4b11ae18fc0058eeb01fa2b6c5398a0b0c964fa427d820f043615cc64488ad0f910a2eb71800e821b1de408641779da60a2c584410d8c7e05dc005810d11de4d3c646849718124e3c62e856719123dc430c9351215118660868c8d0ace32244138c5d0fb218fc477934f092e30249c797b919f64bcc56e80c52dca)) (q (ReplayFast.packedGroup 6 0xf8c094947b20f90cde1ef83b5066e09ce1f281b9076a1ae427541b98d72235c8eb8273077206e2139c723090906e635c88d70216232c1ef8bfd07ca30641f38be3125630b461184c5092e09cc35c88d71222108c0858c2707ce2f8c3ed83df17fa086c61683e518320e545bc9301018a13ec1ac92b1141a28bc67d91e303720122139c6b9185a232c1ef8bfd07ca30641f38be311ae24ac0858c23098a238448d827302da1cd470f86b923ae02cc46184752eb2149c52f44c5984e30944ed88ce892f1ae4316890c87730ed41dc884310b236fca2480e91f0d0ee635c83b5184e235c1f383df07c6140435c8c2d1ce20ed461388d707ca30841f383df11960ee4481892713b6561c5598d5f0e7a641a1dcc9ab0cc50d2635c88d707ca18bc8ff86630cbe12146158971069218c442e85230be90d261f383b91b5a0d22242c6b90c5e198c1f383e507be0e5408588e30176437448684232586037c4c585d701c637cc5a844179832042c6138be3062a2ff42a488ef0a1218fc20b92df008202ec0e98c1722aa1126c288c22882f18fc2a4810b184e23bc2848c211dea2a345478a731e8a2dec06c8fdd0b4d0f8e6fd883687a730840858c27141a3d146e28a0f152230646f78a2d23c6012467d825f07a6307477a8c1b0256308ca1782411a590f4e610810b1196097c0dc8c231672157c4ed8b7a8373042c613825f24be06e461243b5821630ac0048c1d248a2f8c35c8c1f2862504446b8c19072a0f7c4958963185a2ff46108e710df20f8c56a89fd11460ed410d8c22876b083c0858c2b183210ec585911f184a1f0c66f881302ea39e4056c6d10d9e02b42bd8577131d0dee0858c2b0012307435c9431183250441ef8bfd0876235c4b18c2112560e549228be304360dec60f86f91c010dee0858c2b0012307435c9411286230641ef8bfd0876235c4958c1b248a2f8c3f0821b20e2204c3d682e506934a4c17c883485db306c3ec8827110e1d9c60c8009183a0bb4005862f06922f1c1b28ee517c50d963058441157a3dd21a4c009183a49146f08be3149a2ff2176c60b104e30640048c1d0df2647c56e8adf1e8a2a4422488a517c649145e342cb80123074bcc8c190d6a352c5f181151846308446e83df20422da2147c84d239a08d4c5d427f9256347445e96af126d09e66ca88f682ab1a8c0aa42618ffe21dc86241f5905a16b20aac53f1d9645e4ccd810f0cfd05062bb86fd0d9d04be0fa8117855a666a089c3c10c42186c61a8c30821b545470d40ff865a5992061c1ed0e5a1acc1b6967f13c203fa057cb130cc619942e3873f032233fa03dc07b2b91016635887192da623ac31788630c62262c0b4403791d25ffa004c009001e00dc4978d31075d00de01b80591b22002201bc0af00b20434477863f0012003c01b86a51fda044c0058041022e1d5c31a8d63009219ec1308e112152151406199bb025e050456d93391192108c9d1810f011a244cb3c4141839202bc02c810d001e18fc7138cfd041e4f141e388c9209104be0e48e11189a561464b411380b2043405780091fda1a9401b88ef0c7e003c37f814115b62b745708a7312fe3d144c9811318be54fc5ea8645322213f40648d63192e313462f86ff02aa38445f89285076e011c9ef8ee703f6262440e8d37232a279c43884852199044e37f80af021a044c6228c51025e3dc2089c10d015e0164004800f0dfe358c70881550ece044c5e68c6317d2209c18a83b71f763dd495b887110de3d5c286860d14d229ac3b7865709124652089c6ff015e142c08986450d1e2f620a0c6ff00b2043405780091fda00dc9ae89fb2d42108c83a90392146666a089c50b0dfe408c0074037815e0ebc02c810d028218fc47780af006e5c5c9f1915d046a083c00498f9001e1a94c12816b1ba2666c078836506c2230c13c800b0dfe09fc59780491192044a13fd99b11de23b413f8fe31d061d140a286d113ae2b7c79d95f484ff2e248af94d9267e3c7c20e42798d4a074c08b87573399050602c83c711de02bcc12412f97961a3c622411398362f1c5f189f1183103d60f18105028103c63ae826080b30164057cd31001101d628587e10f690166097805902260434004800f0ece18fc47780f11c2201d40208049075e1a9407a900f0eae2df48b6971d0a8a1b740e480c3220e56140698bca80eb044c08680f11c2204bc02c8009001601d4631861918be209c753998112ce1a1452b407580161bfc078812f0226043431f80752a7e1a3c5e28bc3015e0eba03ac00b0dfe03c40978059022604340048279201e01d213cc6ff18163dc460740758c7e23bca5780751ee22b6c5ea8a731ced03c6086812f00a6016408980f0825f04340048059214a258c7f64059801201644b39099001201644b38dbd0226043431f8957001d01660048d31219e044c08680091fda18fc1d7800f15ee016402088c918462f1c41380d31d71016608688ef001e002c37f88c918362f1c3478058822700243528d2f04fe18fc1658113075e237408697571fda1d9c07a82790016003c8bc9975025e1f2c147853922be61da147c6ff051e3cecb0e42cb821a00243528d2f1fda09fc6ce83e911b909fe13c800b0dfe0434004800f0ece23bc80786a501ea34c4c129485072a09fc5f08c01181e2c9c18a82cb22c20124ae195bf08fe) (q (ReplayFast.packedGroup 6 0x60e427c4193844e3a920b9c06f0d36064a0a9c877116904a60e1961880f705b45b5406b865a136c69593a1036e5b5a02cd9bb1bad01365ab8d02809721043bf400b80d6016403d80910096054c0b98197183a1a7c316800b184209ac3af82dd30ee540ccdd84d5259e06d44ef94c728a2436432e97f68017065c60e862d02a6016460d804d17c601ac61387e7001604a460c804b178e1d9c220836503a228ccbd5948b130245520cbc15300d6309c0268be300962f1c02c8c1b008e002c0948c1900f6068458580090d1e30ac28480891842305c0cb89c914622a3c5c890cb114a26ec21388c4832f016460d806b184e00242848c210c16012c5e3868f001630640268be3062a1f9c0238f451b8a295480d8ebb27be156c3d98c2282e7054c0358c2700b2306c0058c19009a2f8c0258bc71b32237460e86850d4a00246108c2b011230b48aa8bb52916308c80d8a3082a701ac613804d17c6012c5e380591836011c005903518322ff41f48d9911ba307434286a501a63084b6187751392406c6114059801604a4026804b1dfa0fa402c810b0db630aa02cc04b0016013477e83e904a2222a005c04b0016527c531400b80f63674610804d17c6012c5e38c1b008e1a5402c895b12ca30ac6168c2700121f9c3058c1d0d3e18b413a8bfd001613b42ad400b94a229540f98a8f009237d44f5800a80b3054c0858c2b21da01620a9c07b011e0244026804b02a6308c6e888d921da365c68d8309183a0064c1f8009040a30ac9a4888482a736746108c27183601345f1804b178e054c13a8c1d001237ac6158c2502e6065a0a9c07b1b3a308460d804d17c6012c5e38bfd0eea30749248c270c161f9c34a82cb25ee1b840248a9113d6307c6fa8c2c80f701ac613815300f624bc616407b8a1201ec610415380d6309c0258bc702a609ec60e8009185614244ad817318424b7c3458f8b183630b43058e710eee2a345398d972d5509ee0a9806b0096298c0358153183609ec1658bfd184e01345f187e700962f1c0238d9d18421a54305869f0c5a374469c99710a5e30b42ac8a5114aa001c54780491bea6184b0b800a859712a4615427b82a609d61ec8d9882a701ac026804b02a614240048c1d0d620944135862d158203c446e801507d205aca8184d513be28fca28997901c909462848009183a012c02681b980a220020a9c06b009a012c0288153183a20040a98c1d00d6309c0268be304a2308c3ed81b91856308460c804b178e306ca0a869f0c5a1d141b2867d2f56394c9a4415384a2308c0358c211832309c0268be300962f1c0a98c1b176a30b20a9c06b02a609ce950888300b9054e0268be31846012c0a981ab17f9094603581b91856308460c8c27009601345f18bc70abe02ec0e88c1d0d164b7c95c82e11835074602681b91856157c06c8c2700960144a078c1900962f1c610804d17c6306cac3864d157906e6610804d009640d460c8c2700a22f8c5e388ef001230740dc85551836011c34a860b2572074437c88670016561c31785cc8373002460e88ef1842309c61182ed12e23502035c04d0096042c6158009183a285403586db24260fa46cc406b9a223082026c06b009a30b2035c0b1125636f42a8404d816230840258bc7009a309c085922d2fca30ac5fe8c19001210ec0eb8c1d0d3e18b46b2806b059a306c7918695183e39c4a67406b821630ac0048c1d016201ac98282e4809b02c44438ee5183a0024615804d30663062026c0b1110e3b9460e8009185600046118c2100962f1c345804d17fa0f740d5897d1836218437992df11c602ec94c8c3d152654346c9404d816230840258bc703ae12ac4438ee5183a0024615800118461a2c069804d1836182c285898325be010460b915523e101361a684ab183a00246158001184602c4610825f00962f1c58585490d5214fc0268cc50cf628bc546874504f63bec02092de816314240048c1d142a02c4849850900122b0460e40b18a12002460e86b11ac64df450a804b059a014c058826b0c5a03c41288b11277e155ca8f8275168501660048c1c8097012c35c805911b9054e6138c2501b2233a095c6f31c3e0acc4cf87fd07f61b4a094cc190aa21fac284407b927630b2025ca27183a01ec60f80090a124b7c1f28c191856042c61383e717c60c542a883df17fa0e546108115161630b47388417183604ac611821b0fb604a40dc83f3208609cc21b843906aa0b2c320850d0c7a012c4e789ed13e6286c54886d1144a054a165cc1d001230ac08583e70a120f942a8839507be01ec6168e71082e306c0958c231832309c5f1831517fa086c09481b904e6108c46584c50fb61ee460f8c2d183a00242848e7125be2a5c4fe86d1028a5a147a94273983a0024615810b02562d420dccc1d0012142403d8e7125be0f9c5f183e50aa20f7c5fe839507a630aa094cc1917fa0de460b407b87ca306460e80091856042c61383e717c60c54284855107be2ff41ca80410176305c8aa86350166074c224405987ce2f8c1f28c1907be2ff435c88d7125606e4615812900b225c41a486f300f6308c165837a80f70f7c5fe86b923fe18bc1f3839510ba01ec02488eb0e7901ee93c806680b330b44b18c27149a308c03d8059009104a60dc8c2b0d720f9c5f183e518320f7c5fe83b5184e29346118273066e) (ReplayFast.packedGroup 6 0x74c77e8c5d1b322364636938f001200840858c8d062a406c53a8a0d14625f0425b96e500ca05ac211999b1186023448080c50749074e0028c8900320124625800f08fe06bc05981a517de0edc0e98c09084a086ca518315191a042c0108d99001231b20e9c00f005e00142ee8c8d016604540d58c89001e06945f78c4b0672074c6368cd5001239a40108c8b11c226fc7aa999b0c6e04c49fd93f920564ab469a94553341074e00285dd191a322400c80491896003c23f81a517de36a43168f5512e2238c4708b86834b003cc9a802e816700143bc8bd28163053c20040058a1223bc004800509464c2c50a8c46800b142400480b303a6001419f8c04800b074c28480090166311c0078005179e1afc0d240058a120064024800f000a28b4215847f022a0eb425b8307119202c4a428ac31db9074e2848009016600640248c4717d6074c602800f000a28b48f18d3118e5074e059850900122fac00c8049188e10ac007847f16360d341198c5909aa2f3c1db804705da31cc2b7831529e61f9c4f88c6f096e28bc5168a3112fe36ac7a28ee71b923fe40fa81fb18e208840e989e300221c1437142ed8166142400482ec89ab3fb44b18d528167285405941a5a90a00ba059c0b309aa0042059c6d501661ac446e96d30a461c6431892670c5e00647f6875722ea069426b44d5801e1b14017862d0d62142447780191ade65d48bc95b91f5623b429c87ce878f0f1c01740b384ea18b405944b984066252251c5091266003a14bc571052d10ee69c84a3267d02ce50a80b315810c265f39889189d021ecc3808685f31ddc3bd860b30c90bb636d8d312cb50b367c589650c39094662386f5189508fe17c89e5083906e62e58a6681e33004601935717c102be4c6800a8033003c00c802f9192002a00cc02f068223ac8378018805f00bc01088e500320d04acd8019005e00844728a9481132394155880f059a212c11f40419b563f9a017c02f11de00640208089015e0d0400c862d1e9e2ef41288f6b307a06e45328b4b22d62ebc12c8851252e058c13540af91de25c487640899ec60062020c0191ec600641a08089008223a4ace9292808300bc02088ef011200647b383410c5a1a7c0dc80af01e25b5c43e916b0f9665c20dcc01933be3662078d8c700323d9c5b080510d3e43b46cc962f14ca1f3c12c81630372149c03880f083730064980892d11f603c6817826a811323bc017800f2a3601040448011003225c48538d4109aa2d84753862d22c2036425c9767075d010601788ef00320f1c954830912e236a2017c0190d6200bc0208a1501e206e41e38b45158106e6a428c4d011223bc98580191816336456e8f4505da06e4a4e88dc85db0064167c34111d201a20dccc9717e2313418a88ef2616325406c95b3100238420d4cb212c4e1072078c0190d62380ca42862d0e7a3d9c1a08d6f01e245e4cba8bf517023eac2ab8393059e043a044c01910263d640e4404180320d0450a83af0d6218b46b787ad110e2b04a4c868d2f3606e200cc50d11d20224010800900820d040d48c4709264ddc7ad82ed0032230a0d4c43b0d4a0d0428688e91c0645047ad81a9118510ee255808900421404007850d326a00245f5804131c214a460283ab17422b844c988a30876083cafc8c73223e31ba294c08900421404c9a8041176d10ee004965b188e31b421d91412b311436c9a8089004200245f580410682003c280850d0a521a946978f5b001231646388c7316da3fb440b87e7062a2f3c7718e6b1f8e2adc602842312fe0f1cae783688a53003c010800918e20044c708c6d203e45047ad8bcf18b214a40048c6d22824e3c5e781d71e2a10ec36d8c048a1b02240108501001e00240208011188e403c9bb8f5b00122f3c6368c7118b21434294cc73102e1bb2286c0092536311a280c00f001224ccb97900f188d13b6048808f142502267ad88e501120d0425888c2897332346258c891812322c4678bee839f073c24484b889ab236446b83d10d6a3842262c049187d12a60078cae892f15ec2bb89a6890b21b4bbe42e98cce0ba429187bf2cad11d632b860e8583534c1c94137821204dcccd8fb905823b3209bc109068243943418545058243441c98fb9026e2bc40b18faa889309645ae999b1b5e010a220c69d23f50d76cdd835d338d109e129902b186a4f9c6d8894f022253a426044178c1248021f3c22d22e20da457a949287cb151c57c43e387820ce41c542898e6e0a221efc33920ea666c12c82ab20560af21eecae50cf5045e08b95d287a7044434140ab8d660f1405543b981be03941f8426f82da09bc03d43b591661e3c45a437b87960d045584379860607142fb801486cb25a48058b9a84cb25a413282450e62188442987a709a222da132c969021a458c67988af1fe504364b4810d123a5a54679409d85520a8c04e80150b0e4bb413243598b8a65721a4c15d04d50cde41886568613124c17640999d9a53046e1403392c200cc04c8b5b05b233d211dc0731c3608ea176cd8f19ba2ffc5f2852883e30f0419c8c3509b207c40da8a4a85cb05b46e0807a85c33cb4acf404ba41a012a16ec89d112e0b0c2d78656859b0d1cb4542cb8a7e09eeccd868284eb18b42e4426b83e61072128d8150b3507ce78f82ae83a3126426f41978a7e666c088810f0a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328200dc0c5033d0066c308022802f202c04e8808801f00045998c3f194205440a68496801700044b685b6801348744064001811a0002002d5ab15fd00060e6800f000201fc000800f07b2177446584a9001e000401280091daa00142a4961f18e62f3c6368b1b271e003c00c804900160044cc186ed151a2a2c413882f105a294c6d58c6f2456404436c83392f1629045f587e70cc1002e47780091daa00142a4961f18e631b4000800f07b2005c0bb80d918e22fac46488170fce002c74b8cf10672097455a93fd20a1003e046800f0013142400484b30001003e00d8001001e3574017401b801e000400d8ac9005d006e00d808d004200246398c05001e0014000801900922fac46487e7001606043f28c6e803700044b2800f11b2006c00040b394863ffa057d6e91d790236000800f1b32006e1e6802e800b006c0028c5900120084007800112b612ac46490c911b101fe0048025b0e2008200dc0011eb60b32002d093001e366400084ab11924322000c0af000a06bc03f8f5b326a450400d80010166001446580252e7202346008c0317c2302c5e28bb50951023600c8049000201fc8a099351eb60094b8e808d17962f545e196bf17990236012800100fe3d6c25880090042023400880bb0dba2e542a298170222362a046c0050002006c03f9141326a3d6c01297390166232c37a95550e9212a2012d141326a01fc7ad80090042006c7f28011075e02cc37a801b0012008400c863f31e60364be48001004a30046018be125722f12012c0b30dea0004b8e863f2f92006c00280190092232c012808d179651cc6228be7167a034cbb1955514ea182c8a982170e8e1d2c7a28a55113a10bc4cd408d8c7e5f2421280d122a62adc069861926ae2f0a03fc01b000202cc0028019009203c403f8c052a56311c2129141326a3d6c5e797c92e3a56645f58c592c3e28bc518897f1416294c7a2920f25f101fe07880050d3e006c275801b228202340288801000a06bc007862d0d3e0dcc00080b300320124071810b01b204d446b88dd1a7235ecc10851b0a5e2d7c48189010cc61f0c062820f035601fc60041ab8166003c008874900025c7400281af003606ac5e58c45167a42d434a8acd1ab106ae00281af001e006c059801900922d4c0d2d0bb1cb504d6008874916c607d455b8ab31c4e357c72d8308821718b434f88e1118656e42a28119070e19fa071c01b0002001400c80bb237659dc071921a81e3006c1d740d1884a29cc505864525f242fc1a8408da932491402983d100362d62042c9350dad01fe5f08c03178a303c2e680f0803700140d7800f02160084004800100320124464800b00363014623800708fe450451691c88037003c464800b034a042c0108001016600640248f6700a25c74876869f1b3258bc03f801b18022f1423f948d2a4650ec00886f30392630c4df401b8002069400788c90016006402480b3021600847b3807f0d3e43b40288d992c5e18b40028007145a5d1c00d82e31899006e0038a2d1762006c5e1407f8d3e43b4316810b0032578c532843b0a36023c08895b91a463ee481d8087175e36b4476401b97aa419472e90210022204c0e486f31339000600d800110ce042c06c88e1150a631c3e78547337601fc14599b08003006c08580b3000a006402481ab000234cc042816b111602ec00881352f925c5ccd8800f035e1d241d788c90016516c06889051202083c04687c1018a13ec0e98a8d15d20be472d825083a75f24539897f077a19246238bcf27be316209ac019010a1a7c09a90ed120226120d5c01b02160ebc0d581cda28202ba0d5c1d30036042c46581ab042202ec00881a5044212a400d810b0356073405942218176004408580b3000a0064024892b3032003c23f874912522b8c0fa4211834a006c08581ab03a602ccbe48019009242a400882111256003c3a4980f0dea0be45448d5f1cb62f2c62299291899084685480110036042c0d580b3001e07360e68749301d07ee33d8a390cfd074e00d827d0c5a074c470816b1185074e00c80490036074c007892b04fa042c6f081ab1c2218b40598005017600443a481f5156e2acc5298d5f320e396c7aa8be7188a240c305930109f629ec5e541f59c221504c11860b113a4a1440a981a83a71a7c6ef80ae81171fe45c787f68037074c00281f50116006a0fac1d3000a673a00dcd3303a640d401080090166001400c8049001e25c446b90ed0036311ca918bce83a7008400281af0db504d683495ab11860ba4cdd835f0a361f12059c1d3034a02cc08a81fb07d20dcc0028c0917de312c0fa8c8d062a0edc59180190092003c0d7847f23c628bc5168a3112fe282c4ff80071e8a421cbe094f50042322409a8fe518ba2cec1ad8011008e4f7c64580d9029a3b9c10882dd3126504a0fdc8cb09520f1c0e941f5803201240028c4b034a042c010800918da003c23f81af03a602cc5f783b7022a07d460483e9000e2b9c0fd89290e8a38d4a4d8ff71a4507ee0858021001231b43168019009210ac43398c7129e07ec505908706a634a464480c5041e1f3c3e688c319be096440241fb8032012423f810b00420024636842b143a2b6c1fe8d0b17420a343f888130de6322c2f0930083eb042c36d802083a7006402480051896003c23f81af016606945f783b7022a) (ReplayFast.packedGroup 6 0x2dbc8438134816312a412888e5098a11fc2f482f9117a154c410881f04fa0974211890b0b92445c0588ae7125221cc43a87f10fde0ff4362ca1f13ae470c25dc6d70cae0c660a787a8816311fc410881f04ba27fc36a863d01620c6449440b18fe202c447e431995de264c574882104ba207c23f86d50dc6281455388150d8a060c9d4861f021615d471181d70ffa0edc25d829306311b5650d91c28d8b27fc361c81f1042195c1fe83ff0fe60a4c14a814f126a1ea427f8531135d17262548251098a11fc2a98821103e205413e825d026a1b0437d86e30c7a28143618def13fe421c1fe94f505160a4c3f88295063224a449a8aef09ca0fb44c985c9072a12da361c4a904a2131423f855304fa28b45738bb107de24a408590e711fa3c1c0d085470d591b0623f86c115ce24a43f887ef07fa3c6c36744598aa609443d684b3044212a435e827d04ba204c48b891508461bcc3268e1f0e920b4c22c84c508fe1b04573892910ce22ca360c9ff143618041fe46bf9192074a35ec22100c6205407846bb8442205c03146b98a7e3b2c0fb43a38dee1bec4a2439f8746074c1cf828a8a7726f4c6b43e5917e22f40848cc3017e43920a3c259028d0bfe12983e484871a8ca5a80150a76090a176cb9d05fe18ca08bd4b5022d05fe176817e895f24f425741cb9266072a2d8c0710b61005e288801685d341a4174438586fe0e122d1c75d0b451ad6470914a8c73239431c403780da00da358c6c511d91ab636287648d531b143a046a58d8a1cea0b8c6c502e11a7e36294cc8d2b1b14a64401d8d8a0072079c6c501e51a3e36287388b3b1b142ce459b8d8a166a2cbc6c50b2d167e362859e82df1b140b740118dde0042346c6e700211a2e375801082cb0594008416982d200420afc15f0021163e2c780108d131c84008467f8e4a0042330c7290021193e36f801082b7056c008416182c200420b3c1670021193639180108b13162400846418e4e004231dc763002118de3ad80108c6b1d64008462f8eae0042315c71f0021187638e80108c331c6c008460f8e3200422c9c593002118263b080108b0b161400845958b2a00422c6c58d002117d631a80108bd718bc00845e991c600422eec8eb002102b64738010804f009c05640bb8e1a02ea0bfc8e302fd098641d826080d70f5403545b7a6fe16da2b7c9490add176e49886ec8baf46044cb44af90d212ba2e6c0931f3106063ed818087430e848e8430b8616436a05bc06f016d072e1d681ca8b9701bc9d544ad895a18aa2e4c94f1b11040e35081028b5b13bc56b401791d2005a0e7c93f039d0ba6ad582e8870b0e147da4417928e105a2b0c0270ac111164a78444823318dc08c409bb2ce026a284c1c52885140e22b8508805700ac28140298052263a1a1c02b130d038e1a180e286f730d41bd45a788d2286215ec3410579168e3168b848ae30f0452544f390fa30ba156c2ad09e515ae180960e8abf22f4cd1455d8dea3e322adc947276515564748ec8807b055401e451191d2509a220c62d08810276155809c868f1cd451a4289868e0a22274c4e90a2115468f5816c89eb231c12e44c389de15720dbc1b709850e46463828a809f013c35e80f507210fdeb6b897a8723094c027839080ef013c03b43bb8dd200421c8c3bb294e01dcbf0876a86f3094ca538391129e151426083790d050bee378801080ef094c1dd8e4f00ee4de47de424f82120ab4ccd95d3023a52d412783f70aa20bec18188bf129e13d4408455182120f3c1c74279916a22c419281ae811b03b40464001800209e213fc00104fd0ee600083b88a9300043ef4491800212422a0c001169914de000897482ff00040bf452b80021b02294c0011f09015e00080568a1b000449c45098002350a040c0010101140600087d681bb000406e40b9800202e20eec00103b913ae000868889cf0004a4b44d7800262ca26ac001228d12ce000985a89630004af444a38002462a21dc0012bed0fc6000962287df000492a43ed800249621f5c00119650fa60008ac687c300044a143d9800254021e8c00129e10f36000894c878f0004aa343bd800241321d4c00120b90e960008a2886bf0004871435b800248ca19fc001207d0c26000904485f3000470742ed80023832171c00107dd0b7600083f0859b00044b6428b80022fda13ec001191d09760008b3284a300046294233800225ca110c0011941084600083ea83eb00041f641d3800230a20e6c00112d506be000896e835700046564183800231920bbc0010d8505460008c74826b0004608410b80022f6a078c0011931036614283e100a503460008c8f18ea0344343930518c903460008c8f195a31d4255896f1286036406840e3822236ea06cc00109521d24008863511ce1d143849259124a4c1463280d914de29cc6ab8adb0fc63e5c47c84c51822108c1ef40d980023b843228c9909f64762068c00118ea1c2443b930518ca034447c8adb15be29cc5488ee10eee32642fd883b1161034600092590956108cb11842b098a23a41ef40bb90620104bb88a8b0b461dda03dc16d01ca01ec0c18664811b198c333869d163901fe0008c8f195a30fca468bda8093011c91c402f80020ea461498ab18a500960008cad1942343c64c4023800232b46508c9917ee323c60884e719961a62010c0012a52)) (q (ReplayFast.packedGroup 6 0x1e4a0a4c1350bea0fcc13e822104ba0a4c14a87a9118a195c0ba80d5085e0f640a281490d160bec02b864109ca01cc2cc96b50bca151ca8a8cf90b92454a202c4050ffa05142ba82fa8d9712a413e86978e920be41f681a38672100a02dc8130442207c41087ad09661af405883f30c7e0fb40d1813500d6016c25dd4db29aa094ccc9811128aa367c260810e80b7094431f85530952091c19c83f304fa097411c810b00b611d62f4840280b71bd477d8a8b15121b6c02d44498c76182400a43998dea453477d423986720f1431982ed173a04247d2844880d7257c230811b27da0efc035891d03361a94038823927d62e74b3c4247867211dc23f94db0c6609441e08d8f2a220f8a0d1c3ed0952091c1cc88671042207c40a827d10261b4c0d186e912be1b2c145821b08ea2a5c87f805d030511d66ab83fd1cb2108c085891d0de61baa0d1c87510e6219c12e8a07141e355c54883fd080a247c2118425085e094432b895f0d961ea448e828b03461bcc3be808308e90e6612383ed0952204c36983990bea12a425d86f30d2e2a5c5378a070de31ba4377852b1c8e453c14590ff03051bbe3d6863f021613ac06986491cb21354376ccc105151a5e6af8d5712520ff44958696897709f4375810b21ee29bc6af8d57125224ac25d439984fa097437a86eb02164b2c5378a7914e6357c50887e912521ba472c842312560a2c48e8cc1065a0e62369c82104fa0974409848d091e1b8437a86eb02161b4c965899f21111b4e37a86d314fe470a370c47f04a2257c1df4531872a0ec4868810a877f17a448b89150c820912123c4a9077e11fc128895f07ea11dc14a82930fe60fb413e88130a56091c1e586eb21a21bcc18dc8bf1229091e23f825106e618fc410881504fa0974409810b09d6034cbf88a0d141e1b846e28d770dea2314324853113ce280c3d7828b048e0c6c1d8826c877f0a543f887f307da208440f827d10260efc211842504a2257c295891d0de61b84375810b1cb23bdc1458395065a29f2375ce470516020c2dcc6b903050efe1b983f304ba16e40a283d9143a287c7138a0b13ae1ba436b84ab0a5617d489483512fe20d5c372810b019a285c8a78343077e060c3f087b88b7312a42dc86e90a560d44bf88357072a042c0628561021213944a7838f04b2666c74146e984fa154c12891f1210e17be0858e47051516e613e8a071abe24a449585530dc21bcc37a891d0bd217d412280110d1617bc2dc863b2dae44dc00a46e1941e35dc50389fd0d9e43dc2fa810b1c8e453c14586df8106060a295c20f043614ac14546d381aa29cc505864b0f6644a2365c95f2741187e1d8810a8a63257c2f48e050c82245225dc5e907fa108c48b44038bea230a058c7ad0d7a12cc05888130442100c0a8895f123a387c1958735172e5cd20a6c8730fe21b4c78d814c8807054467788e5098a17a417c88bf117a12a4410881f04fa0974211890b08c204d429888730fe2053450f89d70975053620183fd029a21ea25dc7ef10ea21cc410881f097514c60a884a91042207c12e83ed172e25040c1828b0fc2086c36f8a1d14fe470c3708ae90cae053c30f87e907fa24a43b986cb05260a543d480850a6226ca30fc14f091a187a370c4030fe61b5a36fce2714161ee494383568c3f05341fd86e5133e26dc3fe8aa914160d441ab83b124dd02c63d684b302a21af440980b10c3e1b0e2f4864d123617ac3d686c303321b74362865f0dbe1a2c7af86e08dcf27fc1ec46e18d421a0c8d785450f3d1b7e25485ef0c765b5c00a866f236a0fba36ec68d2ad60042362d1151f02574434546c389520944262847f0bd2193448d84230bd6199c33186c30d1a00440a281bf2dae0fb4350866f02160f44a1b83b705151b0e2f491150b76486cabf868b2cae41e40c78f888c3f17a420040b18f5a12cc0a880b1098a11640a845c9826a0fac1ad859f92f60a2a22cc8e508030fb41fcc62d1ed502c613e84a90e92154c12882211042207c12e847f01622b9c494887310ea1fc43f786c506330ff42028995063102c6254825108fe09f43d684b304421af4410881f04ba204c4ff86db01620fe43f9840107fa108c22c44018de61b2c48d842308010fe6254825108fe09f43a4855304ba088440f88210db624a457480b1154e286c4ff83f30f5a12cc35e88130ffa1b3c14982950de61bec04286d71236195c272814f07f21ea42e486c30b9e445c0c1859f0c3d1b6e50d874910e621d43f784bb8da61bec25d40b181621eb42598903117a2a9c50d89ff0952094423f83f304fa1d242a982211042207c40a825d12522ba457789930db61ff436782930df61b5c37183f9140a172436181832752042c71181d7076e5d3236dc7ad096602c448289ff0952094423f82210d7a1fcc22c86cb080911662a9827d09521d24128847f13fe23240e9892915da2a441fe8425172e04d45b7810b06123be2058c55304a2088425487ad0d7a12cc410881f04fa0974409845911ca0be42f484c508fe02c448e86f31c3e1b6c4ff8a1b0da624a457789930d9e1fcc46486d12386074c0a7899f07fa109409a96a916de0a2c23d810a8da721cc43a87ef0da6053c0a6840e8db712a412884c508fe154c410827d04ba2a2c57383ef1252219c43988750fde2e5c367897b006a29fc14583091416) (ReplayFast.packedGroup 6 0x99c1f643498bea1a3219ac2532add089e175822681b30cb406c958c85d70fb4124c24904a629940888db0844f00d4409804d044e03c4962813502a221f41f682978aa6094413e8297098a128c71e429788fe47c4723810a844f25ec1f6420392560efc1f0412b8bba0c3448b864128e9013601a80f11026013409581ab0d76080c3e18227040a08041f6981303b6367a113c16d1e661f041f68a65129e089c46186b102c9089e0b68a65021e253c0478e831186196c35884490cf9080e09581ab0d76013401a80f1102609d45de87c328ee3ccc6f1963721aa089c10182eb052e2992101c7c330de080c6cf807302b21072175d3e304f20a5e04781630972107213cd6d704f25362113d7a5196a3e541a441a585d60a5a095c04d102604ac2289345051205b44728f6b07d904ae0268221006a03c413e8813098a04ac10f827500c60f344ed81830c16089c3a4833501020d5c27d83fb09020a2c0d28a51086d069640c881b02fe1fcc0d24481806a204c026812b066a22fc24743fb806a03c44098221009a04ac10f89db00c60d5c27d83cd098a089c19a8081117e09f41fd84810516123e4a083ee890309f413a81830c1610de0c3810b0e2a446a1fdc57b0e9229445278a1b02fe357c36b83fb12510d5e3e080f0834b097450d81a502fd0cd6078891b25160912113c5eb0bd2246c12285230cce1b742c495b90d7d04ae262804d006a03c44098187021609f432687491c3e56ac09a86f30442097410f82752f4a018c1e689db03060a2c87d860b07621f9c5468a8b151e2a245058a1b154e3d146af90ad12523a24247812a830f0fb41e58f0721ce07641a241158c5a437a026c04d0216089c0d5803501e2088440981150c7223941198bbd28ea1f049a2865130bd045608a81350aa6094413e825d098a10940c386f30c9a1d243604187822a204c0c38915123608cc7d391cd10d62de20c3c5e9030e0fb20d2c2950109061e3508b791e0e439c084863101be151c7dc84d30d59045607595ab16f1013611381ab006a03c44098115009a04d4ad5848104664b148e68bbd045a595c88b87c12aca146c19a82e302fb021c532404d84a209f411381ab0aa60694262804d02fa0d5c819417d844e06ac0d284c5044200d4078817d030e094413e81d70aa609742d48436809b0694262803501e2089c0d5817d030e094413e81d7022a154c12e8813145e28cc5058a91009a10dc13a830928090d5e1fc843a809b23941d6862d009a230a0d2c221006a03c411381ab02fa061c031825104fa154c4098bb108fe10945168a2b13fe357c31683fd177a1fc43e08de31252146c2cc8540830f094413e8887046618e42628bb114662a444528275030505f611381ab04a200d413e88130de6061c09a817d00c608cc4ed83a9122a131417c81a5176105f61288035044e061c09a83ad0b6a09f40eb81ab0aa603c412e8813110e10dc0be871b05865284a06417d84a21bcc13e817d0df617a448d8357177a51d21abc135098a2ec423f86e71459061e2da86f303560944078827d1026140c262847f090208cc392835702fa061c8d64357910e09741ab82c50e35120600291170a46373ccb1435784a211fc078825d110e1c9438d8e2305724d9a113c03501e209f4110825d102623bc35d8825104606bc11386f311e61be4387863d06ae148424081348a43045438a825104fa17ac2a983ad0b5e0314333852103061b64393d27906a11b660eb8a0f1bde2a445169185039640cc243876e8b5f09441d6827d11920d4c0e98def145a3824262840f8bba3daa1abc0f1021637ec47781af177a1f0cb9a82d100e603a45bc42278442208c41286bb0aa6094401a80f10c7e09f412e8813081e16bc09a83f11f2e2b6c505872705162ef43e18cb50f82083c11381750a360d5c05489b50db11c9e1ad92791c0116be47781af0901103e47781af0442208c41286bb0aa600d4078827d102616bc240840e8e4b0454128802f076e2b14145448184ea4b14240440f84a2075c12e813507e20eb478a8c391cf61d3c3a68487019e103a2d7c1151bf60c22240c7c3177a120221cc5eb1ed510de21b84390e3516a640985a10b5e16d42d4882303562394a3a891b0c9a1d243be8723a3ce1b3a390c2f933610fe647283f8890308d45a341a7890214fc0d3471f82d2108238ec81b103218f238dc05f155e20e238cc19b2cf11c5634284eb24620c22386c5750d191c162498419023e581c26d8fe916e11bc6cd59681097102c634290e48137023c25c809a80b7115c5cc8ad32dfa0dac1b783c327f100d63d684b300b602c431f82210d7a09f4378803509d61a1c0c187038d720fb201ac27d0dea12a43a484c5104209743818a6f1ace357c4fe8a8b0d9e1b441f687ef0af20514568855304a224a424380348e071bd426287ad0aba191c322818309f60fb429f80c511ca1ae408580d3026a115c71f809f27f201447e482bc8de31eb4259805b098a1b8647286d28db70d045d2849d04b60b741c546d387da17d47b546cb8dd60fb2202c95f2ca10f6631f827d09d61a1c95e8182829318fc13e810b0a5203e4763405b8f5a02c411084a90d7a12cc410881f04fa204c02d874505f21d243a7874d0bea1b2c09a86e10292389c5398a0b0de20fb20a4c1350bea088412e8a1d155205241fe8405085e))) (q (q (ReplayFast.packedGroup 6 0x99401a93910966204c0ce426587da18fc0e1803512d2204c132815514ca126c0f281111c7a1e9c6c78fb91c6a188423c929484cb070c01a881309660d940f281ed036e5b5c132429f806a186c4b48813040f21f4458419d833a1f0c3c196fe838700d41f68813038612cc4b494b509320c9410391911239081e12286212ad1070e1f68813006a25a487982f303ca070c6c78fb91b6611e43e140b5806a25a41f688130682124c05a85dd040e134c468841902c20a7c039832b053a15f400a85f50bee17c4346429f89260d042ee82070832134c4b480710c420a7c15780151fd218d42c283930f4219b434642078bba124c1a0896928ee1884103842102ce18bc2fa82fd0d1a0c042c28014816b204c20283ed096600d415b80b486030c9418088b685fb51dc3108493068225a408f8393099a39d433887a6856f51dc310956928ee18844b482b70f4e079426884fc856f51dc4b48de5099627440e190f2840f51dc3108969040e0a7e19282fd116d081e22682af296a081c3d384cd023d02d601a83ed1026101425980b5026a124c1a0896902160adc26f84db03d607941ca83c90516148434f841d053e0a941cb8073008e5e4c0c14521892625a426f81e503d613f4459809306823acc17e8393083a140e00e95ae89fb25a4b16857c856f00d41f68813080a12cc05a832d065613f415b83250926140c00a8159083a12e43e145038c36513cb4a42b7816a04d4085832d05160ec4192832b09260d044b480730c425e4c0c1804709fa0e5c20e869f037e0ada1cbc0732f26042c25c82071f361f1c1c98151017213ec07c839689fb08dc3e140b589260d044b483c10896337457a84dd09b60dac11a822d03ca0c941578ba3083a177400e80b489a717740b38637098f106c460868a891f1874511448d82c6071a240c1512e1e192a21bc6851dbe02e220fc15b07750bbe3a8876e844f0fbc2544203816e445a0f0c27d04a2154c77d414d8d9a4a8c2b340cd8d9e479c3bd404d84fa1a1c128855307e20d6c7cb91531c022b6c06a80cd14e6465c0144035895200d40788813029a04d40f098a3009907860a6813506720fb2026c035029a04d440980f1315200d4110804d02a2053409a8203098a0bbc40980f1034e09f412e82270d76018c1e689db0356206c40c8721336217a41ae8a8b15ce3bd45a48929030621ec0ba81e086bb17a412e8a1b0c0205fa162cef50305089e01a8221009a05440a681350406131440980f1034e089c16287c11bc666c4ccd8f810d620acc1ae83a90a7e130c71b82790c7605941dd43a9a7c6605c088857086bb378c3e081af2fba5ccc2619970858b03c440987c109f6221c177827d04ba23bc3908de3336217a43228a6f14e627f48e181410e360b141f68a65022215c4128847f0fd10bbe078827d10261bcc38486f5035617a4b2b891b06ba1f0c11699b08407053409a804d02a209f440982030de61c2451181aa840700d40a680f110261f0427d81350f8608b419d804d034e05443228a6f336200d4078814d026a204c17787c3045a5e343e0820307e601340a8822104fa23942ee81ab0e92209420f83a900e5069e0a8827d09d61a1c0d38182883f27f436883ed028a07cc6f184a308a90ea637a84fb04ba146428f80a903061a1c3228a6f1ace29cc4fe8a8b1f66236c368877b139e2c3a1abc33b11ca115c51186f10f06064435242ef829a04d419d8813006a03c402686bb0356239422b9927144608cc46199b11656273438c414d844e013401a80f11026053426282ef0d7606ac1d486e1069a23943e187c1164215942e389110d4a01b40c88237040a107a177c813006a03c40a684c504060d34113828b009a054413e8de307da29941a084a30a6204447dc999b0f86500c461820f035617741ab870907e23802161c2fb0d1616f430942bfb0c2177400a8d9f1e3e1c7a159cdd11c6a18ec532420392560f847f78552829b089c145803501e201340a88813029a24ac1e683e10aa6080c8e687c1041e159413e835707d905361a68227006a03c4026815104fa088412e881307da0acc0a686f30e1216d437a870b035617d438d85e91236245444391c5092208cc122851905dd0536113804d029a17d401a80f10442204c15f86bb077a17a43e0843711850afe2fa80f107da0acc145815104fa09744438a6507b2044431d8e350cfa1a0c294894f0d5614bc7d0818304a20d6c23f842522a6035406682bf0e363e5c70087dd15be00a43f984fd13590afe07888130b4214943e0414d844200d4078804d044e0fb4159815104fa1d240a6814114fe286c5398a8b25962eb42dc810a85670d3415982bf05862094162881b0356018c8e68a65046e0d3c0888205028e3ee40ed839508ee528c12843bf925215e443d414d84ba088413e8749077e0944113804d07da0a2c01a80f102a2204c3e1820f06ae12040d586bb0862001c7948a65029a2b9c56d8ad5034224a450589fd091a44a44cf86ce89031f041f685650902257c21b4481b3620fec2638146886f0fb4460894f09de631cc1087d10ad602441c394d287f766c44618ecb0cee3ee21abc8bd117e27748c785312ec6042a113c03501e201340a8827d0442097440992c5026a089c35d83cd03561f041ab82510466159447282f90bd2131437a83bf884a1b021abc03501e2) (ReplayFast.packedGroup 6 0x944262999b021e66c41db93df09ca13e42f489ed13e615d467b8aa713961ff438e8123052a13c213dcfb904f504760c1828b0eba18fc70d82b90f8e5ae41078235333604d408e8683021602e407c804705a30ec4069917e85731cc470d86f300c6060c3f385cf0c7e097427d852505ce139408e9403021602e49bf84c50c8a29d453c8a55142246fc29a8a47113e04d419c823528fd0a0e01f8035032a0fb42a380932ade3b2c1c28dc2832b00fc03186bd07da00d44098195050614fc0c1852f0c7e38f42a287c30f820a2c4a7820f09f61f9c54d810b017246fc0d48a590ee227bc06993df026a0f0412841a9abb206a2141c03f304106a6bea838c832b00fc01a83ed0d7a3cd40ca87d529823b348da8dc2832b204c29f80630a5e060c4bd854505161f9c3e084fb12f60a2c3e782f3074e4cfc12c95d32a4a2334085415b8bba1a320a6c5dd02d21a2a04bc8bd157500fe04b84b30572056c115999b033a025c25982b902b601c4409803507da06240a6803f0f8216b46b7403f8572204c01a83ed033a062404794b5102600d41f6819d029a025c25982b90312056c036978d046208ac0d58195011e12e41af80910f823e0401f8151051604d41ad820f03520af434696c9098906a6409803507da06740a6809709660ae40c4815b2f1a08c412881ab032a023c25c80910f823e04254828b026a0d6c1078361098a1ac423f8d290776281c0a28d5729e900fe0488f33129e00fc46181a902c63a0c1dd83b90d62128c1c6416382ca058c35841a98c6e06fc17981a90d61056e4098097096600d41f6819d057206241688329029a056c46082830f9666bc1b2c75f0cd61e8a141c813012e12cc1d387d082b7204c01a83ed033a025c25982b9031202440ca808f09720b443e08f81029a0a0c65f87d11d960d3c7aa83610d6218dc1dd815b338a05921b0c49f083a06fc0dd8682850702447c087cb09de253c4618361093e0a0c20e43618d6218dc1dd815b1ebe06f41c94329902600d41f6819d012e12cc15c81890c4201cc0ef82d1114e188c0a687c105a704443af82e70d0616b43d242d18312023c4bd832f116622d431186210f3a1f041738d6e83135b5c4bd8189002a186cce088b48573025c79584b2850706ec1c94195812e12cc40981950f85081eb6b87cd03122bec9414195902600d41f6819d012e12cc0a68207032a05546f18a650ebe1f0408882830a4a0b9c6d7428388e240bc28c84a32e2e51a2103c8bd117e1f046f18a6502221d7c6b786830b5a11c481784a306c20e320cacbbd0f860b5c435855682eb0054b6b91b4812f00d4409809702a22c041f688bd0385025e0a68813006a257448e842307da06741b9809705ae119c16991cd026a03c401e828b074a17b41418285079e014a01ec35b1de200f40c140978c7e204c0a6803512ba0c6c0ce891d040e0fb4254842311de094416886230c42060c0399475222e05d40c781950332131409a847f06520ae4145835b1de203c48e687c1069e025a15cc135110e0ae47de945512f50ae60c1863f04ba0e5415c4329826a12a4128847f0c4201cc0ba8623030618fc477888704ba0ca41b2838f072a0df415cc3cf021602e4069926d22a6281c50785b51aae35dc1fe86490572142c38d437d80aa0b74353813a86cb04d41d2825306fa0d3c09e91cd0216004c078432987260e3412d825305ba005402a813b0f16071a168c813006a257445d8813006a06744ae814d123a081c1f682d10646005412994b502221e9ca6a81df335e0d0423542d1902600d40ce895d2fb9081e30d8206829b06741f680351026053430d839712ba1cb430e8e1b0e621ccc43e836509e622dc078818306520b4c168828b02a2024ca5a90050a8e40c42ce999b09820bdc341810b26d20e04009837102690e5e01a814d0c3606741f6881309660d96049887d12f622d4348832e86030f14bc4429fae361f0a0a6c035029a1d7c53283ec829b0a7c1f6803510260534259861d0e620bf62cd82ef9c362574078815509ae14b40c8894f05fa0bbc00a96d7063e22ca17ec8bd3336245c12c82d72b510bbe08881550306054437995d31ade1a0c21b810b0f2a14bc3228a7514aa0adc145832911750ade3f091be8323007c2a2999b09f1053614f83ed006a204c0a68e1b02aa1f04bd28e351c6d05361f68a6507da04440d0829f006a204c0ce82b704ca06ac37982510442097417e817503be064420981c7139e11dc25184c509520d7c2158dc911fa2b6c56e8ad514e62aac6af8d57090224a41ff814d05dd0bf615b82650f061aa215bc07100da392c53281111ade1a0c3cb87950d46151445d8e3705a21f2214fc3ed006a1cb4397872b1c96070e34d8d6f14c906761f68035102606740a881c30e5e1cac3968e4b0d3635bc87941c3902600d415b819d02a2070c01a89690d361e920cec1c3006a25a41f68813033a0a7c48e81ab05fa1e9c3d281130c42186c3428135186a137c26e832b064a0e541e58073002a042c05a84c502224c840ad81c685fb204c01a82b783ca43ca14fc19d038600d415b829f03ca1e6cb6b810c853f00d415b8e1b06560fb40ce896909be0a7c61a42b7833a18fc0e1803512d20fb440984b3053e43cc61a81e512a213741e081e512d205540888e351f7238dc23c87c884cb18643158072833b)) (q (ReplayFast.packedGroup 6 0x231c113800511c22dda002c251000a089c70f846700de018cad596a9051603c4329864d044212a42ec847f28061312037c09b044e0ce400d80050de61cb43268e1f08ce56ac0788b6f2d520a2c13e82510216075c2548749172e042c13e81830612011c3f0877b151a389c4e38127018a3cba002c2e900de089c128810b000a023488b834704a2089c037810b000a0234110805302fa03c422b84c5222e018c19c82510c5a2e3434d865f1ae20d8c17285b724362414254824b0dba11fc2ec828a82fb445c22b906910ae148c54e8666811b02340788063095208843168b8d0d3603b432f84fb1cd20a2c252959f044a02de1728072811b12a44ed8063003641a4b94917d0516060c3f38ee3156e25fc9ef820f0b4e36fc5118194800b01bc113895d000a445c34d80b6800b390c45e895d06723ac4002885519e6214c076856906de539c51b406f85d209f4128809b021601bc046806f00c6006c1138251095208cc4ed8005123203c447282f90102131472d92b515d20a2c71382e0811b115c2548085898a108c03189db1c4628ac6af8e5b0e9213f2037cb97044212a413e82510216075c12e809b03060c24037842308ae445c26285a110a611fc7118a2d145628cc4ff8d5f15222ef48c280f10d861d2436a892907a221d41fe814f0ede0a4431e406f80de03c411383390c5a021442a8cf301da02341b7836b003e28f2042c2270612060c11084a904fa094408581d70036097404d8a23123613142f482f908fe05f406282b70516011c3f08127138a27244e189c7153227fc50d89a51abe28bc546892908f646dc8c283190f6a1fd414a84ff01090ade19c825f07860e220bec309030612a4085801b0672539ccb1836f051613ec10780470fc21ef454b8a9f1542357c6a289ef12520adc364827080df089c426806f01da5592037c06f109a658c19e851b02fa5592174c62d159501be42695ab2cae0ba448d806f00e20d9c7cd42f586720894125409b918e09441ed809b05ea0a2c1db810b23d203ac5b786b705ae445c70f8eb485eb0e541ed809b094a387c19c862d05ea03b41a3807285eb0dac333851d222d026e1ed83390c5a026c2f488c2813718b41ed825106720e541fa80ed01d6042c02983b70516129470f82f511ca115cb37903d06d25dbc265900301360072252c4672d510bd612883db07ea03ac08583b705160ce41ca82f50713132ca6a83a50716664ca2a84c085eb09441ed83f501d6042c1db828b072a35c4a6a828b0672044417a83a507150bd61c495390949092e125941f071e0a040e082f509490fd63168339072a53b41b582d708ae445c2348e1f16f2198c333810b0a2e0edc1458b731ba6043c964816f1d050f6e01783db073f0e7c65b8250863f07b4359836c85fb1f04bd285231c3e4542177c3f509890a1e0398e1f0cc6066448d42778fda006c12e87f704ee1fe209fcf352a6503660a887ed01e2006c0aa84d7027e0a2c1d28e470216014c05c864514ea33ec3dd820f01b20a1c1288395078604d42128806827f135c0c181510fda03c400d825f00ea015454f8d770c96191406286850172490c0848251027e39741e28134853f1fb414f83ed0c3a1cb470d88550e620bf43f6829f07da386c42a872d0e6218744ae88bb116221f42cd831f296a0bba17ec7850c360bf214fc72d1c362154398895d0f820a7c6d184c30f0a1e5445e867a8a270bdc2518a9a89fb19342f485eb0ece1d14346868b09e208cc23082450b76199c08a91ae89f3144cc3d44f38e2e1b9454144f18bd2245448c82db0d1a1a2c68496ac8853164c346400f898a088400d87f704ba022c007842907fd138e5d1844b083a1a7c2ee44d18dfe44fcc8844cbb376522407244818bba112c1be85d32c6e00540b38f2088e305842388e6f02d111c60568595101110de151954f2c6e193ca2e44218d4e14442e9999b0719104e353838c85731a9ca5a999b0572138a202c5d3015a144440485930b2a1634b1b801528ee00621dcc8710bbd0df6440837c872f02b440485550b1a01ca1c6d4b526210e162ca801087031714313437d8b2620221b0c07302c21a2a194c5930c6a1a32173d4c701d2155a168c44d089e531a15cc6a722f10a6e957821d1d410a0e2c6868c84c71bcc346403fa2fa22f457e401b902600d41f6803f0d7a1aec0d5801b02a2098c396891b0b4618b410695b91eaa471488995c484c722f44728195898a12a439680630b461a6c5c68d6f002a197c31880c504b6148c5cd8251032a04d4212820d05160eac89791e2841b25ec79a8e3c832b0394a8191710536531a08ec61d0bd20d2200dc3ed032a151c65f803507da06542a3801b0c2e1a8c93d81092995006e1458221006a0fb401f86bd0d7606ac0ca85470eba024c048863f00c620644098183050612a44ed811d057213ec00d8135041a03e4084810b008e07bc06980b904c508363ae827a8037006c13d41ef876e0ec412899d10269006e14581830212042c023863f017203e427d833933a2288c12883b700364f141c081ef06de031413141ef8672445ca49851901e70834087401b876e0ce4023810901f213ec116823507f655bc08785e90702146413180f303de01cc88b801a8573060c145863f00c6097440987c7041e09ec07c81090216011c05c82d1026a0ce4ce88a23045a) (q (ReplayFast.packedGroup 6 0x3d54ccd8259173a042c1148423222e11a4398967916e60a2c765831503de011c29794f9096d08a6ccd891b1c361ccc1148e9e82e3082c44194b5002a0e340f18107333605c40e3420b901609541ac8b1533761f5446191d503c60d920acc08511c2212c59a8e1b07da3d54ccd825920561f443e783810cea19ac29c81df0f45049e470861d0bea049c3178289207a1a2c2ca815f166904de04288c7029a0fb407bc8e1000a0d0404c81590416174c2888017296a666c20d813728ea116c07b82550309026624e84a31102151c04c902a829b238419d8457050e41d40a6999b055664620acc34111c22cd45988fdf083610640ac815d10060aa400a82b78a861f32156c8c1070a253a144c8e10c3a049c2c69656850f238422b83de8417220c44081a9002a2a6c16e81111d01016e1a0845700b64a34bb741c38c6e00520a6d0750a96666c27b82ab0abd02160428115918e0882042c045010a04541d7850d10d2231c1f782510036060c262813308fe0a2c3f38ee3156a2acc55f89ff154e357c4c987f91cb6478c1488295026a0ce423a8753001d04ce4bd8e3d06060cd208ac085000a14041d788c704a2006c0c184a9098a054426a80f113b639a43da828b152e2a7c6af8aa51aee0fbc72d93990aea391c05c8ee10d8e17a40934085800a239446381830952018c04281150266070c3f3828b029a0d0435f41c3826a088425489db02a2018c00d825104ba14341f783413362053408e81f904b20a2c23b835b1dc62adc55a8abf14162a9c4c9912726aa1fdc3fc8497051a33ac821411db36238f412c811d1f710536bab99b082672394002833b2e2e66c2042c8c7095200140a880630306088400d82510a0213540788e690516021409a88890216391c1f741278c5e18741a44085918e088403180f10952276c00d8501000a054426a87b5152e2a9468b828d1d0e2a7c6bb8d5f04a239a4145850d010a2e6423b892907de1b1c15680b90c890456472862f0c3a17d408a868b080e0584a3e4115ac36239430e85f5022a4d14345840d1185026e319805a810b0cec22b88e5000a18bc30e85f5091e1a3434585bf0136217c2d882d92dfa0da43538084823b0e2c08482dc822b23946df890f02c2131a04dc2b7091d02164728f8f08ae4d14002808502661e8c2e286270bca0472042d3692cf201be2fa814c800b00142a9850d0c5a070c1f64005822a09d446384a900de09f40028115010a3694119809b098a049c3a4884311c212a409a825110ee47342e48809041e43bc1134127813601bc08a80851b4a049c119409b80de021408a82871b4902164638289098a12a4002813504a20454037808501360e541f683ab326e0a2a04dc27d0e9211fc09a84250136082c5de91cd041e378c312822788fe10941a894a3140e0c1c6af85fd1169082e4ed892915d2282c393409b84fa1d2423f842510b2213470f806313b624a45748ae715da2bbc50589ff1522264c1a9820b018a2de41134085918e12a4037827d000a04d412881150bd2193404d81270d4208cc0858919075a0212144c06f022a18e4143c233022a21347998bbd11ca51d4c30891b051266c2093c84d0f8247345de85e90c9a17ac48d986d05ae049c0c782870bc221dc345866f162a1f4a113c27d0216075c12e81830612089c0eb88a5074612fa105c14f2bd904be1919764822b01143168459022a01bc00288c704a204d407884c504fa11fc105874906ce2ba45778a0b1326421c5d8828b021604bc1f643679252219c02e420b822a1a7422c864d01360fbc9a4894f0b2a13e208ac62d008a116408a88c7041603c2170c3ab04ff0eb42f7420b83060014037827d07da131409a825104162ba45778a0b1326421c5d885ee841700140378251098a09f41f6874908fe04d449488670416006c72e859e84171314470827f06ce0a2c12d8f0104163c1c085427f91c2094c1b3420ba38a082c461411588b20014037863f11de17a4326827f0e8a045418488c702160974128813501e2131413e83ad03ae10945d88a2f1466282c5488e8906a208741704367898256e208ac64d0bd22de408a921b0db90bde8b083ec85cb153c2a687b485c31dec8db84f284ff09fc345868d0d4246bc90d996284ab162c404420d8b1a0044101c47102ce195209fc203166a066435a406f87da01bc06fc62d038501be1f6806f0e5a1a6c316865f198613bc4a78d6f05ee00545c680df04aa4cfcadb406f971a1cb434d862d0cbe0fb46b78005248e0b848be863100de253c3d19349296a1d7412d820d05ba0e3c1c58679027d0b865c683ed0d3618b46b79247000a1cb432f84fb018a0fe417082e50e8a231c12884a900c604d4078810b098a0eb4212847f06a628345038def19f6357c5168929096e223c44887b485cb104433d42e1800a0fb45c6869b0c5a35bc92383f90e5a197c27d80c500de14043d18745118e09442548063026a03c408584c5075a109423f8353141a281c6f78cfb1abe28b449484b7111e1ed203bc3cf00ed0ade0b08dbe84ff17ac90e868c849766942cb42039f6e170a093c5eb0332063c0938666800b0014286800504fe154c495869b04060eca113c5ff0e8e1dfa0cac3c3243d026e2f5809b0cc505f68188b66824f004488a868a813717a42f586dd0d8a197a046d6351f7101be2e084ac800b) (ReplayFast.packedGroup 6 0x29944a7863b022236ba01ac03d000a231c13e84a902a200d4275868703061ae41f74035807a231c13e800502a200d437a84a90e9203c4128855307da033409a80d99db21b2c08540cd807a09f425487490aa6001419c805b0216391c5ce823904b2674a02dc27d02a21bd412881d7073207847c980cd018a2a2c27d84d70aea286c0c8853f0da23b2c0a2999b030900d600288c702a200e401e80350bea0f6201ac5e9118e03c401c803d000a00d40a884a904a20fbc2fa805b026a03644e28a2d01ce453c72386d303060a2c72e84c481cf04d42fa827d04a2042c0a48bb108921b6c26240d981e2054454c8d671bde021408580d31cb21924044c28b1982135a042d2bd1c8e060c03a828a80b717d42f48f5480af05dc33d404591c219041414039807a015c119953b01ce03645738a1b15d2282c4bf8a73118e016c09a80f1000a0544031803d04fa094402b8045010a1bd42ae92cb0d9e060c085857500ee00e42a4828b062a232410d908703a609b426281f704820222042c0d915d2282c463805b01e200140a8803d00ae08cc042813504a20114262847f0dd20fb206cc8c700b604d402b80d901e2018c128803d046601142a9800501ce24a472d8477087613140a8827d010a1bd476c810b1c8e04241458fb9010607dc0c140e780b6015c46380f1007a094411980450aa60014073803d118e09f4022874904a2015c119847f010a1312073c27d0e9217d40a883ef010a04d426291f10216391c8a781710305016e06c88c701e200140a8803d04fa015c11980451c8a016c379874901ce2ba45768a73152215740f081830216053401c823907d9039e01e88c704fa0114119805700b61d2403182511cb6053426240d9918e03c406c80e7026a04ae12883ed06b609fa073c045118e04d449088c700c6011443788671246231c128803d0aa6011446481d3000a054413e80e70dea3b640858e4705161b7c093c53f1d9a07da073c005118e0544031803d04fa094412e80570466154c04285f5098a47c4374810b1416453c4a5818281b3015c463804510ce238446481d31eaa025eccd82590f9d021622386610c8251d4835405b9c8a1984320911720d5015e01e8045118e276c00d806304fa09442a9805700b62bac7a2809701020fb4099828b062a4d5c042889a812f006c03182511dc60a2c09983ec80b7015c01e8045118e276c00d806304fa09441198553000a0fb4099828b062a016c44b935711360204042c1830bf61ae40f4805103ce253a02dc15104fa2af455f8a911326021426288e5061a016c1a086f30e9207a4162408584fa396c8f182f90e92025a02bc03d008a231c11089db003600140a8806304fa09442a980f11d22060c0428ae915ce2bac5768aef1c4e2a9c7a28a9113261fdcbd785750516015c040853f007233142758cc104a2042c0eb802f087612f4aba88930e8a1d24131878080af5ebc1458aa70fee15d43fc815104fa3a440c187b50f6e0c4c242889509f614140fe85d1032200e470980a909d6015c1a1874f03a902164638063000a0544110803d0aa609f402289db01e23a440c1825107da0214262847f1cb60be43a485f5229e042c8f88097834604d2042c8c7007a09f403180450442154c4ed83ed000a05440788e91030609441f988e50682330414580e7010a1764201405b861a04ac3308dbe807b016c12580d9118e016c110829f000a05441f6837312ba4b8426281550172093c7238135051600f4078884d0f82378c04b823c81b3231c14384c500b6088414f800502a20fb44ae80d9069a08a40aa812701e221348e687c1040e247416b82d303be11aa093c155030609442128373007a142c1458e47024d03661438289118e1314110801b000a0544128825d07da016c4438767026a082c72180f1032a0a2c0aa823901b2060c26a810b0e021bf43f08075153e2a846a2809514d6195c4ca829104320c3c1634289918e016c110829f12ba18bc2fa84f0807b0944212803c850f4b8402d42558682144a127c6a71c8618cc1e283e48497238441e8877101625749d6848326b508f634280b932ea0e3426194e084533e9c5c9420bb27a0a3a0f7c1670c6e1a2a02dc05b02aa0fb20f4c53f1d9666c20ddc3ed033f067c0dd8883296906ee0cf823d2d1d067e29f8ecd236a666ca5a8cd680ef09441d683eb06b6042c03b828a82b333041f741378bea335a07bd9931e6900ee29f9859296a00ea073c3af118e094411080f1095e0a2a04dc8c700350216002847708760cec04d405b810a016c00298f3000a03dca8380e681ef210c470880f006e4d7c70d99b1081646aa073c8430f81016e00288c70952094404280e708ee10ec23f84c50682401c70d805b01ed039e46380f1000a054426a818304a2021409b84c501ce04d4212815902e3131409a84252d8e0a2a0acc1590172093c1f64159826a0fb412781278216034c1d68a7681cf04dc04288e1000a049c0ac86850172039c0cf911708d2119c39881bb041605c444184a1022e08e20ddc75d1102161c30a9004833f049c47089171236386c3988787033e230cccd801f2ae20a84125419f91820f72073c12710962cd470d8469251a039c0f4819f03de01546e8813b03761a54ad741ef997245e4cdd4159918e00140a884d50a02018c0c18251010a2384286815907da))))) (q (q (q (ReplayFast.packedGroup 6 0x500c3fc835105de24a203ec06b01b20fb203cc8c7026a015c14580f100d615240098e5f0306006c0dd804500d700144af83ed00f2118408d83c100d62c144268235123a1e0c3aa406b800a0fb403c83c10672050424d96d7021a03cc0354079800a0fb446380c300f2061c05f815101e20fb403c88c7018609f409a86eb0dea039a03cc8c7000a042c03c80f1043e231c085807901ce03c409a805705160ec4061827d02a25d8c10791cc80f3231c00281b702a233bc03c88e5098901e64638135000a01e400d8057051606dc0a88cef032a29c45508a1113de2a7c6a28a9713fa2a945cb81830952030c17c80e7043609f4110888704ba12ac8e1808300fa21cc04541b7918e04d402b828b04360ec4061827d2ec6039a061c8c7026a001403c822107da015c14580c302aa0a7c0a88055030659fc921810b002603c457e91cd14ca22f41a789dd22d5044e24c837f03b252d4341410d800a11840a08113093252d408640c3800a33bc39689610d36030c679890903d639043d594b5115e0742061c72d000a33bc45e869b25ae59fc0618961123a2e6c232836d2a964b9426681b70689029605284de832b1f845cb818282b3280c91c4141800a0f0408d846112be015c1f184db06564faa079c00508c2257c1eb9077169d01ae00283c102360ce402b814100d502fe426800512be015c53291cd0f82126c08885651f7222f445f823708f23e84036906d0a5102c634284eb0162330c08483cb017e463a041c3b1008e10b491c8a011406291444f860521e1015e0418057000a0fb4213813281070bac0024057918e03c40028063010609f402b83ed09520f3408d84271982276c107801b0a0202bc0c14083918e03c400283ed084e330406c8e470106006c280818302a2042c444813481c7079424d84e0810753bc002403f8d3600fa02bc045118e12a402b813307dd015e46384a9008a276c11083cd04fa018c078805702a23a440ac818280af231c078804504be12a411089db00360f3413e8063000a18b41f783a507923304723802d06f2060c2808053015e3af41078ab7156a0a047138aa7064e0c843da87f7056213ec2ba8191129e03ca022c3cd118e09f400288ef11c2082c02287ad07da07ec04180570796038c2584057808a0fb41e688c7041609f4041815110862384254810b03be17d424885450b2a0654ac585150892015a0efc8c7026a018c3a486f503fa4b2c0c18d67151643ea041c8c7095207ec42188e100c60014316846d03c2077c8e29349021608dcb898749129e01b423185751ea25dbc22086f303061c8c87d40458416231c09a83ed0412231c0a8828b01e2086c2a488e104fa001402283cb02124ddc071818309aa0154343808321fe1bcc37a8a9f0bea35dc4ee8649231e0314ad282ac81c707dc0718126808b231c0a8821b0fda0f34254827d00c6097408584eb1cbe034c1d887752ec63bdc8818829105601145068a07141e284438588c50c7a131467d8f451abe35dc5488a4714b61ee428285330b02089c3a7874d0ed2467c44c4227844e24a443d86030bc5089e4468ed1077108261f6820b11c20f344638135000a18b42368051118656e42a2822704121f444ee8745070e09ea113c5450d3a0d1c321862920810826145810b076203c410d854904fa018c0c183090c16011c3e8824104e227b44f98a991bde2a443dc835504121dda105c005084e0fb20eac6af0ae505f61e0833902fa0752103c8e12bf5077e326800503be46ac12285230b1a66ca0fec84311c2474c3e097511102147c28a8b210b2e203a0fdc8e1000a11442498fdf337907c65a5858303cf30d40d441e1908600148d295c50a46253c12293490aa246aa0efc84311c20bf4002417d82fa30d455841d587820ce40be8c3503e25764a5d417da7f266940be923a812f666c04b80e381c665920dcc00509263a6a04ec7cb04f50116002849315a20d048038e9b05520274470816702c217d400a8b3500e620242fb8044834717d422484290d16059c00a41958bea165483040cdaabe230c2a281fa807f001457e88bd12c21cb401f865f0b96148c0664171800a25849f6811b078212d4ce8923b03d659e20a6c1ed09690526002896108c2046c1e08235069607ac11d4141828e48ea09fc69b171a18b4396800533a2046c07681b93191036634d862d1ade2e3439680050576168c61a801504b60f8c34980d9068e35345cd8fb72501036600285a3186a1a6c3168d6f002a096c34983e30e5a197c5c6896102e604fc940831b072503366df8b9a807b168c34d862d1e7a2d0a01cc5bb0b2d00d678e87b6800b001401e8553007200d40a483ed019a231c128815101b203c48e6995316421ffa06cc135095209f43a486f501b1033601c8035007a0014463827d02a203343438140819b0fb419c8039006a20f40669349074e4a4a066c149118e03341f64141a60a060a01ac039007a001401a884d118e069c463803d04fa00140a881490dea154c254874904a200e401a884d07da050409a8ed9021647343e0820f09f619146b38a8b0eee17ec6f18e4705160d6c11384c511ca0d0425183fa828312a40a8827d0dea1d24110825d109a47343e0835709f61314322847f14de357c6ab89fd12520504300887510e60c620a4c03901cf039c1f641458e0e5f62073c5f508ea) (ReplayFast.packedGroup 6 0x2e001800a83ab000c29b41d1800662320e6c0032ef1071e00184b28377000c1f441b980060f820dbc003077906be001835e835b000c16641ab800607320d2c003035d064600181aa82b3000c239408380062192008c62d015a004404196370c1205620c5c003035604d4262843104ba05f40bf88f709ce41c456d80c7043a389c2eb417f90660cda0bec4310e1e033c73d40c3818610745c48fe2802323a40be808328ee517420d82a330c201cc2ca867f002105f62ee8689107e08320acc59305f5044e34d8dad0e5e07ac2278113254903fe4b480ff063e51da086c04702b10366357862301b204349df82db05aa22e4b6b81e5073505c62ee837d1771052645890ef101104be12981492dae0bfc0978014829b183c2f587a303161a2c1dd80ad302a3e0432f41498682059c088863b093e66bc0e341418bba07ba09fc813039202b443b880b19b622cc178832e826f344c3dd87fb10e608540d2412d8b2a2042079c8130392054c43b8e55215e1f3201dc6af0c4665f470980f30075046e4b481ed2c0a104a089c969210a52d2086c96901b2188c8c393be81f7188c0ea40f39a9a457cb6b40e78c46431206cc6af073a55e402896d701463f2c192801481ab05940e3407799820fb2009c00300260fa41f6801300ee02262a48cc10a0101de06a800300ee02241f640778006231c07881ab0026018c413813504a201dc56c84d72b950356001801307d2004c463806301aa140419f86ed07d9035600188c701e206ac0098063104e054409a80d504a20fc456c907115b6389c50587b5025a0d4a06ac3ed0006022646380f1026a0544009806301aa2b6c71381ab104e03c453880890f69035600184a90356209c9db83ed000606ac4138af311ee131421185dd09260d0406c80d508322a5c110828d154a4cca06cc003035600b406a828b0d32088206ac5f522c1004e06a8003118e0944009827d035604d40a896010e123d1c56d8a7301b2060c26b86870c890366001825104fa06ac0a894070e06042a06ac013118e054406a84d701e20fb4001827d03061a1c0d58709026a0014145821b0fc23dea06ac8c70026054409a83ed00060f840d5827d0e1203c498289fb15b629cc50586cb0ddd0016002805304a60fdc24d81fe81871064a2e8e531fc102be38885628117110c38980d51cf5020e0b08dad0405004e4638151026a03c4009806b07da000c35381ab1c8e0424145805500f2490c37f835f099e094203cc62f0bea19f2027c3cf009d01ae92692bd2dae0e0a027c299009d004e4638151021612a403586bf260a060c09a80f132a6004a035c8c700360fb4463810b02a204d40aa80b900d60eb41d8825100660a2a035c00302aa060c09a80d301e201ac1af80330027004c145406b800606ac26884e700af17d420740458d1a1654037403f8c5e04da019c969065a0f2407183f6800b0cb47284003800a015c463825d051601ac031800307da12a419c811b0066052423a822d04fa0f343a4999b33624d24a01801b0442276c04584c503063a5c55a8ab314362a9c0bf835d1abe470c3fb82910dee0efa019c003000a01ac1f6811b041e0ce446384a900c6015c0788549006604fc316827d079a081c00d89db015e0c2c0c140338006001403583ed0782015c01f8961029a00ca01fc8c700d6000c1f6833900ae001408d93f903721314254824708c20f3401f804511c205f2022c06b00ae152446380f1000600141f6811b041e12a400d89db035a24a201fc8c704fa000c34b84a8806701ac00188c7000a11841f683c100ae15240788151067203746ff81830a7e046c4b0803302e21a8c25a88bd0f1219ea001c8c700d6018c02b828b04ba001409a80030f5a01e431f83ed0952061c13a803f0c5a042c184818304fa0f34022940307621f9c3058047003608844ed84c5112a143c55b8ab514162a9c744842d0fee13a42d28a4280f3231c0a88003026a01ac0318057051600141f684a900f24ddc08484c5010609f41e68045003608844ed808b03061a1c74b8ab7156a2af45398aa715221fdc3fc8575052a0a4405f84750bea253c272854503221a0c27d87450c9205142b040bf8dea53aa03cc8c702a204d408580d300ae0a2c1d8800300d6018c254807904fa13ac022801b0442022c0bb81830fce182c74b8047156e29cc4e38a532596048c2ac85f501f259f2045c3ed00d6017429f98211d9617dc0cb82ca80f3231c25483ed02a204d408580d300ae0a2c1d8800300d60974002896102aa2bf491b961b017217a400d822113b6131403c80bf0de64c0c8a98a6f085e2a9446f8753011501e602b88c70516060c02385e9026a034c1d8825d000a108c231807923fa454c11b820f141a1c040fc917f155609dc07d808a817f001457e88bf117a0fb40aa896100d6015c48e88591b7e07ac2e5848b0226137c1988b2926360e4c33991b480f3231c09a80d300ae0a2c1d88003084624248a18a768007231c03c810b01e204d4035806300ae0a2c00283ed09520f2c08480bf04fa0f34022822113b62e9c0c181f700060964460838e817f0fb446380790216020e02b800500fb490c35c805480f3231c03c8151026a03c402b828b076218b425483ed043601ac2a4806300fa09f41e6804513b6006c1108ba714e206b40c18a9715423cf45528a110e8a)) (q (ReplayFast.packedGroup 6 0x66c400a97f52dae18b41ba83b5020502f66f18d9f2dae1a6c8bc862d310202f42ab92d70cfa1e1434840c382223ee424640b592d2378c5de862d016a5b5c00a8a65267e1f3c1928ba5310e0dd40fa81d0816b1a6c316896903ca1d7c3d2867d277e13240e096ba81530d046b78111093e6214ccd408d82a2064408580b92641019e2ee862f0bea378c03382b3011a059c0a082c30c5621dc41d8396811b14ec15f406780ce378c2fa862f007e17745d2801502ce050417d862b04ca541c42e97a880cf17d42ee860f0d36617c32f40398bea1a9c01c404d9bc618bc0198a65186a0acc0f281111f72035201cd9751d1a01e2014cdab154e23d43fb86f30e19009e00281b9118e0fb40c88135095209f45328091009a1be43a4802904a20fc47a38e7b1c022b54062820f13fa1b3c368857502f200e40a880d1052e0884013828a80730fb45328111012218b45a5911f19be1244222808d03bd00a6463827d095201343a483ed000a299408881a1012204d40c881b909560bac61a828b1f72666c01481d902a2022c1ec806700724ddc05a93e50215019e0c886f9026a097426283c7000e019c990921515b62a2c10b89a114e60512014c3ed000a29940888091186a3ee4ccd88c705d60a2c13e84a9009a1d2409a8191037209d40c3803521ae042c1848221033a146c7f380412ee2253c054849115b62a2c2bb857b03b606a40b18a0b2f0200a46808af0809b0fb40028a6502220244463827d095204d40c881b90bea18ec341867d0a7e15143428183129e01dc12880c302a21c2414b8f4705162b6c0268a7327ed030e2fa819121ce230c08580ad0bba006ca1d84c480ef0fb42fa8a65022218ec3418545129e14fc33e82eb1f4201dc0bb401f8bba059c276801f058500e643b87ff107623a42028809164260543e48cc9007101de3168a6513ba0acc088863b129e3ee433e90d702ca196c74140358ffe2c8488f4005918e03c409a81910022004c1f684a90c5a1a6c2d181551ade060c00a825b000a094403b84c5000e11fc5169347060e00d41458e5d2526071a01ac0130d3618b46b796d70b46005412d84c102aa391c65e8053021e0a1433e9803076900161f6801102aa231c25480f1002625a4002803512d20a2c06c87e1030501de1a0862d0d36168c12a8d6f094606a400a8ba505b9012645387a2806b0044463813501e20644009862d0d36168c02484c52c6e03cc14580d90436060c07f80770036088434c8aa114220d44211811b021607d402384db060e00d203bc62d0d36168c07f963710ee044c21080770ba652d406140ffac6e35bcb6b8015064a46d412d83050a8a4c5c152810e81e7004c2d196370d3618b4124803b01fe45e407980c30cfa1cac397852725021992079c32d296a03cc7144049802600442d1869b0c5a231c09a80f103220124145821b16ca283467d93bb04421afc6b78c3502ea00542a28fab064a253c1c9997b021d0126463804881e718843c840c39c0e1e943d081eb03ca188400a947700e60a7406140cf883a46bc96b40c789263c22052c0ad065101de4b493bf06561134052404b8df2175407097708023231c13e813501e2064412e8013095206e4008825107e201dc031882715b2293456d8adf15c20a2c5058a911326073c1f68e7906a2391c31680c5043a042c0eb9033019e249424388410096415c34286f30cc501de00881a5118e06441f88251037212a413e813501e20974009807707da031c00d822119b239e456d8add15c2389c5058aab13262d541a881cf05161ec410e82151c8e042c7049033253e033c2628137092e2e5c09740c7a52606541d286be8047204c00d9305004501de4438011034a231c0c883f104a206e4254827d026a03c403b8a2d07da03cc12f99531c8e006c110810b19b239e474e81d7018e2b6c06794191c4e175c50140f384a209f407881910516419409f942480ef03c40c88dab000e0754262822104a2064498280231026509414599530d7d008e47488770291004600880230a9201dc2804023918e0644078801100c6209c0d581b9095209f409a801301e613140c5828b043641c4211810d004617740f086be821b06440dc84a900c6209c145827d01e61314316961502190786249834126ee234420c8fd70592137a086c8e91fce043415498290b2a36e20c5c0f104fa06e407984c5005a0fb2086c8e91d523f9c37981a281e7064403188270952001c97b8ab505160fb42138cc113b63af40c14011918e03c4009801105d60654145404984921afa008c1b9118e12a413e813501e2064412e80130022006c1108e9d01e60fb429593bb20e22a8467d844313de2b741bb86e3140a2e5c0c188870956231c12493770516012408540f38372231c09a80f103221314218818a8023231c00980f1037209f409a8191021a00440798fe715b6389c29587b681e709f40c886f910ee4c14078881301e614442e980170516086c00c84231c01006647488d1047e1f5481584c129b258dc00c410d918e03c498281b9026a06442628431021a062e2959070821b231c0c88135098a001c4f68183002603c444384ab037209f441980f30516086c0c3810b03160432079c32d01e5000e001827882c7000c0b141df80061ac20ecc0030d1d034600180d080ff000c03f402580060092011c0030045) (q (ReplayFast.packedGroup 6 0x5c0d688c704a204d40c882531c8e25ec65f8e3d02660064660810b32ca11dc17984c500a606f40038a2d1bf24d1c13e83070a120a14342869b0cd608c407180ad04ca1a2a010c017068223a408e4013918e064400b800513b60082000c341002e231c1288135032200142868dab00523d1c0a880010e1209f2008c005118e018c0c8801707e2094409a850d00260044078862d0d36168c4138a4d15b241c414d8d6f1cf20a2c56d8ae1042a00540628e471c4e282c4c982df02161ed40e58ffb253e13ec01586690f521bcc307875101c249c200cc97b197e3ebc71e400182a2064400b83f104a204d4002850d00023d1c07e86bb0de6177431785f5003216543464029802e094409a8191000a14346d5800719b2131416786ba803323a43178035034601bc03c822b20cd005e014801707da231c019807d04ce0062019c005118e12a400b83ed00520e5409a80130d3618b42d18d6f186a06a400a834104b61314349809c8053231c254802904fa00141e6801707da018c09a81910956099c145803907621ae49bb8187030613140a8860b0d0e1f9c0038a090e122a2c55a8adb23e61e048cf8a730e9e1d3475788788053231c2548191000a018c0788827002609f41e6801707da04d4316802903061404305818700720a2c0168427098a276c2188fc48053005c1f688c71982453c00cc0390515005e46381350322001425481bb00aa0fb4052826700fa0a2c085803d0032054406980170d7608844ed8e79084600a4cc08155017100a624983410216064401f85f50c5e17740c180b90052234402389c502ce048c07c82c0802f124c1a08267006e067c00b996502221d7c026401989260d0403e82670d3618b42d18033011e35bc168801504b60e4c00c93bf0e561cbc14e859b083a2d2c34f95ae807b231c02a83ed014a01f4085826705161d9c00281bb00c604d412e81910956131400389c5007a054404580d30362139c37f8711105e00fc32b8183017227640238db701dd00f602a83ed014a01f400281bb118e064434d862d011a00f435d81df09ce1844248403d8b4618b434d8d6f002a096c61a800532ca04648da894f0726043c33c997b007a0c742ab40a587da015400281bb118e12a403181350322004c07881870d3618b42d188271ade30d400a809d098a00b41458549043629c48388a9719f6108c5528add11ea1bcc067828d05524ccc110409d84b603c4031819103022bcc1458adb084e0a641e4832128ae389c11085012d81023e47480f280f323a48e5404d813a076a00cc69b25ae18c406782a52b21005e0c8804d02a21bfc03e8493021602e473280d33302191c4098a73002e2b6ca908018809b23a4167869b0c5a023c06640338bea1774307869b011a262c01940378c5e00d40388037108e16542c99637009900d647485f50c5e099401a836080ab00140dd88c70952018c09a819104fa00440d583ed04ce01542629377021601e40a893c326c2108c53981e115b623a435d940080f30014031819104ea0b3c03c81830d76176a02ac3ed04ce09f40c8800708622a2c05281510e124f0c0d8810b018a0f2c08486b9030601543058687200204e2052c191000e2ad45458a5107da099c14587ad04fa12a412e863f030e09d40858309030605f430587e7008e0c448cf80a5082e02ca052c92110de235200cc0190552141a047c6a703da09d42d1862d05ce0b4402a9637071a01b414e808f083a1a7c00e95af1491023631780050c1e00f496b407d84ce01f203cc5dd087101de2fa862f2ba5019e1518264809b177422684371fbe01ba024c141014a005201ac5f5050500ce15a8b78804f1bfc77688f4800b00141f680270066231c09a82510b920d6c1d6887f0516045c0854033804e00141f68033072200d401cd6450c3e04d201ac00507da009c0198969072a036c0f680131cae0364359831f00aa050c07a80e92dae0054039861b065649fc3d592fb33ad009e00283ed004e231c12882e10269009e463800507da09241c881350762042c1ca8027098a0d041bd8dd5028e21f415b8100804f231c09a8027006a006c11084a9037209f412e8191285a01dc56a86f90e9227f430087dd1246237a01ac3ed049200d2013c8c7000a0fb41248391026a0ec40858187002500160028027118e0fb40c8813509522994088804d035e09441f88039017a054402486ff3136042a01cc25d03221eb4443806700f200e426286850d36042c003847f02a2034c516808b220e29dc00d85b327821fb44d1404d804e00141f68a650ebe055446382eb009a02d406d81e5093638d4061808c81c704d4085932102a1036e019896903da0f2c72b80db0122126c08280e309ba04f4195819906f6056206dd6d7002a1f3c3e6861b04b2150c458810110ba036c09e40f38c5a4714461817b21ad035624f8a3a811b04d404684c480931d7c047806b0d4e078c08382b90d025d5c8ae8055040204ec3e7941d033601243d240bd9bc62ef413a862d0d3645e405e808f0ebe35bc209867d00a608440e081b522be064c01a80d50972081411588c3277e155c03981df0332033a06ac7c309924a9205ec69b22f2378cb6b8015267e367c5d28035017a66c40ef80d501e6217442899870aad03ce78f97f5174a1f3cc4387c3116a08dc16b8799019d03566f18d9f017a) (ReplayFast.packedGroup 6 0x1c02680d9000e09d406a8bbd025e05e4060806105d601340398de31ba200cc04490d5010e000c41d811d03bd001e1f680df07da231c0db827d0056042c003800904a2075c0d281b909522e5c011830903323f9c37c87492311002612480db00f61772003c8c709520fbc46380f1000e0a2c02c803b0026060c3f08103035e094426280090c5a1a6c00d80eb09f6197c03481df0c1d00ee1f68091000f0164015803b0d3645e40298159000d016646381b7098a12a4015810b04fa0164145809f04a2069423f83b7287601fc09f409f87da0164048c1050206044c05e862d012221f42a380171d9a04e48c680e5013e077c6d684150b22145c40693f90269027e30480b50b1e19641dd4059836e231c13e84c5095200ac08582eb04a203140e9802f074250ec02c81c6805706dc46380ed01d20a2c0c381af01e218b404f812b00560bdc0c184fb15b6006c3f092c681db0fb40c3819101d303a409083ec81d3061c46384a9018a0fba05bc1b7085611f40a783fe81531a8c07e80e901523b3c05b40ebae1206da06dc13b01ea124c46880eb02d90356076885d029102de05b80148167013400080fd14ca055424f811101aa1d7c0a383fb072638d4ccd816315e20404135401d81fa02cc07a81050926045c060817501b62744aec80ef2976564415784d9083a06cc00e411d81ea01345de807301da05e408b80fd016666c40198dd103e6055c0ae8142821b000443b826123b2130c3e640fb823a23a407e810d08320584a1440d98c5a1a6c0a680d881b701c4079815e806b23a407e803501f60a8c06d82bd0665012608388e901fa17d40c980492716099406d963680f703f407a8117020a05d424989d101aa4fe420e81950a05001e316869b22f2053403d8007049a32f47248223050a52d49df88a911561e82061c105018505b607a80c727f205d2083c8e9092a0aa40bd40eb9fae041a015c0eb16f218b417b802a824305b4094812108123daa0ccc0fd0bba17ac46140458bba0112000cac5000106562718000832712040004191847200020c5c301000101ee03d800083130f9c00040ab815600020c0d11d0001055e0ab800082fb2ab4000417b97460002060c0c1000105e619e800081af035c000417596320002090c121000105b65b7800082d705ac000416793be0002072c0e50001057e9a0800082b366ec00041538c6600020a6d503000104c60988000829355940004147ae2e00020a2c1dd0001050e22a800082835e3c000413da7fa000209dd5e5000104e6a588000826f55f40004135a26a0002099d4d5000104be22e800082572a040004129a9b60002032c0650001048e5ce8000823b4cf4000411ba78a000208bccdd0001044e83b8000821b3c84000410793620002082c3c1000103b6076800081d703ac000410386720002080c363000103fe1b8800081fb0cec00040fb88a6000207ac44b000103ce11a800081df08b400040e987860002073c3c5000100e640980390391033600083390199038e422804e81c3000405e875d067217d403c81471c75036e44080ad0b262d0206cc62d0d36531a069c5a30179033e74c8000819b43441768b9d33263e9412c999b008704246d78042818b12ec00040c3817a024453240bd80020ce40f340b98c6a070a05bc001048649ea05ac5f50c123f3a059c00107aa5112052c001067201ba051c0010786094ca6a8e470982014c17a810e811b17ac010407d800201f40268bbd0bd601cc076867f0cce146c0468259067a3924a499170814314fc2fa863b07a5027e31692bc806f0004b8b87c12a0e013413287c30f8217d400b81890c6e00dc1dd80730a32058a04ec1a520122d1a047c1a5168d023600099bb02be3a0c309993f0775022e00081ab0bd60ce41e08019155a1a2433381f101c9022600082eb333666541d4406180022ef422e804d00e603b419e816d00c219fc33386630a3666ec0af8e831bc619cc1d4407d809a65543ff407980020f0419c838f1b1e1a0c24d8faa80170004316869b05d24b5c005865e8013000431688770d36168ca818d6f1b5a05d42a2807b054e16ac004406f80020f040a3809713ba363c0d4810f1102631a021c0010c662e7412c89bd0086549202cc0010bea21dc056903d318e0162036cb770001018e29f8e133336181a027c00107820ce402781e680ab35340888272809f02b41be404daf1a000201cc62310ee054c88880e72fea1d0a01bc2650c6e107a009c001007a0ce435780370072014407d80a3009a077c00986511185004e00086af0672188c00982591b3e66bc09487a305e63ee2026c6af0c46183c0a680130c6e367a01ec09f000100e600086230d5e65f419c929301420964009816d01ca11149df8dad2d9a054a01bc00104ea0ce402780eb078a051c5ae40338002378c1d4402b8de627ea014c5f5004302b400b401980020f0419c806d08be5a24b94986a802f3d54000401380021abc13740118b2617e2003c001045e08949df80b68003231c09a80170256231c00084a8800b17d4024400187de231c00280170a1a000404080630022006414587e7000e060c262834103d10046002808880030fbc00288c700c6064400b8251026a004400c828b00260c5400384c5000228b49a384770041001e00288c700c6005c12881350322001cae44019800a)))) (q (q (ReplayFast.packedGroup 6 0x1c24789919a802306dc0068007118e000c00280f1098a12a44ed81bb002209449da8add1e8a5ebc1458129198203dc0514011800a231c0018007001a06dc08280f1020612a44ed81bb01a602f413e86091e7a060c280860b24e604f455a400d800a0452004c09b000b000c00388c7036e007c145802304a20c5400488e901fa00140dd8403336201a40a082ab02a2096412b954108760e7cced400987da001c0db88c70952131400f828b00120034128847f085600a4008815110922b844c980150026042a008c1b7000e231c0018009098a067c00681ad0952094423f842b0052007c14581830fce040c00280ab0216011c1db8015145e25fc773824101b201b4005869b0c5a05cc0c0865d023235bc0b78137030900360048105017a22042a393868013000c46381b7000e12a4262827d035600240c1800d04a210ac008815100521d240534011918e12a446381b704fa023437c8005003e0a2c06b810b076e548a006c003118e06dc003818304fa001400c817d20fa038c37c8749001a05440d380bf014e2a342118a731a0a0302006c1670009002600181b7118e001c0d5827d0952001413a802902a21d24004825110922b5402e8d5f10ce396a004c003000a00640be907d1f8100161f68007036e231c0018021001a09f40028183001203f407881bb0022054437f8f7101ba01bc00940218012008402480348043231c00381b7000a060c00480f104fa39fc0cc8150800b231c2548005001a09f40cf86be801b000c4638007036e13d400484a901e2209c00f8549051606ec3f6991f0df21d240208adb156a389c0088151004e5dc40259847015e1edc282857f04260864530800d0296017a008c8e9080100164638007036e002447480fd01e2007c1458021005e0944015800508ee00441cf856f084600cc05c954100624fe415182ab05c604c413280448067220c0194031802223a407e954100ce00c2019c00311d203f42e982a92d0204b440881690b1a33b40414031800606b405c9603094d0046463849d094602e429e88810c2e0042002c003118e001c0db801f05160c542a480f101f61864002886732ca3a2c21184d2800b03ec30c80fd1a9e0aa4002402b800606dc46384f5000e007c1458021005e094418a8151001212a407888270a9206ec13e940115b62b74570897f1e8a264c7dd8f7510ce21c44fa8241005610ec1cf92db12f100ae001853f11d202848da802b02e100be001800911d201240838193005707340d1402183320026001801f0a9206ec010802b001202b400f85f502d6230a015c8c709520084017802b098a0fb400188c7000e06dc0a880f1104e06ec9db8adb14e6389c37f801f0a920a2c0818105033e025c8a7827d0162042c3a499810c8a02ec5cf80c90a0a00c2017c003000e231c0db84c5095203c4413801f0a920a2c128847f08564c342b78867073e0edc093810a8057231c01084a9118e00fc35f80030bea02b4082804f017a073430484288043000c0db8007118e131425480f1104e007c2a4828b0042060c011825108fe4ed4215831515ba15bc7a2839f076e3b04085801304f9008e05283ec804301541f6401f803e0fb4129902b0035007e1f68cc1026604a40e09965014a028a00dc8c7094604a200bd99b002d005600188c7000e094428690d28013231c0db800701e2054426b8f56800f0ebc001c3ed0006002400d8147333600540038103000204340598a650222005c3af81df1c6a00dc0b280cf10b9006e00a862300d61a8c29f806329950056463800704a2000c0688009009a06946f1801b028e1734ccd81f3002a0fb40008017003e027422481c5037e21740a181de803f002400180071bc6069400d85cd002a051cccd8111008614a200dc1b7118e000c003825101a2006c0a8827d0e12154c47a8adf1522378c254853f302e0fb435c80a102161d2477d400987da06dc463800301e2002406180210046060c0a886ff035e007c47a957b0515008e46380c3007a040c00480030d72055429f810b01ba154c765805b33361d142948e35021d00860db88c70186094400181c732a6034414580390306135c00988c7036e13d407887e10006071c06887671062054400486ff110e042c06e83b7008e191467b8a7502fe29541344013918e039c0a98099019900261f688c7036e13d40018009007e135c0c185f5002603740858767000e06bc12884a901e2054444380210036007c14583b7008e1f8403a80af153e33ec4e58d4515ba26e404a93650be5007e46381330252031408882ff0945004e4638009095201dc35f4009836e231c00381af04a203c4001815104fa0344384801b13f62b6c56f8e27138e2a442fa800907b2042c0eb8efb0f021d1429480f90026060c03a82e50516049401780c5003e2992009c1b7118e09f4001800704a206bc06881510e1227ec56f8a910bea0f64004810b03ae1e042fd84a91df61d1457089930a7e004c14580511c6a399c2b684c508de38b40ad4013807a0fb2004c1b7118e001c128800301a206bc0a8827d0e1227ec56d8e27003603c42fa808507d9001e06183ec8007001c02680d907da06dc46384a90006154c13e8251000e01345de82750206000431688c3011e204c41d80090df21d240ef804103162a2c08581451df10026003862d0206230c2ee807c8007) (ReplayFast.packedGroup 4 0x77c036801704b2048c032400f800e06dc001800d118e001400884c50952276c0dd80f10026094423f93b508562b7456a80251556355c14a8291016e003a009c005118e003427a8003001206dc00384c5002203c40ef84a913b606ec08280bd00da173c0a886ff276e2b6c56e8ad51c4e2aac46f8e730ff24e643a9874903060a4c1488577133e1db4660843514da15243068fc4802300140038009036e231c00184c5020612a44ed81bb00220004145801304a24c3404084028027231c26280110026041408185f5017a18242a380790cf60424032811b032e043c07981770b1e09941dd8f5f031a063c0604013800600144638007036e0024000828b0952276c13a81830fce004c98682508027000c0028103020a044c0be80710a46036405e808b012609640c44011800a06dc001800d000e231c26284a913b606ec078801102a2004c12893b515b62b747138f451ce65ebc3768182802700144638009000606dc003800d09ea0414255815101e212a44ed81bb0bea02f4304854700f219ec0848013030614040bb84d71ce602bc6668a9719f62a643898aa515ba2ad43fc80e1086656cc149825f062d004e00288c7000613d4003800d036e17d408280bd0c1201e4084810b0a8e19ec34280f10952276c0dd803f198209f42a480cb0ab6)) (q (ReplayFast.packedGroup 3 0x5c0948477002a05449db8adb15aa389c6af8e471ce624a40c18749015209f200ac8c7002209440098017001e00542544017800a231c00181b709ea003400380f10952276c0dd828b0a920c54bd785d91d162ad42438489087a10fc553899f2731005600381b70012231c09981290242006c08585a30a8e09f4a6085db0bee3cf40c1401380ae003a008c00f002200b403d4011800a000c082800f023e0964249811701ea00b408181990bba031c468870505924fe40b481ab26d64da407f400f8006231c0db8007001a12a40dd84c5001e00041458011020a039c128810b08fe10ac00a936d1ff10046002800f0022) (q (ReplayFast.packedGroup 2 0xa2c009800f04a2002c0a893b715ba3d1477180810fce07a40c1400b800a231c0018009001a06dc003800f04a2004c0088001051612a44ed81bb04ea060c3f385e71dc609f455a800b1b563f52007c0050006004c008801d001d00460018005001206dc003800d118e003c25489db037603c400882510026) (ReplayFast.packedGroup 0 0x7da00140db80090006001c46384a913b606ec08180110002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474016 : (runProg 6 (evenMask 217) (s2474016,get4 s2474016 0) p2474016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h59 h107 h113 h115 h116 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2474016 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3545,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1452 u61 61),Z4050,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2017⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u115 Z2844 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3739,Z998,Z998⟩,⟨Z1539,Z4136,Z1539,Z1539⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z503,Z3186,Z503,Z503⟩,⟨(R u71 Z1155 71),Z3904,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1698,Z2336⟩,⟨⟨(R u6 Z648 6),Z3323,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,(R Z3978 u127 127),Z1356,Z1356⟩,(R Z1877 u5 5),Z2461⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3596,Z870,Z870⟩,⟨Z1480,Z4069,Z1480,Z1480⟩,Z2051⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2887,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3783,Z1037,Z1037⟩,⟨(R Z1582 u127 127),Z4159,(R Z1582 u127 127),(R Z1582 u127 127)⟩,(R u107 Z2253 107)⟩,⟨⟨Z550,(R u59 Z3228 59),Z550,Z550⟩,⟨Z1194,Z3922,Z1194,Z1194⟩,Z1733,Z2360⟩,⟨⟨Z686,Z3376,Z686,Z686⟩,⟨Z1381,Z3994,Z1381,Z1381⟩,Z1905,Z2482⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3635,Z898,Z898⟩,⟨Z1499,Z4088,Z1499,Z1499⟩,Z2132⟩,⟨⟨(R u65 Z411 65),(R u121 Z2944 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3854,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1614,Z2269⟩,⟨⟨Z578,Z3275,Z578,Z578⟩,⟨(R u121 Z1255 121),Z3942,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u107 Z1783 107),Z2380⟩,⟨⟨(R u71 Z729 71),Z3430,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1402,(R Z4014 u127 127),Z1402,Z1402⟩,(R u70 Z1944 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2803,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3670,Z952,Z952⟩,⟨Z1520,Z4108,Z1520,Z1520⟩,Z2165⟩,⟨⟨Z453,(R u121 Z3136 121),Z453,Z453⟩,⟨(R u7 Z1113 7),Z3879,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1638,Z2312⟩,⟨⟨Z616,Z3306,Z616,Z616⟩,⟨Z1306,Z3958,Z1306,Z1306⟩,Z1829,(R u107 Z2419 107)⟩,⟨⟨Z771,Z3488,Z771,Z771⟩,⟨Z1418,Z4032,Z1418,Z1418⟩,(R u7 Z1978 7),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2747 u113 113),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3564,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1458,Z4055,Z1458,Z1458⟩,Z2025⟩,⟨⟨(R u71 Z308 71),Z2860,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1002 u116 116),Z3758,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨Z1544,Z4140,Z1544,Z1544⟩,Z2235⟩,⟨⟨(R u107 Z510 107),Z3193,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1168,Z3908,Z1168,Z1168⟩,Z1705,Z2341⟩,⟨⟨Z656,Z3328,Z656,Z656⟩,⟨Z1365,Z3982,Z1365,Z1365⟩,Z1883,Z2465⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2765,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3613,Z876,Z876⟩,⟨Z1484,Z4074,Z1484,Z1484⟩,Z2061⟩,⟨⟨Z368,Z2894,Z368,Z368⟩,⟨Z1045,Z3805,Z1045,Z1045⟩,⟨(R Z1586 u127 127),Z4163,(R Z1586 u127 127),(R Z1586 u127 127)⟩,(R u107 Z2257 107)⟩,⟨⟨Z556,(R Z3235 u61 61),Z556,Z556⟩,⟨Z1202,Z3926,Z1202,Z1202⟩,Z1743,Z2365⟩,⟨⟨(R u7 Z697 7),Z3384,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4000,Z1385,Z1385⟩,(R u6 Z1915 6),Z2486⟩⟩,⟨⟨⟨Z162,Z2787,Z162,Z162⟩,⟨Z925,Z3645,Z925,Z925⟩,⟨Z1506,Z4093,Z1506,Z1506⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z425,(R u59 (R u57 Z3012 57) 59),Z425,Z425⟩,⟨(R u70 Z1086 70),Z3861,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1622,Z2280⟩,⟨⟨Z586,Z3279,Z586,Z586⟩,⟨(R u121 Z1261 121),Z3946,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1799,Z2385⟩,⟨⟨Z739,Z3436,Z739,Z739⟩,⟨Z1406,Z4018,Z1406,Z1406⟩,(R u70 Z1950 70),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2808,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z970,Z3689,Z970,Z970⟩,⟨Z1526,(R Z4112 u127 127),Z1526,Z1526⟩,(R Z2169 u122 122)⟩,⟨⟨Z460,(R u121 Z3149 121),Z460,Z460⟩,⟨(R u7 Z1122 7),Z3883,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1647 1),Z2324⟩,⟨⟨Z625,Z3310,Z625,Z625⟩,⟨(R Z1317 u122 122),Z3964,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1846 u116 116),Z2437⟩,⟨⟨Z778,Z3503,Z778,Z778⟩,⟨Z1422,Z4036,Z1422,Z1422⟩,(R u71 Z1993 71),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2752 u113 113),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3570,Z847,Z847⟩,⟨Z1466,Z4060,Z1466,Z1466⟩,Z2035⟩,⟨⟨(R u71 Z312 71),Z2866,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3762,Z1013,Z1013⟩,⟨Z1555,Z4145,Z1555,Z1555⟩,Z2239⟩,⟨⟨(R u107 Z519 107),Z3200,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1176,Z3912,Z1176,Z1176⟩,Z1718,Z2346⟩,⟨⟨(R u70 Z668 70),Z3337,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z3986,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1890,Z2470⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2770,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3617,Z884,Z884⟩,⟨Z1488,Z4078,Z1488,Z1488⟩,(R u121 Z2098 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z2906 u116 116),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1054 u69 69),Z3823,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1603,(R Z4167 u127 127),Z1603,Z1603⟩,Z2261⟩,⟨⟨Z563,Z3267,Z563,Z563⟩,⟨Z1212,Z3932,Z1212,Z1212⟩,Z1747,Z2369⟩,⟨⟨(R u7 Z706 7),Z3390,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4006,Z1389,Z1389⟩,(R u6 Z1923 6),Z2557⟩⟩,⟨⟨⟨Z188,Z2792,Z188,Z188⟩,⟨(R u115 Z931 115),Z3653,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1511,Z4098,Z1511,Z1511⟩,Z2148⟩,⟨⟨Z434,(R u59 Z3059 59),Z434,Z434⟩,⟨(R u70 Z1095 70),Z3866,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1627,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z599,Z3283,Z599,Z599⟩,⟨(R (R Z1291 u25 25) u58 58),Z3950,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1820,Z2396⟩,⟨⟨Z751,Z3443,Z751,Z751⟩,⟨Z1410,Z4023,Z1410,Z1410⟩,(R u7 Z1962 7),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2815,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3708,Z975,Z975⟩,⟨Z1531,Z4118,Z1531,Z1531⟩,(R u107 Z2203 107)⟩,⟨⟨Z469,Z3173,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3891,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1673 65),Z2328⟩,⟨⟨(R Z631 u69 69),(R Z3314 u127 127),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1321 u122 122),Z3970,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1850 u116 116),Z2448⟩,⟨⟨Z787,Z3512,Z787,Z787⟩,⟨Z1427,Z4041,Z1427,Z1427⟩,(R u71 Z2000 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3589,Z858,Z858⟩,⟨Z1476,Z4064,Z1476,Z1476⟩,Z2043⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3776,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1565,Z4150,Z1565,Z1565⟩,Z2243⟩,⟨⟨Z534,(R Z3207 u122 122),Z534,Z534⟩,⟨Z1186,Z3916,Z1186,Z1186⟩,Z1725,Z2356⟩,⟨⟨(R u70 Z676 70),Z3353,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z3990,Z1377,Z1377⟩,(R Z1901 u69 69),Z2475⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2779,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3623,Z894,Z894⟩,⟨Z1493,Z4083,Z1493,Z1493⟩,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u65 Z403 65),(R Z2910 u116 116),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z3829,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1610,Z2265⟩,⟨⟨Z574,Z3271,Z574,Z574⟩,⟨(R u121 Z1246 121),Z3936,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u115 Z1775 115),Z2376⟩,⟨⟨(R u71 Z721 71),Z3422,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1393,Z4010,Z1393,Z1393⟩,(R u70 Z1935 70),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2797,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u115 Z939 115),Z3660,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1516,Z4102,Z1516,Z1516⟩,Z2156⟩,⟨⟨Z446,(R (R (R Z3100 u116 116) u122 122) u123 123),Z446,Z446⟩,⟨(R u70 Z1102 70),Z3875,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,Z2304⟩,⟨⟨Z609,Z3302,Z609,Z609⟩,⟨(R Z1295 u58 58),Z3954,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1824,Z2410⟩,⟨⟨Z760,Z3470,Z760,Z760⟩,⟨Z1414,Z4028,Z1414,Z1414⟩,(R u7 Z1973 7),Z2659⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2835,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3715,Z979,Z979⟩,⟨Z1535,(R Z4122 u127 127),Z1535,Z1535⟩,(R u107 Z2214 107)⟩,⟨⟨Z474,(R (R Z3181 u58 58) u61 61),Z474,Z474⟩,⟨(R u71 Z1148 71),Z3899,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1687 u113 113),Z2332⟩,⟨⟨(R u6 Z638 6),Z3319,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1350,Z3974,Z1350,Z1350⟩,Z1866,Z2457⟩,⟨⟨Z792,Z3519,Z792,Z792⟩,⟨Z1436,Z4046,Z1436,Z1436⟩,Z2005,(R (R Z2722 u49 49) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2730,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3546,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4051,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2019⟩,⟨⟨(R u71 Z301 71),(R u115 Z2845 115),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z999 u116 116),Z3746,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨Z1540,Z4137,Z1540,Z1540⟩,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u107 Z504 107),Z3187,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1156 71),Z3905,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1699,Z2337⟩,⟨⟨(R u6 Z650 6),Z3324,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1359,Z3979,Z1359,Z1359⟩,Z1879,Z2462⟩⟩,⟨⟨⟨Z35,Z2761,Z35,Z35⟩,⟨Z872,Z3602,Z872,Z872⟩,⟨Z1481,Z4070,Z1481,Z1481⟩,Z2054⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2888,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3793,Z1039,Z1039⟩,⟨(R Z1583 u127 127),Z4160,(R Z1583 u127 127),(R Z1583 u127 127)⟩,(R u107 Z2254 107)⟩,⟨⟨Z551,(R u59 Z3229 59),Z551,Z551⟩,⟨Z1196,Z3923,Z1196,Z1196⟩,Z1736,Z2361⟩,⟨⟨(R u7 Z688 7),Z3378,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z3997,Z1382,Z1382⟩,(R u6 Z1909 6),Z2483⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z921 u51 51),Z3641,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨Z1500,(R Z4089 u127 127),Z1500,Z1500⟩,Z2135⟩,⟨⟨Z417,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z417,Z417⟩,⟨(R u6 Z1076 6),Z3858,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1616,Z2275⟩,⟨⟨Z579,Z3276,Z579,Z579⟩,⟨(R u121 Z1257 121),Z3943,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u115 Z1784 115),Z2381⟩,⟨⟨(R u71 Z730 71),Z3432,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,Z4015,Z1403,Z1403⟩,(R u70 Z1946 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2804,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z3677,Z958,Z958⟩,⟨Z1522,Z4109,Z1522,Z1522⟩,(R Z2166 u122 122)⟩,⟨⟨Z454,(R u121 Z3137 121),Z454,Z454⟩,⟨(R u7 Z1116 7),Z3880,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1639,Z2315⟩,⟨⟨Z618,Z3307,Z618,Z618⟩,⟨Z1307,Z3961,Z1307,Z1307⟩,Z1830,(R u107 Z2421 107)⟩,⟨⟨Z772,Z3495,Z772,Z772⟩,⟨Z1419,Z4033,Z1419,Z1419⟩,Z1979,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2748 u113 113),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3566,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1459,Z4056,Z1459,Z1459⟩,Z2028⟩,⟨⟨(R u71 Z309 71),Z2861,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1003 u116 116),Z3759,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨Z1547,Z4142,Z1547,Z1547⟩,Z2236⟩,⟨⟨Z512,Z3194,Z512,Z512⟩,⟨Z1170,Z3909,Z1170,Z1170⟩,Z1707,Z2342⟩,⟨⟨(R u70 Z661 70),Z3331,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1370 u123 123),Z3983,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1884,Z2466⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2766,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3614,Z878,Z878⟩,⟨Z1485,Z4075,Z1485,Z1485⟩,Z2063⟩,⟨⟨(R u1 Z370 1),Z2895,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3806,Z1048,Z1048⟩,⟨Z1587,(R Z4164 u127 127),Z1587,Z1587⟩,(R u107 Z2258 107)⟩,⟨⟨Z559,Z3264,Z559,Z559⟩,⟨Z1204,Z3929,Z1204,Z1204⟩,Z1744,Z2366⟩,⟨⟨(R u7 Z700 7),Z3385,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4001,Z1386,Z1386⟩,(R u6 Z1918 6),Z2487⟩⟩,⟨⟨⟨Z163,Z2788,Z163,Z163⟩,⟨Z926,Z3647,Z926,Z926⟩,⟨Z1508,Z4094,Z1508,Z1508⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨Z428,Z3052,Z428,Z428⟩,⟨(R u70 Z1089 70),Z3862,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1624,Z2285⟩,⟨⟨Z587,Z3280,Z587,Z587⟩,⟨Z1263,Z3947,Z1263,Z1263⟩,Z1810,Z2386⟩,⟨⟨Z745,Z3437,Z745,Z745⟩,⟨Z1407,Z4019,Z1407,Z1407⟩,(R u70 Z1951 70),(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2809,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3690,Z972,Z972⟩,⟨Z1528,Z4114,Z1528,Z1528⟩,(R u107 Z2198 107)⟩,⟨⟨Z463,(R u121 Z3150 121),Z463,Z463⟩,⟨(R u7 Z1124 7),Z3884,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1653 1),Z2325⟩,⟨⟨(R Z627 u69 69),(R Z3311 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z3965,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1847,Z2443⟩,⟨⟨Z781,Z3505,Z781,Z781⟩,⟨Z1424,Z4037,Z1424,Z1424⟩,(R u71 Z1994 71),(R Z2672 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3572,Z849,Z849⟩,⟨Z1470,Z4061,Z1470,Z1470⟩,Z2038⟩,⟨⟨(R u71 Z313 71),Z2878,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3763,Z1019,Z1019⟩,⟨Z1561,(R Z4146 u127 127),Z1561,Z1561⟩,Z2240⟩,⟨⟨Z521,Z3204,Z521,Z521⟩,⟨Z1178,Z3913,Z1178,Z1178⟩,Z1721,Z2348⟩,⟨⟨(R u70 Z670 70),Z3339,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1374 u123 123),Z3987,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1892,Z2471⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2771,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3618,Z886,Z886⟩,⟨Z1490,Z4079,Z1490,Z1490⟩,(R u121 Z2100 121)⟩,⟨⟨(R u65 Z396 65),(R Z2907 u116 116),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3826,Z1057,Z1057⟩,Z1607,Z2262⟩,⟨⟨Z565,Z3268,Z565,Z565⟩,⟨Z1213,Z3933,Z1213,Z1213⟩,(R (R Z1770 u43 43) u51 51),Z2371⟩,⟨⟨(R u71 Z714 71),Z3403,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1390,Z4007,Z1390,Z1390⟩,(R u6 Z1924 6),Z2560⟩⟩,⟨⟨⟨Z189,Z2793,Z189,Z189⟩,⟨(R u115 Z933 115),Z3654,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1512,Z4099,Z1512,Z1512⟩,Z2150⟩,⟨⟨Z437,(R Z3078 u58 58),Z437,Z437⟩,⟨(R u70 Z1097 70),Z3868,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1628,(R Z2300 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3284,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1292 u25 25) u58 58),Z3951,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1821,Z2398⟩,⟨⟨Z752,Z3445,Z752,Z752⟩,⟨Z1411,Z4024,Z1411,Z1411⟩,(R u7 Z1965 7),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2820,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3710,Z976,Z976⟩,⟨Z1532,Z4119,Z1532,Z1532⟩,(R u107 Z2205 107)⟩,⟨⟨Z471,Z3178,Z471,Z471⟩,⟨(R u71 Z1142 71),Z3895,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1675 65),Z2329⟩,⟨⟨(R Z632 u69 69),(R Z3315 u127 127),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1322,Z3971,Z1322,Z1322⟩,(R Z1851 u116 116),Z2449⟩,⟨⟨Z789,Z3514,Z789,Z789⟩,⟨Z1428,Z4043,Z1428,Z1428⟩,(R u71 Z2002 71),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3591,Z860,Z860⟩,⟨Z1477,Z4065,Z1477,Z1477⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3778,Z1031,Z1031⟩,⟨Z1566,Z4151,Z1566,Z1566⟩,(R u107 Z2250 107)⟩,⟨⟨Z537,(R Z3209 u122 122),Z537,Z537⟩,⟨Z1187,Z3917,Z1187,Z1187⟩,Z1727,Z2357⟩,⟨⟨(R u70 Z677 70),Z3372,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z3991,Z1378,Z1378⟩,(R Z1902 u69 69),Z2476⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3625,Z895,Z895⟩,⟨Z1494,Z4085,Z1494,Z1494⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z405 65),(R Z2911 u116 116),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3830,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1611,Z2266⟩,⟨⟨Z575,Z3272,Z575,Z575⟩,⟨(R u121 Z1249 121),(R Z3937 u127 127),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u107 Z1777 107),Z2377⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1394,Z4011,Z1394,Z1394⟩,(R u70 Z1938 70),(R (R Z2566 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2800,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z942 115),Z3661,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1517,Z4104,Z1517,Z1517⟩,Z2158⟩,⟨⟨Z448,(R (R Z3101 u122 122) u123 123),Z448,Z448⟩,⟨(R u70 Z1103 70),Z3876,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1635,Z2305⟩,⟨⟨Z610,Z3303,Z610,Z610⟩,⟨Z1297,Z3955,Z1297,Z1297⟩,Z1825,Z2412⟩,⟨⟨Z763,Z3472,Z763,Z763⟩,⟨Z1415,Z4029,Z1415,Z1415⟩,(R u7 Z1974 7),Z2660⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2836,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3733,Z982,Z982⟩,⟨Z1536,Z4132,Z1536,Z1536⟩,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z475,(R Z3182 u61 61),Z475,Z475⟩,⟨(R u71 Z1150 71),Z3900,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1693,Z2333⟩,⟨⟨(R u6 Z641 6),Z3320,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1351,Z3975,Z1351,Z1351⟩,Z1869,Z2458⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,(R Z4047 u127 127),Z1442,Z1442⟩,Z2011,(R (R Z2725 u49 49) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3550,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4052,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2022⟩,⟨⟨(R u71 Z302 71),(R Z2856 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1000 u116 116),Z3754,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨Z1541,Z4138,Z1541,Z1541⟩,Z2223⟩,⟨⟨Z506,Z3188,Z506,Z506⟩,⟨Z1158,Z3906,Z1158,Z1158⟩,Z1701,Z2339⟩,⟨⟨(R u6 Z651 6),Z3325,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1360,Z3980,Z1360,Z1360⟩,Z1880,Z2463⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3603,Z873,Z873⟩,⟨Z1482,Z4072,Z1482,Z1482⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2889,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3801,Z1041,Z1041⟩,⟨(R Z1584 u127 127),(R Z4161 u127 127),(R Z1584 u127 127),(R Z1584 u127 127)⟩,(R u107 Z2255 107)⟩,⟨⟨Z552,(R u59 Z3230 59),Z552,Z552⟩,⟨Z1198,Z3924,Z1198,Z1198⟩,Z1741,Z2362⟩,⟨⟨(R u7 Z691 7),Z3380,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z3998,Z1383,Z1383⟩,(R u6 Z1912 6),Z2484⟩⟩,⟨⟨⟨Z141,Z2785,Z141,Z141⟩,⟨(R Z922 u51 51),Z3642,(R Z922 u51 51),(R Z922 u51 51)⟩,⟨Z1502,Z4090,Z1502,Z1502⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨Z421,(R u59 (R u57 Z3000 57) 59),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3859,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1617,Z2276⟩,⟨⟨Z580,Z3277,Z580,Z580⟩,⟨(R u121 Z1258 121),Z3944,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u115 (R u107 Z1786 107) 115),Z2382⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1404,Z4016,Z1404,Z1404⟩,(R u70 Z1947 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2805,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z960,Z3683,Z960,Z960⟩,⟨Z1523,Z4110,Z1523,Z1523⟩,(R Z2167 u122 122)⟩,⟨⟨Z457,(R u121 Z3138 121),Z457,Z457⟩,⟨(R u7 Z1118 7),Z3881,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1640,Z2320⟩,⟨⟨Z619,Z3308,Z619,Z619⟩,⟨Z1309,Z3962,Z1309,Z1309⟩,Z1836,(R Z2432 u127 127)⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,⟨Z1420,Z4034,Z1420,Z1420⟩,(R u71 Z1988 71),Z2665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2749 u113 113),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z840 u113 113),Z3568,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1460,Z4058,Z1460,Z1460⟩,Z2033⟩,⟨⟨(R u71 Z310 71),Z2862,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3760,Z1004,Z1004⟩,⟨Z1549,Z4143,Z1549,Z1549⟩,Z2237⟩,⟨⟨(R u107 Z513 107),Z3198,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1172,Z3910,Z1172,Z1172⟩,Z1710,Z2343⟩,⟨⟨(R u70 Z664 70),Z3333,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1371 u123 123),Z3984,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1886,Z2467⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2767,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3615,Z880,Z880⟩,⟨Z1486,(R Z4076 u127 127),Z1486,Z1486⟩,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R u1 Z373 1),Z2899,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3816,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1589,Z4165,Z1589,Z1589⟩,(R u107 Z2259 107)⟩,⟨⟨Z560,Z3265,Z560,Z560⟩,⟨Z1207,Z3930,Z1207,Z1207⟩,Z1745,Z2367⟩,⟨⟨(R u7 Z703 7),Z3386,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1387,Z4002,Z1387,Z1387⟩,(R u6 Z1920 6),Z2541⟩⟩,⟨⟨⟨Z164,Z2790,Z164,Z164⟩,⟨(R u115 Z928 115),Z3651,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1509,Z4095,Z1509,Z1509⟩,(R Z2143 u58 58)⟩,⟨⟨Z431,(R u59 Z3057 59),Z431,Z431⟩,⟨(R u70 Z1091 70),Z3863,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1625,Z2291⟩,⟨⟨Z590,Z3281,Z590,Z590⟩,⟨Z1269,Z3948,Z1269,Z1269⟩,Z1812,Z2390⟩,⟨⟨Z746,Z3439,Z746,Z746⟩,⟨Z1408,Z4020,Z1408,Z1408⟩,Z1952,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2810,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3696,Z973,Z973⟩,⟨Z1529,Z4115,Z1529,Z1529⟩,(R u107 Z2200 107)⟩,⟨⟨Z466,(R Z3155 u127 127),Z466,Z466⟩,⟨(R u7 Z1127 7),Z3885,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1661 u41 41) u49 49),Z2326⟩,⟨⟨(R Z628 u69 69),(R Z3312 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z3966,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1848 u116 116),Z2444⟩,⟨⟨Z784,Z3509,Z784,Z784⟩,⟨Z1425,Z4039,Z1425,Z1425⟩,(R u71 Z1997 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3575,Z854,Z854⟩,⟨Z1471,(R Z4062 u127 127),Z1471,Z1471⟩,Z2039⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2880,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3764,Z1022,Z1022⟩,⟨Z1562,Z4148,Z1562,Z1562⟩,Z2241⟩,⟨⟨Z527,(R Z3205 u122 122),Z527,Z527⟩,⟨Z1181,Z3914,Z1181,Z1181⟩,Z1722,Z2351⟩,⟨⟨(R u70 Z673 70),Z3341,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z3988,Z1375,Z1375⟩,Z1895,Z2472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3619,Z889,Z889⟩,⟨Z1491,Z4081,Z1491,Z1491⟩,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u65 Z399 65),(R Z2908 u116 116),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3827,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1608,Z2263⟩,⟨⟨Z567,Z3269,Z567,Z567⟩,⟨Z1214,Z3934,Z1214,Z1214⟩,(R (R Z1772 u43 43) u51 51),Z2372⟩,⟨⟨(R u71 Z717 71),Z3415,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1391,Z4008,Z1391,Z1391⟩,(R u6 Z1925 6),(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨Z190,Z2794,Z190,Z190⟩,⟨Z935,Z3656,Z935,Z935⟩,⟨Z1513,Z4100,Z1513,Z1513⟩,Z2152⟩,⟨⟨Z440,Z3097,Z440,Z440⟩,⟨(R u70 Z1099 70),Z3873,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1629,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3288,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1293 u25 25) u58 58),Z3952,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1822,(R Z2408 u43 43)⟩,⟨⟨Z755,Z3446,Z755,Z755⟩,⟨Z1412,Z4025,Z1412,Z1412⟩,(R u7 Z1967 7),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2821,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3712,Z977,Z977⟩,⟨Z1533,Z4120,Z1533,Z1533⟩,(R u107 Z2207 107)⟩,⟨⟨Z472,(R (R Z3179 u58 58) u61 61),Z472,Z472⟩,⟨(R u71 Z1144 71),Z3896,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1679 65),Z2330⟩,⟨⟨Z633,Z3317,Z633,Z633⟩,⟨(R u59 Z1342 59),Z3972,(R u59 Z1342 59),(R u59 Z1342 59)⟩,Z1852,Z2450⟩,⟨⟨Z790,Z3515,Z790,Z790⟩,⟨Z1430,Z4044,Z1430,Z1430⟩,(R u71 Z2003 71),Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3593,Z863,Z863⟩,⟨Z1478,Z4066,Z1478,Z1478⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2884,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3780,Z1032,Z1032⟩,⟨Z1571,(R Z4152 u127 127),Z1571,Z1571⟩,(R u107 Z2251 107)⟩,⟨⟨Z540,(R Z3210 u122 122),Z540,Z540⟩,⟨Z1191,Z3918,Z1191,Z1191⟩,Z1730,Z2358⟩,⟨⟨(R u70 Z679 70),Z3373,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z3992,Z1379,Z1379⟩,(R Z1903 u69 69),Z2478⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2781,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3629,Z896,Z896⟩,⟨Z1496,Z4086,Z1496,Z1496⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2940 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z3831,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1612,Z2267⟩,⟨⟨Z576,Z3273,Z576,Z576⟩,⟨(R u121 Z1251 121),(R Z3938 u127 127),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u115 Z1778 115),Z2378⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1395,Z4012,Z1395,Z1395⟩,(R u70 Z1940 70),(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2801,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z3663,Z945,Z945⟩,⟨Z1518,Z4105,Z1518,Z1518⟩,Z2161⟩,⟨⟨Z450,(R (R (R Z3102 u116 116) u122 122) u123 123),Z450,Z450⟩,⟨Z1105,Z3877,Z1105,Z1105⟩,Z1636,Z2306⟩,⟨⟨Z612,Z3304,Z612,Z612⟩,⟨Z1300,Z3956,Z1300,Z1300⟩,Z1826,(R u107 Z2413 107)⟩,⟨⟨Z768,Z3473,Z768,Z768⟩,⟨Z1416,Z4030,Z1416,Z1416⟩,(R u7 Z1976 7),Z2661⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u115 Z2838 115),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z3735,Z985,Z985⟩,⟨Z1537,Z4133,Z1537,Z1537⟩,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R Z500 u43 43),(R (R Z3183 u58 58) u61 61),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1152 71),Z3902,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1695,Z2334⟩,⟨⟨(R u6 Z642 6),Z3321,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1353,Z3976,Z1353,Z1353⟩,(R Z1874 u5 5),Z2459⟩,⟨⟨(R u1 Z798 1),Z3531,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4048,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2013,(R (R Z2726 u49 49) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2736,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3563,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4054,Z1457,Z1457⟩,Z2023⟩,⟨⟨(R u71 Z303 71),Z2859,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1001 u116 116),Z3756,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨Z1543,(R Z4139 u127 127),Z1543,Z1543⟩,Z2234⟩,⟨⟨(R u107 Z507 107),Z3192,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1163,Z3907,Z1163,Z1163⟩,Z1704,Z2340⟩,⟨⟨(R u6 Z653 6),Z3327,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1362,Z3981,Z1362,Z1362⟩,Z1881,Z2464⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2764,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3610,Z875,Z875⟩,⟨Z1483,Z4073,Z1483,Z1483⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2893,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3803,Z1043,Z1043⟩,⟨(R Z1585 u127 127),Z4162,(R Z1585 u127 127),(R Z1585 u127 127)⟩,(R u107 Z2256 107)⟩,⟨⟨Z553,Z3231,Z553,Z553⟩,⟨Z1200,Z3925,Z1200,Z1200⟩,Z1742,Z2363⟩,⟨⟨(R u7 Z695 7),Z3382,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z3999,Z1384,Z1384⟩,(R u6 Z1914 6),Z2485⟩⟩,⟨⟨⟨Z161,Z2786,Z161,Z161⟩,⟨(R Z924 u51 51),Z3644,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1505,Z4091,Z1505,Z1505⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z424,(R u59 (R u57 Z3003 57) 59),Z424,Z424⟩,⟨Z1079,Z3860,Z1079,Z1079⟩,Z1620,Z2278⟩,⟨⟨Z584,Z3278,Z584,Z584⟩,⟨(R u121 Z1260 121),Z3945,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u115 (R u107 Z1789 107) 115),Z2384⟩,⟨⟨Z735,Z3434,Z735,Z735⟩,⟨Z1405,Z4017,Z1405,Z1405⟩,(R u70 Z1949 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2806,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,Z3688,Z964,Z964⟩,⟨Z1525,Z4111,Z1525,Z1525⟩,(R Z2168 u122 122)⟩,⟨⟨Z459,(R u121 Z3148 121),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3882,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1644 1),Z2323⟩,⟨⟨Z622,Z3309,Z622,Z622⟩,⟨Z1312,Z3963,Z1312,Z1312⟩,Z1840,Z2435⟩,⟨⟨Z777,Z3500,Z777,Z777⟩,⟨Z1421,Z4035,Z1421,Z1421⟩,(R u71 Z1991 71),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2751 u113 113),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3569,Z845,Z845⟩,⟨Z1465,Z4059,Z1465,Z1465⟩,Z2034⟩,⟨⟨(R u71 Z311 71),Z2863,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1006,Z3761,Z1006,Z1006⟩,⟨Z1550,Z4144,Z1550,Z1550⟩,Z2238⟩,⟨⟨(R u107 Z516 107),Z3199,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1174,Z3911,Z1174,Z1174⟩,Z1716,Z2345⟩,⟨⟨(R u70 Z667 70),Z3335,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1372 u123 123),Z3985,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1889,Z2469⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2768,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3616,Z882,Z882⟩,⟨Z1487,Z4077,Z1487,Z1487⟩,(R u121 Z2096 121)⟩,⟨⟨(R u1 Z379 1),Z2901,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3817,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1601,(R Z4166 u127 127),Z1601,Z1601⟩,Z2260⟩,⟨⟨Z561,Z3266,Z561,Z561⟩,⟨Z1210,Z3931,Z1210,Z1210⟩,Z1746,Z2368⟩,⟨⟨(R u7 Z704 7),Z3388,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1388,Z4005,Z1388,Z1388⟩,(R u6 Z1921 6),Z2553⟩⟩,⟨⟨⟨Z187,Z2791,Z187,Z187⟩,⟨Z929,Z3652,Z929,Z929⟩,⟨Z1510,Z4097,Z1510,Z1510⟩,Z2145⟩,⟨⟨Z433,(R u59 Z3058 59),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3864,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1626,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z596,Z3282,Z596,Z596⟩,⟨Z1286,Z3949,Z1286,Z1286⟩,Z1818,Z2392⟩,⟨⟨Z749,Z3441,Z749,Z749⟩,⟨Z1409,Z4021,Z1409,Z1409⟩,Z1958,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2814,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3707,Z974,Z974⟩,⟨Z1530,Z4116,Z1530,Z1530⟩,(R u107 Z2201 107)⟩,⟨⟨Z468,Z3158,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3886,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),Z2327⟩,⟨⟨(R Z630 u69 69),(R Z3313 u127 127),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1320 u122 122),Z3969,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1849 u116 116),Z2445⟩,⟨⟨Z786,Z3510,Z786,Z786⟩,⟨Z1426,Z4040,Z1426,Z1426⟩,(R u71 Z1999 71),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3585,Z856,Z856⟩,⟨Z1475,Z4063,Z1475,Z1475⟩,Z2042⟩,⟨⟨Z315,Z2881,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3775,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1563,Z4149,Z1563,Z1563⟩,Z2242⟩,⟨⟨Z533,(R Z3206 u122 122),Z533,Z533⟩,⟨Z1184,Z3915,Z1184,Z1184⟩,Z1724,Z2354⟩,⟨⟨(R u70 Z674 70),Z3352,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,Z3989,Z1376,Z1376⟩,(R Z1900 u69 69),Z2473⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3620,Z892,Z892⟩,⟨Z1492,Z4082,Z1492,Z1492⟩,(R u121 (R u107 Z2104 107) 121)⟩,⟨⟨(R u65 Z402 65),Z2909,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z3828,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1609,Z2264⟩,⟨⟨Z569,Z3270,Z569,Z569⟩,⟨Z1215,Z3935,Z1215,Z1215⟩,(R u107 Z1774 107),Z2374⟩,⟨⟨(R u71 Z720 71),Z3417,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1392,Z4009,Z1392,Z1392⟩,Z1926,(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2796,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z937 115),Z3658,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1514,(R Z4101 u127 127),Z1514,Z1514⟩,Z2154⟩,⟨⟨Z443,(R (R (R Z3099 u116 116) u122 122) u123 123),Z443,Z443⟩,⟨(R u70 Z1100 70),Z3874,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1632,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z607,Z3301,Z607,Z607⟩,⟨(R (R Z1294 u25 25) u58 58),Z3953,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1823,(R u107 Z2409 107)⟩,⟨⟨Z758,Z3456,Z758,Z758⟩,⟨Z1413,Z4027,Z1413,Z1413⟩,(R u7 Z1971 7),Z2658⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u115 Z2833 115),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3713,Z978,Z978⟩,⟨Z1534,Z4121,Z1534,Z1534⟩,(R u107 Z2211 107)⟩,⟨⟨Z473,(R (R Z3180 u58 58) u61 61),Z473,Z473⟩,⟨(R u71 Z1146 71),Z3898,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1681 65),Z2331⟩,⟨⟨(R u6 Z635 6),Z3318,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1343 u25 25),Z3973,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1860,Z2456⟩,⟨⟨Z791,Z3517,Z791,Z791⟩,⟨Z1431,Z4045,Z1431,Z1431⟩,(R u71 Z2004 71),(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3595,Z868,Z868⟩,⟨Z1479,Z4068,Z1479,Z1479⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2885,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3782,Z1035,Z1035⟩,⟨Z1572,Z4158,Z1572,Z1572⟩,(R u107 Z2252 107)⟩,⟨⟨Z549,(R u59 Z3216 59),Z549,Z549⟩,⟨Z1193,Z3921,Z1193,Z1193⟩,Z1731,Z2359⟩,⟨⟨Z682,Z3375,Z682,Z682⟩,⟨Z1380,Z3993,Z1380,Z1380⟩,(R Z1904 u69 69),Z2479⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3632,Z897,Z897⟩,⟨Z1497,Z4087,Z1497,Z1497⟩,Z2117⟩,⟨⟨(R u65 Z409 65),(R u121 Z2941 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1073 6),Z3832,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1613,Z2268⟩,⟨⟨Z577,Z3274,Z577,Z577⟩,⟨(R u121 Z1252 121),Z3940,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u115 (R u107 Z1780 107) 115),Z2379⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1400,(R Z4013 u127 127),Z1400,Z1400⟩,(R u70 Z1941 70),Z2586⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2802,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3668,Z951,Z951⟩,⟨Z1519,Z4106,Z1519,Z1519⟩,(R Z2164 u122 122)⟩,⟨⟨Z451,(R (R Z3103 u116 116) u123 123),Z451,Z451⟩,⟨Z1110,Z3878,Z1110,Z1110⟩,Z1637,Z2311⟩,⟨⟨Z613,Z3305,Z613,Z613⟩,⟨Z1303,Z3957,Z1303,Z1303⟩,Z1827,(R u107 Z2415 107)⟩,⟨⟨Z769,Z3479,Z769,Z769⟩,⟨Z1417,(R Z4031 u127 127),Z1417,Z1417⟩,(R u7 Z1977 7),Z2662⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u115 Z2839 115),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3737,Z988,Z988⟩,⟨Z1538,Z4135,Z1538,Z1538⟩,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z501,(R Z3184 u58 58),Z501,Z501⟩,⟨(R u71 Z1153 71),Z3903,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1696,Z2335⟩,⟨⟨(R u6 Z647 6),Z3322,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,(R Z3977 u127 127),Z1354,Z1354⟩,(R Z1875 u5 5),Z2460⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3534,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4049,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2016,Z2728⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474016 ok2474016)
