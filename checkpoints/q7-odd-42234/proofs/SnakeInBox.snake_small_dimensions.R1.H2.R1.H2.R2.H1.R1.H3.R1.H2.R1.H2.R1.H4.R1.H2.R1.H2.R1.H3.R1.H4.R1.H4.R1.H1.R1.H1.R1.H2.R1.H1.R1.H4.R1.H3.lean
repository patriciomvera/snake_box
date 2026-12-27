import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2473586 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 138551351017536) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769540) (lf 130857723322538)) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (lf 91882494649641645491191824) (lf 62128917192781) (lf 1080995317913796782)) (node (node (lf 6241361947) (lf 1187975) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 53332555816989) (lf 70927023726655)) (node (node (lf 11476983971) (lf 1187966) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268288176160) (lf 1612349146718330918) (lf 3162383))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 15704342614) (lf 3020251173) (lf 3020251173)) (lf 15705145547) (lf 68727060930637)) (node (node (lf 10537345173) (lf 3359103) (lf 10537345173) (lf 10537345173)) (lf 103366442385556) (lf 1777813) (lf 141303419363561)) (node (node (lf 1302559) (lf 1106010) (lf 1302559) (lf 1302559)) (lf 11658900734477227884572) (lf 53332690001999) (lf 70927023743073)) (node (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 66528037642343) (lf 3424537))) (node (node (node (lf 368657) (lf 3318163) (lf 368657) (lf 368657)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1253401) (lf 11274616837) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 53332287348809) (lf 1024101)) (node (node (lf 14966579355) (lf 1106046) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 53332555800657) (lf 141304224686305)) (node (node (lf 127005875314855) (lf 109963377180726) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 132506789404901) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 15301640197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 136904298930377) (lf 1153058409375531192)) (node (node (lf 123708011454623) (lf 1187930) (lf 123708011454623) (lf 123708011454623)) (lf 96111964126363120197550110) (lf 59930162274341) (lf 3227907)) (node (node (lf 89464347790445215167578120) (lf 125356808634426) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1646665) (lf 136905372803273) (lf 3424567)))) (node (node (node (node (lf 10872733828) (lf 3195205) (lf 10872733828) (lf 10872733828)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 663569) (lf 3424633) (lf 663569) (lf 663569)) (lf 132504104607913) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 4093878293) (lf 11275395112) (lf 4093878293) (lf 4093878293)) (lf 1414164371814563866) (lf 15101305037) (lf 1720445434923302974)) (node (node (lf 55528357437477) (lf 105563317338136) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744829) (lf 131407277777095) (lf 3293455))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 1032278) (lf 7315267629) (lf 7315267629)) (lf 5167996997) (lf 132507057873125)) (node (node (lf 30238247673875) (lf 3473791) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973103861782) (lf 14832836757) (lf 141303419347177)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 69825498701855) (lf 70926889590881)) (node (node (lf 56627600613411) (lf 11274993704) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 66527500754985) (lf 3244315))) (node (node (node (lf 630813) (lf 3473761) (lf 630813) (lf 630813)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 8707854109071898132676) (lf 9298240007368016167116)) (node (node (lf 48929945346057) (lf 12482723845) (lf 48929945346057) (lf 48929945346057)) (lf 66524279136281) (lf 48934106505241) (lf 8121032793)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 106390194929471083827036192) (lf 141303956250817)) (node (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 136905372803303) (lf 3424553))) (node (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 61030076833839)) (node (node (lf 1269787) (lf 15704342533) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 1117015867454455960) (lf 8389500989)) (node (node (lf 123708011454617) (lf 15302008932) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 130307766132901) (lf 3482023)) (node (node (lf 128104447402149) (lf 136351925076026) (lf 128104447402149) (lf 128104447402149)) (lf 99135754527523827993837576) (lf 8855486620552901755048) (lf 3391803)))) (node (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 129204361715875) (lf 131954818023496) (lf 129204361715875) (lf 129204361715875)) (lf 58829979639883) (lf 68726792478821)) (node (node (lf 1712273) (lf 3539321) (lf 1712273) (lf 1712273)) (lf 12685090981) (lf 132505178579145) (lf 62129454063665)) (node (node (lf 14832345243) (lf 12483354682) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 139103322218653) (lf 2105473)) (node (node (lf 125905424130211) (lf 123155503644696) (lf 125905424130211) (lf 125905424130211)) (lf 106115557171361) (lf 127558852591782) (lf 3424531))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 15704342618) (lf 11879686315) (lf 11879686315)) (lf 6241787981) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 1105925) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 52232775720983) (lf 9445818464107210014928)) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 69825364451407) (lf 70926889394241)) (node (node (lf 30239724199971) (lf 126455112319016) (lf 30239724199971) (lf 30239724199971)) (lf 55530505183301) (lf 62129454227497) (lf 3178785))) (node (node (node (lf 1417361) (lf 3375461) (lf 1417361) (lf 1417361)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 6376005711) (lf 9298240007367613317292)) (node (node (lf 84628054144109948558278664) (lf 13422362629) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279021593) (lf 66526963769369) (lf 141303956185305)) (node (node (lf 35736342732825) (lf 12483436602) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956087) (lf 123709622460577) (lf 1157563659344281792)) (node (node (lf 8486322024707362447494) (lf 136351656640566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630687948871) (lf 136904835915945) (lf 3162411))) (node (node (node (lf 1695889) (lf 3342701) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 16912466044) (lf 35737416622121) (lf 35737416622121)) (lf 16040845519) (lf 69826438291503)) (node (node (lf 50031738740763) (lf 16643981317) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 52232909840411) (lf 141304224653501)) (node (node (lf 8265006124671624741008) (lf 15704662122) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 864796144299262110) (lf 129757943210148) (lf 3178761)) (node (node (lf 8560081976655523119240) (lf 12885606464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 110514274869385) (lf 61030211084363) (lf 3277119)))) (node (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 1053937981860438178) (lf 737366) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328519692063703115) (lf 68726792478765)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 12617973924) (lf 8855378520966094717072) (lf 111225898279995991998988336)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 1826911) (lf 70927023841345)) (node (node (lf 11611218085) (lf 131951596797976) (lf 11611218085) (lf 11611218085)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3227925))) (node (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 1032282) (lf 11879686309) (lf 11879686309)) (lf 14027432139) (lf 139104127639725)) (node (node (lf 84022336846697872777953286) (lf 1089553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 1540279456911376406) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 16980123837) (lf 15034212558) (lf 70926084087873)) (node (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 66528037642313) (lf 3178789))) (node (node (node (lf 1679493) (lf 3408231) (lf 1679493) (lf 1679493)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 7449731147) (lf 62129856929871)) (node (node (lf 84628054252200188107194376) (lf 737285) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16711622839) (lf 15101272217) (lf 140754200363224)) (node (node (lf 87045020344130017658339344) (lf 13422960712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216705583) (lf 9445746397716005126304) (lf 3162371)) (node (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (lf 127007486189767) (lf 132506789388457) (lf 3178801))) (node (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 12483526811) (lf 1032197) (lf 12483526811) (lf 12483526811)) (lf 9150449853405433495704) (lf 1558297154224209946) (lf 140754468831420)) (node (node (lf 2886000675) (lf 16644186232) (lf 2886000675) (lf 2886000675)) (lf 35738356162593) (lf 1892455) (lf 3244301)) (node (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 1630363545496281130) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994520702001000833058) (lf 12885934144) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 62128917192777) (lf 1080995317913600174)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 1414164371881812010) (lf 68725987057741) (lf 69826438225983)) (node (node (lf 93469629776035) (lf 92369177608216) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228421268019740704) (lf 1612345848116068390) (lf 3211535))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 4094009387) (lf 16107044950) (lf 4094009387) (lf 4094009387)) (lf 15705161931) (lf 68727060930605)) (node (node (lf 1253525) (lf 3383707) (lf 1253525) (lf 1253525)) (lf 1499191) (lf 1810629) (lf 132507192074449)) (node (node (lf 2214846491) (lf 15033171975) (lf 2214846491) (lf 2214846491)) (lf 12953559227) (lf 69825498701911) (lf 70927023743041)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 62129454243913) (lf 3473689))) (node (node (node (lf 630801) (lf 3375457) (lf 630801) (lf 630801)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 31338296188951) (lf 11275378728) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023607) (lf 66526963769431) (lf 2039929)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401632412) (lf 106390194929471084095537232) (lf 141304224686273)) (node (node (lf 100617059360931) (lf 12214517814) (lf 100617059360931) (lf 100617059360931)) (lf 43435608825923) (lf 136904835916005) (lf 3309863))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 15301910628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 123709622395033) (lf 2072701)) (node (node (lf 106113677893785) (lf 15033171985) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 6778560549) (lf 3326211)) (node (node (lf 89464347826474012186542088) (lf 126456320278586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 48933703852103) (lf 136905372803241) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443753096) (lf 62129722712165)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 132505178595533) (lf 70926084202545)) (node (node (lf 6241624093) (lf 12214255623) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 16980386013) (lf 14093889002892771967038)) (node (node (lf 10773096719422698307588) (lf 109961363914776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 141300197744825) (lf 128108608413863) (lf 3326223))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 4094009381) (lf 15033172058) (lf 4094009381) (lf 4094009381)) (lf 6241755211) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 3506559) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501730326) (lf 14564237461) (lf 132507057856721)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 52232909938767) (lf 70926889590849)) (node (node (lf 30239724216359) (lf 11275026472) (lf 30239724216359) (lf 30239724216359)) (lf 1450199766641705027) (lf 57731273269289) (lf 3277083))) (node (node (node (lf 630829) (lf 3490145) (lf 630829) (lf 630829)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 1695823) (lf 9298240007368016167084)) (node (node (lf 48932092846103) (lf 12483338298) (lf 48932092846103) (lf 48932092846103)) (lf 35737953443865) (lf 66526426882073) (lf 8121032761)) (node (node (lf 35736342749209) (lf 12214255633) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 106390194929469984315408416) (lf 141303956119745)) (node (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630151028807) (lf 132506789404873) (lf 3457321))) (node (node (node (lf 9961593105864873607174) (lf 3506539) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040583343) (lf 16107159664) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 69826438324303)) (node (node (lf 50029859676187) (lf 15704563818) (lf 50029859676187) (lf 50029859676187)) (lf 12416524441) (lf 52233044189259) (lf 68726792364093)) (node (node (lf 7084274890716363292816) (lf 15435874321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 128108474179749) (lf 3514795)) (node (node (lf 128104984289445) (lf 138550948364346) (lf 128104984289445) (lf 128104984289445)) (lf 99135754527527676485877768) (lf 9150666052579047833768) (lf 3440955)))) (node (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 58829979607107) (lf 59930565189709)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 12685090965) (lf 132506252353741) (lf 111225898279995991999184976)) (node (node (lf 10805813397) (lf 12885426183) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 16980353229) (lf 70927023841401)) (node (node (lf 11611185315) (lf 125354526933016) (lf 11611185315) (lf 11611185315)) (lf 141300197728441) (lf 1071984270166769830) (lf 3490067))) (node (node (node (lf 79790579942186610048679940) (lf 3473751) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234469) (lf 16107044954) (lf 11611234469) (lf 11611234469)) (lf 7315529805) (lf 130307900350669)) (node (node (lf 47830836371475) (lf 1089543) (lf 47830836371475) (lf 47830836371475)) (lf 104465954168998) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 86441664369572614550798358) (lf 16107044871) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 69825364451359) (lf 70926621089889)) (node (node (lf 56628003266595) (lf 128654135607336) (lf 56628003266595) (lf 56628003266595)) (lf 11953832472922519257092) (lf 66527500738633) (lf 3211553))) (node (node (node (lf 1679505) (lf 3391845) (lf 1679505) (lf 1679505)) (node (lf 4228243495) (lf 15301853284) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 1957999)) (node (node (lf 84628054252200188107210772) (lf 13422862408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953526455) (lf 66526426767385) (lf 141303956185273)) (node (node (lf 53328528777241) (lf 12885426193) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 9445746397716005191888) (lf 1157563659344150720)) (node (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3260715))) (node (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 62125695688745) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 50031738707987) (lf 16644087928) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184553) (lf 1558297154291458122) (lf 141304224522429)) (node (node (lf 1335331) (lf 16107044881) (lf 1335331) (lf 1335331)) (lf 864796144030826654) (lf 127558718357668) (lf 3227913)) (node (node (lf 8560118005452542083208) (lf 12885639232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013063) (lf 59930564976683) (lf 3309887)))) (node (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 1053944579064430763) (lf 15033172054) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328519692063694914) (lf 68727060930661)) (node (node (lf 1243008891726479364) (lf 3416479) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12617973908) (lf 8855446076609906966672) (lf 111225898279995991730552880)) (node (node (lf 14832345237) (lf 704519) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 53332690034775) (lf 70927023808625)) (node (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545776) (lf 66527500755045) (lf 3211543))) (node (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 13758980293) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 1187973) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 12617996333166656798742) (lf 9445818463007429755056)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 15034212510) (lf 141304224751857)) (node (node (lf 100616656707747) (lf 11275321384) (lf 100616656707747) (lf 100616656707747)) (lf 15369576645) (lf 66528037642281) (lf 3195173))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 6375989319) (lf 62129856929839)) (node (node (lf 119307280507029) (lf 1089626) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 16711885001) (lf 140754200363192)) (node (node (lf 87046200935750735069642768) (lf 704529) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705567) (lf 9445746397715736690848) (lf 3187075)) (node (node (lf 57727649128487) (lf 12482953274) (lf 57727649128487) (lf 57727649128487)) (lf 113263121064070) (lf 136904835899593) (lf 3211569))) (node (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 12483543195) (lf 1089662) (lf 12483543195) (lf 12483543195)) (lf 1531963) (lf 1810525) (lf 140754468700348)) (node (node (lf 1306066984232058915) (lf 16912449553) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96716463925156082222497824) (lf 61029942616135) (lf 3260685)) (node (node (lf 32438613270563) (lf 128655746220096) (lf 32438613270563) (lf 32438613270563)) (lf 119310502109321) (lf 1630363545428901930) (lf 3440961))))) (node (node (node (node (node (lf 1335429) (lf 3424579) (lf 1335429) (lf 1335429)) (node (lf 10994736874783114616866) (lf 13422477384) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560226109437932765320) (lf 129758144315562)) (node (node (lf 270353) (lf 3375481) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 1080995317645164718)) (node (node (lf 4093911069) (lf 10201653272) (lf 4093911069) (lf 4093911069)) (lf 1414164371881811994) (lf 68725987057693) (lf 1720445434923434078)) (node (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (lf 96718788228420168508112928) (lf 13208364209916567142438) (lf 3244303))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 16643981398) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 110016824868412175078228012)) (node (node (lf 1286293) (lf 3408255) (lf 1286293) (lf 1286293)) (lf 34638441930791) (lf 1810581) (lf 132507192074417)) (node (node (lf 2214846487) (lf 15033491552) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 53332690001951) (lf 70927023611969)) (node (node (lf 25841275035683) (lf 105564391079976) (lf 25841275035683) (lf 25841275035683)) (lf 4765294659) (lf 62129454243881) (lf 3490073))) (node (node (node (lf 630789) (lf 3408225) (lf 630789) (lf 630789)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 139104127590605)) (node (node (lf 48930482233367) (lf 12214255621) (lf 48930482233367) (lf 48930482233367)) (lf 31339772715033) (lf 53332287348761) (lf 8658034793)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 106390194929471084095537184) (lf 141304224555201)) (node (node (lf 127005338427555) (lf 12214550582) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 128108608659657) (lf 3375401))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 15704506474) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 15435874309) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 136904298930329) (lf 8658067565)) (node (node (lf 123705863938201) (lf 15033573472) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 13134568226422339960868) (lf 3350935)) (node (node (lf 89464347826477860678582280) (lf 128655343566906) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485877828) (lf 136904835670185) (lf 3506487)))) (node (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 126457259802696) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 68727060930667)) (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (lf 8855234388183685070992) (lf 132506252353743) (lf 62129856716849)) (node (node (lf 10537361557) (lf 12214919222) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 15101304989) (lf 14093889002892771967038)) (node (node (lf 10773348923200854310916) (lf 10201251864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 141300197744817) (lf 130857454854342) (lf 3358995))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 15301640282) (lf 7315365933) (lf 7315365933)) (lf 7315497035) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 3539327) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 14832672917) (lf 141303419347153)) (node (node (lf 4228112407) (lf 15436144742) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 69825364451415) (lf 70926889525345)) (node (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 66528037642341) (lf 3490079))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 5436465227) (lf 8855504637150434525356)) (node (node (lf 48930482233353) (lf 12885426181) (lf 48930482233353) (lf 48930482233353)) (lf 66524816023593) (lf 66526963769417) (lf 8120901689)) (node (node (lf 53328528793625) (lf 12215001142) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 141302345474257) (lf 141303419248833)) (node (node (lf 8486285992611741450374) (lf 128655075131446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 132506789404841) (lf 3506473))) (node (node (node (lf 1302673) (lf 3539307) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 16107044869) (lf 50031738724379) (lf 50031738724379)) (lf 16711622825) (lf 52233044189211) (lf 14020102025498287898684)) (node (node (lf 8264866511433774596240) (lf 15436226662) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 130307497435301) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 12483280954) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485861384) (lf 9150666052578913616040) (lf 3522875)))) (node (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 12416491669) (lf 132506252353737) (lf 111225898279995991999184944)) (node (node (lf 12684894365) (lf 12886007872) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 16980353181) (lf 70927023841393)) (node (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728433) (lf 130857387475110) (lf 3178773))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992683) (lf 16643981402) (lf 12684992683) (lf 12684992683)) (lf 6241755205) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 139269) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 1540282755513507910) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 16107233392) (lf 10805829787) (lf 10805829787)) (lf 12953559213) (lf 69825364418639) (lf 70926621089857)) (node (node (lf 56628540137507) (lf 131952670539816) (lf 56628540137507) (lf 56628540137507)) (lf 11953940561512599404548) (lf 66527500738601) (lf 3277089))) (node (node (node (lf 1286277) (lf 3424613) (lf 1286277) (lf 1286277)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 5302214727) (lf 62129856929895)) (node (node (lf 84628054252196339615170568) (lf 704517) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416639145) (lf 15101272265) (lf 141303956054201)) (node (node (lf 53330676293661) (lf 12886089792) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 8302034753247350751392) (lf 1157563658807279808)) (node (node (lf 1384489) (lf 12214845494) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 136905372803301) (lf 3309867))) (node (node (node (lf 1433735) (lf 3375473) (lf 1433735) (lf 1433735)) (lf 62126769446959) (lf 1712209) (lf 132507192090831)) (node (node (lf 10404368998033204142098) (lf 16912449541) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 1558297154291458074) (lf 139104127525053)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 860289795624386718) (lf 129757741613220) (lf 3178765)) (node (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906183) (lf 61030076604459) (lf 3350935)))) (node (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 15301640278) (lf 1417261) (lf 1417261)) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 1243008891927830532) (lf 3441021) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 12349374612) (lf 1810649) (lf 111225898279994892218925104)) (node (node (lf 14832607389) (lf 1106006) (lf 14832607389) (lf 14832607389)) (lf 68723839311917) (lf 69825498701915) (lf 70927023808609)) (node (node (lf 15369314469) (lf 138548666662936) (lf 15369314469) (lf 15369314469)) (lf 9445602264933595545760) (lf 57731273498697) (lf 3375385))) (node (node (node (lf 7379454313395251101828) (lf 3440987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 14832738507) (lf 132507057823949)) (node (node (lf 86871620378758) (lf 10200743941) (lf 86871620378758) (lf 86871620378758)) (lf 1515577) (lf 1540282755446259734) (lf 1024121)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 14966964382) (lf 141304224751841)) (node (node (lf 127004935774371) (lf 102266795671606) (lf 127004935774371) (lf 127004935774371)) (lf 15369609413) (lf 62129453998121) (lf 3227941))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (node (lf 12819243183) (lf 15436071014) (lf 12819243183) (lf 12819243183)) (lf 7449731143) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 15033171973) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719513) (lf 14564270233) (lf 140754200232120)) (node (node (lf 87046201075363972919820304) (lf 1187926) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216672815) (lf 9445746396616225063072) (lf 3195139)) (node (node (lf 89462576903014139050622984) (lf 12482986042) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 126457260597382) (lf 136904835899561) (lf 3359031))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 53332555817037) (lf 139104060407996)) (node (node (lf 11208532131) (lf 16912621692) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241712) (lf 61029808136231) (lf 3293453)) (node (node (lf 58827831877675) (lf 131954281152576) (lf 58827831877675) (lf 58827831877675)) (lf 128106595131529) (lf 131407546245291) (lf 3473729))))) (node (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 13422510152) (lf 102816082665643) (lf 102816082665643)) (lf 8560262138234951729288) (lf 130857655943338)) (node (node (lf 401425) (lf 3408249) (lf 401425) (lf 401425)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 1076488969238724782)) (node (node (lf 6241394717) (lf 11274616839) (lf 6241394717) (lf 6241394717)) (lf 1414163272302936090) (lf 12839492372788972978204) (lf 1720445434923434046)) (node (node (lf 55528088969251) (lf 102264782405656) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421873) (lf 1612349146650951718) (lf 3260687))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 4094042157) (lf 16912449622) (lf 4094042157) (lf 4094042157)) (lf 5436448843) (lf 110016824881924623227781164)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 1396149973103861798) (lf 1613973) (lf 132507191877809)) (node (node (lf 4228128799) (lf 15301640199) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 69825498701903) (lf 70926889590897)) (node (node (lf 30239321546787) (lf 109962437656616) (lf 30239321546787) (lf 30239321546787)) (lf 5033730115) (lf 66527500755017) (lf 3522841))) (node (node (node (lf 368669) (lf 3440993) (lf 368669) (lf 368669)) (node (lf 3288719403) (lf 15033417824) (lf 3288719403) (lf 3288719403)) (lf 15906611405) (lf 139104127590573)) (node (node (lf 31337759301641) (lf 12214902838) (lf 31337759301641) (lf 31337759301641)) (lf 66524279136297) (lf 66526426882121) (lf 8658034777)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 106390194929471084095471648) (lf 141303956250849)) (node (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 128108608659625) (lf 3408169))) (node (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 15436128358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 136903761928345) (lf 8389501021)) (node (node (lf 123708011454621) (lf 15301640209) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 130307766132933) (lf 3449251)) (node (node (lf 89464347826477860678565896) (lf 131953878499386) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135164195684672269221896) (lf 9150666052579048063144) (lf 3522871)))) (node (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (lf 8855301943827497320592) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 139103322218701) (lf 1720444884026638398)) (node (node (lf 11342749859) (lf 10201284632) (lf 11342749859) (lf 11342749859)) (lf 141300197744801) (lf 130857454854310) (lf 3391763))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 15435874394) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436448837) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 57349) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 120960776175764) (lf 132506789224625)) (node (node (lf 6375596055) (lf 15704342535) (lf 6375596055) (lf 6375596055)) (lf 16980091067) (lf 52232909938719) (lf 70926889525313)) (node (node (lf 56628540153895) (lf 125355600674856) (lf 56628540153895) (lf 56628540153895)) (lf 55530236715075) (lf 62129454227529) (lf 3522847))) (node (node (node (lf 1286289) (lf 3539297) (lf 1286289) (lf 1286289)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 84626873552489231146975240) (lf 12885991488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023577) (lf 53332287234073) (lf 13872528070709319761976)) (node (node (lf 53330676293663) (lf 12482723857) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 141302345474209) (lf 1157563659344281824)) (node (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630687883331) (lf 136904835915977) (lf 3522857))) (node (node (node (lf 1433745) (lf 3309933) (lf 1433745) (lf 1433745)) (node (lf 62125695688749) (lf 16644030584) (lf 62125695688749) (lf 62125695688749)) (lf 16040714439) (lf 69826438291535)) (node (node (lf 50029859659795) (lf 16107217008) (lf 50029859659795) (lf 50029859659795)) (lf 16711622809) (lf 51133398212635) (lf 141304224653533)) (node (node (lf 8265006124671624773776) (lf 15704342545) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 129757943210180) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119310502125765) (lf 1925227) (lf 3277117)))) (node (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 837765199746654370) (lf 13422805064) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 1234000593027235859) (lf 3375485) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12684927125) (lf 8265082710607389065360) (lf 111225344864161882050265136)) (node (node (lf 14832378013) (lf 13422362631) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 1135030266232406172) (lf 70927023841377)) (node (node (lf 15369281699) (lf 128653061865496) (lf 15369281699) (lf 15369281699)) (lf 141300197728417) (lf 1908841) (lf 3195157))) (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218155) (lf 16912449626) (lf 15906218155) (lf 15906218155)) (lf 7315497029) (lf 139104127639757)) (node (node (lf 47832447049751) (lf 1187845) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1540282755513507862) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 12953559197) (lf 69825364418591) (lf 70926620958785)) (node (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (lf 13758963909) (lf 57731139051561) (lf 3391779))) (node (node (node (lf 1417349) (lf 3359079) (lf 1417349) (lf 1417349)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 6375989323) (lf 69826572574827)) (node (node (lf 84628054252200188107210760) (lf 1089622) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639129) (lf 16711950553) (lf 136904835801273)) (node (node (lf 53330676293657) (lf 13422362641) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 9445746397716005191840) (lf 1157561459784024256)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 98531217821735768159698950) (lf 132506789388489) (lf 3457325))) (node (node (node (lf 1695879) (lf 3408241) (lf 1695879) (lf 1695879)) (lf 35737416605737) (lf 53331750412361) (lf 132507192058063)) (node (node (lf 10604478619) (lf 16912523388) (lf 10604478619) (lf 10604478619)) (lf 136901614182553) (lf 12765570287955624935450) (lf 140754468831452)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 1581121) (lf 1062977070777794724) (lf 3195149)) (node (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107132035269) (lf 1630363545496281162) (lf 3375425)))) (node (node (node (node (lf 73735) (lf 3539273) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 15435874390) (lf 3288703019) (lf 3288703019)) (lf 13826097355) (lf 62129722662957)) (node (node (lf 10537345173) (lf 3506557) (lf 10537345173) (lf 10537345173)) (lf 12617810068) (lf 1777861) (lf 141303419363565)) (node (node (lf 8117414157133615939732) (lf 737287) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 53332690034719) (lf 70927023808577)) (node (node (lf 15369347237) (lf 10201579544) (lf 15369347237) (lf 15369347237)) (lf 9445602264933595480224) (lf 57731273498665) (lf 3408153))) (node (node (node (lf 237585) (lf 3277149) (lf 237585) (lf 237585)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 15906480331) (lf 132507057823917)) (node (node (lf 100066162565254) (lf 10201636888) (lf 100066162565254) (lf 100066162565254)) (lf 35737953558569) (lf 1777753) (lf 991333)) (node (node (lf 12819095707) (lf 1032199) (lf 12819095707) (lf 12819095707)) (lf 16980091053) (lf 1843297) (lf 141304224751809)) (node (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878649892996) (lf 66527500509225) (lf 3309861))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 7449862223) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 15033475168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 16711884953) (lf 136904768684216)) (node (node (lf 123705863954589) (lf 737297) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672799) (lf 1876069) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 123157785346106) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 126457663250566) (lf 128108474212521) (lf 3408183))) (node (node (node (lf 927837191354318982) (lf 3506545) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 1080995317913796814)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 11476967587) (lf 1032209) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241696) (lf 1612349146718330950) (lf 3326221)) (node (node (lf 58827831894059) (lf 136352327729216) (lf 58827831894059) (lf 58827831894059)) (lf 128107668971721) (lf 130857723322570) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p2473586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3140618acd16e223345b6876f0dba03044508b73163e23e41b58369068a22dc29f84b10e2e23d419c81e90536044c0b64ad989061522566cacd0e222c7c55f834515b223343a5874911ba23e44768523096222843b788430a92120c5904ad984ce1b4415e80c106ee0b2c46081c111ca2bd446e873d15b223d257ac377068a1b443888ad911ea1cec47688f915ea2c8626d88d095b322dc458800b0d82238426d819d00760a7414c81f70956029411d857700c218f41474acd857a1b7c2cb87111162004c0068b1f157e0d141338acd11820b2c466874b0e920e2446e88f911da0a64258817d114207343b785cf102a2e0a566c5970026003459d85d111a22b644724aa590ae228c40a44b391aa02c446280a7018a2a945c38b35119a0b7c36d8597001a003c59080d9029200445848abf16d60d141b481a30ede23e40f4885716f223d446081e30f9a1dac40e8acd11ca17242e788ed11a21c542594b35966a055c5b94b35801e003406c8b218f461da43e5881b164112ce009800d0f8a1f343b7876b1142207438484b307d12a964628b3511ba2c7c55f834503462a9259ac8c5167a055c466873f11ea2cd45844b3d801a003c06c879d0ede228458f8711068a2cf257ac013001a120c2d1865d15ea0fb25c3cb2711892e1633787049707234424183ec81970b6436f40c5818a032c46a4b818c7a01825bfc3390df52df644881e30f9f1db43e745878cba161a3e4c88b0f9122d616882cf1182233415e88b496f7004400681e30b2e16fc2dd85b511a223b447086bd11ea18ec5aac3bb0add2cc63208b54916b22d419c8b30916b0a640ce88b496e30af4009800d0596230455f81c10db623942cb85e511a22b665b883cd15b2217a5bcc6db1632165c2f285e311ca23444768b77879a2dd632e857e96e7135c46e4b718b2e068c0e085e511ca23445b7c3cd0b052db615e8b6b90a220543e280130022003455f8b2703461b6c2cb8b6b1182078456688e50b9e170c2e488d111c223b41f6868f0ac92b36009800d09b62b325b5c5970026003458c85e5159a239257acaf50e0d2da626b8af296cf19742cc858096cb0f3425a4b6386c60ad2591c1c10b1d2c860098011001a2afc16c81a30db6165c59181e31642234259ec8f90963148c38440cb8162231405384bf0996131426484b1019623c446e88d1164e2d8c388874b0e8e233447688f90e1222843b787f7167a0e0a5b1c345163d2d863828b5f95da210a5aec26700fd2d6e2e486d896b31c74293854908a7114c3824b23802200342cb85e516452d5e17486dc90a7226c4294b558c8601825a9ca910f892d464478b4f909a1e925a6c65d0e0d2d2e2f086d89693199c2c34b47914e2d163b387e1054d2d0e3ee8b4191461fda59fc76711112cf613e88c1167717945794b398e12117c3834b3786a20a9a59ac2df1162002c1c486c1166a23820f4c2df0e7e1b6c45b800b06722afc14c83a302fa07a411c828d0baa068259ac299032e0022588c2df0e962c42599caef0e112cc635e88f4965f198c3824b2d8ede22843844b2b86720b4c1ce4b29865e0c3a593c2d90db92c9616c8b1189ae1b72552c73d11f223d436088e109ae2afc16c86df1622170c4608aa511c92c8e0f188c09623165c47c81c10bca23944688b11079a22a442e858296430fa446083cd0382239258fc2d905692c763b487ca96031bec37b833f06822c0258dc64700c12c662e882f30db52c5e28986f69133226c44c4b158b861632589c74b0db12a96008800d05b21b7c36e85971622078c55288a096231c443a387070cba23b2587c5c30dbd2c3638e8b0b8a3a1c22584c2d305692c1e458800b15f206ec0044b05833a0a62581c6530b1d2c06322806095ff029c57c4afd85e60a240fa4afb8676018257cc2d5056d2bde39f86dc95eb2bb440a4af385da1b7a578c71b0cba1b3c3838aef910a2bb645188a095d72224574c88b10f122d635f88e0915f068c55f4001916a0004457806b03721e143e0c8830f812b9e39f8ae585be1b6a571c2e90db52b8639f8adf85be1b7256ec3bb08152b6e2e186d895b30fa456bc76b10392b5631886f895a7136c36c4ad19062222c4534acf85d21d2436d481191062042566c8d1079a0fa2565c6670e0d2b2629583d109692b1e1698ac0958b0f042bf4ac389f613ca560c33907452afe16c82b6957b172455dc7470db11f4e3d588730fa52ae64518856956f028c17786f305352ad61de84ab053e0cdc559c33500c12a8e21e8aa28407091c1014ab18ae615c4222863f00c12aae2378aaa955f08543034aad8c1617e2431c8a310c52aae135807e9553077c553c857154b228c3e24aa3887e1bda0dac0b7016a06d2550c2a70b022a7e3f1885d90fa21720dac1b5036e2a1e5438002953b0f042394a9b81620aa254cc1af054d2a5e1998a8c8f0718043038243087e01823bbc7830ebf01343af8776952b19542c047598eb2000a549c003009a1d6444987749523228c3ee4a8f90ae15fa546c6390c6e0182545c323061d2a261ab8706950f01ac3ae88950f052a163c1806a9507228c4424a818382164253fc0a3001229f60c7829c94f726fc53cc2cd134129de53b8a1b099a281253bc4c3098e282253aca75149e29642cc8a6694eb29d452485a1149929d62cd85ad14ad29ce50e84c31475) (ReplayFast.packedGroup 6 0x147438288a71142222c451885b1086303c4ac83bb158a100a377c78b093a258460f8091011a31344ba8c5512e21bbc2cb85db0b8617744ac896d1292195462b89650906318436e89750bb6256424185dd1292170c4b6859713022e3428e8705114e22a4445887d10b621ec62c869b129a09f45f34c618e221cfc4c089550a3a1c1413e8c5f91521a6c62ec87d10f5315e39e855a8ddf127436c86ef18ad316e2d18b2098b3165c2ee8c0098ab01c402986311893107c2ff478b80de01c43c58c4912f2315434285c318af128c2b74c5580de01c462a4c498f1601bc0388c4918ab18c43414c498f1625d43298961189225b44c0871b09f6142c4b2851d0e0a22844518843181e2564629c5c516a931263c5806f00e215e4342478b8ca612744b08c1f0122023427d863b189217bc339898112da31344bc8c4f12ca1e2c266895918a3175c5aa4c4f8e82156a626c63b0122023c39d85d50d751e2e28e88fd011e022c040871d0e0a229c45288a11116226c451885b111220ec42185430a8a313436782bd0b0215fc27984f50346113c1d484270246105c41287f50f1601ac0d689490bb207d2626c5970b4e15bc625c3bb12b1312631d8653093a2584048808f011a022c27d8c490b8215bc35d89810e221cec3a1874112f225544b2851d077612b43828959114e2284266888b11462224421854502ae251407382bd0d9e16fc1758948989301bc0388686988f06742e38572988b0d343834c438cba0f34620c8b50e0930fe05882c117be0d4461ecbf105512f765ee8b1e9583023c04682e915811e163c2806a98770f3425c4c398b8215ba563c2cf05922554563894c986f1af4285897c986b0b9c4aa4a8391422a0c3674c338b7e1b3a618c71d011e02343a189750b72303c423884b1116213444488ab0d9e1c2415e8345073130be35f8968985b2d7c2a24c2b8c761ada3adc2d10eb625221d0c3a112a930a6426884a984f100c4ac4c25811a022c17784df1829308e0ab8bdf17db30842a24be5859e2fb44a280a317c930863b48842983f01c4036853c983b1a4c60dc8a11833228c43a4c178d7a25f260ac0a301cd304e35e8978982319542bf4c0f8e66120c26685428ed71dac4254c0d81460be2605c157128930261878950980f024404786b90dde1ad2602c091011e1cec2e486b88ecf216c3b388a70e09300e0ab8544980325245ffc1af0b012ff6241854297f7229c3f0c88b0fc12fe64538bf79116216a5fac62b0d0d2fce32b85ff12e12b1e047808d158d1dae5de876b10fd2fc641a8bef909a1f925f6c08d01160af41678beb81ca25125f4c27d03c92f9e16f895497cb0234045806d120202f405f82d701cd2f8e3b4888497c301b402780f697bf02c425b4bdd80da240405e4bdb84fa1a525ecc08f01160b845cc4bd78cae1c12566c72515992f5617686da8eb7023c04582bd05921d6a5e9c1c70b292f460e38590979f055c56c4bcd8c9a1bf2585c34d16152006456837f0edb1db44004bcb879a2f26333857e978f148c3824bc58d8225f25e1c4830e5a1a725e0c2d905312efe2418692977b1ce4241869c9777023c04581c103d92ee63338580976f0b4c1d14bb585a21b3a5d9c6bf12f12ec60588baf868e0aa25d6c0a305392eae2e4873b0db51f763ee88a30f392ba657487a09753194c2c6475d912a1d725d3c1550eef1ddc0354ba5879a120c3498875151f228c5474ba38cce2daa5d0c2ed03ed1dd63ba804c973f1464387475b83ea07044a647598eb61d625cec1fd040213d427980ed01e6104c2078a928e171c8c1a6870a9043224c41042b182fa0ac414e4b178e862e6c57d8641162d2e6e37d86f90a2a2cc25ccc1c103e92bee19e8afa972f110c220856e972b19e40e2858e97232e445c9c50f0c8a1bda5c8cb1b0dee1be42888afa95472a8c20f4b87970e2e444d385b114152e462de85af135d2e3e50b85b714a52e1e5c38a4c971b25d439089809717165c00c801b11a616dc5c4c57311c52e1e50885b713692e0e5c18a0d0b6e26c25c1c59d0b3e269a5bdc72114dd2de619c829a96e712b4205481b90fa206a5b8c34703460a9a5b6c35709612dae1a8870696b30bbc36d4b3d89be1b72583c1a3056d1dbe3b7882d09692c0626f86de8f4b1e944784acd8a462ade1a887088f4b000445e87a514ff137c3e548cd8a4612c445acad109691fc644588308f970bbc36e47a5800222f426f8001117a0bbc05388b71162002c05180e30f4a29fc01e47a585de1b7c05185db07fa238425786c1156e23d23b4c8a31059030e13e81e68003030c47888b5000115ee03583610f0e21cc3f840c5833a17642b8400191aa02c446280c311e2029c00088cd1162002c35e88f505a60ce415b829902fa0022000c8d50162231405780c311e2031405386bf0d7a2c1c47088f5118223e445b800b000223742858b010e822b342dd88ec80031c7c007800d02ae148c06c879d0f421e8c3d2876f0ece1da43b5882d1142211c3e5888f096a12c43828b590d9e0d4c5bd857b00012cd6321833f0df11d961a0833f0ec92c861e6857e95eb06742ec86290ae12b361678011001e003438886cf111a223c3b4876b0f961e940f380d904fa055c476874111b9114e22884528ecb190403044b386460a620f4c06b0eca1e2a061c0a711aa02c446284b3057a)) (q (ReplayFast.packedGroup 6 0xed600983b4890b02242424033801a00ca04ec00f013912260448488890f02242434035801a00d2670c2e9096508c6047823099430b946504c79812231e25ecc5d117b12dee3998b7a87bf00b41ef43db805a0f6a1eec02d07b900f6013803c892f024424b449b8122126a24cc09109310a36047828c8517023c145416b811a05aa0b8c08d02e100e601380388077009c01d4203843e080a0b6c08d02d92aae0168aaa817b00a405e41d1805607420e5c02b039502fe01480be851f023c147416f811a05ba0e7c02b039d074e01581d2839b00ac0e643bf80360efa0d0c0190341337e2ee86de99bb063c0cc821899b7132c5ef423184620a3a66ccc1b0e0d335e35984650d7533561a2870699a72d7c2a4486990fa21a2668c03701cd333e0d183c10b2133361798ca4999722145768bd690cb226c43243b9877215da664c62d0c5e0182663c20d06191e063c0806a998b08dc10c4cc387d60fb41d283b49983095c12a82a68efb0134420877c997f14b425a4cbd8e2a120c60e8bc690f721ec43e88489033222c40c83ea9977059c1cf475d8eba000a405c8831015202644a88089973179427386e0996f179436d4cb598361a52659cad117bd32c627386de995f123c2aa4cad8cce1c12655c215061932a63ce80d6994f178c36d4ca58bba1b6a418c88b106212da60cc69310af306442b485b914e19742cc885a9947179436f4ca1833a12ca64fc3b90add3276189830d021e1e0a5c0c6090d39192e31f8b808c93192402f864a901f224c4074c9b8cba160264cc1c10565216e445885b0b01325e2d88bda992b0d5c1824c9395121c1c648c34d137d323e0e382ba987b017402d864c968302c461e8c88905b0b040ab8bdf06fe2d044164c8d8a6e1c22645cc1d1511322605884c90971321e5f78706990b216c44588a70e0d320e1ed846108de1ad2640c5150a26018263fc50f0a220182290c5210a92113c25a439387260e241594c7d890619542d1860d0d2531ee1b580bb056931e6221849698ef0afc63ac347054d31ce2f18bd496bb00ac5ae4c718baa15da3c0c8930f0131be51a84db140d1d96471876498db17846004c6b84fa1a72634c96d0b2e168c6008958984f024404583c1079a309a633c2950ae5319635d86b90c521a1a562c4db1589313e174875490ab222c42a47a191161e825f7cc4f115120765f7881c95831cfc5604c638e922d6a630c74916ad316613e838298af222c40c47e790061f9a627c85d0afd1bbe32e898087430e844b486ef1765302e25a857f180f21744194c018122022c480807107be10225fac091011e194c33386b70c5625c2377c6ef1301228662e87fc9097228c45087048ddf313c285896512c2147437783a1093a13ec425897518162d6c4b68c5712aa1c9438288a71142222c451885b10862fd4600894d18b21b725fac091011e01bc0388c0717ea1aea600c5970bc6300262cc2e30db225142f0815712b2133c2a24c578dde2b046274c0b8122023c32986b7180a18ac4b6866712e1212e4258ac112a9212e39089610a3a212c18a8b27129a0d4455b88a111461fdc36e82bd06fe0df40ab827d128a0bdc4a4484b92c214744b486f90c12316439080910116302c4b685990cba212c38483c1115221f443d86930d2a120c13e8959129217942044c0b8e421b642cb85cf0ba225644a4827d177a21d445188a116e712c44ae46ef8dde2572425c59916ea2fe438446ef98ae313c285896512c2260428e873f12aa1cec4ba86f30e221274048808d011613ec4258c61114e2294450888b1136228c418883b0fee13d407486ef17fa256460583c1097a12d405384c5128a039406f86d316e5302e3888091011a022c2018409095a17944a4827d07061b4c0738c0a97fb13045fe4bf38ca62fca630c4b118b32f84377484b8a3a212a62bcc4f0a1625944b089810a3a1cfc4aa873b12ea1bcc38883a1093a13ec4ae8c5718b2256426084830a86212e422884b1136213441d88ab09ea12c407486ee98b30af4048808d0116100c20484ad0bca039c4a482cb1289315e4b483c118ae25b42cc865d0ece2dd262bc2bd120201c436f85cf07b531565d68944989f0e845e2896898632cfc3674c0f8ca61c1a604c5c30b1d222626986ce874326044b0895d183e024424e808d009e014c1d085170ab625f429687110d7a25e43a3874b184a25d44aa894511122564562c5db15b922262648c3f129a0b6436f85c3188625b23c5c65d12e91bbe1a2834d18110e8624e8961183e0244046878b0dde25e41d08711111225d46038c4f0b82175c2ec87430b2e25944b68959129226044aa84cd0a3a0b343678885114620b45b2895c91131bbc4bc8c37111225644c086ef12f212744b084fb12ca2b742cb85c5158a25b25f3cbe30d9d222637789790d120e84379896109f6222461b8964911326044bc853f099a1474618875687431bbc4bc878b093a258460f8091011a13ec2ad896517ce25d4399888915ba25642dc8483074225244c0851d181e30ae0ce8570981f182431889710cae30745eb4add8122022c56e4be78122023c61548898b2e2f9c4b685c50b8e25644a483a1812202342ad8965099a1ccc04789810a3a303c423884b1116213444488ab0d9e1c2415e82cd068a0e825f3c091011a156c4b28981158b197439980910116) (q (ReplayFast.packedGroup 6 0x348448b4db98c621bf26dbc6310ae936d601983ea9a5b19946964db386b60d645424db188ee0f241f54daf869a36b618d8dab82ae0dfa095c3bb0ae50256095809501e936a6096812701ad369e00387ec9b4b001c41d4da38f5a0c1244fc89f1852151223ec50308f9368604984b69b3f17545724d9d8cce29626cdc7b3150a05646ccc4770a91003e26f898c801b003c006800101a9365e04a84b69b2b14d445a8b849b27199c51f4d919482195c51f4b47968e1c1a6c7c181042d35f62738d7c9b1b280c1a389d49b17020c04381e69b13093412a81de9b0f233c5988a8d1afd361632e89f88fa703d43e982049b0727dc6b085d50cba27f26c0ca4d0cae292a6bfc9fb0cae27f26bec5db0db135ee34a869304e6341a6bcc0b1130535de09d839e9aeb18a42f54d738c6a15d26b8c03107d935be2e085709adb187424086929ad72a3437c4d698cae2a226b3c7931159359651e865d1481358e32e8a889ac327dc2e189f89abf120c26785429abb0e941eb4d5b8906195c349496b92d624ac3bb4d598b7e282a6abc1ad03522a1a6aac7751aa713f423ec47d0a85354613e837c9a9f079c0f281750371353613e88b2954718c45518c810ded352e0d78bb89a93297c2418a0e9547191c37c82350c0218142358aa29a8f1dbc4424d459852150a6a1c7eb107a2e741814d41875a06142b94d3f95a21c1269ec76d115934ee1e68c0a9a7317542b84d3786ae2a6269ac2f50dc134ce1ab82a89a6322943824d2f88de0f6a696c2730d3534ae1ad83590eed34a62e486da845f062418b827703fa08ba693c4df1a4b0b8c36e4d2381e62a4a68bc4df1a2d348624183ea9a3f173c36c4d1d811202142a44d1b867a14542898a8d15f61be268cca3b143a146c516496192c2001c3eb48b184fa22c268bc2f50db908be30a822e867b1bdc37d833d151934560ac87630f69344e012845507aa000e001881285ff0bfc27a4d0f9a1e3444515852d1435344628e85231431343e5238a290a3628e2686ca4309fe28d2685c34706360df2684c9a50b6227f264ec2151939341e240847b0eed341635e883a9a07029419b829a9a0302c425d4cff99fe2684168898499ff0b24163898299fb273430889c899f70b4401881e699f3291c27f8a3899ef192c0308cf5877a15d2679c26504d2060a678c1c50b2931f64cc899518fa262a677c4c917bd33b60ab854699d711b41ef4b9199222e42674c34d06ae26fa648c70916ea3242673ca650c22294a672cb75139e2f5c4e64c498caa17da5c8c9d7156e26f2496c92d14be18445264b7586ae1c22578c48300620faa29dc019002e0a7229cc53b00f614e2350c6a10d5217fa4a0cbf1055524f649e8941099a134c4c84941941213444c5493d9486266c2678a12923b0edc2014915923a245249cc5b10b76293a01ec08b007924d649889a10582260a498c2cb057e2612496c60d0c36292a494ca3b09a2264a492ca3b09fe28b2490c98f0162271248ec91d1436132c4c8491d898613444c649199082130c44143f58b1e16541fa85ec922b290c51284c513352446016802b0b2924362cc89b092130a7414d823f0341241626d89018b9e1b7a47fc347057e0df247bc4db11b7176c36f48b98bfe08dc30348b382ae0b2c1c248b1868e0afc0d782a716860df2451c3bd1891226e3a28b90912b168457848938e2e2f1a445c59916e9002647780089107235c44a487d919e224a439c8c71115213647b88829083237c43e483b91e621ca41cc8fb109920d647588409047234c41d4805917e20e2401c8e710691fd647188228fdb230c40247e99196200a3ebc8db0fe9096645d87ec846322e43f44027802a009a00ec8b30039002e00587d680ff0964118403d802a00f201cc015007100ee00a803a8067020c0194035810600d2019c01f006500d600f8034800f001c03f4009926a002244ac91d0011224e48a8008911724340044883927a002243ec925001121ce49c8008909b250400448419262002241dc919001120e64828008906b24b4004482392520022402c9090011200e48880088feb248400447ed920200223f4c8ff001101d603a800880e701cc004402d805a0022015c02b0011009e0138008803b007400447d79162002203bc077001100a60148008809b1fd402640038fea000a035c84100d51dee439877a8ec721cc3b1476191061d823dec8830f791e6644187988ee7220c3b947d1912a208a3ddc8950f751e5e44a87968f6f224c3e843ab91160eaa3c4c88b0f1105ee44d817a812f226c04b47af913620ea3d6c89b0fd11dfe451877e8f4f228c41c4133900604ca3c9c8030fd91e4640187a68f1b21343c64787909a1e1a3c7c84d106908be43e822e875720141d5422f8fae08ba0bdc7b702f504ce3d781328f1b1eb409940978f1e025a3c4c791012d1e1e3c980968eff1e3404b406b8f1201aa3bdc78700d501363bf804c8ef31de402647638ef60132001c76300051d863b08002956b006c55a41b5804206d2641c02d190531f63968c7c8ecb18ec3b24c6d89b631b2671c71f174532e617b8cb898f70b7463d4281810e0a0213fc08704fd0566042815882bb02140ae415b810a056a04dc00f01350636008818c831700440c540b9804202e20dcc02303710f4e01283d287af00941eb43d5804a0f521d9c0130765) (ReplayFast.packedGroup 6 0x23ec46b888d18ba015446f8609000a002402b805911d6193c32b83290d2a09f4467405580aa03e248ccc45119d23be00b8019053d231e00d8019118e18242ba48c7800a230c3f68e890dea235c4468c5d1a0a233c463800904fa1a5432a883511bf307c73448d7800a1b3c25f8e7d1231231e002801b003215d431d8e689187005400b8019117f0b5414e48bb84a609241be40159176005c002801911ae20ec46f88ef1bee238c14f8015118639d43b28e68802b001470d88031bee238c74788c711ae20ec00a84bf0dea3a2445f86cf110a2a4454c4e1b9bee238c46f88ef003600642e08572917f001446b88bf107537de00288d71cd52e26227848891bf005425f86f5000a235c41d8d05119e1cd45c486cf118e3a3c4428a910552005c00c829d053e0c54448876d06fa09f446182eb1d51235e002801700320a741778805053e1bd446388fb1c36213419788d71c9a37dc46f4e1b800a220c70d80150a46135c46f4e1b9a0a233c38c88c7000a005c00c829d05de201400a84bf156e229c3f88bdf11ad2e2e197829e802b341446788c71cba1bd468288cf000a00545c5884d0e3223ea5c5c6f5002a34144678b8b11be1c9447d4b8b971637dc4794b8b8dea005445fcd051d251bd615e853a802b34144678017000a006400a87e30fc221743fd86f511e60a7414f82ed05de0c543f6880506fe0df413e815711de237c7528747171600145ad88030b0600145ad880311ae0f3436c85e110451bd600d8017000a006414f86bd0d7e21344718e1b0dea15d200ac8c7000a0aa415380150ff62cfc755883b118e006c00b800500320a7435e884d1d4e22fc17587ed1d5a1b3c35f8e7711c6208c72885729d5b16d474488e29d4f231c0028ea69d57231c1548017000a006414e82ef1d532014753c0b1110536ae39d8b5a802b231c1538d05119e005c0028019002a23cc752829d053e237c17783151b56201200ac8c70552029c68288cf002e00540028019053e0c541bf814901be20140ab88df1cfb001435e8e7c9d4b341446788c7002e001400c829d053e0bb418a87ed06fa06bc13e88e7157a23ba751c27d09061a6a74dc0a71d350896112837c9d43084c1894e9f84d60dca74ec535079212d274dc14901bd3a6632b87069d2f04dc05f4e958ba21b7a749c8cf1d231c7c47d4e8f9a0a233c72e88c68fbb03543ee82aa9d1b1d242f086e09d1719ac3c04e89803600642cb85729d0f0d7c73dc0ad055139d600d80190bb215da732c51d0e1213d41a280e9061d1fbe3b187ee9717006c00a85971cca2e2a682c0051a0a39ec4264e4d91960d5c2918e4c9bef135c6fb4d05800a39d46824e85874e1052741c7e7055539362628e4c9d0302dc25b4e7f95220aaa5c4c597003600642d68b889ceb005c00c8e749cfb37dc4264e7b802e006473cc339053d39de25f84cd1bee237a73ac2e9053939ce191830c9ce3146c5fe4e6f870604141be4c418a6a3102736c51b1c9139ae35f883a9ca300142e285df1ca2200a734c6bd1099399e10986009ccb12542054e638e962d5a730c58d0b2219e40e54e5f83e607dc12d828e9cbb0d4447d4e5b85ee1b7272cc6c11099395e13e88fe9cab0f346084e5381ce038c09b816e9ca306bc3f64e4f8c360022726c0b105521f943c78bde9bc7378c1bf4e4b8e4a148c5c84e498e722ff2723c6350c660182722c2ef1c87028c14d4e41897238fe60385829c7b06bc05883cd0b5600c46448833106e2c743c887e703ca035c1bc82ac9c7711841ef4e39879e0f445434e37867e0d040304e3586620ccc6408061088a1bda719c495081138c6058899e9c5f0c6c4584e2d861e0c441318cc4893309f42dd869a863f0c7c0a883848723142c37b86fb0486126403084430aa615741c8813b827605aa24cc11502321262715c2d9157e0acc1b780bc876710a41d94e29833a18d43198299053a04640304e2792ca001c4204e2585b20aca711c8570d2938860988a849c3f0aa412982aa878b0f1425c4d9f8e92367a559cd03156538760038028970b14c45c24e1b802e006c2574e1989a613245124e17877a30e270ac08901060fb44ab4e138a621c12708c52d1439383e249855c9883198c1e48c409c1b16b44d74e0b8e96345a704c0d71c0f1e4441b44998e7a142c257855d0aae118c22086d907ee1262702c5110df5380e5fb8b209c031fc45ef4dff904e121219dc33d0a220cea6fec089010e1a6a6fdc3591bf319943834b1b8c8a2c6a60fc6310032006c2ba455b983e156a6fbc0170036142c257433b867a35ac19d8c7e8ab70234048855a9beb172436f4df3859636ba6aec4cf1ab937c624184cf1abe11f42a485051b9d202e1da880b0ef137be13c869c849b093412a81e49bdb0b2c0ab83829bd706a42c04de988760efa6f3c34d1b5537962ed812a9bc71db44274de1878a12d26efc4e711b53776310869297df19bc1e58bef1709376e13c86230d2937662cb86de9a0f02246834dd789761da440a490189ce24026eac7a71085374e1a687089ba315246a98dcf829a1dda6e6c4610935372e2e0863b0ae1371e2808dc69b931304083c48317fa041c2a44dc781da13d26e2c4f5085613e26e1c7af09f1370601883e89b7f05643bd87b48863152421885449b7b0c146ddc7ad0ff1357601883eb1aba0fb2690c025003e)))) (q (q (ReplayFast.packedGroup 6 0x22dc05880b7016a0b1c4a286cf01ca22145768a910ed230d461b8de11db23b745434c35858e069c59b8c349dbb0d74332870c9db31da474e4c019896256476a8be512da1d6c0538c011dba221457686bf12d23b64770c5711dbf065c12c4ed98d7e25a435e897d1daa18c431d897112ea0e8476c8bd69dbb1af436786bf12fa16e42df896912ea252431d8c2a980302340458c0097e702fc072475b87422fcc76c84b71896256476a8091011e1fc43c788a7111e1d6c2d985b912d225d438286530d6a18ec60b475b97ca25b476a808d01161b3c15e875b182a25125f9cbe512da3b540388053185e17044ba83a11db212dc20f87f1114e1c145eb8bf312e21af4318897c98ab1b3c15e82d118a9312e6258c2e97d70af41688bea9db70d143844ed98122023428c85230aaa2592625cbe512da2b762e28adc98030af4072875b12892f9676c8c3717ca22146258c2f184e30044ac4c278ed22d92600c5791802175c1dd8975184e19745474c4b81220234036807118952f96048808d00da01c45f28c4b8986259429e83a10aa92f9661b8ed91daa023c04686bf0d9e25a435e82bd12fa2f944aa833907461d0c4ba865d18160f346258c269db315e4048808b00e2165c2d38ed712b130de2918965011a14640488c370aa93b5e1ef84089dab1c4438e855b12c93b4e1b18ed3021a2a2a769c2d305353b4614486b29d9f178c766c2e10db53b2e197830c9d93182c2fb4ec78e361c12762c9bd13da352c4f24ec3856e006c15a4ec1868e23fc6ddcdbb06053ae610a860482330a7414c81191d713afe14c8ebd86560cb40304ebb853a0a642b885730232111475cc24300c137e61258df89d6f17445794eb585da0bbc01c4eb3899234ea758c447023a0182757cead0a2231fc59883310df13ab637d86f706662cc2755ca8d06821bea0dfc1bf0b1d3aa64a6800710e53a9e7528a010e3e29c2752c7130e56280a749ca0113d631d44e94013802600442b24e91814a03da402c945000e2012747c2b3056e3a260a180bc9c77102c71d84069cfb39dc15382a9035e02c44ca4e779532287a71ac27b0eed00160028e34956700145594e37800a38da70ec0051c392c6e0028b1a9c8f00147234d6b800a35aa68dc0051a3538a60028e28872300141c84cf7800a33da19ec00506792a8e0028aa2993b001464e4075800a01d2039c00500e500a6002802880ef001403b402b800a00aa016c00500592446002891099030014640464b800a192a63fc00518fd33260028cc8973700145cd4b31800a2cc258bc005162d226e002889a95f7001457d4ab1800a2ac2030c00500c11e0e0028782951b00145464a97800a2a5a73ac445077d39ae29687049cd3137406f4e4d8876107a60fc23b051d2106285883b8e821bda1bac005005600a442082b7000a210419c807300ea307c1ba883b0dfa129414d4e1b8466085a6fbc0051bed20ee4208339053200144208e4d0e7e20ec734833900ea0964120829b0d7e1fd40ce8b1b051a044c1cc4c1f800a2104726873f10760ce412c84b3053639ac37e8c1f1c5a043470d4e6b800a01cc12c811b01ee0c441198c80908300147268745108220e439f883b0e2239a4004833900ea0af417282e705a60e2c3f6880510e616ec26886cf110a2bb473587e91cea0c3437e8c1f198939d60028b2900e63972735c005005600b41ab8a89112a194c2ca88029c9b0014734833900ea393473582e5051a08f437c4e6b9c9a0ce45bf800504b20a6411c8c809c9b0ce437d8005067239341d182591cea35ac73480730df22c6c223864d04820a840518e6a9c9b0ce41748e4d107539d619c811707460ba441d8b7f1c9b393437c41178672045c37d4e6986721d0c73486430df139ae285816c9cd31d0c19c86fb000a09646404e67822e05b272ec11101ed39460d082989c4311447104e4d800a096428a8e1b96362c1a60fcc1f107618c45834df78ca6197448888029b130a6c14f82ed0341307e002802900562afc4398259151a0d0431580090c7218c4304807300ea009c41c8c1f06e621f414787231b120a6c14c811b021a068437d8b2903ea1cf43f485970ba217944208803104619742418c8a9b130d0417681a11a0b029414f4c1f86822c1c41d82e90e7e1bec08d829a960f1afc3fa433b800a0cea549c5230a852466247844891f706b46c4858086771d1419d48f38312061c54948ef8bc223ae27086d891cf138468f48e389c23a3246fc5e30dc1235e33e8e6691a704f405e48cf8a5a2f5a465c51b0969005e05780168a7703c41a58132802f14bc25b401584ee06240ef4005800a14ec00b88e3002a0b6473548c7814e2c1a461c52d096d1bd624686b080b314b438440578a3612da02ac73f0db5006612e828e802f001400b883b00323a4402b401b84ce073200cc01b11e6005e00a801700320b6414e401b800a39a447d80050dea3a2446388e70032006c2b985c511a639dc367888515da307c4758055068a170474c800880af341443e4055800a39a446388e70032006c2b985c500aa232c46985c10dea3a2400b8c1f1cee23ac367888515da0a740028009002a23ec32b82d31231015602a801b0032231c47385750ae6170402b8059061e230c197864e9187001446f40558036006446388e70aea15cc2e0800511861fb437a8e8911de) (q (ReplayFast.packedGroup 6 0x170c2b788190d3e3c0616c86da903306944b48ac500e22062777c04f12ca148c61b4e8392921bbc4b681a512d2013c4b28ac512b230944a284cf006201c4396848307d6315c43c869317bb194c40cc3db16291bbe4ae804f12ca06944b48ac512b230944a284cf00620f345ee8975090620643774bdd834a25a4562895912ba0f3461289450122023c2ea8bdd12aa1d246cf86db0d72253415e8653035e02c42c28c659d0621825eec1a512d22b144ac8c25128a260402789650e62055c1e684cf0a461dbc4218bdd0a891bbe027896509061cb443c86ef0d2501b60d289690122023c037807100da25543a48adb18c901b64c0804f12ca0af44a481a512d22b144ac8945006201bc036807102ae0b644a68eff0f3a2bb47774eff809e25940d28969158a256426780d70162257269ac7491a6906960d289809dfb31746354efb82fe06823f7c32f0df90c863f783209dcb08543004daf809e2594261895c99a3028c14f4c6d83760aca5fac2eb09ba028c6684bdd809e2594037806d00e213fc4b04bb3867225f20d2cbb3034a25543608ac112f92f661df84ae978b0aac5a981e28f172fe438641a592ba1e2c5d98bdd034a2f644b68bf517891e2e5d9878b12b2013c4b28efb128a148c0d28bdd18da194c392894905962ef44ba8efd12da199c5fa83cd12e225f43b787f71b5e3b944a84efd80e217241ed858c977b16dc01882cb02ae09f42418549108e21243e48c5718ba079c6b8856117791e2e5d98bdd034a3bd43c54efb984a2eca77cc4df1be931b6027896512ba13042628959128a0b8c482878b92da31b43c54ef78bc2032a6ccc229045a0e125f0c5271b312f765d981a517ba2f845ec89490b6e256477ac2d912092f865ee896d0b3216744ba8c6d12b12f765d98bdd069a25441a281a500da2f8412c831303020acc15d82e301792f760d2804f12ca1c940368bdd12da1afc4bc895d0a461c344538bf70b02068c61280bd157d2f760d28bdd12922f645d94bdd97ba2f12779c17d03412f7602789650e4a3bcc35f8979115231741d08bdd12a20cbc37d86fd0e76182464b897497bb0694036806f06ee0bec1b886bf12f230945ee4ef3809e25943928706834b06945d94ef18c3e1dd2602c2bf0b3e06bc2c088610fce2cda0d2cc05129a06944a482bf06a2013c4b28725184a1c1c4a288a70fc22a6c4ae48319062229a602cbc5129a06944a48351009e259439286531de222b43b686bf12f22fd44b68c0512ea09f46f6808c97eb19744ba873b17e93bc64a6806d00de01c402789651ddf1e6c4b04eed8cae336464b479b8e4a147455b41a5976606944ba879b18e506965d9894d009e25947748959090625742608eed128a137c17b81a49ddb148c1a8872502ae2cb4775c8430a913ba626d8b3a9dcf380c453455b89b23052046cc251289013e046855b0e8e25e40278c169dc714b45b2408d9dc60ddc0464ee580e2014c20f8aaf04b102362ad83a1009e0244046806d00e21d4426b853d0aa93b8e2ad804f12fa25543a58c128ab7013c4be855b09ae304a76ac5bb129138d617186de98b309d471a4c4b8b861b6a61bc76f102930be0538b1e980302bc29b84b685b70b6c64c4bbb832e0a7a599c3550265117e2de80c380620b2c061431d863a0df2228c45108be1a4a027c04f12b92b1e32b8c44809f2b1c39e89790e221d04027898100de01b4038852d12c12b1e2ad8bbb12f22ccc56384d912892cce5dd8979185e2eec4bc89811666024404683a10ab214642ad84bf0c7618c44ba89710e362f5c4538b3f180130d610b86069503171c5404bbb89ae156a599c3a10ded138e1a88a9a809f1d144aa898109c60d141a6895100da013c07b8b2889c7260435f89690e8a25544ba808f011601bc02880711666251438488a717ee2cfc27182bd05860b344a68949033a07dc5dd829903da165c4b686850de20cbc0d18d8f177218044b844e392ba02e425f84e30d9e16e44ac4b3392ba1d144aa80b909962ccc1678c018d9e16e426a895897e70d4c1aa8e8a97d708a41be4be59052121a56ec85d1152224a3cdc73b17891d6e2d18bbe84a7168c75941a5811a022c0368bf281732f944b680b9098e256456e8c2e81732f944b68ed5189625643ad80a71802165c61785c71292094c367888f0f1e02e461b8de0817330042cb8ed50eb6029c5f2896d185e171c4a482530d9e221461b8c010b2e3b543ad80a717ca25b461785c71292094c367888d163a30d42e089751896256457680b90f82253405388fd116e2fac4a280ab00621d840d28d4f04fa255476d8b0881733b54625895917ca25b46008c2f0b8225d476c8aed0b2e1d6c05385c71292094c367888d163a30d44a688fd01021e6c05c8beb128a02bc0188785034b09cc0d281e497d7023404582d701c91e6e05388fd011a022c04080ab016625143c280e50cca0b74386835312a902e63ad80a717ca25b46008c2f0b8e252412988fd116e1d743cd80b884a702340458bea81733b54625895917ca25b46008c2f0b8225d476c8aed186a171c4a485970eb623f404086cf111a224458e876d017202bc01887850cca09cc386825303c902e64a680a7011a022c4a280b901ca04b409282dd18b2255261acbe512da300461785c112ea171c4a485970eb6029c62589591daa23f4046808b0102) (ReplayFast.packedGroup 6 0x1bea027c981010225e4028895900da25244ae804f05a2251426e80b880db013c15e805112b206944b4808f011606742ef81f6809f06944b4805112b2013c0468955158225f42ed806c809f02344aa8107034a25a40288959009e25944bc86ef0b2e175c4ba87330d9e22145768979034a25a402889590b8a25b402789650bae25d4399806f00e22604342865d04b22574613889312e225f41d082168ddf25e40288959034a25a44c083bb009e25944ae85230e3a041c0d289690ade1bbc7838f030d9e25d466589708b0b0d5c153408d820e06944b4805112b2013c4b2808d114e2cfc2c2808112f21cdc36783bb0ddf06944b4856f0ae63c1c0ce8ed512e916160288959034a25a402789650b2e176c4bc87370d9d09660288959034a0eec4b4406d80da18240288959034a2d544b4410780a225640d289691b5e2b144bc409185b2236a046c081034a25a40288959077625e40468edf0ae902364ae804f12ca1cdc7838f0312ea31544b84081834a25a440c8051834a25a402789650122023c028895501023c1c12c897d0b0a25e42ea85710d6a06143298981020e23f44a686ef05b2252436f84bf011a055c165803112a2229c45149518f421f2406b88c703c502362c2808c91fb01444aa858512f21bbc4a482bf11fa229c3d0804f12ca30944a2815700623bfa47ec25912fa16144bc80811e0e26040478091034a25a42ea86b50ca6013c4b288a391262572083c58512f21bbc4a485ab12da16144bc81a512d2020478385d50ae20f840834585982e09664c0804f12ca01444aa81a512d2020462689790e6e3c1c2c28259110a2bb41d086fd065e25441a68b728b0b06944b48081189a25e478385970b7e30ac4a44259809e259402889550e6e13340408f07034a25a436782cd018a2522040c1a512d2096402883e1009e16141d086f70eae02042e181070ae102064c0804f12ca25d42418081075a25b42d1865d12ba13041e683e5151e2052046c08d12f116164ba897d11fa25c4028804f0eaa06944b4808104b201bc03888a30d0a1af44bc849f15b510de0a78ba684b325d421b89790b723c0c4b88609009e2594241825912b910de781806f00e21a0c4b88609009e25944ba848301020f840d28969093e25741ed8259162a31a2028c3e1034a25a4027896500de01c402884370c123c1c781897512e21a0c241895d07b6096458a85a312d910de02881a512d2024404784370baa1d2435d443780a20e844ba858512e223f421b897c91fb18340364585810201c403785850d0a06944b48071114516160d2896900a2170c77044378e7e1bda029c5c315c501460d2896912f202040288053130216142b68f071e0625d44b8864f0b72195c19c8437057a0a622c2c9791302013c4b2871d034a25a426686bd12fa0ce41d086ff0e8625d42dc8585114e2cfc5d986cf12920af458248b78a3a13fc2a14585834a25a419c8db9009e25944b88c2712b910de0278965099a1824783897509061ccc3498aeb0d9d0206040895c818f00c416581e6810302040d28969009e2594063896d0ade18247838f0312ea25c42418c47129216f412cc975009e25944c08b8d0cae3074613410780e20f6c12c817d0b21031e04081a512d2013c4b2856f0c123c1c781897512e2120c2d186551caa2fdc43c8f04810306944b4859712ba031c4bc85d50bba170c4ba894912da26041e6804f12ca120c26088fd010222dc39085230cba2a3c4218875102a041c2a4869b0d260fac1f2827304fa09e421b803103b21d7c2c28d9b10ba049c454870c818f031c76fc1a51dbe25a262ac981184f148c5eb4bb38d9e0af416682d112aa251419c8e42818f165c06381a512d2171c4a485c112ea013c4b2873312ba13042ba86091e0625c45d98879167e31525d9c04f12ca304c4c040c792ba1b0c2cb83e1034a25a44b68bb312ea17ac61380c7157239544b885751e0706944b486090c623c0a063c04f12ca1ccc241895d079a1304047808b110a205436783eb057a07b40d18bad1c82031c4a24c2797661b0c1f085eb034a06744b44bb3834a25a42ec895d12da165c5d98981009e2594260871d0a461b3c61388849767252415e82cd05a225544a28e430d7a2eca784c4bb15a212c2783c1a512d2182431d8f029e0b2e343494f0380da25f2777c5270cc63b1a10bc1a512d201bc02886310c0236e42ba817f0652085a741c17d0ae5356e2ea8ace982716f46ad4bdd8636395a036c6bd12f201b4377c1a512d21774047808b0ddd2f460518ba185d60a72377c19d174101b660989490dde2f444b6859700da25345ee81c704b12f760d28969158a01c41ed859080db1bbc4a48bd112da06944b48ac513023a0c0388bdd00d93a0e02789650a462572036c981009e259438b8705114e1fc403684bf09be25145ef895c80db25243778bd112da06944b48ac512b216f44ba8597161e0bbc0364bd1834a25a42d485ab12f2206656289588ddf304c4a481a512d2013c4b28ac512b230944a284cf12ba1bbc4b685c310320f042c6865317a225344c085231966224a5e8c1a512d2170c5e8825890332524377896d034a25a42e1895d009e25945628959184a251426780311d0625d44c085231dde0fa41d68573030a20644a682c51a0220cc3f88b1d114e078c4498b0383462c0a40cc1a512d2))) (q (ReplayFast.packedGroup 6 0x27c44e18b1105be0acc68781a3030205f40dd81c71352287c17f8c2d0ece288430086531937332c38247678cce1d9c5dc4c2d8b2e167c2b88a1c85ff220c559835713860d141a689f11dbe289416f82b3038e287c0d18b111a1e286c50c895b1236235430482ff1442199c38288a7114a2fdc3d788651692371c2fb85f908aa103c0fe8d2a85ff220c559835713860d141a689f11dbe289416f82b302fa06045888d0f14320bfc5138b5b8e7e346a17fc60914360d5c4e1834d13e213fc5ad8705114a22643d782ff0dd92d6e16f86530c0e10fc08c4ab39dbe28944418ab313e23c2c513831b185a3c3464d87090a323c445ad8f1914452d6e76f8a250e8e2d6c36c8a1f0d562b2c2a98a210a1a332278cc7070ca6195c32e8a21143e3c1c5d3c6330b862c542c78ba70302181a788cc9b0e0e3c2c5138edf144a220c3608a1d032e15c42ea85c31446197450f4c9b9e16289c55989f1185a3b7c5128883114a1eb44538bf70fc20c6c3608303143a07e40cb818303463c4436f8b0f0b2e175464d8a1e9e230af416c8b3713853c3650c895b1236235450d8d0f09fe1c2445288990f5a1ebc37684f30c12103418181f9173a18145104c2d9dbe289450c84bf09ae003c50d8d0f02ae13fc61687089e172acc4f88edf144a3c2c78684bf093a128426b84db001e286c6878a0502ae1c244558c290a92120c511829b0e763c42786cf0b156627c476f8a250dba1cf46878709114e22b442a876d1dbe289436e873b14461b7c2cb888314323c344c68e45014638dc37986f1053a12bc0c2817f032e0eb421d8a1d0c0a15943058a209e1b1b7439e8a1b0e76288c0608f0d13863a3c0dd89a91e2f09f46f64f0d85823c3447e89a9062a3c560c782989e172acc4f88edf144a286415e82ef05b20bb44c689c313523c2c7868a1b0e7a142c17783911e271bec788c6f71e1f190471b4f0d8f36229c45687e10eda39dc6f68dab04fa288a785c2bd1dbe289450c849d09ae1b5437d8a1b062a23f469e879a95673b7c5128ab314363c1626b8e629567286476f8a251106147438488a511323c1451382e915660a640cb8f078d822872559cedf144a0ba45594f059432147438488a918ba3b7c512873f162e346c5118a210cae0ba47824d2f8b1e34bc2c84f05962e288c76f8a250e7e015436e8597093a136c37b8a050c122efa559c3151566286444184ff0dda1b043048a1d077a065c2ba4c9b9936288a76fcedf0d7a289a108c211000d3c0e1db85ec9dff064c19f829e9dc3071c0dd85ea9dbf220c35f8a1d032e303676f833f0682303276fc29f1a0a129458d86fc9d5f0c44193c13f01ed0c96193832500c10cce199833100c133d62078776981b018458d8cf497d70a64606829e845b1d04757422b845a2faa112c22b04493b5615f81a7166d3afe07b8061027e0cc4104830c9d7b0af414e4eb19d6226bc2d48a489d63166c2da89b0809f013c7584eb5809e3ad208cc04f02313aee0278ebe9d5f013c7574ead809e3ab2755c04f1d750cee027833a800b013c0024ab3809e2aca71bc04f1c6d2c6e0278b1a9c8f013c7234d6b809e35aa68dc04f1a3538a60278e288723013c1c84d87809e361a67bc04f19ed0cf6027833c9547013c5514c9d809e3272003c04f000d32060278c808c97013c3254c7f809e31fa664c04f19911d9602787649737013c5cd4b31809e2cc258bc04f162d226e027889a95f7013c57d4ab5809e2ad2558c04f156100e602780388077013c01d4aab809e2aaa030c04f00c11e0e0278782951b013c5464a97809e2a5a72ec311061a04fc72e4ea7946e016453846038c56180a72ac51b16c9392e14e818f005138f608a8e429c730b3c26586ce9877131c61d4e2184820a7a6d2c04f1b493876027819d185615cc22281189c3729ac1a889fc9c2f271c0d78a3c990f19742d18c869be7013c75e4de7847e36fe08e83429b63013c54686009b4f013c6d34965809e0adc2c889650b1d36be0ce829c9b5b36b43938729148136b6521872d14cd366e393872b13f9363e1a88357140233844f54477879611dc1f54d5784d2072a689c04f0a1214340304cfb89822d92665cbf90b011e2e32e878b16cd31a639183510e191fa602780070fd131560278eab0ded31367538a6c984f275c38f89e8984b217c3c784c10a462d9260bc1af0b56160a46fc2f30e92237a5eec3cd0992085c5d9cc0709752e9e233841e971b17442c74b738aae1ab42aa4b5d822605aa575c5c10b1d2b162e2858e88ff2d7c25843e588fe0ec41f242af86ae0aba560cc5d0d292a3e0a78d06930306f40f9497d8cce30124bcc0b11c8125d64f3861b13c125c61608347114525b62ce8599142125ae0278e1c92d3013c003884c92cb050c555495d84d201be027806e92b313244ac48f386ee392a271c2c109c51a063908c268cff19fc03e8680905b13144164011802223ca4acc2bf1c7925560128e38929b008c6ab49498caa094a4a2c7251be523f63928de691471cc46d6487d810a36fa40cc8e512d5200e3978bdc8ddf18f470b44998e6a12621d9c4c11b610e861d48d1284b316fc67d42178b4639520d2c0891c41041e1d383b2817309846c7408f82fe386a046c04f000e200a045c04f000e21f2040c04f000e2442038c04f16b901be003802a80db0b8c6ef40518652) (q (ReplayFast.packedGroup 6 0xd5c7db50559efe288a458c9ed14ba29ac4dd8a03116227527e6c9f9068e272a7b7cf6f1f9911fe5218faf144a11fc54950539486284c5378faf144a3dd42588ad116c9414632e8c4498ef06bc63b504f817625aa826cd3d1889412e71b86fca093374c6c28704a013402470c84cb1409411e4ec834d13dd410e384904320054116037896b0571410e333903ea073183434a4ce599ca40e44f2504195ae21fa6c6cd8d13d940fe4f1834d13f140f61a889d69eeb3dd4537503ba04a1c1281ccbd713cd40de29189da9b0b36144fe47e981161fa46e98f5ea06b0b5414c5033877a3c82818ca3d16422822817ca1f17be2652816ca111332273c7bf8c8884531a6c11486929cef276c4e189f1068e39da815c9c116ca272a7e1cd1d12c51fae4f489b714b2299c4ff8e2f13a11ef63f087ea83171ef40c54cf19f8626ba040c08119e22442806d00d1e9940a6172829ca04f17fc1328604a04b409432e89cf16ea279a812c9e316ea272a811c969000e3d92810c0790d09407e0cc8298a03b1b044e4501b93ae0d444de50199ace0c0a80bc20b0c0940566028ea8a027289c52d8b65142940465108a3f200612c2807cd3d11f9403635f9006a0172fe43875009931a131c4c54e9793d60d5c4e943f981ce3a5c07143f787f20fdc2a9500793c20d344fb500593d60d34500500393ca0d344fd50019ffe1c1c5fc90009fff3ffc32e865714a9400638388a918ba1a6c52b8a111642288a7ffca570cce297a7fec20d0c091ca63948a4514da1cdc50047298e5227fc3988a428e531ca439589f49ff33fe47fd8a410e4627d27fdc7210e4a27f27fcca4714d61ce45014ff79f9e3fd4533872114853fd638f871b13f93f1e7bb8fc69fe7046c08e829e9fe3276c05889869fdf3c8415047358e6a366e6cd8a670e5e27fa39aca0114da1cd45344fed85ae0a727f5cfeb148a1c945004feb8e321c5c4fa4fe9948a130c5134fe79be60a7a72cce590fe92b2e5fc8aca9c4709f439786550c1a388a7f2ca6313a6296c6a589b89d8b278c76289a29fc73d1c5388a6d0e3629a27f0c9e30cba279a73bc9c31cee26a27ddcf21053d3dde7bb8fbb0e5e280a006c00d11793f7e4f889ef13f2085c4fe4fdd8cce1c3a7edcbfb0e1d3f663a48ade9f7f3efc6e94fd794c6199c52d4f6f9ede27f43988a409fab0bac14d4d3b8cce34ea7e9c1af15293f4638e8a409f9f29ac523873314dd3d1e7a38a6f0e2a299a7e6ca6914021ce45224fcb9ef629c4534872114893f2602e805f06853f1e5388a690e4628027e2c19304893d1e3898f4697bb299c52c8a1314c22744512899b01622f727e1c27d13ed3f063aa86dc9f7f34f44a24fb9925a3ee45284fbd8d8229c2107c267041e060a7ddc7151eed3ee6531860b14d13ede4d78a49149627245658bf91a953ed638487071f1a19747c74fb38e9a1ada7d8c9a1156626127d7ca77142628942608a429f4f3e5c5378fa714e12dbe5148a5d16de285a7d6ca7114c61d9c52d4b5d85320a7c16b8b5c9f573c847d4c2d305313e9e3948a469f4b0f341628b409f473e545384fa1949628745248bcb14153e7e7b48f6b8d7a3daa7cbcf9f1f2e29b27cfc7130e3a2912752c2e71c8531367528c4c9b3b36745304f9d9496199c5244f9b94de1af45384f999e9a29ba7cbc71714853c561768f149f2b1b045294f938d8229327c8ca71144e148c5224f739ee628727c7ca3d0a46287a7c6ca6b1f17288c2918a409efb3df45144f8994ba27e451e8a1f136229544ca86811f0f34f45594f85944629ac52b8a5f1efe3e0e3338c0a9f0329ac52b876714bd3dfe52b83cd14213df650b8a6b14ca29744a4899e9ef73de4535871714813de638a872d148d3dde535871913f93dd6512852314850ca637e86f706521d5a7b9c52314753dc651286bf14393dbe397872d13e93db66d68a6914da1ccc5224f6b8d7e29427b4ca4f0d8229b27b3c6bd12d13d9636087f49ec7050c09e83129ec3099c1b940bf827a02fa702c0e719be00f2150c19d05ca0a8244dc7451c0a226a334c1ad0cd216027afc0071071383e3a68e0e9ebb20bc5ef4ea59d4a27fc38c8a6e9e4b01847908f249303063c4c04f5b8a36130c25a4f59875a311a7abc19905412a3e54783829eab171c2c74d2381da348a7a9c735059a35427a8c99d14d22bc45224f4f8b2a19dc33c80069e9b1afc5294f4b86c60c3a7a4cafb0dfd3d1e3938a6a9e8b11c40a3826b000d0896112827703cd3d0e1b5807105a60da44b582b69e8319f433d896a9e7f280c39a8a6a9e7b1ae4358823d05151ef63de87789e770b5464c4f39822a05aa441c00711053cde16a8f22958318345604f358632341a799c5bb13612e261f48b8907d90a3e0fa81f304720a3a5a8c2d100621b3c5a880d496fb0b440188b7d0d9d3cc611c828c9e5f11841ed4f2d832e0a72795c19f023215d2794cb610a8d3c9e12d828c9d1719b47454f25813e0a6a791c1c1056d3c8619b833500c13c7e22280609e3b02840304f1b8c0e22e405c4f1996b21f2c27385e89e2f0b8c1708038998f0cc46634f118bca136c17086de9e1f3c3c4c482c313093c3e16782c9137d04ee2ae813b0aa53c365cd8f0f1e171be437b85131c6d332e11a821a985b173c02a4ab38e723c5a0c8c1910ae50bfe76f8a2511062acc1a2834d06ae) (ReplayFast.packedGroup 6 0x229c43c884722e615228bac14f0a9145ce38683790d3545c632a8483042e168c60c513589ce179489a516f8e121c141a28653193932c62f08cb0a1cb439450e516da03a274a8b5d05913d545a62ee8c2aa2cf1774579516589c2236a8b1c19d228245860fb81f304b6074a8afc095192939564d28e55137d32de1768cb6a2bb264c4e4915b97be2fc45d85159a1ee289a8abc1a31c49215e2cc8c9710ae2ffa63cc2f30bca1b8235cc6b918f21aca8a4c99f17be2752411c0071045449617b8ca4a1d7452451450c98886126a5dec4cf17790e4639e839096a3134c5a84b7d8b7e2df2769c59d164139562d28fd297271a2472a4b35865a3b4a3a0c741166a31fc789489b8e8a226c5c98afa9be31cb46f84d7b9bfa35ea1cac2d30729233626088cc9f7f009c8754ebf8e2e3efa07ccebf01f12ef639c8bbc8723135c1c84d9587a23652124c59904910a06043828096a316fc5a84b7d89a62df2609c721182523ce2cf90c887cb16bc1f248b78e2e22da17dc2fb11e539562bc9124871f130472a4117871e045a84fc2fb213d45561698b78a0131b0c804515388da0f6a742c4291d09013e121804e83671d7c3ba8a8503661d628a8c085010e0e128a7c6310ae106ce33081b30b0106de0db8580a29b148c656509794ba425c2d289ba87731bc41dc8e36a05f40bc4e5514b8d76335c24b514993e21c9450d4395833a40d41ca81f6a28f451c2d585a31369451e50885a5134d31de4e38c77135945163a58ae2a287067481a5141832e3aaa813c4e5204d3e964fc89f1137e26244f78fa5134944fe27282ef0dc138d62728e34a04f0bdc370408fa04e023c302513d9a7a12c289dc2ef1bbd44e64c4834713092d0e5a18bb185822ec289bc1af1c8144d617b86dea26726ec69989a092fb28ec52389ad13ea28fc4be89c6a26316ac4d7512f947a1ce44fc4d2589ce349288fc73d223d3bb63058eeca25b1b045244c2f868a30ba820d04107d544ae534865d14e144a6526865d14a5408603d9020a24f111c32850eb805a01dc87551259ffe19545324e2f935a271c71789f4a247001c0045121957e2c7c0d1834515962a52702c2ef09ca027c0b28e04a23f138459343f981460bbc26f83f8a23b139469248cd879a233288dc3cd0982302a88cca49222f1b0452d51159452199c5105113941e199c50b51119f3a294a87bc9eb142a26e450090f713a5443e39b89f8a21b02c416282aa90c7218c43a510b833e15d2884c9e713462f6c4eb510794ae44164fe89cf18ee26d2881ca5513f6273463b89b2a203288454d8996a1ff28fc0ab89968fa7067445f412386fa0dfc12381230fa506660cc9034a1fb0b946da50fb8f0608d41a150f98272050c0724e4f800e393c3fa50f3a1e6296287bc3cd21eb31dc54f8c16a1e731dc4e850f1800e1fd2124c85d18ba19842c082490d2943be45387e109c508ee0fc8aac83db08fc11d81eca1db219476450eb8936100a268ca4509a22672874c2150305439e5778ec6a0a329a4500905113d5044e0898115053543963608a269aef1bec35486fc828f051c6bb50e384c60c3a870c1f9060d437e175899aa1bb0bc40b483a2a1b704542ac50d99c6e1bea86bc2cb11f9434e41490d28cdf19bc1e8857ea1ab0dbc1b68da4a1a72a14243814f0a8d3f161058fc4a1a302140438382a19f113c2bf50cd89221122865c827090d43260d686710b01431e01280230b050c7613b831c9df708cc77d50c58e821bfa861c0a71611430605382b695832b0445450bf9e860ad2795c05f1e5542f616682cf130542ee52f8a3f1a921a4a85ccbf917fd42de4f38a89139d21a643488a8a16b02ac4aa50b397fe26da858c99d09a21f626dac19d1c5215d222dc5690c660462228c45108b621e45fb8bc88ee71dcc6da412f83d220ac8584129825e04a406b50b187d20fac2178488a15f05443bb50ad9ffe1c1a842d08514dd1ade50a83cd144d122e24586b6a1570dbc1b680069dcf3b9c38250a98aa60e5c2aa50a78ab20ffc2ab4f2585ce3c92852c0071106131c41147d98d9e1af44dc82d113390a063c087d90501428e4d68a3f1a96271a850c30f0622098c10c509f99d2363284ec9a9143e2ffc4e1509b8c2227da84cc2350c09425e52e89bb14ca280c4ea89ed1fa62a7c63b50959f2629a25d9cb21079a2eca83fc6c120fe2922849d05f14893f464ec89a7141a270463b89ee9f9f3f3c38d8fd0a1230ba414c4fdf9fbe27ea847cfeb14e2291c3988a02a11b1b044fb508b8e0a199c8405043a0861c1279fcf3f14de299c39189fe9e7f3fd479f5089a11229bc4ff872514854226844871f0e3a27d2844ca470e6e280a843c70921022f5c70d508593a20d444ff508393ee2adc4e44a7b94f60b0c16389a488c7118c23886b6a10327ec55b89cca0ff28745058a531f42309451d507d984a2c8283dcfff0e0941e64e6835113f532d65eb8657196941de1048182a0eb297452b906f1f1141ce52e89bb142e28a44ea8a0312b2267a838ca690cae29c270dce1b139d41be4fc8351139541b610a83129f6f27244fb83511f6d41ae1918ea4a0d327dc30889faa0cf06142b250658d7e2982831ca1f135227c4510897d138541868138684a0bf1b0451d505d94b6294453489b91402274c82dc65d1809416636089e08393072415950579392))))) (q (q (q (ReplayFast.packedGroup 6 0x290a92fca6714b22a54530525d85e2028c725525b9466290402b8a2283a709a40e9507384e20d246f648a38dee110c2ae44ed89da228c6f244ed814a13b414f88a3832e20e2276d257133e496450188a3023a27541608a1700ba0c5471b8df314e227b46c68a291e3a41cc41c8a39153613242e18adb032e1f7c8ad87110ae222643d68609060a13b4376411d814a0b64065829d053615ac08e84ae914749645019257133e285c052805d097e135c523815724ba496c4ea87d305b226ec14d82cb006238dc6f98a391a1e29c44f684ff0a8a211c42787a10eda035c61788a2a4b7496426b925b24bb016c02e8711211e38dc64086faa4b7135c5238a29097e49645019257133e029402e8d0f1c0e308c53884fb1c6e1bec36a829aa4b30ba46815257a37a00f471ec0a505de137c71e80e695530afc0d78aa917fd495639e86f90dee143e2878e369d770a6c75d80a504820182703c53f1472343c27f8c2281a7026451c80d31c0e015a5cdcb9b0d3e1bf2929c52d13b5494619c86fc9017068c2c9442f885e202a927c74516fd493635f8a4c8e5f27ac4f3872f13ad492e160899aa493067c2b852478b8e30aa41ac007106949164d282d11311490e2e88bd4a4833174908523f91422aca91ec63f0d6948ee2e0858ca473055c136838298ef31dc51e52378b42160291ac17d03a52a3e7378a8ea42f09ec3078694a42b182c32d81ff17b6218c5564f5583823d52706c60f04f21a522dac93914ce16d45264939927238344db45b3a42a299c52685b31421485690b9215142548ce4ef89c7068e27d290bc5ad242d3a06558819b00c114962928e8094f30b0c53c43d1879e0f440da84b6a463434462c875f062e0df2917c3170ebd476e2e191da837f17440df521ba43628342d98a48a45b260c8ad89a09a1334244fb520fa41e277a910d221141a16e452b50df93d2437c4ff522b806e39a22dac5b5136938860278e208323177c0c8522984da091244fc157113e1bb2913c6bd144e267466d89d29fa726544c28fd3130510d60a68d06885f10d42178542a44b27644f08ed313b535ce0cf8d72a447286c7698a3aa44316842d38a10a43b487452a521f879a322286fc9d121e62ec486f89b6a43b28845078ed3149506560ca8570a437166c2d38a0aa4330bac70e4005800a1bea90bc5b9141548562d78a4ea42729a42d68a50a42329a44dc8bdb1401483e4e38c7513e948365308a4f0c2229b2905c5b30b6a269a195cfe7065608cc1884b43868e2d0c559520394d2480c4fe520983820a3a903c3df081146f626f91bca40b30846804f5d91323d72901c999139e290451189e724032d0c4b851ff9842152272dc4df1cb5461e4fe918713f52e965d2899914be45c44e7867d136947f64fc898913e227bc4d2867d137d45668ac8a5a98fb31f44c8518793f227d48c389f095a7176c5694385898a16941c2467d879a06bc16280b118ca305a0dfc67d037d32660e082e112ca32628fdc73d0db147e64ec89e70b7a268a8fbc67d0c0d47d68ce89faa3e728044dc8a15148a2ef44ce490185de24028f8c11302dd2b963a48ae4a3df2e5400351ed94020d444e9446d88da11c42c651e794e2479c4e951eb9422195c50751e99b02294a8f3ca0106a247428f2c2f51201478e235846717a54786104831080e3476c0388aab0b1d21a62fb88690e0d477e015802d0b21477639f8b18a303270c4e38523230136466c88a46a3b716444ae858ca3b311ac233858c88df163c2378590a3af1d1c2f19026a3ab47044ce51d38b4a2f6a8e8cfc714e229445348a0113723bb453151cf937e1c8c4e751cd891e04ea898c1af0cba2d1a5c1cb83141644c4524509b91a60c4a83cccfd20f20d4484d51cb816226228e4c865105d471e36089eaa38b288c39189f0a387284439189eea3831b044c951bf8ae609042b74959944e296c50a899d137225644e951bd85ee337a82bd05713c146ee02e805b0ca146e652d89b913a606bc7d651b791d224bc4b78776a227238449389670eed329e1798749194d41161b89044a1c72fec5c84c7793be31dc4fa50a3a1c60c42358c6bb0d62097c1454c05980a282a845ca3d135a16ac8514c05941a444c4d38c05138141be845906f0e1146d60d18b46881310242038441093538be8848693090638bc5225107a20e279a8d9c9d71346278460289bca3630aa4699903ca04b4094648901b0e1946be2ee82ed22c543fe87f89faa35b0d5468351a9a3522afa8d5c9d91d46268a8d4c071163d469e1708ca2a28f451c52b89b10b7a28328d2c351168d468e1768ca4a3430b8465250ff947e43fc6a48548a33f27e43b389faa33b28fc52f8a0f132e2ef44d94acb95962f228cdca57136246663058c96a32f1bf42248332a32b27244e6860b139d46064e689bf139e46044d0519398ba2f6a66eccdd1df5464652991291125463e17a8ddea31b29245268a53135e16947db518ba11e1c128c4c05d00b6193a8c3d17113dd46160cb90e8a307016c0cf8ab0a30309f465a517f85de1dca78ec5dd05da38723b9cdf31d760a6c0cf8f1c869f206c3b9878484eb0d3c13a8382a2fb1c14538517b8906316434d51798a46280a578ca1700da2752347c3cf0afd0e161e68af084971a544508384824f092c3478a85024e15228bbc0b30ec1054e0a98544a2e7) (ReplayFast.packedGroup 6 0x32be2848caea4d3183c6f7522f868a455a87cc6c1146d355e6ab8590a1df00e420550998e4a276c15387e1114e12c2840c2e119bd39863a584e118f137d684c80609b57148c4ea4d459a8a22aa6c7d0f90709347632e85a315b932a62968c4295bb2b7459049118e121c145c89081068a194c64e89109757487c4c94b5f863248ba41eca710a3a28da41ccbab241e0fbc849920f1a1e20e46fa8ef90b921b6c38884bf1756034c90783ef159e2d7c282883d1f291416282899c907b1724567920f01a62eac6fa84bf0db61c4477c883916be0fbc68e8545107a229c3f886c1096e264c05889c8907b12c4575883d0f3632a268ec3ef0b922b3c4218aed0d82420a5afca2913e2270c9378b5f156d33e68468a009953055c4c2483d940226244df883d17bd320e4fa89c713222ec44ef4505940214144e940d381a6248616c88398b9220e40158964907300ac712482d99f229c2015c1c70055034e06985c915e6137c06982ed17560fbc8b685c9159e0fbc90780d305da2eac84982ed1dd200ec4c08839124220b450084ff13e524864ce84ff131d20e651384ff143120b61e588388a0b29c47c8831c8a07276c1e5d0ef15990c768778ab681a713ec934920f0b922b3c84780d31bea0af4177831d079626744dc8a0113a629c40ab83511f22289c59684c5016212c43fb879d114e0e0c06b87e103b20ab21e5c4fb01a60c746fa82ef0b922b3c9079269211e13fc6878a39138a28644c789f315d643bc384431d8b920fbc6d540d38b922b3c90784fb24d2423c1f784bf09be136c41689211906424c26f84bf063a280c4ea8a29133e0f2c49a815701a60a7a18ec4ff13e613fc26f8935138a140c28284db09be12fc18e8f06800700c40ab87a10fc2315c06b8ed507d635c46ae80a9074a000a18ec351159a148c45388ab115a1e843f087f118521db40068d1d09c6260c481898b1daa0c746f087790f321d8404e80b51b2e1e22641d08f133a26e45228a0113a629c47c88a27142a363c0ab82c1006202c45968ca89243136c2e483ef1a5e3bcc0be82390482320c730482d89b60fbc2e4882d047e3bcc697482d905a1b54250829c905b0c542e486db0522172436d82bd159e483c27d9269211e0fbc687909309be1b0c41684ff14722bac490482d933a28044e98a71144e363c41652698e763c4a490c4bf18de28e450c898f13e626ac49080310e4a2cb40ab8ca8907b1fc4453883ca41f17243a384d70db146c6188830d027e3a7a80dc345061a36366c6909f2035435e4eb871913d533f667e89d299cf339c538470f8e0e1c3c296926c9e7b28b451b861114612e564908a1895d727141a889f287df17241f7923b24d2065c6b7869f0db2127c2b943ef87de1d1c57543ef8b9249a40cb85731e3a2e5456786d907de3cbc1ed86771e792bae93481971ade18f431d86090b92450417782d9057a2ac456787110d3e2bac0d18f1d014a13b414f8fe71a1e0c545c888a7114a22b43f088990eda483c86b86ed09fe271450c8921236149be4c68a1b180627c2936ca270e3227c2935d09f054d49a62e491dea1af26744dc8a0121ae27aa933c07d051540f618d86ec855f324c45387e1055a0abc81e4dab8db21d1c6d590929b07178c579489d94e244ac382445d900e20343c0804d08ba08a2002c50b000920f644e883d05462e4438284ff09ea03a435e86c113fe27dc6c19267062a37cc37683bd0c1215ba933c2a317221c241a2830ea4cb271c28e89c49927324c80d8706a4c7407c030525d85da1b7290fc0b1098a015a778c61d1de147c63f8921ea1f320543b4838ea15f135c8fd4ffb833e0182791d15b13a938c60be8d2e97e718ec628487d87822c521e5c4df1c6228a21e3c3c707962a1a0acc7491695054e2808152824b120c6e48549024a21f40ac87b30ebe187c137869c8313013c78541338ba21b6a072c55f212a04cc52f82e30a36157c0c484df0f961c4439f8a6b13fa2fcc45387f101ca394672280a30de638dc64cc3b7095d2fce3848dd30e0a0d144f38653193a331c1978e508313137c0c44aab8ba232620c4d13514220b8c36f87cb1d2a165c3888a571efe29ac7918833119a21741a291570b0504ce171851b0bde137c36f8597026626d489a8e95142213047c241339ff6137c3e5871105c6214c36f85970d8229a45f981330aca0eb472280a30de612ba099cffb09be1f2c38882e30dbe165c3608a690e7e157c3d785ef155606140c482990266109471b4ffb94d6229441785ef0a3614fc7918ffb1f961c2483d834512022c7c50880a7098212da791c2e3226a28441c784c114ae015c0538f229ff73fec851c3391d493fee2f78ffb09be428a555c5010a362aaa851c51b105e2294072890120f52fce16c855f0bde3ee430986150a361ebc26f87cb0e7e04cc2808aab9b8e13d44f380e9065e428c1888cdd053104ce53589fd05b2146c476893312e607542f787750ef204cc48080e50fe2229c3848bf30e0904ce535851b11da24cc4b9907b1ffe3e0452b88a7115a068c0d481ad17ee0acc15b866f0d1e0d1405387810ec2053c077813281cb0b6429f803d1422130402b80a7163e039487c91f084e30df41bf8271215d2a065918a8106d62aaa64fc0611636327a178c4dd24ba0bc401b92618146038a7e7c6c114592dee7e78a6716f6)) (q (ReplayFast.packedGroup 6 0x27f43888bd70e0a27ec6c2916f00d1006e262851d114e22943f887af243e230c27a89bf014e03a416c8abf163e0c4448281810035020642288430f5e2bb4732406f865e1be437d8ad51636191c0888ff3032e4282016c157099e152a013ca0b0c16283a003cf5f00163694003871f004d001e0058da51ece001c013c2310115001e1e4808d000e00b401386530101009e0058da5004e369c16683f7110a2bb44b5800700de14f21fbc0271b4e002c6d283f7000e1afc61990f10936208a29ec707068a0d4415d88728793001c4b5806f0a7a21cc1e48007001636940138da70462022c16685a907ee3d7c38f86cf110a2bb444180590fad1fa6018812e8a7b002c6d280271b4e08c404582cd0b520fdc7af871f0d9e221454881af166d141e1638d36881319548e943e5835e223442e85a90b01009e0138f5e8767169c5f38c3a804f002c6d28f6712d6001c037840910e60f24003802700120ecc4428aed00163694118808b0e3e00b403783e50b2a2d3404643e587662214576800b1b4a08c41f2808a804f009c3a08e268813009c71382310812023428387412245141e04583510016369416183f7112910263f485c700162c1a1f2c71f181d0ece0058da50462022c38f83f7000e1af442683e505861b3c1d986bf0b2e43c40ce914f0d0e372c34143e5800e25ac0378af910e50ece003800b1b4a0fdc35e884d005a01bc204402780163694118808b0e3e0fdc003802d00de009c32983b30d7a21341f282c308131b3c35f859721e2164c24d808d0b4e208a1d9c88515da002c6d2823101161c7c1d9800712d601bc55b870910e60f261a282ba804f002c6d28f6704620ecc0058da501161c7c1fb8007004e01bc1e488a7115a2cfc3b683e505860d4436786bf0b2e43c40ce8bd103e248e440243e580163694118800710e60b5482286bf21e20cbc8a143c980163694045871f0e090ece291888287632a3437e43758e662b62118c00712d2002c93c401d8f1e12da005cf5f000e002c29e80090e461c54045884d000e0dd2005c00b1c4e001c7af801d011625ac8d48ea906a2220c013896100b2229c3f084e3100a1394114c2ef24c1049e0d78b46803b00740058e631c4d0496461852d1a7d007600584d71c4d002e00e8823000e14f40048f5f00d2023432e853f1ebe001c29e801d104601a404688830a460fdc016802700161c142cb88a708121fc4273891d100a2f7c75440698b9e477a005c8831ebe148c38288a717ee220c3478523000e0fdc118800b12d601bc3828d95114e1fc425b8581036a317a00ec883000e14f4004801d011a168c7af865d20f90076003801d0fda17448ef401d9ebe01a401880070a7a002401691db0fea16bc241888307ee08c4005801d0a4637dc09281271ae20ec45e388a91156317461482290d3637242a482731b9d049e29185af0906205440d8c5715da212443c870d1b9208a46b6869b0d261d7c09341259db220541d94069800e14f4004802d23b61fd42d7848311060fdc118800b1ebe148c6fb812500d23b641e4884310ea20541f28dc917c23a8c1148d14824b220c2918007005a476c29e80091bee1c14003853d00121fd42d7848311060fdc118800b003a229c45488ab0fe231746148ea3045235b43498dc90a8604947278763118620fc283496986ea213229ec0070fae001c57e8823004e00b429e8e2712d2022c7af8883123a3aa43cd88a70fe2487c1fc880495fb2474754800711062bf44028cb71b4e19f404685c9005a01bc2c84cb78bc63d7c4b4808b123a3aa41e58e27193f1d1c26b82ed0dc12bf6003891d004e0fe24b4c00706ea25a456785d51ec92a562f18afc929b136c0ac491d92d601bc55f453d89c225321fbc91d07ee20141778a9507ef0fdc8918007097e2474441802d004e13242628823129a389a1fbc88307ee208c29e84c9152b201425f8007004e25ac930453d87ee208c44184c9100a0bbc48e43f78d12247425f8007005a009c54a83f70da6101c20491fb0776408a1fbc91d000e2b4c72c84bf123a347c0468689152a32dc6d3800715a61fd436c88831ebe14f432e83f71c4e13144028d171a4a405404543f78a16429c1fb84af01ba0e4254ac91d000e23dc54a808b06ea408a54ac007123a25ac0378a9518bf2afc4394a95800e247447b87f5120a023425f86df0bca369c82d8f5e929b1784719491d9b4a429400386bf0d7a43c424d884c81bf02840b280de906b123c48e47e9800e477a24dc3bb005a01cc03b8075004e126c26a8961080e100c44185970b8a175c2ef85db08ea226c04680091b4e36947af808b1fea09f4296865d18be3b1a24dcbf300ee01cc03a88830012389c885849b00ba017c3228c9f18a6177c2ed808d1b4e36944b083750fde1ccc28d808b059a49ec45387e88937442c03b807300ea0eec44180091c4e00b411880270016126c7df8405097e136c26e85970b8a177c6d28805011a369c39982d112c2107c367888d110a21743b48f5b00ae2b241e780ab015e253454a88350c6215d48cb808ea2170eec6408647221549ee59f87f100e601dc03a84c3071e1b3c35e88230b4221345f99122a4f31af46d24b079b4a001c583527798ae1fc41d98de1150d49d617688389f83360c7e05273879a3094445527189ae141291ad23503ed1416513908f0a09) (q (ReplayFast.packedGroup 6 0x30845ef50a784ce0742852c65d2349428628e8cac99eb104467a50979446263450d8bbd135141f639d84d707221b7283acff91a36297c3908a3ea0c7261c26789de9c7f0f3471f8b64a0b7132461f473b8e763c32822ca1f0ece2882813c9a713522d944d84f2393da267c7918a02a04b0d5c54d5023939a27944d98bf1132d40564f9834d13b92f2e4d989a7179626a2405c3c110154026875926e9feb287c2968a2e9c2338445164fd38a5a456a776c7231dd9022e197808b17152cae15a8b2b026e317a7dfc9b30c2226ba7c1ca6b13ce28cc511852d1ba53cd628590c49bdb0d241a583171e690bf625286fc849709f40ab86550812092c43b888110ca1db42fc82fd1565355e6ab858c9bc70d345858d3d9a7a37b23b5c76b00591ea60ab82c11bc51d8e736887b1d4510d62a284350a8507ee19c87450dfd03d618283031b2e03d43d487ab0ec207ec3b14f7d98aa08c402792549a8b35146e94bf181620b145ef8bf11a653d9e39e90269ecb0f047b24e5f85da067492381f7047a067472f4e2d8b7a38b27b2c6531629393604791d91c993d861e6854c985b0ba461649418162250490f4f158c1e07f42fc409f813e3c527afc27d15513c5616b829a9e1305d40c64ed795060162323c64724913a8e2de8ea29d9f0bbc2728b0e9d8f170c0654ea98d02306c6094ea18baa3c0272ecc1b17ad396644c86ec9c9f148c0538f089a7318a469c43fb8bba458c66f857307f600ea146c39d074609741464e338a36456a716cea31c4f306c6224de39bc600b2703cb2117f239aa700c6df0dba17843aa409b8e621314703409381ae0364049809a9bef1cf488e4dcf827204dc15d4dcb8b32197c8678692843301ec10c4a9f953e2ffa6d3c60108d6181221fc6010c0e10fc20f4da586da3a82114c4df0451361e1778b0e9a7f0bd457b4d378d1214fc5018ff91d45349603d807d06e1143e62a850f046134560538abe99e728543608a0a86e70c44186813f06e5337632e8e6a999f229c3cd4cc598422d9265bc693196721ec2a1402d8e72120c016489d913a296a633c2d92282067463380bd1d85319e16c8ec300f2050c0e68e2498bf044c0b64c35842a0c420c8c073077606420e2c1c519e6163a607d009144a266c2648a128257303c4cd80731c32065c50985c50255303e60785c52011308e2b8856f033e0ef40304c0f80e640240cb812a980b267c32b899697cf09040d04be18b8e38725ecc07d0cf630d25e3c87b0d31004e00988e086cf0d9c186465186ce001a150c05d00b60cdc04f82a10ca12e9603c8cdc971b29bc512812514691a0e2c7846f0d0507be17281ef0c930ce458345fd8e7e2b8a2e6c65714cd07be03b8445188e0b9403981bd031e060c0f786490bfa2e347cf41ef8b9a0a240f74b4d85ca2c1e14c8075831e01ce039807480ef0b946818f2124c501d603b8075000d2bf6537899b146a27444f48a250a5a32cc5ba4af989d212ba3dec7bd06050c961928367073d07d62f184df1d9e00ec91a81f48cf319e433b800695ab14b451b497d93c627e44e58bb1132925ae4c985b1130525a651d85b11359258651685b11355247652885b1137124465fd8058839705f40e548b580b2220e56888c290e714b445a8058909b352c54f8506907f05e455648238bbe4862402c50b0df5095e38282570e111fd626185448fdb177c5aa46458e7a23aa2a6c52d1f05152e2de8b1d10362fa466783e88a2314b4467891087ef176c47b83bb15a63ad4205854d18ce12ba118c6fb0a2235aa0b8ca1d13ee45744f0400b9c8a15e400d8d0f1dd2002c1fb82e9046205c424dcc81094a3bfa0b8c2e91dd200e400d86fb0dfa1b4c54680a5240e01ec07d8171023d0fde6878e4500360a6c57b80a5094a0ec411843c985d22bda118c5791ff208c48c690251ffe418c45391b30fc22fdc88291031caa16643058fd317624602118d09714d5086603e837280ff0b6414d4069898a308a00dc3f70fde0f24197801b163619140528ebb17161b542b684ae8037126c1fb87ef07921cec197854b00fe086400d806900c2193405282151b1101a61e48231088a110c0348039011a1b4c205401b8792006c3f786090e761cfc39e8711046209840348d0f011a1b4c5c380cb1a5e3df48c690751ffe418c6028ba512f909865468637014a2f6210cc32f04c206046628d89014a2a3203fc3c90e761cfc03f8231065e1b5436884db05323aec01d817f1df618dc10c826103e9152e1e483f70fde1cec39f873d065e3b2c188813f0a963a4414d47d7932a295c51e8bcf1419152e188813f05b23ad436986d523620dcc7b0807d2192163c76b8e910a7b39d4257449b87ee1fbc02d823701010fde1978e5d1902082400543c9865e1be437d8e5d046e3202118c32f1c89002e03b807500e6002a040c32f0101006e1978e450e7e1cec501873d13ea1c444c489f30a3a006c27d87ef00d2023416c89bf0462017402d8c3d014a3f9c0d0916f13e2229c2628e0084631cfc501873d13ea14743888d870e0a229c3f8921f13e10236197829905363bec045c0a501033abc7654069865e0bb478a901f05363aec05286371c5a03dc03c813f04323b2a00dc32f0e7e1cf44fa8a030e7627f44c487110a3a02046af89ef00d227c445387f109b6006c8d3921f137d01a639f8a030e76) (ReplayFast.packedGroup 6 0x278c4f3865d0e421c144538bf70fc227844eb8d07130e46ac4ed922509c63c444de4d0793c2279c4f1905913d627b428e865d0e421c144538bf7115231744558c2923b214044eb85991ada1fc4464894f121e0a3c4d1910904fa23cc6f5861f0d36276c683877900ae1a3c8bb51d993ae278c4f6865d0b321c846b688c9129e243c2a2854302ae05540a7847b130e316414786951346187c4798d06a32f0b644de4d3f89ce34fa7b3d19713d534d626f8d348bcb27b439089d913b6130465489dc851f275c4f68c271972277c4ee89e30e7646b445387f1051e276c1c7913b13b10a3e4f189d713da309c4ee8cb913be1cec8d688a717ee279c32e89e116ce068c65c82f713c6489401b84e70bca481c03e828e9973275c4f191d713ce27b4613865d23b227ac6fb873d1ece324c65c85dd114e2fdc91251db8b46381a8ecd1bd20b101b64ee89e313ce268c2d2827d0cba309c1bb91ad1152317434d8ea308ea176c03684db077643ba8d6c51d1fc146ae4f3865d184e268c2d8827d06ee23244878705114e22a445588ad17ee3174614876d11e6442434d81531566187c8d64c0d981a46a60cb8072a1af1a5434c85b9090932361aa8c8c950319941a9870685b7171c54082da984f0ddc86b8c270e46465e39d89e68b5b27242d689cea31b391c611517b83de30aa72ec60d0cae147472e8bbea18b29142418a68a14b117c01689ac8367431c0d94271859609c27f7c73922f52a3e39c8a8e984b309453842af85460aba751c7392355030e8a380c29cd313148624de38e4642926cdc7251bc535163928d448f531ce43d447638e721d8a3f5cd9b0fd5026e1e5809a8767131c1d94b0b854649aa564c5b1242921362d4884c87a31c945854375899a0dd21c8c7391d450b7639d8390818726c44ca8a0d14ae030c4fc416394d2058c4dc42a193722df450a416381862852088c99d13722d4450a40e182c63052050c6310c5204747f18631144e04740508a370c5229a452d8e470c6646345138a6d133a132c2d08e390fb228040528fee814318c43148a69023a29b452d85a1146e391c8cb8f6d148a3e447f482dd0222058c05086cf058e0a82050ca2714b625ec47a88850ed2232c564805720260f3c05381b5111e30a44468b1d0b42028426e83bb245639a407084af137200bc15e84fb07ca0794346854282230b741518631023a29b48cb8fe91f2229143148f6d146e289c5348a5b0b4225ec47a8e4714020b0c367888515221da4465901307a23a4c05084dd077612bc0278111234f30d403942dd8c62274c8cb811d0c5218c416e86091c8e3db45228a6914da296c2d0912b113a22a462e80a10fa6484216ec631023a29b48cb8fe90c523db45138a3714b629a4723816305ba0284538912b024a309405384dd01c146068c08884a32f18c452d811d14da391c8cb8a27097e131c8d28a14a32f13648cb42a1854226e28cbce470c6218a451b9197234b028428683bb095d465e7f18a15144e29a46548a70a31b22145768cdd14e11d6e3ad8a38a3032bb444ec83d11391d6e5198a2f1456281c32e875aa2ff29c46128a5aa2e7146c2418e710a9213fc7025131946628e45178a071a3a2862824ca6914e2296c51b8a15133a289c817c4c919513f8638290491fc140ae52d8a37225628547038a269feb00244cc4f83935644c4517401d8a5a0072717d1ed14e138165228a0102ae26724acc9591401337e817902b096e2d94058898a98cf24d44c489a5058a26fa22dc9df138e27d44c8915b1435083e0cb8182823b18cc08e8df322fe083c16c8bc108b6319a1fdc52d13860d444f8420f823a18cc6f983fb00e608540cb8cab041e0dca1fdd2591c8d047672392591c8e18c431483fb05b2047422d84d70eaa1b6a1fdcfc709da18246c683fb0eaa468c5699257228e2ddc7da9203114e22a432e87e118ba38bc7e84b7794ae278c51789b1132a27e451e827d1bc50fee7e384ed014a143426b83f707f6381425785670dbe0af48fe8b7713c63fd44e58a1f132a2834264915a96ef36345bb88a70e0e19747c14b77a28e1f845fb91071cee2ddc7e843fb85da06741fd84e519bd203653889eb13a6289c4dc8bf113390e761d1880d0739418e83189d8984b19745228a27142a309462d411ba28201ca040c11b190208cc04051718a7e3e3280bc33903de1be2406c25d1e6118e617a84df15ed082e2898c810c72405c1058da7083d002640680091fda03928b7ce3d00c13fb60518a7d94fa01ca072c03d07f1002626f880d01ca0b8c36f80a31ad600240cb8a7d0bd135ae0518fec952f05f40e7480da2763e4c4064a7f914a1c22406ca690f6f139c72884e70f950cc628f8331152e320437b451f8df614546b540e581ca139453f873d0a3d039652082ef1202288c26f8e95161e00f45198a4d01ca0fe228fcd872129080e403880d0f6e1e0402682030a3e371a8aec0a31ca5380626d8e009b2728f46c98a468d73178c17988df0e920a2426d81f500fa1ae2891ca3f14aa283c56e8a20a2173f5c881c6c12221433e53290cf14d50e365cc838d1e7536ae4e38dab13853a5626f82f71d29399e1d1839b0272399a808ce99202143c61708e94a1d7017461e904a94fb0bb453e50cf942e45c452e4e0394be29945108a55141e35247ff85230b46380c8b950c58a92)))) (q (q (ReplayFast.packedGroup 6 0x32e44ed4003930e00640368839120a279c4ec816f20c60e0409989a3000601b4482801913b6312c41c89d913ce277c241805d13da1c84549852322d6210c68d8aed19c90e06036890513b220e44f3816f13be120c8318987003226f402e8711072e268c2e889db13da0e04549852313ae211c421873f0fe22bb44f58d0111260f045d4439780da24140b79063130e00644de81d50e2201b448289d91072279c4ef848300ba27b4001873f22d6170c8a08d5713b60f0454985232409000e4f689bd058a16f44ef848300da15e4464890f13ae36341e58ab3165e000c3fd416f80da135c58783bf0db9006622e84a700da0b6448280bb0076261c22e883900ba0a6c14e823f02de12fc26b81bf072e17449218f3b17320e3400c439793b2279c4ef8483030a08fc1d689a323f206846b883bd103e206c79087cf109242944eb416f85b20a7414d823f1d6e2c3c0df81a081770b644828e9509be349c0518d6b1c8a00f4071823f1c7a305405d8061072e05bc39e8fc888bb0b6403684fd09be349c051845d095d06fe16c81c7037d13f6220806c88bb01cc252802b05360a741c986f3032636fa220c2d9005606fe1598e89157d01760df84d700ba2c9c39e89eb00da032c2e19058877f1cf48b5405d837e135c02e873d13d60efc1fb9058877f276c4de81bf00ba1d2c03684d71d6e2af44f389ed0e22276407289871fe213244ee833d9106144202ec9bd00da06fc26b8abd13ce13ec47386d915b61b744ec85970ba20af44d180e51cc6261c4eb803113b63fc4264805d095e0264052907d01aa04ec4f5872f0f4611d44ba8efc80bb0efc02e8441027506fe0df89e701a601b20dfc9df13da0cf40df84fd13b90e064f689df00da3a54281433d8a0227720dfc06d037e275c1c089eb0e7e0cf4217c4db1a3d0cf60df89d7070227ac39f8d17130e277c4ee851d09f60cf44f2845d13461c8434488c9129e27648fc9063090600c43758d7107d60e944ed8ea90d02182c30788ab185210ba375c65713ba1474390884b10290e061c089de8bcb0ba4482445d837e275c4ef806d05e6174402a89eb070313fc4ee41bf837e27641c089df130e01b448289db0796465a1c0c90100d906fe4ef872109062cbc65281bf09be0e0422e8c690bc9117603687211192253c487854b1b0e27821c0c3e113be1a2403681bf1d2a47e465287210906268c635860904fa137c597837709f623244a7890f109e1db463c82e31a4e2c3c3aa89e10a961bf41aa814f062a0e020dfcca5165e277c24183e106ee1c84344806d130e00ec831815708ba17444ed8523079615244de884305c22bb49048681037e279222ec48307c21c8434488c9129e243c4d191f91d4631ac01886650dd6213c40f85e507d6152c22e8cc28dd70b2c13e81570eda22cc6cc86eb064132964ef84830e4221fc6148c69194a261c0ab90370a9132961f089df00da3a5426f803d18f20b8c81b85490292305263cc06d1d2a0392634c9df0982276a597c3e10d12277c03685270cc62cbc63c91f91d46278443a8aed18d226f465284bf20c60b8c5874ca59db2276a63cc66307c216bc751887513b6130476c4b2f93be149c24183e10e4201b474a898720c6276c0ab8ed91dd5179629491748a9716bc2418c591fde1a7433287811de114d61658031163a152c6a0845e88c313943e5428f8a6a2cba036c28f08c201b46cf89e705be23dc58885e493c7176c5aa406d851e01b463c89ed0e22135c55d89e7194a278c1fb89d9007a27744ed83cd0a5a337481788a7130e1fc411480a7097931e60368b2508c12aee2ea8aba80db275c230828f13be31e47b382d900da175476280ca80db277c6528461051e01b44f64f6788c20a3c26d809088c3329414789e3213244247b384db11ee0eec2ed8eb50816101c23090c916a93d9e4d18f671379442665289a3137a278c14784d707ee3d9a2f2c5e513bd426665289a3137a44243a489d7057e1d1c4ef8d8d13da278c0d79098a2130a3c4f18ca5134626f45698f6793b62764072867d130d32961768ca499730f2c4f64ca59ece0a3c4f188f713b2329438889db19721d243a389ed1b1a23344ef4cb9851e276c652871111ee27644f18f67137a279c88489df0e9632e44f689870cba324c8f888a6a2130a3c47b89e70bcb17944f14ca5994a0a3a7b3c28f0bba42041708f1123421c44762c4d713be276c4f6852313c627641e684bf051e32b44f2811d093e15ba656ccad114e1fc45fb84bb118e2d22683c4ff17db146c5f6838e8313147c0c48c5498f31cc439c8f66984f0b847e0428f93c20a3c39d91c6851f0a3c4ee45038a06261a147c9e320b227ac4f689e70cba27842cc8d07097e45dc4ef851d051e1c84382873f15be346c45388a913ca2fdc62e860b1d8a2efc63c89d8851f27b44f1905913d6341c8bb89df0a3a279c32e89e10b3223244a7890f13ae309c8d688a7114a22a45fb87af18ba35b48d9828f1346442413e88f30c3e182c34d89db08f6150434784f309ea105c412804d01d607a28d9c9df130e13144ed4d0793da41644f58d0713be45de4f189e70cba3c148bb91ab8e7a41f28bbc9e31bee32e48d94d0793da278c82c89eb13ce19744f085990a3a1c8438288a711522fdc62e8d070e7e346c4f2860b177e276426d8adf18f23b12683c9ed0a3a) (q (ReplayFast.packedGroup 6 0x22be510873f1a2e006c811465985ba3ffc2e791eb16962cac06e8d7f0ba226d4457873f1a2e196451182dd1ffe173c8f58b4b165603746bf85d1136a22bc6c884cf0a3a273c5f8801b13cd22be5888005139e288c00187258a5a061e2648bf081bb2d2c16e8b2b1ffe173c8f585d101ba195c7fa89b5030e1cf426b80051446000c29684c917e22c9c4e7418785ba3ffc2e880dd0cae3fd42e791eb00122cac2e191e91b2214740c389cf0796425a0c3c2dd01ba195c7fa8d9102ae3ffc2e791eb099e2cac28e83771ff217444da82cb006225cc499866b0cda288c19980af0f021e540c387cd169e30a413bc1530125061e16e80dd0cda195c499866b12e63fd45958fff0ba226d42e791eb00620b2c2678157066602bc03587c30156029c151851d11da170c8f485790b2e353c13b9277030e22bc0f14277908e229c13b43339c12230a06ec2dd14be1c8c5a58b2b0e4a28fc39e84d70dba288415e852d000a000c6e988a705de2c9c3f08997204a2732002c4d70e7a1b742858005100a41f425780dd06651c9616e8fff0ba20ddc2e785c323d200f429f8b93164909de28e84cf0e4a09dc4f681531aa92cae519865714612c96518851d23e92af6057853a85bb2d2c16e8abd0e7a2c9255ec2dd14d62edc2e191e90b9e285c2e8803d169628e46c88abd133e28a4345c51b0d152af626f8ae117251a2e53589bb01822ef4501873f0cb30b7c2b1cb2b073a0dac62f42dd94ca29ac5db85c323d2182c2e78a170ba226ec51c859713aa1964388868b05ba36447fc8d171452267c2608031058a487c4198c5d163a206c55e856303cd196632c82dd96961cf45358bb70b9e174426b86dd01ca0b7232cca6514d62edc2e78a170ba226ec32d8659147225fc47c893f0b2e36442418d0f14521304072899f229220cc3f88c5d108e49a46344c6b8992230a634c4cf0a3637246e84b4b9696170c63490711696170c36091e898d347a43608a62982726e45d4c6c1135d2e4e17784df1c7a45725a5cba917262d2a5dbcb9314b92ea67ff8a6a96fb296c534865514c52d462e18fa296973ffc52e4b2fa256296a591c5c30add2af624185bd182635c44cf4ab7890622da549c6571d910e7619c839d053127b61df87811d16384a297c6bd0d7e280460689f68a5714ac297878490b7216c66e49e5879a132468049dd99020cfc4ee48c796a2231c5be49dd9902067c14f8c81033e145458d84ad0ae90e464d089c1072226fa4ecc4831cd1275e5f48e7f0f89066e0cd81f09147388c10b40dd81ba228a496c2cb1aa1235e3068408919340b451146eb8ba22c8a374c8d700e63ae410a91e32156001c7b18c8e8dcb2f6c370cc1b1cd5184680e8b1115ca25342cb85c920fd183e5148a5d0b2e389458f81a3014e3902281c74709ae1b8227ec71913a9122e37186bd241a122c28184fc89171b8c35e920d125a184430786e90e8e122c372906919ce1bac1e58cfd0bc21cbe26d80ca8dd31b8c35e920d125a184430784db1695184637186111f3d09562c182550afd19e616b8e428c23184437545038d82140a308c6e31e7a1b8c3748cfd0c220f3433c8fbf182e2174454872e8cf319e424586e30dd233f430883cd125a475c27e8c890fe2229c397cce70dca41a483c871900b119e637186e919fa18441e686e520d21304398867911961fc44538ab719cd1ba6371872f091619e437290690e620b643748611079a339c65686c114951cbe49686f58e8e2c92374c92d0982132424584fd0e8e349a372c6e30e5e483449682e90dca183c26d8e8c8dcb24b4371872f241a1bac1f0898709fa132437186f50dca1ba446487f1114e339c8858704930f1d246938d350bc60392464c6eb0dea2d9430846f58dc61cbc90688c909161b0437a48c98dc6339c29186ea8c231ba4308472f8dc63daa374c6e30d7a48344648cfd125a339c39787110e921d1c83490790916261c27e815705823cf43cd88ad0eda1ba41bf49878dc61af4906892d0b9225d61778b008e5f1cbc4ba892d0dc61af490685c916b125d63718ce7091624b435e920d0b92232467e84fd159e41a41e590e48e5f1b8c35e872f2419243e1a290c31185238e59f8c3291bf00c46a748c98dc624b435e892124191a1e3598cd70d0d1846524861114a9220e5fd8b6c8f47194c09246f58e5e140c27e8a49125a1b8c58884d719fa237c7df82e90dd6238c33e860e8a071b0c371920d05de1b8c906892d1df21b8c59e8b0119621c443a485970bc6339c2818fb68cf3148c67342838e9a19e437a82828e5f483c49642838cf2001c14186b289171cbc51d43879e420e1c245472f8c2228fa375ca210c222872307ca0f0c22282a2a1ccb10a0700f405184df1a4e38f43a38e52866b1d2419a8287176e2c4462f44fd932e18444c9413d827a03da22ec193053d10de2a18545086610da1dfc53306aa1c221cbc02d00db14d44244019830a3792001c06d0032000c19ece9500bb2404072400380da000c174805d241e0e5c397833c872f01b402e920f13ce135c00182e913ae0bb44d180190a161cf462a89ed1b1a2b6c4f28eed13c10cf600c800305d20174036920f13d6416426b89ed07ee27644f38987137a27744ed8ff109920cf21c0c4d7052a067c2b6816f9a2612ba099d1a90ae1017600182e913ae00644de898713be) (ReplayFast.packedGroup 6 0x267a475ca29099228a44ea80b1079a44da474c73d1545228e34480190d8229c443fc73d1ef90c960b083248e5f1cbc43f873d1f4521fe39788eb0bc200647be8fa290af01cc10a878318691cbe2ed88eb0e5e1d1c00c811d13c51cbe3708a5309c2173c8fd8fbc8dc313841fb439b8c021814235841e84cf1b8434d4253861a46c41b982670b1d092e186836f06da001a06ec74711dd006606e8fa300321cf426b87cb2356006206ecc0d14ca29ac538860d0032135c02a84ed07ee285c7318a031eee459c4dd80dd0b7a2f6c2e18b0f1d9e21e44408c2301960af44cf87c90eda0e044ea8031100615cc5f48003077a068c327907700e5037600c84d707ee285c5358a5d0b4629c47318a0314ca26ec4518a288033291c00c8fcb0496267c06e82ad0736285c53589bb0b7a120c01884cf00aa2994538860d177e21e462b83ed075a16342e182528b1b46a42b9439b94ca29ac538860d1f96291c2ee82ed14521b6c867917b0ea90ab65698c4f11ed092e00c8a711f2a0bbc12584df14ca29ac00c8a710c1a3f2c5238b0f04a7433c514424b8032037456985db164a1d5206ecfa30033291c535805501ba2974125801913763ba450b8a291a1e168c88d401994ba291c53580550b4a28a468780192236285a00cca6500aa34fc1f08a6b0b4a280c7fc827d04a6294c57880191551094e26f860b10ae27547288b268497037452e8a2900aa29ac4cf8253137628e45238d8f0a36285c26d801b0792000c4cf8a4714d616945328a031ff2276416580cb0bb6294c305824a84a73ba450b8a291a1e094a06eca39148e2994535805501ba165c2e885cf0b86285c52984830c160ab439f8d170b1a21e434b826d022d05b605780ab150d045e39f82e906720e6c1d18139022e05b22c6c73f1a2e267c52387f105d2158c514921f13a90ab65238a6b01ba173c50b84830b86294c2e8803d1376165c51c897f11f224fc53280551ff234dc43b887f10ca30a400d8b93155a3b24001899f03fa07fc2088c69145103762fe8ff91406291c53580dd1dd23a5450b803b1452343c4cf848302ae39a44ea82e104bf1bac5cc825f2411037606e8b15088103765238a291a1e006c02e89d880ab0ab402a865301ba1cbc3458ad109ae1b7c177899f15e626ec51482a30b1a163c1e081a311d21f943c786c11912294c1fb8a16969701f41ed4ad180aa0ab44ea80dd09ae032a345c055055a29c406e90ae80ab0ab4514868b00aa1cbc15680dd0ca63e54562c81d15891a2e345872f1dea0152345c68b00aa1cbc15680dd1b22343c2fe8901003627664cf84c51e4520761dd8e8300e51a2e1568a7085bb291450a89d31f22267470289d880db13048b9405580aa1cbc16e82ad01ba280c7fc8a171b2228a424184c115a226ec40e8b15133e055c78087551472343c345854900da294a58ac2e3160120761568a1715a200f402a8ff91406275440e8b93133d207616e8d91055a120c0ab881c95a30ab450b8d9105ba120c02a8ff914061cbc3298e95133e055c37589d5103b28a46878e6880ab1cbc15680dd103a0bcc02a81ef18563e8a40ec0dd0e5e2c9416e82ad0ca62b4458a858f0782068c5a582bd05be285c6c8899f137628a44ea8483099e16f401880b1055620741f54b4b81ba1cbc3298b2515a2163c0d18b1507820b741568b0f097e285c6c8899f1376120c2de803107d62054548802b11d12c9617a8b0095a30ab406e8a530bfa3ef2474ca29221a2752405c9fb141e28fc01689968f530d1c3d4472f85ba0ab45db42dd855a29aa034c51b00d10ab606e82dd1fea0ab4534872f139e288c8578d91079617f46bf42ad85ba00247ff80dd055a35fc8a2880b0fe223a422089ce91d30b747fa8d9114461314058925a901703747ff82ad1afe0ba416e8ff5228a364451184c51f1a1b8c7e58653108e229c38483450e5e339467083230b1e2cac27f8545212a05248bd819f1e4e0e62397c2dd1ffe002422042ad85ba288c16e837701ba1cbc0658e1b139e3ffc36f82bd0e323fd432980b1165614b402c88a70fc21fc4156880b09791cbe1bb86e305ba3fd406e84d7144636443aa83cb1e02273a16ec0dd0cae0b74531872f1602137c36c82f50eaa1b046c0872f1d9e3ffa457cc8d15a23002397c0dd1ffe195c3978a3f09ae1b7c15e91451afe301416e8a630ca61b046c083f705b20bb460491eb139a26cc0d185bd00622cdc5a98be88e5f30143978d7f0cae0b7453180dd05d21b7c25f88e91a9222bc45b8a30915f195c602872f1afe3ffc06e88e900762b8c17488af13660e344e688470fe2288490f8a3091d303743978d7f05d2136c36f48af980a195c16e8a6312de23a449786630cca47ac2de8031115e206c62b88790c4621246f885231441188e2de82790c462f0a457c6571a9247ac06e8fff180a1cbc6bf82e90dbe12fc32983eb07821632397c53f0cae0b7406e83770eaa3c0459242dd8cae3ffc06e865305ba35fc8578d91115e301459286eb01ba195c16e8d7f215e36444578c05164a2cac28e872f0cae26cc6028d911afe1c8c7ff91eb233a133c6c0806d21fd2c964e683cb144122be06e897485bb17f406ecb4b05ba03746bf873f1a2e19646028ff48cb30b747ff8b4b01ba35fc39f8d171656173c8f585d10cb2195c510852d099222bc16f8b110ac5))) (q (ReplayFast.packedGroup 6 0x25dc43f846701b607542e78589807a2d6c4a982cb0b11119e020804300c60194033803f08ce158488940db8082010c031806500ce00fc233911303aa1c9c4bb85cf12ae00f406d87030ac11e464b184c112b51c0e25f83c910fe258c26785899726250a06dc72712ee173c4ab85c912e60104021806300ca019c01f84672226165c04380830112036c0d181e50f9a2c743e48c290ffa21e42c4897b0c361a745e18f771e0a258a2c4c087010a2d6c0c489530e221cf41c18dfd1f861c0c00540db8e4e25dc2e789570b9225cc020804300c60194033803f08ce444c2cb80870106022406d87cd0f922b5c43c83eb0782165432986971bfa186c388818912f5036e39389770082010c031806500ce00fc23391130b2e075406d8d8a84631cf411840db8b2e173c0c285c912e6036c14e86d303121586360897a81b7255c0c280db010e020c04280890132162470a83eb0ac20f042ca80e50ca6250c34b8ae901b1162604c8083010a207c3c880d91301036e0438083010a02245e08e2505b22afc18a834502860a74053858907820fac40f87910eda035c1bd894312a6036c1c98ade8e4f0104021806300ca019c01f84670d7e444a2c5c6bf12ed119e2e189770b8a255c2e0859708ce23ec2c544678b8625dc16884671285162e4b98977010e020c0448727111a317458e881b1b160fb40c283ad1b6e15d47f18b8088cf119c2e18977057a0b341638953129631ec01585898b2a3d0415b44678b16232c2c483c10b8a255c2e085c308ce25cc4bb85970106022447d83eb1036223439382bd05a23cb44c0c0a312851c9e61987110e4e2a8c4bd48fb898e3b7a47cc6bd12f5119e1ed846711722f62465d18500e5228e48f8e6b123519865198cbf1445197e51b8cbf144d006639e86da8017006400584d715e6006432f873d11f6002a32fc01909ae4974005434f914600620fac4d71575006600581f51d6e23e400c800b069e294c2ee811d18550d3e52e88f9003229ac00581d50b323ef47748b5b142e28a41e68a6b148e120c2608a03127e25fc51c8d0f11960e3c605814f02ae20cc330865f069d23ee2ee8fa291f3002c6c181f5801607d42e884db09be00ec176882d930201ca0fac4db09be00ec005882d05e623e43a48289152a1ae413481f491f320b400c8b5b00160bcc7d188eb8bba3872465c8cb148d20b652384df133e280c0ab8a5d09b6285c51484bf105a1cec465ca391a1e0e3c6108a64905b291c26f899f1406055c5548a5d09b6285c51484bf16a629c23bbc3ad095d1cbe30485708ceb24dc4788a8686b31764768428194461cb450d4271947a1cb452b41b38e2a25fa097c9770e2625fa094c9630e2e25fa084c153015606ca082c1c9209e0ad2024c5bf0d9e22443b6888515da223458e8031169e041456b8049008e04243838709025209c412688851522223458e80310b7e01240238281150a1e040f4806b025e09640f287bb104e204c3e181750afa2e240c68d4f075e40941eb41098b7e1b3c4468b1d00620d6c1a683591b660a043dd825903ca05d435f818c820b041408480d88ce30d4402c46458e0a0fec383461191e619c41a98c848c1f4394708852d21f113b68498d190d8220f21cec339073a0a6462f80791e6112a62708b128923176c23dc2e9023510764cc89fd139e2ec451143fb87f62baa093c9a5137e27e46c28126879f41842ff43878b4a229c4548bf718ba19a47068776866b26d44cc89cf17e2288a008c5db0c89002e39783350016004400c836b8bb60ab43188b5480230cd400585db09b60eec47b84ed1d6a192c2058c7109223fea005c335001600446168fa280230cd40058ef5066a002c480872f070d002e7d1833509b600441b58a5d0e5e1cec00d8ff900160c544584387933e28a44ea8a03148e343c04d89d9003629c2008c36b066a1cbc16c8e0106d6294c19a84db1376280c39d8a6b04fa006c001872f1ff228a416c8a5d066a291c4bf88f9127e1b747288d0f00e6267c51c8173098a055c165838702a61524218847b00221fec5598ded11650046262859f0f921fc45fb88cb00ae0f3c055816d002223ea1c3c4c5108e213c3f8876d1196005c02b907321690dae174833509b63a345a843358e5e26ec50b882d133e2b645788b8f176e29744758335102a2ae45b781a3157e38941b580bc866b26ec50b872f105a2b645788b8f133e2edc52e88eb148e0ba492c82a314520f3401884c1070a0fac1f48a6b08ea0eb439d874915a22b94538860f0c223d0c1b58cc90cea0e1c19a807f00c212a420e8448976f0ba441c8b5180322d6c7d14af1933e285c5238b51145229742d588eb1b3e29ac6c78a3895b320b44cf872f148e285c51484c11406055c56c8a71211e2bc45a88a5d16a7341c51c4b5187de170c00c84ed23192bc67d18ad9940620b44cf872f148e285c4dd873b14d630345298d0f17792b466318fd911d62972416c82d01c92aa6554908e905b00f43978b93162a137c5708b511a4e1d2453584df15c21c443978a47142e28a42608a5d1a1e20b46628bfc95531cec7fc4a65948e29ac7fc8ad88e5f1cbc53588a38e76135c55d8fa28e5f01cc39788a314a629940cb85710aea1b4c2538f2c94cb1a2400c88a314a613b4723472f89ae2c9c3978a171146294c26b8adb14ba26ec2de88eb01ca) (q (ReplayFast.packedGroup 6 0x1694043808912a6207c133895a8023257c29f801112ae018c032804100ce00fc02180191032020c4bd873b12e6075409780d1128504be01e84df17262b8407240d19b1e256a008c97f0022258c03180650082019c01f804300322064041897b0e7625cc2d2865d0e4237f443a8aed01a2259c1b5895f0a3a41ea068c06300ca0104033803f0086006440c808312f61cec4b9865d0b4a37f443a8aed10f22fdc5b38bff0346252c66a8e248023020c4bd873b12e6019c0328063008600fc020801109c225fc889801b079221fc88f8953236e3634776408392b6020c4b981b300c601940208067007e010c00c88190b4a018c032804100ce00fc0218819010e02244bf865d04ce257a067c65d04cd020e04189531ab6186a041c1d506ee020c15e82cb057e250c2a1894a810710ec041915121a20c541a2812f1782389458f817d0051020e21d806300ca0104033803f0086006440c808701061fec3fb87ff0f922bb461480cf0b2e16ac2cf895712ce037452e897f01a2032c0c2894b035e0772068c06300ca0104033803f0086006440c8d39236e03445d1894a81a30b6475540cf8f921e8403180650082019c01f8043003220640438083010a362c0f28185034606bc4a582d9157e0a740538099019e2602063c7491a510066020804300c60194033803f0b12444c2c580190082010c031806500ce00fc2c4911301a2061406384e50b6225cc39d856089cb0104033804300ca00fc03191b7010e02246c587c910f21b044bd873b12e601543058696818f0104033804300ca00fc0318019236e162488980d1030a07540438089057a13942cb85c90b9e25cc02a89570c161a5c43c87c90d8225ec4af86470dba2cf426b8943018e0b144a985631295191e04387110e7a25fc4b1851d1969139615e86db0dbe1c4427284bf12c6191c3e68c291471191e15e80410086018c0328067007e162488986470b6220e44b9464781a20614043808303c2068c15e86df097e1b6c38880410086018c0328067007e16248898083011216442c783c10ca6191c1f5890512ad191e043808918ae21e4360869b12f61cec4b9458981a2061400c80870106022432389570b1225dc2e1869d12e601542de87131b16078415e81a318961b7c2c88711097e0f048208dfc89cb13943a589528e27170c04380890f9a1f2456b88790d361a5c388860915b615bc25f8a648d3b16241f789768b131a742c489730dde25fc2c489730e221c7c38e871312a6258c4bd850b0c763d2234ec97f0c8e255c2df80d1030a0104033804300ca00fc0318019236e021c041869d12e6195c6fe887910ea1f245768d8b03c23a6415e82c703460d14159894a8d3b1af4377897b0c76277482546478c8e171440e85908c8f191c4b9895b0032021c0448c530c121a744bb8055085e1c4434c895f10ea2bb4735897e8d3b314c304864712e60f640688185010e02242dd87270f9221e42c4869c8e4f021c0418d8b03c20af416382cd0346252c4a98f430565191e32389770b8a10bc562869f18a5191e5f988f88c370104021806300ca019c01f872681a3006406d89771332034414e829f057a0ba4177831512a6250c8a8861b0ffa25ec62e872b0c8e25ca068c0db12ee2664051894301a212fc30d89d905d2398c36f87910b9e255a4ecc01912f61cac4b9864711021db44a982cb22a2434418a8bc1025d186e06d89771332006439d801b142e25cc4a789530c8e0b2c440876d21a2186c1a38bc1129526664ec8973036625ec4cc8a17867242424ecc73b0b92483c567897b12c61cc44a940d181b625dc00c80d10c8e25cc39d872b12f5191e02080670086019401f8063236e1a2402a864681a3028c4a1809901b625dc02080670086019401f80630106021443c87a101b2034415e82c50596029c14c894b12a62c2419c838912f6312c3934647810e022434c8dfd0c12182c2cb857112cd186e18a833922a2254a097c94b06a225fa06dc6bd12f61afc60689668033036c00c897b025e191c4ec8a17010e0224174872b228a1b7c4b984bf14ba211c4248c5718ba1a74304861b12ce12445918a65875a385252ec4bf12c628e64bf8fc30a46256a4ecc64701b628e44bb914513b128e600c88f88c8f00644bd8647142f1af44bb4647803225ec033806500c6010c01f80410e4e191c00c897b01b61cac4b9896312a6075450b8957007a1e445c98943072e13fc4af4a178e560daa4ecc01912f61cac4b985b10b7a259c1b589568e57019c0328063008600fc02083ef0e4f1b04889464792a6036c907897309ca191c2d885bd12ce1b844ab44e5857a0b2c36f84e51285191e907897312a6036c00c812f12f61c9c8a890d1062a0c6c1a2894f09cf32ac039412f92f604bc4a98f770e561cc44bb920f12c504be3888ae3025d10ee38c897e803300644b380db0c6210ec4ee87ee8877453c32386310ade023c21d8c812095119e318856f229e006c726401988ce25cc00c84e71333254c40fc72312fd139e00c846712e6139c4bb85898e3625fa273c0db0bf9006606d81d50d7e25dc2fe8953103e0af416580190dbe250c2738588903f036c35f89770bfa254c23389730b62021c042801b129e1c9c1c1834d12fd1c9e06d808701061fec3fe87c918ba07945818dfc8e0710f430244678e76162a06dc4670e4e) (ReplayFast.packedGroup 6 0x239e0088b5e914700146f64435800a10d207ac005002203d21e3c00500220f1a3f4c00500221fa20c5c0110315207e0029230903b00145474819800a004462c47ff800a004486947cd800a00446914791800a0044745432180220c820d2c00503491e1600889548f0300140088df08efb00146bd477b800a00446d9477980220014695475d800a1d723bac011000a350a3b0c0050ec11d6600287588ebf00140088a848e57001400887848e4f0044002878083d3001400881e88e4b0014008877a80d70014008806a8e2700443be404d80220132381c0110ef11c06008875e8df300443ba469d800a00445ce41b5802206d234bc0b11765191e1628ba88c7727d48bc89f08c372fe4769459b93de0f2c4c5458997ee1fc44f28ed31325161e1db84488ac317543258c228a0716ac59044e186460d9a21ed20b1ab226ba1cdc17f0e060e6a1fcceb9087a0e6a038c17d056e0acc0a18d2500e23d3c2e583da81f704fc07d43e787ce3cfc1fc8741038112ee7e98a6e87f331341f3c1c10e22064c0be8197031e002c1f384bb1f8e03745c1803d24da13841fc89590e3227cc4fc89891f4a27bc29687011d65138655f8e25223a3a2225dc00b0e221cec00d8003238a12ec2f491c3227e3c0467491cf1f4a1c8c1b944bb8e22138463f887f0e76118436e82910dfe30f48e6864c87cf07040058711031e483c47384611f8e470c00d8003238a06fc8e783730e4627cc4d2872513110dce7fa89b50e4a28ca0f0c52d17e10706554908883673fd45118e33148104a64e389bf0e721cc44e7873b13a503fe51e910f14b1036e672851d165502562d48a56804b1b0c7d3402385ce1b0c0518b7900e63cb47cf402186060c2407f8094800b008449d8005126e1afc6068926804300141b9401f865e19e2002c93f000a248c00f87690382246a002c0db1256001448b85cf09c247ec49d850301b624ac0028917085e1c4449f801f15da173c56286531145007e00f891301b624ac00285e5122d007e3ce8005122e246c06d892b004a242c0118923003e2404481401f803e00840ab82c1098a035a011c0250f8a036c4958005122e008c00f84e11202483c59d89351266241c5f483f70b62249a012c0db1256001477a8916800b246c06d892b0046007c2c380050982132449189031c1612ec74a8913120e09f401287c517d2078415f81851ad6242a012c91b127e15843b481b31235001648d893f0b0e0f8406d892b004200941f389031d2a241c2de80051246148c6eb8d20800b161c06d892b07ce240c74a89070b7a137c011801f0042382c48980050b862c3c71a82bd13ae242a002c1290b0e24fc1f389031c16244c391891b004237dc0028d8d116a247a1f3c93f12360f9c2b0c52d123d12ee26b85870b7a158448343e79236161c1f08021004a12ec4198b1d103616244918d210b5e0f9c49345898b0e036c4958023003e3c1426b89131d6e241c16585bd17d1161e499873b1276140c06d83ef125504a609489268ac3036c75b892a8a071b0449343e781b624ac00f802507de24cc2de8483120e3d641f3443b85ca2c142ec819d066e2ac21b5caa717d1036e48d893f01b6247c0118021004a14b425e883310ba2d24497836b126e16842d3859b1266245c493862918a10dae012891f004214b425e883310ba0dac499873b12761b0448f8021004a14b425e883310ba008c5a4892f01b615e4493811d13c6245c8b485ab120d036e48f8021004a036c86343738d7a24da1b5c023004a161a0e0c5230367008401284bc82531b0449d40db90be1e3c25e852d127d034605184af0aea388468940cf83823cec16a89648113165c2b78a74810f0854039408580f201ec125837280cf0ce437c406594661cec51a406395aa289a021c825082d01064fa8ca7148100fe7748cf28023257c06880cf12f6256c094806300ca0104033803f0086158440c80db12ee00444a380850112021c4b1836b1cd213fc262894b17da3c444ab408781b625dc4bf81b30022251c0438c9f12e5021e06d897712fe00444a382ed010d06ce06d89770022251c2cb85e3087503460688942810f033c4bd806300ca0104033803f0086158440c80db12ee1b0404389670b4606ca21dc08712e506ce47b8956819f257c4bf80cf1286036c4bb873b12e6256c094806300ca0104033803f0086158440c8011128e40bc04389570b32136c8b38966819f036c4bb873b12e600444a382f709be25fc6ec808792b604a403180650082019c01f80430ac220640438089019d04a64ad806300ca0104033803f0086158440c80db12ee04a44bd873b12e6207c4a9897f0e42258c19d91b70022251c730895712be1c4429689491cb6250a094c12901b625dc00889470876254c0d989730bc60bcc281456181b625dc00889470ba215843888bd48ac325fc008894701b625dc2e8895b15e649d425f89730b12258c52e836b0ac2210c1a28aed1e762f5c382894b12de194c1ab894f0b173274039458981b625dc00889470ba22da22b0c08501120dac66984b08a8718ec57d8f3489cb1424707436b8a4625fa041c2d50105077679d8e891e6d03460088075128d020e2ef8e1c80eb01d45e840118022036c4bb401986723ea2008c01112c63c14041897b0032257c03180650082019c01f804310321cec4b9897f0cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc25a8dc70752010a0d8c6bf005e142c51d830913ee1cdc01a8d190a2638dc27d81b1108a210c3d78aed14a639941e889e0861300bc28586bf14e600d468c8a3b1902087428984fb11c21b0c58b8a4d0e660f5c4c98a5306120d821ebc02f0a2638dc752436180ee26bc49c8bb4861322144478aed1852095c0a9843484ff3e64137c6bf1476293439986c317ae1d5c0c48a4a836306c451d42518d7e28ec38e82511db6331a04ec6bf13ee28ec38e821d006a1044207809d04a2420c12b8e65077e19e43d79113132624a4422815284a31afc51d88a511561ebc61484f501d20cac05181b1932624a4601409d806a103c35f89f711c21af44f084511ba60c6445286f9009a1ebc432887109ea1a7431380f10f2217e2017c6bf0d8610a435f8a1d06c200d4361802f065e1bec388809d0e8a2c5c7528a3b14e6293452989930362272416480b1243e04943c79129111e292436781ef127106c61978b3522aa3d2c1b18fa9151a3a445d28eca813b00bc1b080350d8610347cc809d0d7e27dc19786fb0e221b0c3ab81b1014601d433c84d9171612bc1208efb088a19348d8860683631afc5268a1d0d86264c49d8c3f139206c43828125114e029c59f83d71c7106c63298d81013f2abc039409d865e1bec38886bf143a190c3208b310c562e6c3a086a90d5a3aec0528a53149629cc29c8fe7013a264c49a89c905aa3bec779824b08e611bc1e08a491d62153204ec6bf1faa19e4779858f1d623eda017c6c31f321afc4f08a1d06c218244708457013a292c62a862b151a1c443788a4d0216229c45487c90fe231740d8802f013e116422a844d096a1b24349402f8d7e28741d484b5097a0a7c14d84bf0d9a1b24539893b014e061417580df067626bc678802f03cd06c635f836113c2115c04e8a4b18aa1c4408588ab185222943d788a7167e18ac52686f1151a287401a86c308563714074811f02921fd451d833b02ca057c4fb8993127605c45ae80731c72063c49c410b93c21c245ba900722aa272204fc0fd006a105c41288210fa20134413877b00b2229445488ab0f5a3174614809f0612088c182409f81d203c4277811f03d20524332826f0fea435a04ec6bf13c228741b088e1006a1b0c2098411081e02743b28b31162e1d0407e908913ee401c2288a3b14e60f4418b827f116a229c45286f913261f843d6809f0166272407887cd05862c2c0d88726813b00d42078411082617bc35f89e1143a0d8430488e1149a47a438d8bd7114e22943d687af10ca3c542fc869d03fe080427786570182042c37c870301661d643cc809d0f11042e280810b1476493c1284657943a23844c9893b02da049222bc6bf143a18244708035014602944c9893b151a2cc45258a4d23d2104c208871b17ae049445288650bf207fc100816c81671be43bc830903fe080439380b30eb1114635f89e113ee1c7c6e988a50f5e1eb480388e1006a094418184ef0d3909fe38e8035081e104435f89e111c227dc80382cf02ae0f4445388a5115622b459f87ad18521db436785450a920dfc1c184ef062e239c34883090fb620a40ff827f0b7e121a1b0c6bf0d860d84214ce111f310d8635f86fd06721fbc3618361200e3e6220ac4dd095d0f5e53a8f3712710d8601a86bf0dfa0ce44fb83150dee1c443f789e111c210345298dd304a2229427787ad0f5e0c0c0fc869d0c0a292a152c2cf059a264c03a89ae84a327844fb9007060a359c6e94035806a04c635f8c0d145900d635e8a3680671afc35e8bd708ae3a641a28131006609440f4875f104a10544678a27143a235458d80fd08521c02019c6090d7e1af45eb84570cae17e44328877006637e454086950d3214bc2dc8485104e208420a88cf144e287444d8d0e8067195c30485f910ca21dc43387a10d7e1af45eb8457097e3a64098872703d21d7c15287710f2a1ec44038827102620941da8415119e13c45138a1d11aa0f5c58d80fd0e0200cc2dc85bb0d96121401a8699103214bc0ae80931136008c4c8403380d61fcc39388270ee217e4432887710da1e4c4338b3f18ae1b3c34a86931c1a485c1138485060e0fa41b082c900650a9625f86bf1d320d145eb81310c121af42d084510cba07a43af8825082a233c2788a27143a2c6c07e88d50e0210a42fc886710da21945fb8b3f0f2621dc5dc86cf0d2a485c1528227060e15ea214c1f903fa3b2c92943b588520ed2228c65d08a21c1445388a517ee21942bf84551891173602a85cc8aef18f42bb493b9326132c50e45cd8b9a2982483c2b7056a068c4834937944a23c44cd891502da2e3249ac9f7079628ea04dca2b013627ca499c65d16c2357a35cca2f1456281c4c384c1079a16744c78d0115ba20cc329885d0d72305c4d54043809a010a497c97d143d24ae2cd8a04920f0d144834927949a1cec52849238e4e1be248fc2bf1531246e2f18c9e922f19f45054913944e285433e899c821326a408489ab136226d44c1902f134d242e5068a1f145e265405884c90249241e80585808ceb06bc64d4109936a1c544dc4011802219d2024c01102110016002801100910e1e0028011070d14ae00280110a5505b6002801102d910de0028011086d240e002801113d92406002801118d1080e0028011040523e6008800519e9152e00280110a9515ee00280110af5) (ReplayFast.packedGroup 6 0x267426982cf0d9e221c4428a910ed23b7c01786bd00ee28044ce82cf04fe00ec35f8a51033a089404c80a500e601840b98097206a0b540dd81ec812f00bc35e827f142a267426988f5006a274c91380b109e2387c1e280970ec214aa112c19d0fa63f9c4e98bb113d5079601786bd0d7e2944002819d0aea00bc35e86bf14a200140198a69188e296c13f8a1507ca06740508a631dbe085c42e888d0d9e0af45d686bd209106e60d1820f00e500ce2ec858c800b00bc35e827f142a1afc52888f5006a10344dc8033000a0f940ba8edf037218fc3148d1314c612bc209841109b201cc2c6899d0fb205cc2e082d1111a296c42e83b30cd205b20dcc6bd0d7e0c2452840d18c7a14240684175814a192c2ba819f1a260184068c49308910016253803301a21b0c01786bd0d7e29441de83ad0d1209fc01e89b90a7e285447a803502ea26743ec803105a22234442888f11222c7440d87690eda35c4213844d0912209c414882b04de3f9c7dd89eb140206e410e8701000a3e6a0dcc8f500c2289c07e8017009a1c9c1a4822482eb1af435f8a5109b246a435e89b91ad63f9c14f8fbb13a63af44f58315140230cc1a3888511222a443b68baf1d360dfa068c02f0d7a09fc47d8a1480671af4017827f142a23ec01786bd0d7e294406883bd075a09fc50a89b914d200cc1378459006a129c35e829d1fce3eec14f82bd13d6280418a8c3304a209f44468891163a206c3b68e571ea6274c1a48d6b0e5626743e080311b82353c2be8be881a300bc35e827f142a26e413783e501a230cc3ec82bd1759034635e86bf005e2944019826f0aea2234442888f163a206c5488769169e091c14e817509b203420bac02f0a7e3b7c15e86bd0d8609fc50a83e508b229a44dc86bf14a200d44ce8031049a0a8412c81e502ea005c3af87270e561e5c3dd87b10f820634023809302ba0ddc2c682f90bd60a8c2bc81b8854300bc35e827f142a00c415e84590d7e1a3413e83ed07d614bc1d283b505a6201c4e987271b5239ea123ca51014a391c8388a62806700bc35e86bf14a200cc8d486090d7a1afc0178a510aea0ef401786bd0d7e29443048575048e129c7dd4247805e1af453489b9140209f416686bf14a21b0c13f8609142a15c42f58247186604ac0518d6b1fce0a7c4e989eb062a23fc3fb8aed19263e6a123c02f006a1b0c4428aed1f3639ac76f40338d7a00bc4dc827f142a1afc528840d0066298c12382a107ca15d47238633014a0a7415e8c331f76490444642a18d7a1afc5288a150d860ef415086351ffa27ac7cd84051f56274c1a58aef151110165008e2724210a8635e86bf14a20ef44dc8061014a0a747dd82bd144e484426388e310f1091e017826e806700bc35e86bf14a246a401786bd0d7e29440198247097e13643ec888d18ba484455a8574848f00cc01786bd04fe285412386bd0d7e29441de82a10696274c6b5899d09a61f62150c88d054231740309211014a3eea1a5c6bd13720b1c47d8c32854329a4443888d10ca31742fc92110d2a07e47909228806700d420884130bde09fc35e86bf005e294447a918900660ef4030821d048608dc14f8099014601cc088899d069605cc10789d3034602a415087590f720632019c02f006a103c20986bd14d214fc13f8a150d860f9412384d90fb2221457680331f35091e35e802f04fe28541f280350822104c534834b048e274a1f2c4c7144d091e35e802f13720b1c01a827f142a1afc5288c33110e22344328c5d0bf21a54706824701a23b7c4dc8a15133a00c41638c33111e2d3c442876911ea005c05888f90222040c06b434b8d7a29a44dc8a1511ea35ac4ce84d305a230cc443888d10ca31742fc92110d2a091c169829d096602644f58111040205b476f427f8d7a1afc0178a51077609fc304834b080a135421a85970ad2175c2e285df01a229a452d80a116fa26e44ce803914c63b7c26587d9111a0f9462e885d13a648446088fab078220d2202c34b04fe1af435f802f14a20eec5228405086a165c2b485d70b8a177c8c090b101460a7c02784ae886b0eec2c64405805e1af4522834b04fe1afc52883bb006a12fc26e8a271f2210d404184511c0a10a401c860907761f644468885111e31743b48c291eb615241e08475080a175c2e2921101422df2228c6bd13721b0c35f8a5105a6340c723864b14c629a42dd87d9110a2bb43408f9a886b1af44ce86bf14a2274c91382c90f1e223c36784298b2e16321ebc19d13710d2e13f86bd0d7e00bc52886c306960d861dd8073032e15cc14f85d7009e3db426a84ae869702943258fe2861346a42ba427f8d7a1afc0178a51077615d4137c6bd0d7e46a45284251869603c46de8f52836307e4107402f981a00ba085c9dd0df5036e28e80db0e0902ce4dd83d1134502762078f150d3a13bc059402f8d7e1b0c017850b1a320c2404e810b114e09fa085c6bf143a00d4017850b1a3229cc3f884b507521f8404e8a4d036228ec18489f70e6e320410e85131c6e13ec47086c314a61d5c1378189114a22ac52587af1852103c27a8e490fea365c505814902aa2fd437c8679135e1d6476a89c8813b06c405186bf005e142c51d830913ee1cdc53980351a322874640821d0a2638dc27d88e10d12294c04e8a4b04a227840858d45114e2294213844d0fe2)) (q (ReplayFast.packedGroup 6 0x460c030803d014627446b78fe7053a18a44f482bd05ce29844ff8beb1fe60d1c18d8115028a23c46978a351a1a3dd40d18b450ee90516377806109b2037c5b98073028a11b48f742e5800a076c2cb82e5136e00d450985bd0b56299c52c86ef2306018405291a9053a3eec17c42e58b2e10d40ed80051336165c01d82e5036f06dc03942e5800a076c509819d13a2165c52c91630b460af41728a6713fe0b3416d8fe713d20d1c5128349879a2d02170c00513fe299c16682db1fce27a44e8853f1a1a25c43fc88990e5e40f216dc0a515610b361de857683b73c740ed42a182ae33b42a28427089a133c38087fe850b46f417988f7007633340168395235d076e2cb847b03b5096650285bd1445076e0ed84d709b600bc12c8f77050a1cc44d683ef04ed096612c800a80d3265451789cb09fe01a2142c9ef0542269212cc1db005e0014206828504b10a862d583ef13f10a1625f84db09ae137c142859707de0a8413b8523058e337c3f888a7231641bc329811d0bfd0b1e16c811a84ef09dc50442a1940a16ac50f4285934a26b44d3898313520fbc0ab89b11a0e26aa12cc4df09ae136c2cb827f0eaa3c0412c89a5130626841e589a884b3165c26d914709ae1d5478082590ae2065c6978d571696072a12cc5970b1a137c2cb84db09ae1d547808c67077a12ac2b68fe7050a16f490141db8b2e10d412c800b1576165c8a286df057a1b64388802f000a10a48a383bd01960bbc0998381050a076c4d289a106a20a84001898313560bfc29684c92459076e2cb86df02660e04065800b1576451415e86d90e22001420685bd1c3627f44e782a10006076c32985cd1e36163a0edc9cf216e2d1c45681db0eda342a142c98b134e28444e089ef04fa0d4414282a19fce0294039918d00c217348da9076850b27bc0018d0b0ff61f845d88a0484b3165c36f86d904b2313a13fca09135a16f452042778b5628f212cc03508520ef42cb86d90e221d2406586df05de09642b080a507de0d3c0398d0f032e083c69c8fe7053e07e483780031b1a0c5480c425987de0d3c54b8561014a3f9c0018d0f05fe324445387e10fe23f4463b8cfb12f908e63cd8bfb166d00d62cb8434805f165c0028a6d006a296c11c825904ee26e42d5802e84ef296c8b3823884df1b643a3850484b30014536803514b6136c26b84df142a16ac2d189b914d2329c2828ca7144e29141708a71211e23341a28c6d00e509460f691ae847329442cc859d0b3e425450a89b909b6360a01ac00514da00d4528823909b628542db85af137249d484a42398b2e3adc06586df123a0bbc1749095241e141201ac005006a29b20cdc23d033506de0de8d2e812f016c91e8239156100d62cb83ef14d200b44dc85bd005f10d450a402d833a3adc1768c4709560a72002c6bd0d7e00d40178a5104fe285400285970d8a1b2c2df85b90b4e26e45348a5b033a07b43778d6f0c52274c32581ef14c602945008413081e2e847f3829f007627ac18a8347005a0df413681f1037a01ca016c9d3140227ac1a388f50ff61fe43f087ad1d260c0c18281fd02f21f32012ccc1036d001601a802f0d7a00145228097133a00b44e9827f142a133401282c90d9e22143b4921f1dbd093622a844d07d5025e35e802f005a274c35f8a510146025c15e82c707ae0a7204bc02f0d7a028c35f8a51012e14bc112c2e70221025e01786bd04fe28540028a45099a0094367888515da00d401689d30d861e6c7cd402d804a00bc35e827f142a001435f8a51006a025c1128a69005a091e8d48d6a805b280452284cd133a381416786cf111e30a401684eb06e9089601786bd04fe28540028a45099a009401a809714021b0c35f8a5103da26e416686cf111e30a45a788850ed22bb47cd883d077e095c1e8870513d611643938795044a0b5c3b986ef20250896522899d1c0a00c413b41ed8bb2074e16a8e1c812f1af435f8a5105a6340c068809702233cb403940d19ff63eaa04bc6bd148a28542128097218a1af453486bf14a21b0c051837705463e6c06882db2091034635e80a3133a026450a84cd11ea1afc4dc8111216200c4446888518ba206c5768d2d19863bbc5868809025a1dec2bd409780be1af4051899d0d7e294404c82d31a06192c67b80c5030a231c4dc4025800a00bc0124005805e1af435f8a510d86001404b89b901a2274c0e983bd03da02940398061189a3c8436186bd0d7e29440cb8f9b1fc60a1c3258fc5048a35bc531820914b621344f541ed877a31348d48fba83cb344c2528e210611074e35e802f012e09fc35f8a510d86103476f8073061216340cb8fe30c7a17040ba8a5b1fce3eec87b40d1800a00bc3618fe30d8600bc35e80050d7e294420681d303ca0b4c6818061077a03420f2c6c3005e313400241d380be067c7d58c4c832b140c5528dc0812f1af435f802f14a21b0c04b82d51c3a17647f140978d8600bc35e86bf14a20674363827f142a00d44e9809700ea26740ca8033077a018403b80a514020a7c7f38315144e27ac112915b068e1f7c2788da2832b1af435f8a510d8629a439a807705ca0ef46da8c471dbe298c52d80b1042e301c61d409780b6017c0ce871100ee01d439a803b0bb2192c1428d6f032a07c40e986b2800b00bc35e827f142a1afc528800503ca0ef403b8a0100ea) (q (ReplayFast.packedGroup 6 0x1cec01786d90dbe002c68787110e7e0af4579801b05de000c6c68b9105fe229c45687e10eda320c20e81ef1f6226fa0f7d025054e22f44c4898f1306068c0d58e5704fa163c18b8653103a099a0e2ca2d175627220d3cc5d106504063e684f4819b3dd45f88a6e802b069c0028073052e005471b829f1a0a129417e8061046e060c0de81c717d6493c0804015852e07bc0028a25146a01cc0d38c0d149e00bc2128513038a068c0de8181038e26dc04589d113d2005425780a3133602c416282ab0fbe1f8c3f287e10f5a2c743c787fb243e290c3a0924f14ce27fc5f5827d17d20d1c18a837b019a0c142788bde802b00144e889b7144a28d4039817311e200bc25f84a11cf20a7c14e89ff062a0af417c8c75068e136426e87df0fc61f947ba8a130f5a2c743c78305002a37843e641c580e60a5c0e281ef081a069c69780f5078a03d42898f0b0dfa112419c848f0ead0f1631b8682852f07bc03981a7031e05f40c9858f0b2234bc64083c5095e028c05282970072018417e844308150f161f083c100e6064c6408005144a103425f84dd07e613544cd8a431eea12d441787f110a6229c1d3844920950e9e0398193000a06145128173181a293c478802f0c12159408383a7100e1d64055821d0c8218dc5338a610d0229ba10ec653190243643888b8c83df00145128a3500e6069c6068a4f005e0eb425181ef030a05f42c78d2f0ca60edc82590d90c121c442b2885114de2bb473541ef894e001451a807302e610340d38c0d149e23c473c829f17160a744ff83151c6e27a415e8425088a0edc1728d2f036e27440d18181136e0d1c63a86050fbe1f8c53087ad045e104c3e68304834f00144788a6d1f3e04cc0d389ff00e616342538197228228d41dd83bd053e3f9c15e82e51a5e06dc18a89e913a2068c4db834718ea1f7c3f087ad0f5e1fec1828303100613c4277869d14ce18a453041a79f3e01cc2c684a7032e0ef47dd4035857e00145098a2514863dd423f8acd089a229c3f087f1006904065218a3513a228945378b171d4a299c4cd89150e4202c457e88b5171a0d1466385cc81f33204379845c81c73c2c38889d114de1bf43f78339172227fc84288a7057e1f843f88e9d006b37840d3402f806a303401740cf978e152201ac02f000a00d40678a6e806f028c17584dd006e392c07140cf805e00d40028a4f11e210340f789ff019e26dc49c85b714ce284c07a8e37020213ec28a8c810a1628d410e8a4321123dd407c89e91ba6229445588ad0f5e30a43b68dc7078a266c051829f032601ca1e2d073054103e671b83c501f201ca1e2d1e100e50406017840d000a00d4067893914ce293c4db85b7142603d471b8597006a293c4db859f14b224e453386fd0c862cc4052829f1de62e6c2c740f58a2619041db90cc819f0014017803503de10340678315065e38dc1a089e9084a144c03a80f5020216cc1db84d5091e04ec378844882031d0401740f5800a266c4ff834d144a23c452190891eea24540ab84b1115e229c45288ab0fe21eb461484b5060a15141d484ef020203d2067c005005e00d40f789ff144a033c1788005144a00bc4cd8375800a0dd479a8a430796274416a901f19021bf21bacb3100e6063c68240cf806a27fc2cb8a751e7e033c4e8908505e2266c27187e1114e016451a42f181463f520f7c02f006a00145128597081a0ce41ba8a35078a2c5c28f833b14ce29d43888939019e0bc40f789d1133624542ff80b10f450f1601a83c512722c5c53343e596621bfc64082871ccd0f1601a8375144a165c178899b078a1c443a1874514ea173448a80cf171a02c44e843c5806a405c58b8a7486eb2c5c2d9425f91ce1d7a0a6c14d0b6224320a6c9b50b3e295a01ac5970bfa42bc39d8035029a136c26f896d170e00ec176800b03b60dd42d78a4113fa288c52b83cb04be273a1baca0913de281450683cb04be27020edc98b0b5e3fd20a6c0350036000c2cb85fd215e1cec36f8af30196002c1778d0903b605344b58ff483b726a42d88a22829b05345209171098a0cd20a6c5b112d20f2c4d040358b2e17f485786e3124e287401a86df15e6032c52982ef12d624d44e440358b2e17f44fb90af14761b8c49387390036000c25f84db09be282c4c9848302ae294c2918cd31ba500be2cb802f0d8200d47cf81db13920dd41768ee917aa2bcc5808a0b097e135c8728993029a329c49a8a52829b1b0451d8711149a120c529852318822f7c73487f1029a211c453847d116e1a0476e84190fa21d7a1bac6c103b63e7c1ba82e905de264c1e283d7a1ca3ddc36089f71392294c27187e1114e384484143c58d823e7c1ba82ef13260ba40ed89c907662e0c06e8a53126a28721d9c6c105de264c17489c9241e0e9650e8395926a002a1bac5970dbe136c5c18839170d076e7cf85970196136c87281db170624845c341db8d82165c06584db14162c5401d899309ae12fc780871105b2051452685a314920e3412f41458d8228ec93a8ca7149227dc0ab8d07145900d62cb814503a6076c0a28597000a26dc01a8a130b562964172c073038e34ba0a2c59705ca0d3c21a8144869f028c1758dae828b00140ed802f05ca46a40a2434b8d62452c9338496834f0a9c15481a7035602d405b8010828b284c4db85ab14b216f453386ef0b2e) (ReplayFast.packedGroup 6 0x229c04f83151c6e0d041be848f0e2204ea04fc005016e00443a08a670a16493c40287110a2229ba046cc0d0119005e00280b7002a033460785d3136e004448a850b249e27fc3a08a67005e103400b832f0fde28d440286090e2229bc3728653013e1732066c0f9002202dc00a8005019a0cbc51a80fb1aee1bec3888a6f171a22d42e6834509cd03ee19784fb0a2632042858a431eea015c41787af09ea03a4188821b0655033600280b7133600444f48a3501f6274406681dd097627fa0eec1dd16fd033600289d113d2266c2858f7522b627fc06689b7202e07763888afc819b001428580cc81f7001405b8011146a27a407c802b002e144c640850b1c6e290c02b87f1114e066411a82b305a627fc1e88a6e802f077405b8011081a005401580fb046a0aec15980bd00f2373c00b807303060a541488193095e1bf408f8f1e846b00ac07d8e89002a00ac00880b7081a0adc1698235046d03ee46980fb057503e600280b7133610340088015014e02c44e8802b1e6e0aec15b82d313fe08d407c80fb046f30340398183052a0a440c98c811aee1bf425786fb088a0184326811f23ee0dc40af875681f30d1400280b7136e10340088c0d149e005419790d506220dbc53780f914ce3bb42288a6081f33a447868d7701f201ca11ac005016e0b4c4ff8345136e10340088c0d149e005477d8263002e0cbc5c580a514de086c6408d770762299c7768a6084370cbc11a4017981a3bec00b829f014a086c0308235846e0bf210dc05f0a260ec410d4017852638dc6658513031212bc3508f02802302dc00a80051f3e17142e385c1136e299c130899b025601cc0cb8a35144a005c0df829d1f760a7c7f382bd13fe1cd417c831513d209f4015820f03f208d46df84af075a004405382bb068a36ec1be4011800a27a418a873513fe05cc509803114ce00bc15480d702960da44178833106e1eb458e881b0eda0c1c5f4824d07d222ec07983a900210da64618f9a85531e7c3ce87ad0ed20c1c27884b6802f00145128a351f3e01cc0cb8173002a171450985c7136e00c42e0802f0132029425383090c12391c53084130822005c4e8802b041e07e41d282a9057a0b2c14c82b313fe0c8c1b48cca874b298451a817314ce23c4053816d056e196c16989ff0e6a0c763728a6e855303543cf879d10ca1da42fc84b90ca60f042ca4017800a0b1405880d50fba1e740d5876917be005c278877f0021098600280b7002a3e7c2e08a670b8e29b40518247030e0af41738735136e27fc13e89d100e6065c5f58315037e37cc4f488031d821fec0fc87e116e2083a0dfc3bd095e069e2238308830f028c08840b7802a00bc20685c30b9e17442e481bf0dba1c4405b9095030e028c0728d6b00fe02ec0158efb07260acc03983452156002c22880551f72474438386c1115226bc8c989f6830f11040c38f0508b9061e220845d0882033c19184b305363bec18884e11d21033e00590e50006033c360899d142a3e44264880c819f264c4d789c914163dcc0c340b7837e1b7438880150ba2170c2e7803d0b92001400d83c90e7a000c5c9800b0882319c6c6837b1a1e033c5c8842d114e22a445587e10fe23174614841d05521e9417f80b1190602dc4c98989131637242608e9d0a95033e0058d0f007a0f245c9801b0006103463380cf1722229c45487e118ba10740d38653117217fc6408260834f0dec01781a70d262644241898a837f00542e485d10b9e170c15e86d305d20b6417781bf0036090e0c48f0b0c12000c83e8aa9019d053e4c889890e723fd2067c37b00aa00bc0d38993132222f44c491391fea263c4c1898b131a265c2608483177e146c3b1827d081e10445648881019e14043b6814f103e1d7a0d3c1a71482288c8b889fd142213048ad41a7848628145038a0b134e27bc504921f034e325a121c02f04860c7450d8a1913e226a45de84eb08310dee1bd89c6863b1324058831d13ea27cc5df81a700ad0c765d887e318ba2efc5ed89ac84870e944e441bf85de0b6417480150b9e170c0df86c1132627244fb8a0b21ca13240058e11187d06fe00a85cf142a0ba450082d913a60bbc4ce85c321ca13240058063187d005600a81bf0486116436c86df01960ba4177846d0e220f5c872899d13a628040058063063911b617782e901960ecc137445da1ca002c1eb8a15133a274c031905b14010f5e36083d71325116612181bf002a136c22c80731a5e128422dc17d0539116626f84d705d20b6422c83b30a09116616c82e909ae0e5684a8f6f05bb439426f84d709b60b743608993072a2722121c243093e1632121c015005a10d4099860907de06fc017840d0db21b7c0658711057a0ba40398d2f0b1a05f40d183bd094e3f9c14f80030486193c78d86530016363417f8b47137e273c4d086e51389115e3aa8f010a09114633d8606885324d44c9441984fa1daa202c48319662efa1f9c8a711521f8462e8bbf08390f163049066852f26344f88bcf140906fe00a8073052e2c540df4297802a17f414b43358e42322a14bc015052e136c0db84df00e634bc0be81a3094212fc857873b00360a7400186d50312015419a800a872326244f9894113e10dee4e489bf139e26144d08dab177a270219acc6719d2343c7fc870908b60cd45a388a918ba0e4214bc015215e)))) (q (q (ReplayFast.packedGroup 6 0x1453780ab13fe00547cf80a9144a01cc0b989b7149e28d40088a59005e1bec37e87110c1218440568a670e8218ac5218a61006a104c2088032815b197437240ab802a3e7c0548005144a01cc0b989b7149e28d40088a5911e200bc58b83391d4a020c533899b122a3dd45bf871114de197442d8125181606b405780ab0f0902a624d80728107142c92740358cf2390c4e882bd035e08e2019c667126d00ae00a8f9f0e820014537801114b2103482587ef01ea27a41a69052802b001400880b70056274400a8035142629640398a25079a020c4db834f13363224419885d0152029425383090066391c0568a668153274452c834f1336065c14e9029057a42141a4408394b228941e68073032e274433e8c171336218405184d9030e1f9c14f81bf05ce37cc86f4035800a296401783bb09aa06445128435095e0c244db85d7014602940d7899b1c8e0b140588c6524bd00568d48005005627440088a59006a0eec1de8a130106028c14e8fbb1fce0af44ff89e9002a2892041c005133600d400283bb14260ef46068a6d1a1a290c01589d1146a00bc04180a914ce36b407c80a5231a298472e8a6e81f30a7c7dd8fe7062a27fc3d489e8815300145218a6d0d120b6c7dd872905c1020e01a80050776284c1de840d181a29b46868a430056274451a801114b200bc2b38a6f1f4e14744998a670bb226dc0d782c50ece08e453089ff0bfe3eec79086a5014a01cc7e28060806b00146068a6d1a1a00ac05b8a350022001452189d114b200bc2c68309144a3dd401a80a3014a266c3258e47243e299c5ee8a611066177c32a885d216500d60028f75144a0c2401784af053e12fc18a8035142613a471f834f035e26da01ac4bf0c122894536836109ba1bb47ae899a805702dc0028c0d14da004452c802b148634348d48d6b133600d41848f75122a182404184af053a0a7c27482d3062a0d8444f89fe81070c243048915000a3dd4512899b148600bc05284a10c96391c5338dad14c219544a48c0b14260f040418039080611d465b40359ad6266c5368d0d148628d452c83bb077a284c49e8fab13fe1ca40ab8bed144900ae8d480b7181a00140088a59005e35ac01583bb010613544db8039086a12bc03983090bae02943048e4714ce298432a80351f5227fc39a840910f221dc5fb88650b0217e40d181b0806b13541498119106a110c67583df195e42a403d8f38805735ac2068c0d000a00d43e982d5206a02940158a611b6a38a41de8df4805700145098a35002229640178a25181e0f340154035800a284c05b801114b200bc20689b7006a02a42ba857314c217ac0ba864b0d561aa4257829f022a156425f8a250a3234ec5374035800a284c6b5899b006210346068a350022296401783ad077a129c5128c0f053e3f9c1e6803507d20c544f48a61102e20543d68ab90ed22c845b2865309e2438430340b7981a128c8d481e51fe6069c28b40ad842e2982054c5751aea15ca046c031035e0b140178bc503c602b405487c70f8a2ae45488c1717fe00942fa817b078d00d60028a350022296401783cd099200ae2a68f9a802b0f341a3834921ea266c1a789b68023005400880350056170c2e786d70da2174405b808c81c7045c5bf823d190102de22084d7093a12845bf829b0646033a04fc6090c0a3ee2046c02b002a170c2e880350022110426b85c90da2173c046801b0729023626b80cf18ce090a015c005006a266c4788011097e00542bc802f144a02343718c0d149e01cc2508173146a02dc015915513fe03344db809f07c2172c26a8a6707ea290c7ba8ff704fa194c0718833106e1fc462e876d108e1a6c6b68bdb156622cc0a9861f11460c82071c4b7096a02ac1d040cd831e22fa05bc01109421274039808d181a00145128035133600544e880b70e82135492785ed13fe063c0de8b8b053e060c4f4831503f22ec41a387bc816f00145128035133627440588a35011a004425080731dfe127424f840d181a12fc00a8a4309d2487c1f083ff0b96174c41788370fe226dc42987e7114e0b1415581a307ea087422483a7053a39e417c409f89d21d042f6408d800a00547cf85c10b8e26dc01a80110b8a13a453684bf005e01cc24f849d0942065c7968a3506120a7c304808d00560b4c5368f7713fe299c5128a6f0ea21b9432985cd17a6461487d91531e5e436a046c2f906463d1c57e40358022005400284df0146136426e8a251486284c01a8a6d1f3e17045338f6d00e227fc039849f032e28d46868309053e39b430483151cb22112038c0a3044900d600a8005002212fc26f84dd09b23dd4606803500ea284c51289b70bda3c3458b8d770d52038c19f832f05ae35ac03881a0806b3034051800509f6144c6408e37002e26dc2f68b1714de42244ff80350cf2274201ac3510069005e1758f568023005405b8011081a303400b808d000a028c51a802f00e601d477f8a25136e3204257809f0b960edc5338e3700c2412c86c8f25053e43ac304871113fe05fc30386530639027e4db8a25142639d42f687411a1e3ebc071408d81460b5c33c91551c6e0d0403a8513095e0edc01e85ed0e82394a00bc0b7000a289400280b71336004400a80cd122a303c2858741249e174c53389ff136e0b2c13e801713a20be404689e9068e2ec451a87e10ff6) (q (ReplayFast.packedGroup 6 0xcc498800b15520d440838b37168e1f846c988a70962445450f4107854606bc70b89950796287a019c015002200cc083811d0baa04ca083c03301f20a8c49881d500260054008802f081a446408387df0fc61eb442e8bff0ca617fc317862d199202940058351022a000c0b98315060607e43034173853e3bec3034115955e37cc6c44107835e03ee59b800a806703e41518931002600540088033212a44640d78de3001500ce00a837700263f1c07c82a312620044017840d023a17fc4f186050ca600cc4ce8a5b14d228540d78bff00620daa019c1f906ee07541518087000600cc13e831b1d8103e60088015002600bc07180eb85de061a071c0a314fa0bbc26f87cb01c642543a38c61196200f45c940e385de2c0426f87cb01461a242f48e43053a242411f817d008612bc8938d1307361a24388800b0c1e1d541c9832323721b0482b404385de2c041db83fd22dd004e00a8011181a004c021804b806a21fc0518a7d025d010e00a801316b61cec008840d2356010c52089fd14ae006c0c480030e22002c1a6804b0ca603ac07187e1114e3ed2071cf1b01c503ae39d8ee91446233450840e3808a441a025c01500261cec021818900161c4400d80030022295c5ad89fd1fea23b48d58a410bde00bc0028c45114e229445588ad17ee1ebc61485810afe068c22a83a900ce26d401981ad157e01940538f8b02ae14ec02540678e763ba482a404b8ebe1f4420d84171b8e012c21582a0808700548d58013181a0044021834516b6006c0c480030e22002c84f903f200e197471281a316ce217445480499a1e1c12021c0152356004c5ad8011005e006c0c487110016038c32e8707114e1f845fb85810346010c50d8c83008b019c55f4043802a004c0c4800b00222d6c38880e30cba00bc38388a717ee16040d187f1008627cc4f88989098a487c0928d15137d010e0088015181a004c0c4800b0e222d6c071865d0e0e229c0178bf70afe0ea422a88a918ba22943d7801b000646ac2f78d0f0092263c4c988bd008a371c6b683170085012600a91ab002606240088c0d00161c445ad80e30cba1c1c453802f17ee343c2c081a3115630a43f8801b000617bc0248ee901f2233426280eb140e2bfc09240f9940a03ce267829681d7131466f40498cba1c1c456876d1566055c01788a717ee15fc1d48455115630a44548c5d135e23044d589a91ada01142628abd062e012409240e3a3561cec4fc8fb5132a28f439d88ab115a30a43b68ab313623ba450f8f8f098a1f5a022c02f114e22945fb87ad0b0215fc181830508aa0ea4127817901e603c43af87d10eba011420b40b7a0420dc2057c71310de189204ec87b177d00ce52b89cf136a2a7c8824013802a004c015c4d70e7a1f2c83e4013802a002c39d8055181a004401780051a1e00ac0198ff920f6229c42a87e117ee006c7748003006a2ddc2bf858108aa0ea40098a411fea288c4fe8065220e26d40ab8d9b098a0b6416581d703b22542009c0030016004c51889fb132e26cc13e8d9b147d004e0d18003001602747db8d8d18ce39543058eed002644cc73b81b51341027689080679d12389201acee909b61cec7288f188067136c1e4402b802a00ac39f80670e7e345c071402b802a343c005873b00aa3034008802f1ff241ec4538bf71f423f7c012802b0036000c019860b243900ce0178d0f20f6229c5fb8fa1004a22a462e8d6d114a21943d787ad0fe22154455875b2176004c34a8bbf0d26104c2088dc7242e17e437c88190d3a2814100875901e2150404e8da10f0d00ae7fa8a11099e3e12012d03114350056002840d002a3e7c019803514ce2c5c53789ff004a03d471b82f113360dd45124025800a00547cf803514ce2c5c4ff8f0d0e22009437986f10055009601982f1005e001451a80151f3e00d45338a6f0e82290c28e8f0d0e22004452c8a1317de2c5c4ff8033133624f405789d1004a333a057c2d503320a6c64080a501572cc437e402597ee1f8400289ff02ae29bc28e88f1005e2744842879b0582009445588ad1d0e30a43b6875f0862054c1bf8383044e1c0200bc0a319021bcc00b4035806a001451a801114b200bc537865d0156381c51240ab800a00547cf80ab010627fc29f801114b229bc01a8033149e28d4478802f081a284c01b899b016e1824512865d0a5a39ac45388a911562fdc057888a816f142c82583b7123102be1d4845518ba197434a82490d2609ec2138485104e20a440787270e020f4c075814b06aa02bc3c640ab800a004452c8a6f0cba00d4344803303aa00545278f9f146a23c40178a430a3a1c1445388a5115221545fb87af10ca31745b3888b1ada115405589ff0eae06247858a610c1232d45569217177e09240fc81790406041c2b281850316022c6e389e8815700cc00a8f9f06720bc400a8f9f067200140088a5914de293c32e8035146a290c28e8705114e2fdc44583a908aa2d9c45488a510ca00cc05586fd0c12092403b863714c220fc49b40ab8a2601da01ac689002a3e7c0028a6f1e7e1c840418a428067001405589ff002a3e7c0548a25136e28d40088a59005e103453780331c6e00d45338f3f04fa197405682671c0e182423a8587142500d600280ab13fe29bc00a8f9f00660cbc4f4834d1c6e004452c840d0e8203d484490528067) (ReplayFast.packedGroup 6 0x286468783cd186e0e120cac3571f05062e24191ff19f503fe07f912f0e76295a0c3ce310ae1060e32e91da82f743f41de807682ef0b148128bfb1ad105d62e381d282a70d5c7ed9024825b371c6ea815282170ce408541198bae10d2022c1a3008903e63968404813f27044c58a05141248044f7408d94b628f44ca89b11d7e27e2017c73b05b2006439f811703d6158a00ac7e12049004e05887e10fe2138c4f78c6b13e50046408872a800b00bc0088015002603e4002808d013e45b408c812d142a267452284cf05b244648728f9102e738fc0a1c1a31d1d04b604f801302320234002916d0022005401784d71cc61bd40058fc720550466009809f000a45b400a80112232023407c802f0d82264c5058119025a28ec26b8e63001644a48728fc71c0e28b2096d0950e5a14fc3608a0b223204b400541198d82264c88c800b0dea28ec26790e501f71c5c29188cd245e38fa04fc00501f6004407c808d002a27044e58985005e27144e183cd0992046404f89cc8233023400280fb138203e44c280151386132400889cb079a00ec8d789a1005e103408e85ff0612194c1d6819481f70054008840d00e603ec08e8eb9011e15d425382d91e5903ee00a8073011a03e40098011005e03ec78e814300aa0b640cb8f2d0532128425386dd0aea3cac38886090232110c0b9875507260e240058d0f03462c7c084912320f63e0482280bd0ece32d445488ab024223945068a3d04f231746148dc90ef905ce00a82d90dba1c440528055002202341ee80f9002600bc2068e63001619fc1a181091c56068c0c08173068a42ac85684731152146462e8f8117b6467a0b9d09b163d050e00a81158baa0b1a07dc99d14b628545318a270d6e28dc264809f8a9a002a046c015022a00540028013011a274c07c804500260054002808d13a6136c06585e1212a2c9c3888a510022296c0d18a3721ca216c005408d802a136c0028013002200bc20686c1022a44644e48ee9164e032c60987110bc242548728073145a023455f8b1f02fa06045e0809f071227dc056800a811b004400a80f9081a004c00281150d822724774807309b6032c2f09095164e1c4401c82d91326446401780bd00f6050c1ef82b3034605f40c082b1013e129c2018475011a18142218118811b196460c858080670eec71d4005802a023408a808d002a00cc00282a301f2004401d91af130626c463389a5134e03ec4d4408d802a004c019800501f2004488c8c131dd202343608993141627dc16090e501f70d241a8800a811b0054009800518263ba4008911900660a8c07c899d140228541608e2f06924392019c033000a004c00a80111e0a03ec84a911918263ba46129119212a3c143608a3b14160234872412d8d8228ec68c8925126503ee00a82e91e0a00cc00282a301f2004c00888f7007646bc4dc89ad136a269c4d889a9011b34740054033800a004c00a8033194e356c6094033800a03e40098015002200cc2ea81f5086a00ec1288983134a26a44d683cb001500ce15190e51826246c00585050d8210a2002c2a301f2004c00a801103aa00cc002808d0d8203ec4fb8c6713f207d40d7839113e903ee4a68d5b2232264c48b90e4811b26745008a5b129a285433e8a26800b03e40098011005e00144ce8a5b058a06bc51380b105561f8c42e8b2f17fd0016002803303aa0a8c07c801500221b0404689f7023a278c8fe408d811a03e40098015002203ec52b89952232287c2488f05141a28f4517921f09fe308473840fb811a00140ea8013002a0044017840d01f61d2c005812d023a17fc3298d0f0ce904b6360909321ca44a485c919081f703ec26d8b5681f72d5c57182e90bd204743028087011e0a742558574811b004c00a801101f600540098fc70e2203e4008802f133a296c0d78b57097e136c35b8979144d001607c8013002a00440178055000a03ec4ce8a5b058a06bc5ff88610fce023207dc0fb0e2a002a07dcfc70e2242547fa8a5715a63c14508867d0501001600a805501f20a8c0098011005e03ec5ff885f0f1e001484a811511910016017801500aa03ec5ff88610fce06bc07c8013000a04b43608993058a0aac05890e4800b00bc00a805501f62ffc43087e7035e03e40098005025b2674162808d855602c45134005805e005402a80fb17fe2fdc43c803301f200440028989132e3c1408a8c7c800b00bc02a8bff17ee21e46ed88610fce06bc1628a99055604b404689fb0c1a40e43498273089a1c9c3dc8004811b06bc017805517fe21843f382c5055602c4046860d14410236017805517fe21843f382c5153206bc155812d17ee21e46ed86930d2a113413987270f7200147828115217500160d7802f17fe21843f382c5055602c400287a50abe216443285f9020e023408a8a04820f05dc0c640fb802a015401980f9002600440178a5b13f2295452b899522321b043068f05022a28f450684830062133c5df887918ae1fc41f583ed049a0ea41da8807101e20846ae921f1d0900ce0098015002200bc1bb8033020e3f1c02a80fb14b6295452b860d17b621d45768b6b001503ee0178033020e005402a80f9054624c40d78bff10c21f9c07d41158bb610d2083c03301f20a8c4988013002a00440178107223206bc005910b153e2cda083c015002203e4151837703ea))) (q (ReplayFast.packedGroup 6 0x876112821d1c5e024452d86b701a6285453881f514d23f1c643421d944e024450a821d099203ac4ce421d94e2018c112821d0e223a847e3421d8122296c35b80d3144e285425a883310ba087471a85970baa2cbc590421d81a602440fa904883a71fc45b240d3844a089c7028a270122285452284c1211e3e44538805301a62fb42a2823114b5034e0298225044e3814282899d144e024450a8a45098208745008a7103a6115c16c914101a626e476182cb0062029c1994227843a089c58a89d2844f08945008a7106a20894847821d148a289c0488a1514e22d643aa83ef119a296a112c091044e296c782821d044a367c653874913a626e436d82f51225089e2e191450b862b3c5138091142a291426082351372089c4e985c300a629c45348fcb0b7a2c944ce921f016220cc092881b0ca621f47a842358b860a12118c84710861fc45768cbf1eca39aa113c0910b860b92112cc2514d1087604885d50b8645fc534409189b6024489d821d09b605662ed84a902b20ab210ec6e10a0907360be81cc84370ff425741958776136c0ca4217821e04f2101c83907de0eca0fbca3d03ae287a0f9c9ad03ae26a20f5c34d03bb001443441d78a46002a0d8c6bf1415022e5049223147901de19d8d1b16b62c5c03b832919020834663808b071602045bc40779a3618c454686371a06029403b838b17163bec76541a58d7e24ea04cc0990eed026e3618915014612fc53b8edf0986069404d84ae834b02a435e8fe881370eec032c6bf1475014e0298a2d0d86075c0d88a2b1e0a01940ee81b11456002c04d89ab00a628b44f990151dda28c411890f880cb069419c81dd036228ac005809b1356014c51686c313e640540d280651dda21fc51841e59f6612342498325000d07760298a2d003643e20d8c053145a1b0c0d881d780ca43e20d8c053145a06c487c41bf817603920d8c00b013626ac0298a2d0d8606c439f8b5b1462182c5ab8c6f1d5228620d8c53f13e606fc4e281d7003606c20ebc09b13560b2c4c784df1a4e394409741b18016405400181bf138a026c4d589f304fa1c840298961145a23640d88a2f0cba184462288a9115a31743b691d30d36187c40e41b180161c8429f80bb131e343c0d841bf93e6002c390809b13560a8c15f81d700360174001898f168628620d8c9f3013626ac00190151f0e374a0d2c1a5146d026e0298a2d0136263c72d81bf036228aa0dfc09b131e07642f18a331d2a28bc17b81bf00a628b400592731431026e04d81dd145e31cc51981e514310776921809b81820bb4774803b0136077493a85d11e760e345cc825d241107760298a2d145e28640f990f8813728640f58a2f138a077477481f3146e14fc0298a2d0016343c04d86b9226107ce36181e500c907ae0608ee900760bb42e8882c83cb002c0ee8053145a49cc50381bf1e220bcc4e283cb13e507760298a2d145606c426b925c83b30bdc58041bf8d86281c6378ca283631cf487c41a580a63f3a0c6cd2d183637ea029c053031a27cc3a58a2b0e7e28dc3a482ad034a170c89841a580a6069436a811a834b06344f982e90dbd06568df856f081606545cb864e832b15bc20584070c6637320c6c00b01d63c744d58195146e014c38888d9131e0b2c0d88747146609f40df8a2f0b4a19740c68a810e0e1c140ec8b1d0f921ff443c831f23a61a6c6ed86210e0206920ecc98f1e3a26ac0298377007206c40df8033140e00c43a38a33145e1974388818d0e0e0d1416581d70b4a455c5f440338bb6136c019418d80a61c441bb81951e3a26ac4c782cb03621d1c51981bf03ae28bc32e85a504fa28dc46c88a7115222b43e48bf718ba1db46f591d31bb60c7c31087130f7e014c3a38a330abe063416c845f22ca281a0ebc9c515d63e0a0dfc5c3026606c426b8b0f0b863c744d580530e8e28cc13e898f0596065451b83770e2206fc4e28aeb07ee0e0450385730b7a0ef40eb918d014a01cc6978fe7174e2e540d18653055d075e5198a3100aa2b0474c41bf836206d626b8ec6836306541bb80530eaa0fbc4c7837700a606543aa85d51456055c78e89ab059628dc0d889c5013628620d8ca2f13561b0c16c80cb22823b0c25f8c6f1432343c0538031079a035c3b7879c834306742ee82ed03e607dc12d8e5f183e2f048b0419586ee014c388873d1456006c80a8a190962229c5fb81950bba0bb40ce81a107722c120d0c5dd033a453c5188a190d8601945038217005a28ba0cac0530e220ddc00d90150e7a28ac50c84b1115a1db4361806513562acc4c7913b025d01be5fb8c5a80a7014c005806f034228bc0d891a3032906c60d08a2f0362263c0378053146e06d451985d50db60bb44d58a19013619f406e8a06836b002c02989f3146e1c640d08a2f00de06c44c782c106a2197438388a70fc22a648d189aa834306c44c7806f0016014c4f98adb14320f2c0d041b19afa449403782a301c906562bc89f313560afc36180650e4606540d3c01b000501be4e2806f145e170c780406f801628644e291a113561b0c0d38a3700ca2b4c50385bd00a627cc39183cd0cba01bc00190151c5a2b2c51588e9146101be0d3806f146d069e4e28ea115a60b645938c4b2262068626b8a2a80a7014c6ad8a3280a7014c5178ccd13562b4c5038d17131e2d5c78284bf1456) (q (ReplayFast.packedGroup 6 0x8d400d8194846b04a41e489d282534074077c9d5181a274c07782370e2e3c144e340ef847a03bc0948c0d034e27044c289c30992272c4e98235139e17540fa8acf138e26fc0ab8d0700a508d611e80ef0252069c4e08985138613244ea89cb1952014a0d3c039006506564df89d501de268411e8985137a36347c38c9083171a244e389c301de268411e89c106f61cfc68d89cd232a3aa2094c129139e062c0ca871513a906560158235138d062e0c585e51382062c09489cf01de268478289c7138606544e985fd0e7e346c2e189cd232a3aa44ea41958252273c0c589c31e0a36ac4e38483047a261426782e901de26842de8031118a40742e191411aae27541e083eb102a206c62b8aed1db2212443c82570c461e020c5c129031606544e0802b139e08e411e89851386132401589d50dc603bc4d089bf138a1444454853522d9065601584d70dc60fdc8b6418b8252273c07789a1137e09f411e8985138e062c4e989c313aa006c4de8d8d1a7a0bea0c5c9c701de08f44df89cf007226844c286e3203a170c0ca89c1099e0e5c27f805282531cec10189d281df03bc12181291dd22702094c0ef031636ac11e8985138e270c2628129090609244e991dd137e055c2a4884315da275417d81a684931b8c8b6802d01dd04a60c580ef0e222c640944243a4ea273a077c0ef138e062e01584d70dc6090a077c9cb0a7e062c1798ca70326273c6d589c31382092407789d2849334744ea418b9dd208f44c289c3098a14fc6d589bf02ae08dc4e589c104921cec0c589ce8493270c4e589c1047a00ec4e989d51a3a273c2f182ed22c645b2121d16722d903be4e1873b139e08f4179873f1a36064c077423d81d63fb402e80e5006a45b211cc5c3203908de4df812909fa00aa11ac72113a908c644b87a7045300142794227a17a4912112ca490e76445a10ec0050bed040e081815c83a3175c1dd84d5092a064487741cf851243720e2c8f71e2e00ca0d5c1cf03a2429c1348c9c8353103475c416f80723ad46d7415b838a2872015c02b00c503be4e68985138225244e540d9800a2a4a04cc0ef02b5024633281ab168d018e04c809100c605bc26d894d0bc209ba04cca150122274c0d48a5b02de267451380990cfa26e204cc09100c605bc65385e324e209ba048c06301221bd4522409180c605bc4ce8091097e133c77b8a14812314fc0d48a5b00c605bc048908f15ca25342cb86b71f220264419885d008a160a04cc4b5144d024651381a914b6026426d8a710d6e03640d1809081b32afc71283451c9d02460d48a5b0122294404c84db142a167453885231c7d026653885230352296c031809910861dbc77b86b6813305bc4ce80631fb2280429f8c2713720b2c0d48a5b012229442cf8e0514e2148c2a284fb043a285435b80310ede1e7440a80d90132370210ecef700c506a603181a91242274a10cc4530e4e432a0d4c0630b920a8c5678063241e05bc282406380c63f2c7828fc680c706a4782806281df1c943da406381de05bc2208219137229a4500827d14e2289c077816f133a02444e991e71c5e02c403185cf142a132445a8a3680c738bc0b7899d137228041658a2714e20874043806304a62cb418a87f706f9087671789d3140205bc4ce800317621f844538ea6843306a426b8eb701dd06a607781a91372174410c82f3032606da10cc16f0eaa3b3428241a99f2203bc534816f012229440ea81a90eaa10bc8f941d9910634ca0d4c0ef0d8629c45138f910352173453486630cca194c0b7899d148a13140488a5111ea014c0ec89d305be241450a90c50432197c1e08bd300e508662d888330fe2317442389010c3e37ba0ecca2700a607540b7899d148a13147c88a71054602c440688b5068a162a0d4c16f133a06a44e980b1148a1314418917c835329a40488a510b6205bc4ce8a4514e203bc47a82df120a285486284c500a639ac1338c41115609e41398c29120103be534816f133a02445288a7111ea296c597859900a607644dc80ef144e337442d88a7035a06bc0d48bf713a619bc3478b1102da2914262812481df05bc07783e1209103be0ec89b9012229445388a5b14021844534827d00a61664597816f133a23d410c8deb144e183c66e8267015a19bc34788ad086605b409284c5090a209c393875901de052c599421994e2296c3088a6904fa1664597885d17ee22a443c889d170a0efc64b869b0e4e18746ff404d890a013441541d99dd205bc824419389b6328a0b7c16f1d2a396c38881d90bc6165c89a902b14e105be1128a5b043a0864693871105c6137c0488a71014635ac484819302fa2afc7128a2700c6029c1a28ea7114e1fc425e86b71c02010c0b74225843a086469382e3162a137c04885cf0b9200f43aa81bf014635ac1148e3d182a242477d813d0a9e0c4c2578345215639d46d391d0843b086458a821d0b9e41ac0df421d84322c4452284df1fb22c542cb8d2705c602445388a5b165e028c721883d12120e4c1588906843326e40488a5114e2274c02e8a5b035e08647058d17148a1c443a48a6916ce2174454889c843301744ba809114e203942f0905c81a7086421f409181a60874767821d01a6135c2e180cb043a034c0fa8a69144e024450a899d0992089450085c3044e26e429a88a91f8e38bc7534227805a) (ReplayFast.packedGroup 6 0x39540348052821f006c09a8ce1027a0674087413d9a1e002c174906b027a23dc087c10f00a504f60438055009200fc07781091216451c33a413580363f2a012c02506ee2aa4099c02b0e32002a034c21710b10096012801b026500963618253027a05bc043848b009203ac0128ee9034d00961bb803f01de0d4411e88a702de021c24580eb17ee012401d91af00d201548a381c5004a4274687825d098204d2034c03f010e05bc245804906ee03bc075803b235e07d412e8377007e03bc1a8823d114e2fdc024816f010e122c0fa908b01d6014c0a68069143d05365fb804903ea00fc043908b01d61fc40778259071e44540a6425d9256282212ccbf70fe216ac0a0908a838b135c5fb87e1007e03bc1a88049010e03ac8b383f71216247c5e5416f86ee00fc0778351038a08f20a6c377009200fc07780eb029a05bc8d781a7213a00941e5859b1642265211ec049007e021c856870720de44440fa8d0e838b00fc07783510092021c45387e1038a030416084e32202287c88a81dc838b00fc07783510092021c0e281dd2222199c0758994838b292c0758996829b02942b041358fe2337a099c6c100c5043e043805500c6002c0d49092818f229402ec7af04510126043801b00c60174024805280bb182424585c30265012601f80ef0092002c09a805d1e0a319c00d920f1f8e021c0639087114e1f840e2814d0b86043c697414d838a021c00d80491e0a483c7e3800b007e03bc063908711523174031814d114e1f84846823d09c63fd211ec03f01de01240058087026a006c031920f1e0a01547e380c7210e22a462e908d06a207145c38bdb03ba26ca0e2c01b00923c14907803f026a017426b806307ee0f5a063c04900163c1490784d7007e04d4043852d018e22a462e814d07ee27c470883fb144226a47768a22829b006c0248f05241e3f1c0438055026a27c44d48a2304b22f6a063c03f0092002c00d8f05241e3f1c04380550c89012600d8063007e04d402e808701de0534174800b018e01547bd80530352264402489051412229c3f881388353147410b8d30829b006c031803f026a021c077800b211e080c02a8755085e06a40a68052835328fc52089f5135a09fc306835119b22f6a0a6c01b00c600fc84782030016021c28e9087042e22920a0c983243e26a209ccd0f19de286a09ac5d11dd206da087c1a3038902765108a23143a27c45028739052e182c2d7809c81a70f044394087807e021c069865300a601cc655906d021e03a409c813506622d6c54687110016343c75c8645081a370c45241358272343c029808700e641b4655810f01ee04d40748315028208540698653007e39cc6f9800b2316229444c87af029a06a427c4139810e01cc8368cab021e03dc09a81390282135c2aa8df3088610e475c41c5966e0aac8e589f0836b11c4232855481a7162c043c0d3010e496419340d3810e0c2c09f803f1d3e034a09cc215009e0fe2043c0870646469a043c0530036018c1a2803f00e6021c61a83151be60cb442b86531e8a3a7c09c800b0e1e229444c87af029a0fe475c823d081a10e40da8d0f09e613fc84941b589ae15520a6c0630c123324319844708863f1c37686c1212a249416e8554828b018c8ea90e5028a33ca01fc03f027b006c031411580c61cec0a68927149216944d7403f827a06d401f86e300a6002c7f58115038a13b467c90930eaa13fc69391c102ae43942628545108e210c3f88aed118630bc7da41c5822a00fc00581b500a6071482f851d00a6002c3718feb042e22948818704842f1ebc27f8228841f1304267898c838b0b640e2862d1be63aea0e2c073010e369c8558217163d04560da811500e6083c0cb8d38822b1b8c01f800b1fd606d40298115055a1d548d09147038a08d452b8a551cba283211ac00b00a6451c0e2851d09fe1b8c3aa8d271fd641ec4558c29046a202c52f42358dc61d5469386e300163fac0299147038a147483d88a717ee2f244548c5d02123f7c46b9054838b1b8c7f58a4113ea28fc51e89ad0c1a02b450d41b5807e1b8c490813d0eaa349c220403f8dc6002c02986c309ae2c44360803f21e2483c7e381b513ee09844d78a4d05b2376450e86e50ca61734374808723761e0c12e403f8dc600fc26b908115762c440e291471f8e014c00582d901d6083c02a8073032e0a6411e86091c5608d408481a30a5a3e04372919e846b288c07582d900e63a3c50f8a21030244847b180bc841f047404380730252083a01fcb110d82135c371800b00a627dc52486f501961c645268597007e26bc11a80ad21c908d6304848b00e6021c7728da7046a1a1201fc6f5149a2924005803f00ea264c81790e484c31824374848a846b0db411a425d9d5e0c3212dc00313d1094e0058a6e816702cc4d2424f8e022f92126c8190d2909262408ddc802300441ea4243951a1bc46824141995641b40a0810f01ed08f66f98195877a0c22098cbbb00e5014e0ca8a3700a604c451a42178496085c189423986ca194209ec36316122cd409e8a8a826f0b4c7a1839918be04dc85f423782d213642728f211d4908d613282691b4a0c3410b82ba832b014c35e8a348317171421a41298c0a1804810846b12b903be4ea80ef0252274c015873b139e065426d818a832b04a44e9873b139e00ac4e392650e42))))) (q (q (q (ReplayFast.packedGroup 6 0x55c39c827504be23f204fc02d00163adc25f873b00da012400d80bb1dd234444f8804914461ce400d8003052e210c5768b750e1603bc32986ea805b01b402480130036000c031809f140a27c468780bb015e1cc418d898d1446133c14b884f0eda1b046a68a1d005a26a206dc00b0036000c0098042813f004c21780af0ea901b600d80bb0092004c001805301b6043c07780af026a00b42e1818b08ce018c7e39203013e01b4423884f0fe21db490f8133028104d60098aa9021e03bc029801b017601240eb8003001636345b688a7114a22a445587e10fe21ebc62e8c29083a056c90f8dc7131222f409a892b0982354c74e85250a9504d6029810f01de012400d800316da229c3f8921f115a1db43f080bb1dd2173c633896b03dd04ce4018988821f006c04340db8036036c05dc0bb0679036e02480db097e13142608eb71312265c4c1898b015e062c7fa810f1325036e220813300a601240eb80130036000c07780b11312265c05781b3029e04d40318c0d02e2036c0878982826b0c6c30684ff04621bb2057c0af1071043e34487390c16015464b810f10ed036e4cb89890036000c07780530092004c361924324ea3ba438880550366262c0ed860b07e6036c129413380a6012436180570fe2229c099924324ea1c4402a8e6b04a504ce22080530092015c41b87e70036000c36180ef18ce34cc129408b800a3b22024c04905b203bc009801b0006022c0608a1b19061f84453800b1552343c5ba40af8e76018c16c82028093004c057804902662902024c0131552002c00d800313ea0d340248d0f0e11012602480af002625a44fa89ad0036000c005827d14360d34554808b0596030445388ad0f921f843b68c8306fa0c545e081850286077a057c00b0026286c00d800313ea0d34554808b009226b416588dd0abe04d451e813d148235947da827d0b4a229c45488ad17ee31743b691d30d360df41c18e6f045610cc18d814b015e19bc1c3413d802604d451e800b14362aa44fa801b00061cec2ea86df1a1e12fc6e98e01114e074c5044135802604d441c8a40826b2c3c25f8c4b0b86002c009801b000627d41a68aa9009226b404586890eaa136c2338a09202214d4454410f800a43b2024c08b0182012408782ed032604d401d8250826b004c08781338e76424a087c0530092002c0098aa9021e290451e8a1b011640bc7888a08821f01240098a1b0116030400d923319061f84453800b15523ed2024c0131436002c00d800313ea0d34554808b01822aac64187e1114e0122045c013132204cc74a8013021e264409991350e7627d400d800300162aa41a68d651f6a229c5fb91bd011502663fd88a71cde0e0c59c83bf013104ce0878013132204be3db812e821f043c031407f962a137c009801b1726028c6b5803d00fe379c10d410f80262644075905e8213197471640dd8036000c3618ab3069a094a021c6c113ee28ec4d789931a323afa015caa9002700ac37180130e2204cc7e3920f1236037426b86dd05de0b648fe40138036000c015800b09ae004c90781f50e8e246c36e82bd0dea0bbc6c6803f0fc2229c64886c11c2100fe00d800301de39f46998d791ced004e009803f09ae00ac371916721c900fe00d800300561b8c00584d70026459c75b8cf91dd233cc029801509923fd43608183149100561a68059114e1fc43718cf31dc644b2009c0430036000c005803f069a004c00a84d70212043c7fa8a11099204d407780cb0b863dfc4398052826b002c00d837300050426075800b0036000c1a684d7134e260c2648109019603bc05888b500a5042601586e30016170c084410f81d6002c00d800300560c6c1a684d704fa043c06585c300a60164456876d06fa0b2c4c581831329043e00d800300560c6c005834d01de395c3fb8aed0093016402940438036000c17f800a807f004c2af801509ae002c4f789fd134a014c075898913e2006c001852d030613246b08bf1019603ba009c02b211a00fc021801b000600ac00580490026021e05d84408027014c00d80030056002c021803f00920d3400a86e301de3c1c02c88a7037e004c8ea40438056423400a802b0dc6304c00d802b09ae0af436f85e90dc60afc16580ef0176475200ac4d700561b8c00d86e1002a33e45d482bf059603bc8ea8d6b0cf2028c6f3823f008612ba00ac02b0dc6002c3708015120a33e400d8003212a012618d834d17521b0413e8a4906fa44a48264015802a1b8401fcf930055005600d82d901de0bbc370800300561b8c0058f070d82304c4fb86c11006264c00a87fa804b27c431d89fb13f227f44c4894913dd006e012801b00561b8c09a8049007e03ac67c4049803600ac012813509ae1b8c8b38cf8807f009409a89890036135c02489f913e2043c005803f010e03bc4d281af00a614b433e919f13de167c1fb89f6826b3c1400d410f80363c1400d800b00561c543888025009200fc4fe88ef123611848fe401b821e2aa4087801b0e76018c6878049010e00fc0778c61159e002c25f85970bc21c5c8358a1b147a364c4c886971411043e00d810f0e76018c02480871ab62b3c2cb85e120fd043e00d80530e76018c01289f5009227e404389fb001601a633381a8803700940248087007e04d408789fd0c7627ec4fc89f50036018c30691871dd2) (q (ReplayFast.packedGroup 6 0xc26483cd001600541a2835701de389415a81a3014e12e43f888a70056343c01780131e0a3f2c005800918862904019859d1c7d00ae0098f05005500ce0058579005e004c782800900c63f2c68e919120f605ec4da4015801213242bc802f00263c140198a41002a00d48178052806b00bc0098f0500121c447e590751ec2014a019c02f00263c1400481d719f623343f887111f9641d44538fdc805f004c17488390e76356c88c80130e76356c872801318c212fc56785971e0a343c174800907c2261c017817301dd00be00480131e0a1cec1f089870e9231cc6ad801b0546033a016c1391321009e43185f6802b28f400483e100260ddc13b85a3008226b2004c009002a136c00983c9002605648724015940a00260098009002a3c1450440158026136c174801311b61b7457b874b21250026009801505be009c4a684db11b624145708adf0e22002c029802f005a0022017c0530026136c57082df11b6241456f87110016018c4a691c100e61314747817d03022f041c482b5014e02f4092807b204210fc02a402d80c606a432e9118804f004c00a853f004e18e4015c02f15cd009e013806d08820052013ccf300c6004c00a8d9f14221cb40139147134e2834468800b0cba224c45388a511522fdc3d78c5d0d1e37ac1248ddb00a6075c00d800309fe0402013c013002a0b7c4758cf2802b004c00a8639004e03941a78cf2804f004c59285970c7247948c780e2802b03bc0098027002a136c1e48013129a00e4077802b0066018c29f801b0006002c7e591d50162191c0ec402b8bca004a00ac0ef004e006c00181d70d86269c00a898b17e2094a013c01305e6064c00a898b0162014c0098ca705e6064c508801b0006015c3f888a700161c845b64025802a01144c64015898200fa009c01505de00b40098ddf006a01fa009c01500262e4c03a803c802b0094025803b005a004c01580150e76360c25f8251028900560158015005a006c005802500ce410c4558c29115231744538bf70fe2012c024801300aa3f7c029806f011a28344c58a1114162814679802712da372c2628042811b083c04e8ee30fad01be01282ed009600ec2ee91410341019e6888048808b133c50240438036000c0eb8c0b00ce0f344c588d1141e282c0ab812d000a3b24435886d10ca30a455e887708620932012c02d002a012c01280450016004c554801b1a1e010c8214045808a004c012802d00c600540258235013d01160058015005a004c00d8a57207e3e2201fc4c5131500960128053005a0124009800b1552147401f40258e7600b4009801b004a1c440058b7700a60094388804b005a1cec8a38044804b0054025802d0e76451c02a80490026006c0018b27097e00940058aa91a1e380c622834d16ee2b2c45388ad20aa2fdc3b6806f179603744c5404b9dd2012c01681a68097005401680490036000c02589f9149226540468fcd1dd226c41128a5500aa295c39c923f23310236016804b132a3ba416c802d1492004c700802d1362005452a89f90092004c39d80ff00aa295c046919a8097014c02584db164e032c38885970bc2011600a8055005a012400d800b0a3a3f844538bf7008a1602046c8a101b9012e7748015009626944d789b3011a26d430580490e72005402a80ef0036000c1a386c303ba094a046c73b0119012e00d8d8d18ce03bc00a802d15321f8c42e808d0dc61cec345811517fd0056025802d0036005426d80af05b2032c03985e11d1e05f40c081c3053a2f040528783016e2c7c81080bc815f00b400a804b1dd2027e0098d0f155200fa046c0db00c5005600d80150312002c388873b009600b402480131a223f844558c29011a27e45068a1f09821f5a046c049005a0054046804b0e760624388809f0036002c17688eb1a223f8445387f1015e01bc8238a0b02861e2a057c00b0e763fd40338a23098a1982037c65d1fc2229c455806f185202ba04fc01b0006002c01d802d0092004c07791af1b1a24ac7da88a7115222ac45687e118ba30a43b6841d125e19742d1809f0b1202be079898c813f0124009801b0006075c29385290c763dcc46a898d1ada02ba046c01b000600540c4800b0e221cec025802d0092004c04680ef18ce363401f892b024e07cc7c6810903ed023639d8c0d05b217a403986df0942116c747401580262aa40318013013e006c001802d0016023417691a31f8233e487284bf002a014a046c02d0016018c0098d0f0036000c0258049007e02cc0468b271fc2014c25f810e813f1c4401680130eaa012c01d80b304a2027c7e084bf028902ce03180131a1e00b4005801b0006012c024808d007e014c02183d1016627c44c489ef0b56131407d404380c60124029802d0016006c00180131a1e023404f810f097e1b7c2ea8042821f22b43b688ab1852229c3f884ff20120e3c813898b128a27ba01fc00b00363634633803e813f002c00d802d00260af417682d91b1a343c01fd0e3007d01fe05184df05de2c040098b9300360ff4721829d1bce12ba025c0eb005a01fc02582ef0026137c7e0407f8026027c097807e813f0bbc04f810f19620392087c02d00261d5478c409f809600b6361802d04a501b600d80ba805b006c036802d013e26a408780bb1319043e4f880490e76288c00d800304fa366c02940af8582) (ReplayFast.packedGroup 6 0x14a078c04b005a000c30d914c81db07042af80f300da182407680f102f6094c28e806306a61c3445287af045203d412d417b81e2157c07980ed04b601b412981c10c1205ec07a804b0a3a1c1445287af082213ca0bdc0f10abe03cc076825b00da094c28e81c100c6012c30a86130c16019c30480f5030605540bd835503d220ac0c68b61086d06360368253006613042438f2882f701b4129851d038205ea0c1c60901ea147403180670e021d7c1aa817b818e1c3207ac4fb0fdd03c603682530a3a012c30a86130c1617c407880f509f201b428e81c10f5e29fa07ac5f104a619b4335806d0a3a0704031806706aa1e4437c850102aa13dc3d78845114a10dc2a3821907c2027a078c04b0be2157c07980ed04b603a40788345165103c603682530a3a07043048709114a1ebc56187ee81db01b4129806302f600141298063069a01b428e81c100ce012c309861501da1c3445388650f5e1eb42af80f302e618242fd84f303fe13ec28084f90dfa1c0407883010ebe060c2258e37006a108c07a40ed8f5e1474335866d0be203b428087010ebe03c427c40ed8cd619b42f884f701e203b449141838c2618543808303060a17cc0ff820101e21f343af83af07860eaa0bdc8a507a105de12380fa82e7012c022860b005505c6025860d008904e60e8813902df192c628416d94f2012415f806e82b71a54219869a815b169405641598e2e06a20a7cee500e502461ae8090815b1c8c056414d8e461b92096c12d02e105167e392108287040445841419f8e414209ec5d91d0102161b38084800300040b6405f80be0caa09cc4dd234904d626a8cae8267135441a40df89b2037a097c4d1007d04b649d802a820f0884083412b841601ca093c5ad009104767f4803e822f484c01f4115925200aa001c0031b39043e00185b48217000c7ba410980062be2080c0031e7d0226001808881ff000c2d940fb8006303a07cc003025503ce001920c81df000c87940eb80064212072c0031f3d038e0018fe281bb000c7b440db80063e9a067c00316f5032e0018f98817b000c83240bb80061faa05bc00317d502ce0018f96815f000c7b8409f80063eba04ec0031dc102360018c4c8117000c49e40878006245203fc00305f101be00189b680db000c5214067800623c2031c00313fd015600187568097000c530404980062742022c00314cd010e001874e8083000c3a9403f800629b201ac003142500ce0018a24805f000c4cd402d80062962015c003149d009600185ec8037000c2f34015800629d2009c40d09ed003e0018f0f13a2492c4ff400b800614bc4ff40098006289470c8bde80071b0c129801501de004c0058b5b0036003c05d8033005e3c14004800306ae3f2c38488a70fe200b4012801501de00bc009800b16b63c147e580330036000c1ab8709115630a445387f100c6014c00484ff243e2ff47fa4025802a03bc017801300162d6c7828fcb0066006c00183570e1222ac614806300a6003c05d800907c2286c5118025156d002e007800b2486002c01a801b001e02ec00483e100560094017805500a600cc5c3803f00c63ee427f80f9212900fe00d800f017600bc0098f0505d20e7408b400b805600bc02a805300261c4439f800b00c500d6015802f00aa014c007801305d2011462580630e22002e0d4800a8057006c00780bb005e004c78282e9000629044c88a1b147e00ac01f8c4b088226b438880ef02ee002a015c0131e0a28fc50d801b001e02ec4c8802f1482015451d802b002a03ba015c009099200cc04591c917bd005600d8087001f014c00480131e0a003c51e802f14ae120c00d8003002a29242d7803500c62d6c31c802b00aa295400580ef0c160cd201ac00f225a00560078a1f00263c1451e8009005e295c019804500c609c427f8e71042e2112007c02f00263c1400483e10036000c2bc800f03aa00d42f48045002a002c7e582fe802b1b0c12980131e0a00bc00483e1001e07542bc80350bd2011468783cd002a132401885ab1f961dbc40a83e9075a0104453907b023a0c22020c009005e0f8400781d50af200d42f4804500c6010c68e83cd002a1324020404580261cfc08540438af2004c782802f1aca2904004800f0b563de46878ee6806b002400785ab0af200bc0098f0515c6002c3888d0f006a010c6b28ee68087002401a80131e0a17f403182e91a1e15e436f84bf15c61c44005800f0b5600bc00d8d1d0086229c07d903a8087002401a83cd00260ba436f84bf001600bc020c7f10cc100d60098f050bfa018c1748d0f0dbe12fc57187110016003c0048015006216ac017801b0006288c46a8a1b0cba120c382818d114e22a44558c5718ba30a423b8ddb0f010056020800b002a15e4009873f006a010c0294041805e00240058ff500263c1400a899100c634744c64015801e07542bc802f00120f840098b2501d617a2007c013002a011400783c90081011602980150066002c0178ff500263c1400480430e221cfc62184c1132203ac8494043801600bc7fa80131e0a002468b8b57132212fc3908ca8802b00540608579001600d4020c0131352439401fc5dd050900d601780131e0a00241f0801b00062d6c2fe81170056165c13680ef1446286c1ab84830e424002019c0131e0a343a00ac0c100263c1417480090036))) (q (ReplayFast.packedGroup 6 0xcc08580870182096c7568b9b0d5a02d2060cdd3114e22a445587f1045e30a421885490a42093a05ac24b1d96014c1a284210a722a74439403784a601b4031802f001e00dc18a832f04b623f43fb8aed07a2014a01bcc0d0dfa2cc405280179cea0422009c063001e30340158013008a005c285825301d600dc05184d900ea12bc029806f021e00cc1d6805904fa229c45688550eda0df418a86fd078a334201bc037002e03ac129850b0092018c017807300fe0cbc12d82ff00a62444271407f8762029414f805f8536063c03f4017802600dc02a8188802700dc0c485ef0092018c00787410c5601b412980eb018e028c05a84fb00a6320428a86f3002e1e6c28e806f114e22943f087af0026096c07786731b6208cc05b4013841a017c8d880e90026180a05ac0a300da01243f7904b0dfa096c04083150066042c17d81d9114e229445588ad016a1f843f887ad18521db41538c9506060dfc1be817902aa087c0608122818f094c3a0806d00c600bc02483cb006500de129801d00960124031835102421d04024806300da00dc27d80530f361474063403780c601240368033159a229c42a83cb005e028c00e8c0d00563c4c0928b310d521bc434f815109ba00dc0398cd1095e01bc0c2817d075a15942c7859f00590546019802b006a03c40398d2f02fa3412092c04b00c601240368033159a22943d688a70fe21f841e5802f0146042c1a88067001e1fbc82586fd04b610940408315166e00d404f8c95060637840bc81fd0f9a014a090c5cd03b902f61a688b481030edc20a400f8102003c05e82470d7e0a944fb40bd857a003c04080bd044d04360528b308103003c15e8063010204846b583e700e502060078c0d057a020405381251ad619e411f810d028f3bcc15b413d857a02f2092c2bd001e018c090c02f059602f4037408180c6003c040810d00de0b2c0178d6b014619e426e823f1c6e320464c410d857a003c05ec07300ea06ec74740818066094c0158063001e0af4029852d010212fc04f80fb0a1601d46b580a3003e19e4257806f1df6096c71b8de91ba611143a088a90c0a011462e80bd0b9a4662040c125116a0d141a6825b065e007c1878ecb05360a64469810d1df6020479b83b10005003e0078075023705b453d806281eb071c74740f382a22062044c0a5248e171c62383bd00c201cc0de819a800f001c10891f680fb11e43318c1d051d009e002802680f316942d0806e80d3219410e40418066064402991db00690076034807d0082182441d80f30c1201e403e8089003a094c001802d235215c42eb85d9006a01bc0298097806639ac5fc850281131c4437b808c803b010400e808901e6170409c82e481130104304884080fb010428580410112123403c801d0c1203cc07a807d0cee17047aa86b5012e0a2a07ac07901e6094c00e8041005a000c046825300a604e401a80331cd614b445387f102ee2d92044c079003a010430480530a16344c07981390112091c019803501f6094c046852d0e0a229c3f88ee3005a067c6b740898ca60224001825281130f6c91d407980821824420807901e600748d48fa880f3182419c8f21032a03ca00ec60902e601a407a860902e600740348089005a018c01a8049018a01bc0b685ab035e00b4024825301d6000c550406982e605c4606803e803b0104304801d02e200fc28581fa803b18240b9801d011201040248069046e00ba034c033187200d4016867d00d100760b980890082012c30483bd0a8600fc30c861700f23c8402484d9005e00cc01a801d1ade00b433e813d00dd007626c802f006612fc1de804900ce15ac00e8289050e01bc03082c5006203f438087b304a603f42b5804901620ddc29f811b05060484029815d0665007605884bf0e9a335c35d8551073e0e8c11c82bd04a6096c81287e5003a014a03cc17300820224304817b04a60ef403c802d0e9a00d4024804b0006046c09e806f0b5606bc6a5886110ba1f9c4548571028e059c030824502c212b47dd41618e9a060c0b08169005e0b142c2825b040e079400386a308c6154a0b3c1670a1a060e1cf8557068a2e7a0a3c74d050e1abc6898cf702ce157209ec74d039e1764144835900761a1c13481f082370ef43a6856b02360a241ac813d0d0e09ac65d411b8ad60614016874d0092012c03785ab035e352c43087cf02361acc343826b073e059c611411b84da077c15e811a80f317046b780790a1a308a03cc28302c201e43a685570aba051c35382891e5e072c2c9417ba06605ce020860902e5022602480410c1202240b9c0f3108205ca044c041009618240c58139005a05c4022803f0caa142c37b874500c60eec022802d0fda15d4044806f030a3d7a076c4f31baa1512020c04104a501a621d806e8083010401f817101da00ac304806901eb062c2e0818700e501a6020804b00a600b4059803f00d201b2020c0f50082182492840f581da2774015405d80ba2112020c041007e03b4606802a818300d403680670066027c6f08d530f990106373817101da00ac30480c1005e314401a86e3008201b41a780f500de00b400185ab03050306060817a83072b7401940f58316491c07a417b80c601b40ab81c10216151442287af0452014a060c0c1010d03d66b786ef0b82067c1a540ed8abe03cc0b98b1701da) (q (ReplayFast.packedGroup 6 0x3c06786bf139204544f086cf110a2bb47b98b74802f493400b801319fe043c00780cf0d7e292c08a801b8d9e22145768f7317ad005e03b80068027001c19c8b4c80230d5c0ee400f8106001a006c15b009a1a6a005c04b003a0772003c00703821d0408040078016003c00880071c6e144c606800d00ce005c04f801b002622143b48aed05ae0cbc029808b068a007c03f80251452374c4ed402580ae029c15a401f948e0d344ef4013802601ca00dc007065e363471b8513001a019c0088017013e30340078053019601744538b3f0d9e01d421e4017800e38dc2898011001a019c0518c0d067e0cbc18a800f09b201d402980f100e612bc76f883b007a37a400b8d6b05ae05f404780e705663d340a483451002007a00bc0251b1a005c2ff86050ca602e469783cf028606d464981491001005e7a680c7098e06c2006c00d000e303419783150022003c00586bf0196264c51d8a1d01022782009c0130d9e071c2cb8d2e801b006c0038e370a2600341db84d5002e01cc25787410c6e0a4c74781c7030204a2006c741000e30341978011201a001c71b8c0d01fe109418a8011001e03ec3678885111e22445768b4f0eda0034029803700be01ec02a8a0300b227c202ac37d00aa0dfa03dc6cf110a2bb459c80ca80bf263402c899e80ab052c079403794d60164511401b800e0cbc60680370021005e71b851306820edc26a848f02761bc4224842308d201ec0b58134800f02a400b800701460a7c178801b181a137433c818900221bf41d884af00e63b7c02986090c5605f402a810f0d7e05944fb8a53149a26bc08f80ad029a02fc524865301be0fc42ca40078152006c1d880a50dfa18ac31b86091b720624008805500e63b7c029824300be03340bf80070d7e27dc5298a4d135e02b4524400780ca107c003815f023e234c09f8c8e80cb478c228401b8152006c00b8cd1014602bc60682f11df619e4008800f016a01cc04d805302fa3d3480d8b9b1aee01742c788a71d6230c200dc0a9002e006c0578053016a3034008800f0dfa02145cd8d770c86017c14f829b05aa3bcc2c780ab00ca3d3435f888500fe3e74425405f80e6017c68240b5818202be28584d5181a01cc2578eff076e1d045e640ab9d621b3c35f8114803702a4052801b010b02ac060401b8022003c039801b00a630340d280850e8202d408786cf110a2bb400f80ca810b004400d803780a63d34057852d0d7e04b200dc0170a16135403980a50022003c3f7822d181a069406180370072043c36788850ed202143268445088604cc76f840b0782006c25c83d9014e42ac64740c3801e004428587ef181a0694116801709aa01cc05280850c9a111422180531dbe030c3678597024e032c005840106a2034a061c88515da03a406540858412478404280f6802f02a400b407f8a3614745144017802e36e437e862b01fe0ec405281890022003c02a80f101f61b3c4468b1d00fe0a7c14d818505aa009417280531dbe030c35f89931416294c8178a4c80ff005c6dc86fd031218ac02a80f100fe01ca00fc0ed0241005e37e8c0d0df6007c33c8109002e043402a4109981a0424065412193f627c446789fc8213007c0298011001e19e407d8c0d0e8203fc367888515da00dc0128edf05ca3ffc73540ed81da28845118ac713b503b629680591ba6400c46789e6818f03fc367888515da03a4063401f803e002c008800f0dfa1d0460680f101da032a078c0a309b214f2076c0ff01f61b3c4428aed018e014c074c52d210d031e51089c314460d4474c408b910a2bb47a6805d961a016450d401f981a00447a68c0d0dfa1bec02a8b31014a005c354801100e6341403a817d087a34bc35f8fb68027486c3674011801e018c00980110312007c18a832f0de63034378805d1c6e06243798067005e00cc1db832f04b61bc419f831504a60204036874109aa01cc25782931d1e02e40e3812881030d3480784b080cf028c040405d84b6094c1a6805d0e82019c6b580a309b212bc6f4808e80cf00cc0228035005e03ec02988b5205e029c0168f37018d017612d8253069a01b4019810b013e12c445388ad0fe21db447e802f1ad60b5c03984b702fa430200fc0110312004c031801f0a161d0437e83b11b72011412980730c1218dc05280cd00a6090c037810f1df600cc0a680ad0ca600b430391e3083d007e008818900aa18ac09586fc8023007c285806d00c6004c640833f0cf200bc0ab804b00a613ec129851d00ba0f840198087115e151407688471086104c20887f115da32fc850825700210176036808b00ba151200fc0630026007c033832f04b60074025806304a617340f54067981a019a05ac18f2069019e12985cd003a012c05a802b04a617340258045006e01bc8cc8eed10ee0d14432823b1d9500de16a8b06803f1d0400980371ad6028c00f82d70cf2303411f8e370066020401a809f00cd031e01282e480cf00ac12d806d0026018c12980f100a602f40538f37028d00de0368063001e00bc01b8067006e030602a86fa816b07ac12d4067865e094c12d8315008a173447e87f715da34443854037805e01b4031800f04a600dc18a832f04b60d3447e913d006500de01b8c0d00560f84129868900da018c01781570096004c03386fd1662190407e80a5053e0a6c16a806f1df6) (ReplayFast.packedGroup 6 0xc8c1698fa916c6065c0144075833a176406282cd0c9602947f34015801a328403d800d002a0c8c0078fa905a60d8c7a581cd11a60ae2032c353015d008e006800f00e608540e380f500ca43a4148824a802b0d941098e72801f028c35e8037001e02a400a85bb0156004a007c0a30d7a008c028810100ea01540298019001e22145768094801f1af400c808d004601d400780a302021b3c02784c700390256338801e80eb091c046401581460054910882300ea0252055c2eb17c1028e006808d0132014c35e801f011a008c02f802b0146007400c80cb098e21cc12380b88147013c046409981461bbc6f9813080f706ac46540758b423cca006c075001a01ec35e806a811f142426a818b091e04cc041c07319d6065c8548fa880f7003415e80a3022201ea03fc1690ab501a6034885880eb003403a807f0d7a01da03fc13d001901de02a82c9009901ae00982d10099003e02882c300a90036007800d0116017c023c0830119008606f808c8037006426586790099003e35e800f003e006c01b80b5003a16e4023807f004200642638ed6804301542dc801f0032131c3678887110a1eb45768a911db237ec06d8e990b0a34cc392806b0f561f540104047811a1af400d8037016a00742dc801f001e00342bc82a302ea004c029804700a201dc04781771865023e13e85b9110a2bb46fd8b39019e2c3403587c3111a2cfc58e88df0131011e00f801902ee14b4367888515da1da44878708804300840bc82050446011c8af401b8d7a007c006808d0b8202d400e8053017e015403f801b0d7a0144007801901b2131c05e80b1114e013459f834f1866004a00dc01d011e004c01e85bf0b82460c37780ab00c2221400d86ce817f0b9400640b5811a062c00640af8cda1c1a055caed01a5029e07a8072811f17048bd401b897e006c07c40838dde3c842e0805da30601840528130809f0eec05184dd095e01cc184804f17750036046808300be1af4015800f003e01dc04780c3006e029c2d08895114e22a44568bf7167e31743b692370afe039401b85a100a2017400980af09323d4c13e81ad0456113c1f18319103a0032047c6bd0056020c04680b5011e169c2d4801d002604e441180be811f1af405a8055003e020c03b800f0056017c04680ab011e015c649884d03ba229c0098609167e0d3c3f680dc815702d435e8083011a028457a8c51015502d635e801f010601dc007802b00be02340f680130b5202d402b8acb0232032a05ac02b03da004c2d486890142314400c801d019605dc4668c331b2a2234442824710362174576804d04aa036c3f440838d7a00ac04180370b42030c045801f001e023405a805500fe358c5a388a7035e2cfc00980e583220d3c06ec01d1112013205ac08d0d7a007c0298083011600ac01b85a1048e013400c8cdd09962a0a042c0250a3a1c144538b3f016a1b3a041c6bd011a10ec009802b010604e411b80df00320074026867d00a9020e35e808d0876004c029801f001e00ac04280250a3a020c02a850717f62dd2041c6bd003e014c012851d010a00ac046843b002616a405a80dd0d9e2f8c04140e385a6340c070c0d1077a18cc18440df85a6340c325819501a103761698d0302dd025604a89b480b70b4c02d83370226450c14640cf86b6033a06dc53706b61c2206cc07701a7016400c40cf8a661c22066c7910e4e0d743834001800204ba065c0010d6d031e00090708187000459740c18002058a05fc0010a0902e60008e2e816b000408e40b380023eb2057c001028902ae00091588153000408b40a78002050204dc0010fb1023e0008fd6811b0004072408b8002038a043c00101b9021600080da81070004809408180023f9203fc0011d2d01ee0008f6a80ef00048024067800202ca02fc0010119017600088f480af000453140438002010a02ac00113a500fe000803e80a30004500404d8002267201bc00114d100ae0008a5a804b0004522401f800229c200ec001142900660008a26802700044dc400f800227aa003c52d19b50006606800700021d1400983390a1e014c01b806f004a094c2e6850b1d4a0144017825b001e012416280330a5a054a007c0070672142c0fd8ea50026006416982411de63a3a000c007162e003c00e802f0216001c00f8b17001e094c067807704b600040248b75114e1f84009835700de0b1454d8032803f30340298037009600ac03682530a3a009402280cf003e2f5a01bc007162e003a000c00700020b4c00383390e863a9468183e4802f16ac7b04001981a003c015806d008a094c000804b003e1a040194001801e094c009800700320ce4067802b021e011400b802d0cba00cc003833900da004c03785230e0a229c3f88bf711e637ac347866f1d4a014c043802f0002230a012cb17000d007e452886501b1006e17380e0801f303400780ca802f0b4c00f8024801f303492680070672005c33c8037001e033c026810f0d7e04544c98a4b135e0b4400d404d802e001c1698648806f005c00380190672003c06780370d7e04544c9804d021e26bc01282d114923dcc367865d21cd013600b800722aa0ce40cc80a519020ec200fc01f1e86041201bc007067219e400b402585a6007c7a1813703923cc200fcefb1b4e01945f34017802e00768518006802f005c0098cff021e)))) (q (q (ReplayFast.packedGroup 5 0x3402f800f000605640368139012e00d2007c001001a017c005808d00ea01bc0298253005a18a462880350b5600cc296800f0ca63b9a007c629029d003600380010016023403a806f00a6094c016906b001e012c001815900da04e401a80150065002e000825b011a094c0168013002e018c02f8c45114e2fdc005800d0065002e0008253069a002a00bc0070002004c029808d04a600b421d800f00de00cc025815900da04e40388035002b03ec00b40138002096c029808d04a600b4001862915ea31440378035001e018c02f834d00660f3402c8873114e03ec3f0824701dd003e000808d005a00cc000862918a200d457a806f00e2037c017867d00910036000862915ea314403785030069001e01f800180021af40038037015216ec0078012800f023435e8007000200340c58075003a16fc009400f801a06740039247188e11147f3800f031600ec0444007811a000400686bd005616842d4803700ea004a002c32309cd000635e801f001e0134046800101f2001402a8077000e014402f86cf110a2a442718018800f1af4007800500ee0154046800101f2007c00a808b0d9e22143b4800f009a00640038052802b003419185c10dde0172002c6bd011a00040c5801d001e03e400f804d0abe05d40298023002601ac02b8031000a014402f86cf111a221462e8b1d15da019448187b9002a00dc06380c1242e3c245f44015800a017c35e80010046015c007808d02ea01ac07c86cf110a2bb40068053003e014403289030f2a223c5a7888d163a062c00e804d002600c42e086ef230637cc03080fd014a024c14f818503ce00641bc8058800b0234014800c80031af400080c3000a017c028801f001e013400c8e39110a2bb473580528003001435e80510056007c046800d00ea000402a8015001a01d403d400180a6003c35e804d000a0144167805f0056007c046801b00ae000409c801d09a63d8400c40018d7a007c0078001004a1b3c57790a08037014c35e808d000a017c028802b003e003c02680a118a2006406581771c7214b46a3401580ae02045fc8ce2800b1af4015801f001e0134046800d1942004c00280670116037c09c8055003a19f400c40058d7a003c046800d194201ac009802b003e01342af80210186014c00d8055035e005402b808101662164430885d0a6614c443287cf0fce223445480cd000a026c3dc82ab0bf6041c06481e28037023435e801f0042030c007800d194201ac029808500720c8c0158b3501c6034402b80190036023c7b0801c80431af4046800d1942004c015801f00a6008402a81af012a02cc2968018812b0034650807a8053) (q (ReplayFast.packedGroup 4 0x1fdc57680590065005e0078019002e00f400582d300fe029a00cc0030002096c021801900c60024000800700da005c01a848304a6014c27f851d013e351200cc003011a016c070808c802f002c0c5808c80270b94005400f801602342e3818b036d002e00480070002000c0168013009619540b8800f00160404129801581d60772009c003000e0004007800b002602ec03d808c801f00040078252802700240008003011a00b4129865d00160404020400f80060004004800f006a02340058101005a00cc123805301f632a2008c0030002002403181011259003e0048001005a094c046800b00c60644029806f001e02b4019400f87761824184400d8022096a005c00300020024029800b006a00b4129865d0116476c019400b800600040048007005a094c32e8087001a0124005817100960644037807900d2352a005c0010016021c1dd84d5061235cc7238d13014a12ba006c0010016021c1698191009e1354681803901a2123c09985090105002e0048007000200b4129865d00da056402940098006000402240038002023400185c10066014c0058063031600d4129805f0a5a00340248671114e1f843f88009005e0d3c04c811b1a5e2dc412d400d811a000c2e0818b05c9002e0238003800e00040058053011a094c016807500de) (ReplayFast.packedGroup 3 0x4600280010095003e0028007000600040b84005800600040048253000a018c045801101d6003c08d806f04fa00cc02980490ce222b43b6837d062a02348d480b68023002c0018011011a062c0098073013a4612002c0030002002c0298017009200cc008808d011641ac01780f9016222d41a28004802f0044191836309cd00460018009000e000412d808d001e01bc04582530022012400b806302360c6c13e88031d821fec0fc87e103722cda00bc00104a6096c008804900a60004005808d001e01bc038802f01f207840194011800e0004001825b002e094c031834d0636014c007806f011a022c123802f0022))) (q (ReplayFast.packedGroup 2 0xd7c43387250f421ed406b810301a9003600180050002003c00880130092094c2e6808b0019004e002800b0002000c00780110012004c031808d02ea01bc12985cd0116062c01a85bd004e2f6a009c08d0052000c0028001001e004412985cd0116096c00b82d30025005e046800b048e029a009c1eb00c5) (q (ReplayFast.packedGroup 1 0x14000800b000e003c0088009011a00340198ca100de0ddc009804904a61734045818b20d600d401780f90b7a01f465e803101620b140ee821d0122) (ReplayFast.packedGroup 0 0x18005001e0044000801304a6173404580150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473586 : (runProg 6 (evenMask 217) (s2473586,get4 s2473586 0) p2473586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2473586 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,Z4100,Z1022,Z1022⟩,Z1846,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z315,Z3832,Z315,Z315⟩,Z1187,Z2025,(R Z2854 u127 127)⟩,⟨⟨(R u6 Z642 6),Z3942,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,Z2333,Z3220⟩,⟨⟨(R u65 Z830 65),(R Z4014 u127 127),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1611,(R (R Z2616 u49 49) u59 59),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4127 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2767⟩,⟨⟨(R u106 Z460 106),Z3880,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R u90 Z1321 90) u122 122),(R u106 (R u105 Z2147 105) 106),Z2890⟩,⟨⟨Z686,(R Z3962 u109 109),Z686,Z686⟩,(R Z1506 u26 26),Z2387,Z3272⟩,⟨⟨Z894,Z4033,Z894,Z894⟩,Z1638,Z2652,Z3434⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3756,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1944 70),Z2793⟩,⟨⟨Z527,Z3905,Z527,Z527⟩,Z1381,Z2228,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z727 71),(R Z3978 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1526 90),Z2446,Z3304⟩,⟨⟨Z933,Z4065,Z933,Z933⟩,Z1746,Z2674,Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1991 71),Z2813⟩,⟨⟨Z576,Z3925,Z576,Z576⟩,Z1410,Z2266,(R Z3104 u122 122)⟩,⟨⟨Z775,(R Z3998 u109 109),Z775,Z775⟩,Z1555,Z2560,Z3321⟩,⟨⟨Z974,Z4083,Z974,Z974⟩,Z1799,Z2690,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3633,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1850,Z2753⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3860,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1207,Z2035,Z2859⟩,⟨⟨(R u6 Z650 6),Z3946,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1454 u25 25) u61 61),(R u106 Z2366 106),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z858,Z4019,Z858,Z858⟩,Z1617,Z2626,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1073 6),(R (R Z4131 u107 107) u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1912 6),Z2780⟩,⟨⟨Z477,Z3884,Z477,Z477⟩,(R (R Z1345 u25 25) u59 59),(R u106 Z2156 106),Z2896⟩,⟨⟨(R u7 Z695 7),Z3966,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,Z2392,Z3276⟩,⟨⟨Z902,(R Z4038 u107 107),Z902,Z902⟩,(R u1 Z1653 1),Z2656,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3761,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1952,Z2800⟩,⟨⟨Z536,Z3911,Z536,Z536⟩,Z1385,Z2232,(R u58 Z3066 58)⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,Z1536,Z2460,Z3308⟩,⟨⟨Z942,Z4070,Z942,Z942⟩,Z1751,Z2678,Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3806,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1999 71),Z2819⟩,⟨⟨Z580,Z3929,Z580,Z580⟩,(R u90 Z1414 90),(R Z2274 u107 107),(R u58 Z3176 58)⟩,⟨⟨Z784,Z4002,Z784,Z784⟩,Z1565,Z2580,Z3335⟩,⟨⟨Z981,Z4087,Z981,Z981⟩,Z1823,Z2696,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1043,Z4109,Z1043,Z1043⟩,Z1866,Z2758⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3864,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1306 90),Z2049,Z2878⟩,⟨⟨(R u70 Z668 70),Z3952,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2371,Z3264⟩,⟨⟨Z875,Z4024,Z875,Z875⟩,Z1625,(R (R Z2644 u113 113) u123 123),Z3405⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨(R u70 Z1086 70),(R Z4135 u109 109),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1920 6),Z2784⟩,⟨⟨Z484,Z3896,Z484,Z484⟩,Z1356,Z2177,Z2906⟩,⟨⟨(R u7 Z706 7),Z3970,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,Z2396,Z3280⟩,⟨⟨Z909,Z4042,Z909,Z909⟩,Z1705,Z2660,Z3469⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3775,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1967 7),Z2805⟩,⟨⟨Z549,Z3915,Z549,Z549⟩,Z1395,Z2242,Z3095⟩,⟨⟨Z751,Z3988,Z751,Z751⟩,Z1541,Z2479,(R Z3312 u127 127)⟩,⟨⟨Z949,Z4074,Z949,Z949⟩,Z1763,Z2682,Z3517⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3817,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1168,(R Z4167 u127 127),Z1168,Z1168⟩,(R u71 Z2004 71),Z2824⟩,⟨⟨Z596,Z3933,Z596,Z596⟩,Z1418,Z2291,Z3199⟩,⟨⟨Z790,Z4006,Z790,Z790⟩,(R Z1584 u127 127),(R (R Z2589 u113 113) u122 122),Z3351⟩,⟨⟨Z1000,(R Z4092 u107 107),Z1000,Z1000⟩,Z1829,Z2703,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1053 u69 69),(R (R Z4123 u107 107) u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1876 u5 5),Z2762⟩,⟨⟨Z421,Z3874,Z421,Z421⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2060,Z2883⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,Z2382,Z3268⟩,⟨⟨(R u90 Z882 90),Z4028,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1634,Z2648,Z3415⟩⟩,⟨⟨⟨Z188,Z3733,Z188,Z188⟩,⟨(R u70 Z1095 70),(R (R Z4139 u109 109) u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1935 70),Z2788⟩,⟨⟨Z495,Z3901,Z495,Z495⟩,(R Z1373 u123 123),(R (R Z2194 u41 41) u59 59),Z2910⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1520 90),(R (R (R Z2429 u107 107) u109 109) u127 127),Z3284⟩,⟨⟨Z924,Z4046,Z924,Z924⟩,Z1731,Z2664,Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3786,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1974 7),Z2809⟩,⟨⟨Z553,(R Z3921 u109 109),Z553,Z553⟩,(R u90 Z1405 90),(R u106 Z2262 106),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z760,Z3992,Z760,Z760⟩,Z1549,Z2485,Z3317⟩,⟨⟨Z957,Z4078,Z957,Z957⟩,Z1778,Z2686,Z3545⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3828,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,Z2017,Z2839⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R Z3937 u127 127),(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1426,(R (R Z2302 u41 41) u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4010,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1595,Z2594,Z3375⟩,⟨⟨Z1004,Z4096,Z1004,Z1004⟩,Z1839,(R (R Z2722 u49 49) u61 61),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1025 u5 5),(R Z4101 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1847,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3854,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,Z2028,(R Z2856 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u25 25) u61 61),Z2343,Z3231⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4015,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1612,(R (R Z2618 u49 49) u59 59),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1065 6),(R Z4128 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),Z2768⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3881,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1322,(R u106 (R u105 Z2148 105) 106),Z2891⟩,⟨⟨(R u7 Z688 7),Z3963,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1508 90),Z2388,Z3273⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,Z1639,Z2653,Z3436⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3758,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨Z533,Z3906,Z533,Z533⟩,Z1382,Z2229,Z3052⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1531,Z2456,Z3305⟩,⟨⟨Z935,(R Z4067 u107 107),Z935,Z935⟩,Z1747,Z2675,Z3505⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3801,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1993 71),Z2814⟩,⟨⟨Z577,Z3926,Z577,Z577⟩,Z1411,Z2267,Z3158⟩,⟨⟨Z777,Z3999,Z777,Z777⟩,Z1561,(R u58 Z2561 58),Z3327⟩,⟨⟨Z975,Z4084,Z975,Z975⟩,Z1804,Z2691,Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1851,Z2754⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3861,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1210,Z2040,Z2868⟩,⟨⟨(R u6 Z653 6),Z3949,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R u106 Z2367 106),(R Z3235 u61 61)⟩,⟨⟨(R Z866 u26 26),Z4020,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1620,Z2630,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1074 6),(R Z4132 u109 109),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1914 6),Z2781⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,(R (R Z1346 u25 25) u59 59),(R u106 Z2158 106),Z2897⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1512 90),Z2393,Z3277⟩,⟨⟨Z903,(R Z4039 u109 109),Z903,Z903⟩,(R (R Z1661 u41 41) u49 49),Z2657,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3762,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1958,Z2801⟩,⟨⟨Z537,Z3912,Z537,Z537⟩,Z1392,Z2233,(R u58 Z3067 58)⟩,⟨⟨Z745,Z3985,Z745,Z745⟩,Z1537,Z2461,Z3309⟩,⟨⟨Z945,Z4071,Z945,Z945⟩,Z1752,Z2679,Z3512⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3808,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1156 71),(R Z4164 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2000 71),Z2820⟩,⟨⟨Z584,Z3930,Z584,Z584⟩,(R u90 Z1415 90),Z2278,Z3178⟩,⟨⟨Z786,Z4003,Z786,Z786⟩,Z1566,Z2583,Z3337⟩,⟨⟨Z990,Z4088,Z990,Z990⟩,Z1824,Z2698,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1869,Z2759⟩,⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1307 90),Z2051,Z2880⟩,⟨⟨(R u70 Z670 70),Z3953,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),(R u106 Z2372 106),Z3265⟩,⟨⟨(R u90 Z876 90),Z4025,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1626,(R Z2645 u123 123),Z3408⟩⟩,⟨⟨⟨Z162,Z3721,Z162,Z162⟩,⟨(R u70 Z1089 70),(R Z4136 u109 109),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1921 6),Z2785⟩,⟨⟨Z487,Z3897,Z487,Z487⟩,(R (R Z1370 u89 89) u123 123),Z2188,Z2907⟩,⟨⟨Z709,Z3971,Z709,Z709⟩,Z1517,Z2398,Z3281⟩,⟨⟨Z911,Z4043,Z911,Z911⟩,(R Z1715 u42 42),Z2661,Z3470⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3776,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1127 7),(R Z4152 u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1968 7),Z2806⟩,⟨⟨Z550,Z3916,Z550,Z550⟩,(R u90 Z1402 90),Z2243,Z3096⟩,⟨⟨Z752,Z3989,Z752,Z752⟩,Z1543,Z2482,(R Z3313 u127 127)⟩,⟨⟨Z950,Z4075,Z950,Z950⟩,Z1768,Z2683,Z3522⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1170,Z2005,Z2833⟩,⟨⟨Z599,Z3934,Z599,Z599⟩,Z1419,(R (R Z2297 u41 41) u61 61),Z3200⟩,⟨⟨Z792,Z4007,Z792,Z792⟩,(R Z1585 u127 127),(R (R Z2591 u113 113) u122 122),Z3353⟩,⟨⟨Z1001,(R Z4093 u109 109),Z1001,Z1001⟩,Z1830,Z2710,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1054 u69 69),(R Z4124 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1878 u5 5),Z2764⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3875,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2061,Z2884⟩,⟨⟨(R u70 Z677 70),(R Z3959 u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2383,Z3269⟩,⟨⟨Z884,Z4029,Z884,Z884⟩,Z1635,Z2649,Z3424⟩⟩,⟨⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1938 70),Z2790⟩,⟨⟨Z506,Z3902,Z506,Z506⟩,(R (R Z1374 u89 89) u123 123),(R Z2195 u59 59),Z2911⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,(R (R (R Z2431 u107 107) u109 109) u127 127),Z3301⟩,⟨⟨Z926,(R Z4047 u127 127),Z926,Z926⟩,(R u106 Z1733 106),Z2665,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1976 7),Z2810⟩,⟨⟨Z557,(R Z3922 u109 109),Z557,Z557⟩,Z1406,(R u106 Z2263 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z761,(R Z3995 u107 107),Z761,Z761⟩,Z1550,Z2486,Z3318⟩,⟨⟨Z958,(R Z4080 u107 107),Z958,Z958⟩,(R (R Z1794 u97 97) u107 107),Z2687,Z3546⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3829,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1178,Z2019,Z2844⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R Z3938 u127 127),(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1428,Z2329,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4011,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1608,Z2600,Z3376⟩,⟨⟨Z1009,Z4097,Z1009,Z1009⟩,Z1840,(R (R Z2726 u49 49) u61 61),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3625,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1027 u5 5),(R Z4103 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1848,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3858,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,Z2033,(R Z2857 u127 127)⟩,⟨⟨(R u6 Z647 6),Z3944,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1451 u25 25) u61 61),Z2345,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z845,Z4017,Z845,Z845⟩,Z1613,(R Z2619 u59 59),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1069 6),(R Z4129 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1905,Z2778⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3882,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1327,(R u106 (R u105 Z2150 105) 106),Z2892⟩,⟨⟨(R u7 Z691 7),Z3964,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2389,Z3274⟩,⟨⟨Z899,Z4035,Z899,Z899⟩,(R u1 Z1644 1),Z2654,Z3437⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3759,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,(R u70 Z1950 70),Z2796⟩,⟨⟨Z534,Z3909,Z534,Z534⟩,Z1383,Z2230,(R u58 Z3063 58)⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2458,Z3306⟩,⟨⟨Z937,(R Z4068 u109 109),Z937,Z937⟩,Z1748,Z2676,Z3508⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1152 71),(R Z4161 u127 127),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1994 71),Z2815⟩,⟨⟨Z578,Z3927,Z578,Z578⟩,(R u90 Z1412 90),Z2268,(R u58 Z3169 58)⟩,⟨⟨Z778,Z4000,Z778,Z778⟩,Z1562,(R Z2564 u49 49),Z3328⟩,⟨⟨Z976,Z4085,Z976,Z976⟩,Z1820,Z2693,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4107,Z1039,Z1039⟩,Z1852,Z2755⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3862,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1212,Z2045,Z2869⟩,⟨⟨(R u70 Z664 70),Z3950,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),(R u106 Z2368 106),(R Z3236 u59 59)⟩,⟨⟨(R Z870 u26 26),(R Z4022 u107 107),(R Z870 u26 26),(R Z870 u26 26)⟩,Z1622,(R (R Z2641 u113 113) u123 123),Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4133 u109 109),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1915 6),Z2782⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,(R Z1347 u59 59),(R u106 Z2161 106),Z2899⟩,⟨⟨(R u7 Z703 7),Z3968,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u90 Z1513 90),Z2394,Z3278⟩,⟨⟨Z905,Z4040,Z905,Z905⟩,Z1693,Z2658,Z3465⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3763,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1962 7),Z2802⟩,⟨⟨Z545,Z3913,Z545,Z545⟩,Z1393,Z2240,(R u58 Z3068 58)⟩,⟨⟨Z746,Z3986,Z746,Z746⟩,Z1538,Z2475,Z3310⟩,⟨⟨Z947,Z4072,Z947,Z947⟩,Z1754,Z2680,Z3514⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3809,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,(R u71 Z2002 71),Z2821⟩,⟨⟨Z590,Z3931,Z590,Z590⟩,(R u90 Z1416 90),Z2280,(R Z3182 u61 61)⟩,⟨⟨Z787,Z4004,Z787,Z787⟩,Z1571,Z2586,Z3339⟩,⟨⟨Z998,(R Z4089 u127 127),Z998,Z998⟩,Z1825,Z2699,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,(R Z1874 u5 5),Z2760⟩,⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 Z1309 90),Z2054,Z2881⟩,⟨⟨(R u70 Z673 70),Z3954,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R u106 Z2374 106),Z3266⟩,⟨⟨Z878,Z4026,Z878,Z878⟩,Z1628,(R (R Z2646 u113 113) u123 123),Z3412⟩⟩,⟨⟨⟨Z164,Z3722,Z164,Z164⟩,⟨(R u70 Z1091 70),(R Z4137 u109 109),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1923 6),Z2786⟩,⟨⟨Z490,Z3899,Z490,Z490⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2191 u41 41) u59 59),Z2908⟩,⟨⟨(R u71 Z714 71),Z3972,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1518 90),Z2399,Z3282⟩,⟨⟨Z913,Z4044,Z913,Z913⟩,(R Z1718 u42 42),Z2662,Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3778,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1971 7),Z2807⟩,⟨⟨Z551,(R Z3919 u107 107),Z551,Z551⟩,(R u90 Z1403 90),(R u106 Z2260 106),Z3097⟩,⟨⟨Z755,Z3990,Z755,Z755⟩,Z1544,Z2483,(R Z3314 u127 127)⟩,⟨⟨Z951,(R Z4076 u127 127),Z951,Z951⟩,Z1769,Z2684,Z3524⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3826,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1172,Z2011,Z2835⟩,⟨⟨(R Z602 u5 5),Z3935,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,(R (R Z2299 u41 41) u61 61),Z3204⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1586 u127 127),(R (R Z2592 u113 113) u122 122),Z3372⟩,⟨⟨Z1002,Z4094,Z1002,Z1002⟩,Z1833,Z2716,Z3613⟩⟩⟩,⟨⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨Z1057,(R Z4125 u107 107),Z1057,Z1057⟩,Z1881,Z2765⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3876,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u106 (R u105 Z2144 105) 106),Z2885⟩,⟨⟨(R u70 Z679 70),(R Z3960 u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1496,Z2385,Z3270⟩,⟨⟨(R u90 Z886 90),Z4030,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1636,Z2650,Z3432⟩⟩,⟨⟨⟨Z190,Z3737,Z190,Z190⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1940 70),Z2791⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3903,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1375,(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,(R (R (R Z2434 u107 107) u109 109) u127 127),Z3302⟩,⟨⟨Z928,Z4063,Z928,Z928⟩,(R u106 Z1736 106),Z2666,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1144 71),(R Z4157 u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1977 7),Z2811⟩,⟨⟨Z565,Z3923,Z565,Z565⟩,Z1407,(R u106 Z2264 106),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z763,(R Z3996 u107 107),Z763,Z763⟩,Z1552,Z2487,Z3319⟩,⟨⟨Z972,(R Z4081 u109 109),Z972,Z972⟩,(R (R Z1796 u97 97) u107 107),Z2688,Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3830,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,Z2022,Z2845⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,Z1430,Z2331,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4012,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1609,Z2613,Z3378⟩,⟨⟨Z1013,Z4098,Z1013,Z1013⟩,Z1841,Z2730,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z4104 u109 109),Z1032,Z1032⟩,Z1849,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3859,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1204,Z2034,(R Z2858 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3945,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1453 u25 25) u61 61),(R Z2354 u42 42),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z849,Z4018,Z849,Z849⟩,Z1615,(R (R Z2620 u49 49) u59 59),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1071 6),(R Z4130 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1909 6),Z2779⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,(R (R Z1344 u25 25) u59 59),(R u106 (R u105 Z2152 105) 106),Z2895⟩,⟨⟨(R u7 Z694 7),Z3965,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2390,Z3275⟩,⟨⟨Z900,Z4036,Z900,Z900⟩,(R u1 Z1647 1),Z2655,Z3439⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3760,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1113 7),(R Z4146 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1951 70),Z2797⟩,⟨⟨Z535,Z3910,Z535,Z535⟩,Z1384,Z2231,(R u58 Z3064 58)⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1535,Z2459,Z3307⟩,⟨⟨Z939,Z4069,Z939,Z939⟩,Z1749,Z2677,Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3805,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1997 71),Z2817⟩,⟨⟨Z579,Z3928,Z579,Z579⟩,(R u90 Z1413 90),Z2269,(R u58 Z3175 58)⟩,⟨⟨Z781,Z4001,Z781,Z781⟩,Z1563,Z2579,Z3333⟩,⟨⟨Z977,Z4086,Z977,Z977⟩,Z1821,Z2695,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3642,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,Z1860,Z2757⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1213,Z2048,Z2875⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),Z2369,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u90 Z873 90),(R Z4023 u109 109),(R u90 Z873 90),(R u90 Z873 90)⟩,Z1623,(R (R Z2642 u113 113) u123 123),Z3403⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1079,(R Z4134 u109 109),Z1079,Z1079⟩,(R u6 Z1918 6),Z2783⟩,⟨⟨Z481,Z3895,Z481,Z481⟩,(R (R Z1348 u25 25) u59 59),(R (R u106 Z2169 106) u122 122),Z2904⟩,⟨⟨(R u7 Z704 7),Z3969,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u90 Z1514 90),Z2395,Z3279⟩,⟨⟨Z907,Z4041,Z907,Z907⟩,Z1696,Z2659,Z3467⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3764,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1965 7),Z2803⟩,⟨⟨Z548,Z3914,Z548,Z548⟩,Z1394,Z2241,(R Z3077 u59 59)⟩,⟨⟨Z749,Z3987,Z749,Z749⟩,Z1539,Z2477,(R Z3311 u127 127)⟩,⟨⟨Z948,Z4073,Z948,Z948⟩,Z1760,Z2681,Z3515⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3816,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1167,(R Z4166 u127 127),Z1167,Z1167⟩,(R u71 Z2003 71),Z2823⟩,⟨⟨Z593,Z3932,Z593,Z593⟩,(R u90 Z1417 90),Z2285,Z3198⟩,⟨⟨Z789,Z4005,Z789,Z789⟩,Z1572,(R (R Z2588 u113 113) u122 122),Z3341⟩,⟨⟨Z999,Z4090,Z999,Z999⟩,Z1827,Z2700,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4112 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1875 u5 5),Z2761⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3873,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u90 Z1312 90),Z2059,Z2882⟩,⟨⟨(R u70 Z674 70),Z3955,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,(R Z2379 u109 109),Z3267⟩,⟨⟨(R u90 Z880 90),Z4027,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1629,Z2647,Z3413⟩⟩,⟨⟨⟨Z187,Z3724,Z187,Z187⟩,⟨(R u70 Z1093 70),(R Z4138 u109 109),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1924 6),Z2787⟩,⟨⟨Z493,Z3900,Z493,Z493⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2193 u41 41) u59 59),Z2909⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1519 90),Z2401,Z3283⟩,⟨⟨Z916,Z4045,Z916,Z916⟩,(R u106 Z1730 106),Z2663,Z3479⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3784,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1973 7),Z2808⟩,⟨⟨Z552,(R Z3920 u107 107),Z552,Z552⟩,(R u90 Z1404 90),(R u106 Z2261 106),Z3098⟩,⟨⟨Z758,Z3991,Z758,Z758⟩,Z1547,Z2484,(R Z3315 u127 127)⟩,⟨⟨Z952,Z4077,Z952,Z952⟩,Z1772,Z2685,Z3531⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3827,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1174,Z2016,Z2838⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3936,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1421,(R Z2300 u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1587,(R Z2593 u122 122),Z3373⟩,⟨⟨Z1003,Z4095,Z1003,Z1003⟩,Z1837,(R (R Z2721 u49 49) u61 61),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1060 6),(R Z4126 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2766⟩,⟨⟨(R u90 Z459 90),Z3878,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u106 (R u105 Z2145 105) 106),Z2887⟩,⟨⟨Z682,(R Z3961 u109 109),Z682,Z682⟩,Z1497,Z2386,Z3271⟩,⟨⟨(R u90 Z889 90),(R Z4031 u127 127),(R u90 Z889 90),(R u90 Z889 90)⟩,Z1637,Z2651,Z3433⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3746,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1941 70),Z2792⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3904,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1380,Z2223,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z726 71),(R Z3977 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1525 90),Z2435,Z3303⟩,⟨⟨Z931,Z4064,Z931,Z931⟩,(R Z1742 u97 97),Z2667,Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1978 7),Z2812⟩,⟨⟨Z575,Z3924,Z575,Z575⟩,Z1408,(R u106 Z2265 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z769,(R Z3997 u109 109),Z769,Z769⟩,Z1553,Z2541,Z3320⟩,⟨⟨Z973,Z4082,Z973,Z973⟩,(R (R Z1798 u97 97) u107 107),Z2689,Z3574⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3831,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1186,Z2023,(R Z2853 u127 127)⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,Z2332,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z824 65),(R Z4013 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1610,(R (R Z2615 u49 49) u59 59),Z3380⟩,⟨⟨Z1019,Z4099,Z1019,Z1019⟩,Z1842,(R (R Z2747 u113 113) u125 125),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473586 ok2473586)
