import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 1187952) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 1695903) (lf 3260741) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 136904835915977)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (lf 103367511432038939215151126) (lf 62129856897103)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 53332555816989) (lf 7986667575))) (node (node (node (lf 303109) (lf 3473689) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 125354526933016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 1062977070778040516)) (node (node (lf 5570224147) (lf 3375445) (lf 5570224147) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 13422559304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449731143) (lf 109411845445267746617638954)) (node (node (lf 972861642219094152) (lf 3441021) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772715033) (lf 999917328870719638) (lf 1144045712428351662)) (node (node (lf 1335331) (lf 1106004) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 53332690034775) (lf 8255135803))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026554915) (lf 126455112319016) (lf 58827026554915) (lf 58827026554915)) (lf 99135754527527676485861384) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 16912449620) (lf 12550840499) (lf 12550840499)) (lf 101553901350691461298487312) (lf 62129722712165)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 66526426865689) (lf 974899)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 140202699579551) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 12080513076) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 30238650343447) (lf 3506535) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568007182266614972436) (lf 136354072559706) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14698569923) (lf 130307900350637)) (node (node (lf 14832345243) (lf 1089632) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 104576584825607806998102042) (lf 8389566565)) (node (node (lf 8412526040113556504708) (lf 13422960712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692867) (lf 6778806307) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 16912621692) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 107598382910851810972958756)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 31338296188937) (lf 3375481) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 122610110882003) (lf 61030076833839)) (node (node (lf 12819095707) (lf 10201653272) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 53332555767885) (lf 2040040))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 136349643374616) (lf 97318121808009) (lf 97318121808009)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 12013707411) (lf 3490133) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 13422690376) (lf 11879686313) (lf 11879686313)) (lf 16040730831) (lf 131407546245347)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119913) (lf 66526426882133) (lf 7584210993)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 53332690001999) (lf 16980476124))) (node (node (node (lf 7379382255801213173892) (lf 3506473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 138549740404776) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769540) (lf 1071984270166999206)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 125358687682646) (lf 12282388643) (lf 12282388643)) (lf 5839167571) (lf 68726792478821)) (node (node (lf 981886983952621714) (lf 12214902838) (lf 981886983952621714) (lf 981886983952621714)) (lf 102816351084699) (lf 136903762043081) (lf 811091)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 97322144410151951708749891) (lf 6510338141) (lf 8523849825))) (node (node (node (lf 253969) (lf 3227961) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 129207314784459) (lf 62129454227529)) (node (node (lf 47832447049751) (lf 3441003) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995733) (lf 15435874400) (lf 103915996995733) (lf 103915996995733)) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 12684861589) (lf 15436128358) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 121510733439179) (lf 7852564533)) (node (node (lf 56627600613411) (lf 14362484822) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 7181459523) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 98966247473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687883331) (lf 130307766132963)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 1117020816129425576)) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465887019174) (lf 139653681234026) (lf 104465887019174) (lf 104465887019174)) (lf 119311441649815) (lf 140203773485263)) (node (node (lf 14966841503) (lf 12080701492) (lf 14966841503) (lf 14966841503)) (lf 12819325087) (lf 105181121531399715726917660) (lf 8389615723))) (node (node (node (lf 188423) (lf 3440927) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466157489772093574) (lf 108203214782563847118798886)) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 14362001492) (lf 3959857203) (lf 3959857203)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 50029859659795) (lf 1106053) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 53332287348761) (lf 974965)) (node (node (lf 12013854883) (lf 15301927012) (lf 12013854883) (lf 12013854883)) (lf 12819341473) (lf 69825364451415) (lf 139104060407996))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 136353804124246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6107619411) (lf 68727060930661)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 136354006221000) (lf 1859795)) (node (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 15235326147) (lf 6510321745) (lf 8389599345))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 119858981978166) (lf 12685025453) (lf 12685025453)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 100615582834835) (lf 3408241) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241173652) (lf 16912449632) (lf 103366241173652) (lf 103366241173652)) (lf 102762974726248130400632852) (lf 1135037413930401964)) (node (node (lf 2214846487) (lf 1089648) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 999920078253867210) (lf 8121147495)) (node (node (lf 30239724199971) (lf 1187936) (lf 30239724199971) (lf 30239724199971)) (lf 97926681079912863791333380) (lf 15369789635) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 10201235480) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 1925227)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 855784546461073558) (lf 138555109113976) (lf 855784546461073558) (lf 855784546461073558)) (lf 999917878962176198) (lf 1144045712696983758)) (node (node (lf 10625473221738958618640) (lf 12483354682) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17114325175) (lf 121510666272924) (lf 8523833435))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 108203214782563297027211302)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 15435874388) (lf 3691405347) (lf 3691405347)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 1187973) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124557991190806554) (lf 66526963769429) (lf 958515)) (node (node (lf 8338730055520019054755) (lf 15704580202) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12752224416) (lf 122610245099679) (lf 140203773386943))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 12080382004) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979639883) (lf 57731273498665)) (node (node (lf 810733705035423876) (lf 3359079) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 64324987297813) (lf 125358956118106) (lf 64324987297813) (lf 64324987297813)) (lf 6107586579) (lf 68727060930605)) (node (node (lf 85837127663781805736280084) (lf 14362386518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 52232909840411) (lf 8389599349)) (node (node (lf 125906229502117) (lf 12215001142) (lf 125906229502117) (lf 125906229502117)) (lf 14161633475) (lf 1859683) (lf 3162371))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 128655075131446) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 66527500509225)) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 15301738596) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 69826572574827)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 16980091053) (lf 999919527894007962) (lf 8523800663)) (node (node (lf 96218610196643) (lf 15436226662) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 15504007331) (lf 3178765))))) (node (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 16643981329) (lf 127005875314855) (lf 127005875314855)) (lf 1026932878649892996) (lf 64328208785445)) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 7896026205551422750854) (lf 3539315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 15435956326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 103367511405016791359471638) (lf 62129856897071)) (node (node (lf 12819112095) (lf 1105937) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 51133398294605) (lf 2039929))) (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 1062977070778040484)) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 125357748158536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449862223) (lf 109412288176133265261412394)) (node (node (lf 972865490711134344) (lf 3473789) (lf 972865490711134344) (lf 972865490711134344)) (lf 66524279136297) (lf 1777753) (lf 7584211053)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 140200551866551) (lf 53332690034767) (lf 2072701))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 17046683732) (lf 12148170915) (lf 12148170915)) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 66526963769417) (lf 1007715)) (node (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 1004422578034032798) (lf 140203706269886))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 3539303) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 138553095848026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14698569875) (lf 139104127639757)) (node (node (lf 10805813397) (lf 15301640197) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 122610379350227) (lf 8389566549)) (node (node (lf 8412526040113757855876) (lf 688145) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530236715075) (lf 7181492323) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 17046683665) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 107598678058756990325784612)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 12483035194) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015642841239) (lf 15704391786) (lf 105015642841239) (lf 105015642841239)) (lf 119311441748167) (lf 140203773485287)) (node (node (lf 14966579355) (lf 11274616839) (lf 14966579355) (lf 14966579355)) (lf 11732696719070832476190) (lf 68725987057749) (lf 2040024))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 138548666662936) (lf 128104984289445) (lf 128104984289445)) (lf 127008023109831) (lf 1892455)) (node (node (lf 14161191059) (lf 3539285) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 136352864600136) (lf 797232803100295312) (lf 797232803100295312)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 32437539397651) (lf 3441023) (lf 32437539397651) (lf 32437539397651)) (lf 66524279119897) (lf 48934106603545) (lf 62129856716849)) (node (node (lf 12013838499) (lf 786439) (lf 12013838499) (lf 12013838499)) (lf 140200551833759) (lf 69825498701911) (lf 16980476092))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 139649252048936) (lf 129204361732267) (lf 129204361732267)) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 126458199326806) (lf 12282388627) (lf 12282388627)) (lf 6107603027) (lf 59930565189709)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 119311441666201) (lf 811059)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 6510338137) (lf 8523817073))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 109963377180726) (lf 12684992683) (lf 12684992683)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 84022336846697872777953286) (lf 3457387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 15704342624) (lf 99517816152213) (lf 99517816152213)) (lf 64327135043605) (lf 1135037413930598604)) (node (node (lf 14832345237) (lf 15704342533) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 121510733439131) (lf 7852433461)) (node (node (lf 30239724216359) (lf 14630469649) (lf 30239724216359) (lf 30239724216359)) (lf 55530505183301) (lf 7181459491) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 128108474425541)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 12483166266) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 119307280507029) (lf 3506553) (lf 119307280507029) (lf 119307280507029)) (node (lf 104465887019158) (lf 16643981424) (lf 104465887019158) (lf 104465887019158)) (lf 122609976631447) (lf 140203773485231)) (node (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (lf 17114325179) (lf 139103053766861) (lf 8389615707))) (node (node (node (lf 319495) (lf 3473695) (lf 319495) (lf 319495)) (node (lf 1044928033423917192) (lf 102265856147496) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8486466157489704943750) (lf 108202919607636519910162470)) (node (node (lf 12013756563) (lf 3473751) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 14630469716) (lf 3557187619) (lf 3557187619)) (lf 16040714439) (lf 131407411962059)) (node (node (lf 50031738740763) (lf 139269) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665770) (lf 66526426882121) (lf 1007733)) (node (node (lf 15235080355) (lf 15435874311) (lf 15235080355) (lf 15235080355)) (lf 12819243169) (lf 52232909938719) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3375413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 12080283700) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 99516339658901) (lf 3457381) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 5839151171) (lf 62129722662989)) (node (node (lf 4093878293) (lf 688133) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 119311374549144) (lf 1859763)) (node (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 53332555735073) (lf 8389599329))) (node (node (node (lf 1302673) (lf 3178813) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 12214599734) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 66528037642313)) (node (node (lf 118207768879251) (lf 3441009) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517749035156) (lf 17046683744) (lf 99517749035156) (lf 99517749035156)) (lf 102762974708232082422267924) (lf 1135037413527748780)) (node (node (lf 4228128799) (lf 16643981317) (lf 4228128799) (lf 4228128799)) (lf 12685058221) (lf 999920078253867162) (lf 8121147479)) (node (node (lf 56628003266595) (lf 15301640209) (lf 56628003266595) (lf 56628003266595)) (lf 97926681115943859833552900) (lf 15369789603) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 117657945423896) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 13422461000) (lf 16040452263) (lf 16040452263)) (lf 5302214727) (lf 61030076801099)) (node (node (lf 119307280490633) (lf 3375485) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 999917878962176150) (lf 1144045712696983726)) (node (node (lf 10805829785) (lf 13422362631) (lf 10805829785) (lf 10805829785)) (lf 17114325167) (lf 138553297944732) (lf 8523833403))) (node (node (node (lf 1368199) (lf 3424547) (lf 1368199) (lf 1368199)) (node (lf 25841543503907) (lf 119858042454056) (lf 25841543503907) (lf 25841543503907)) (lf 99135754527527676485877828) (lf 131407277777123)) (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840803) (lf 15704342612) (lf 3959840803) (lf 3959840803)) (lf 53331750412361) (lf 1062978719843958954)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 53332287332377) (lf 1007735)) (node (node (lf 1351717) (lf 917511) (lf 1351717) (lf 1351717)) (lf 104466222547104) (lf 140202699612367) (lf 17114710238))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 125356405981236) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979607107) (lf 66528037642343)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 126458467762266) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14698602707) (lf 68726792429645)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 104576584825608357357961290) (lf 8121131109)) (node (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235375299) (lf 6913040483) (lf 3187075))) (node (node (node (lf 1433735) (lf 3490115) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 12214730806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 136354743648356) (lf 34638441930791) (lf 34638441930791)) (lf 48934106488855) (lf 62129856929871)) (node (node (lf 4228112407) (lf 17046683653) (lf 4228112407) (lf 4228112407)) (lf 16980091037) (lf 1810525) (lf 8523800631)) (node (node (lf 100616656707747) (lf 15704342545) (lf 100616656707747) (lf 100616656707747)) (lf 125907840344261) (lf 15772442819) (lf 3195149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 16644186232) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 107598678076773038304280644)) (node (node (lf 927837191354318982) (lf 3162439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 12482936890) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 1253401) (lf 3277173) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 136354877866086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 103367511432038939215052822) (lf 69826438324327)) (node (node (lf 14966595743) (lf 1187975) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 68725718605909) (lf 113643491687329514818043960))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 126457259802696) (lf 11879702701) (lf 11879702701)) (lf 14027448519) (lf 109412288167125515646877738)) (node (node (lf 972865490711117960) (lf 3359103) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524279136281) (lf 53332287348821) (lf 62129856946257)) (node (node (lf 87650737709102135901454371) (lf 14362402902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 69825498701915) (lf 114852565098911132447113276))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 11275206696) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 114912791199888) (lf 62129722712141)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 53332287234073) (lf 1007699)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 1144036915530023070) (lf 8523849849))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 47830836371475) (lf 3359083) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593222676) (lf 139652607492186) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 981902380672499858) (lf 139104127639725)) (node (node (lf 12684894365) (lf 15301910628) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 122610379350219) (lf 8389566517)) (node (node (lf 1368103) (lf 1187924) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 6913024067) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 17046839422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687899719) (lf 107598678076771388835266596)) (node (node (lf 401425) (lf 3408201) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 136904835670185)) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 100617327796375) (lf 136355146301546) (lf 100617327796375) (lf 100617327796375)) (lf 119311441748119) (lf 131407411994831)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 12819325111) (lf 53332555767837) (lf 16712007896))) (node (node (node (lf 1105927) (lf 3375389) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 50029725442067) (lf 1105925) (lf 50029725442067) (lf 50029725442067)) (lf 66524279021593) (lf 53332287348809) (lf 7584161873)) (node (node (lf 15235063971) (lf 1106016) (lf 15235063971) (lf 15235063971)) (lf 9371806279240076607646) (lf 53332690001951) (lf 16980345020))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 83418980840616371454885892) (lf 3375461) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824099) (lf 128657222615126) (lf 12550824099) (lf 12550824099)) (lf 5704933443) (lf 59930565189677)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 136903762043033) (lf 679987)) (node (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 53332690018337) (lf 8523817057))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 12214501430) (lf 15906218155) (lf 15906218155)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 84023517546408279781031942) (lf 3506539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 917600) (lf 103915996881045) (lf 103915996881045)) (lf 102762974726248130400632900) (lf 1135037413930598572)) (node (node (lf 14832607389) (lf 15704563818) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 122610245066955) (lf 112434676557187076642734132)) (node (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 15504023779) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 102264782405656) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 128108474425509)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 1117020816129196200)) (node (node (lf 119307817394327) (lf 3539321) (lf 119307817394327) (lf 119307817394327)) (node (lf 100617260679318) (lf 16912449648) (lf 100617260679318) (lf 100617260679318)) (lf 118211661586583) (lf 140203773452495)) (node (node (lf 53328528793625) (lf 12214919222) (lf 53328528793625) (lf 53328528793625)) (lf 12819292335) (lf 139103053766813) (lf 8389615675))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 1044931881915957384) (lf 109962437656616) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1646665) (lf 108203214755541699262988326)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 786516) (lf 3557187603) (lf 3557187603)) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 50031738707987) (lf 1187845) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665754) (lf 48934106505241) (lf 958563)) (node (node (lf 12013887651) (lf 15436144742) (lf 12013887651) (lf 12013887651)) (lf 104466222547104) (lf 122610245099727) (lf 8523800687))) (node (node (node (lf 1286289) (lf 3391797) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 66527500755045)) (node (node (lf 702645114753925252) (lf 3506533) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 5839151123) (lf 62129722662957)) (node (node (lf 6241361941) (lf 1089620) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 136354006220952) (lf 1728691)) (node (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 14161600707) (lf 6510321697) (lf 8389533793))) (node (node (node (lf 1433745) (lf 3277119) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 125356540198966) (lf 12684992677) (lf 12684992677)) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 102762974726246480931749908) (lf 1957999)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 12685058205) (lf 999920078253801626) (lf 8121147447)) (node (node (lf 56628540137507) (lf 15302008932) (lf 56628540137507) (lf 56628540137507)) (lf 112713432342723) (lf 15772475619) (lf 3178761)))) (node (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 119856968712216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 6375989323) (lf 109412288176133265261609034)) (node (node (lf 119307817394313) (lf 3391869) (lf 119307817394313) (lf 119307817394313)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 972895731106496662) (lf 1076488969238724782)) (node (node (lf 10805813401) (lf 13422878792) (lf 10805813401) (lf 10805813401)) (lf 17114325151) (lf 138553297830044) (lf 8255266907))) (node (node (node (lf 1630343) (lf 3522851) (lf 1630343) (lf 1630343)) (node (lf 58826892337187) (lf 11275075624) (lf 58826892337187) (lf 58826892337187)) (lf 99135754527523827993837576) (lf 128108608643239)) (node (node (lf 46730922074131) (lf 3440987) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840787) (lf 917588) (lf 3959840787) (lf 3959840787)) (lf 62128917192777) (lf 1071985919098699946)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 66526426865737) (lf 974947)) (node (node (lf 29139809902627) (lf 1106032) (lf 29139809902627) (lf 29139809902627)) (lf 12752126112) (lf 140202699612319) (lf 17114710206))) (node (node (node (lf 1417349) (lf 3359031) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 17044108140563) (lf 3424615) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025198314593337380) (lf 128657491050586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14430134467) (lf 139104127639781)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 104576584825608357357961242) (lf 8121131093)) (node (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8338874188302428700867) (lf 7181475939) (lf 3195139))) (node (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (lf 7315497035) (lf 128108608659657)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (lf 103367511432038939215151174) (lf 62129856929839)) (node (node (lf 86441664369572614550798358) (lf 17046741118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 53332555817045) (lf 7986798679)) (node (node (lf 127004935774371) (lf 15704662122) (lf 127004935774371) (lf 127004935774371)) (lf 918844288368394372) (lf 15772442787) (lf 3244301))))) (node (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 16912449553) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 107598678076773038304280612)) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 14832738507) (lf 136904835899593)) (node (node (lf 31337759301641) (lf 3252619) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 138553901154406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 103367511432038389123694614) (lf 61030076833871)) (node (node (lf 10671579287) (lf 10200743943) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 51133398294557) (lf 16712007896))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 128104984289447) (lf 10201464856) (lf 128104984289447) (lf 128104984289447)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 128656283091016) (lf 11879702697) (lf 11879702697)) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 48934106603593) (lf 7584211025)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 53332690034719) (lf 139104127525053))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107668906181) (lf 1071984270166999238)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 14362083414) (lf 12550856883) (lf 12550856883)) (lf 1728595) (lf 62129722712109)) (node (node (lf 981886983952629915) (lf 12214255621) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 66526963769369) (lf 1007667)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 1144036915261587614) (lf 8523849841))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 47832446984211) (lf 3391851) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995749) (lf 15301640288) (lf 103915996995749) (lf 103915996995749)) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 14832378013) (lf 15435874309) (lf 14832378013) (lf 14832378013)) (lf 16980091067) (lf 122610379350171) (lf 7852564565)) (node (node (lf 30239321546787) (lf 14362001425) (lf 30239321546787) (lf 30239321546787)) (lf 55531042021443) (lf 6913024035) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3522835) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834057990211) (lf 107598678076773038304034852)) (node (node (lf 663569) (lf 3424585) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 1117020816129425608)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642742935) (lf 138554169589866) (lf 105015642742935) (lf 105015642742935)) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (lf 12819325103) (lf 68725718556749) (lf 8523849851))) (node (node (node (lf 73735) (lf 3440925) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 98967321215016) (lf 792726454291169416) (lf 792726454291169416)) (lf 8486430125394151096454) (lf 108203214782563847118798918)) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 16040714443) (lf 130307900334251)) (node (node (lf 50031738724379) (lf 1089543) (lf 50031738724379) (lf 50031738724379)) (lf 11511308765289750265880) (lf 66526963769431) (lf 111225344864161882050265136)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 12819341489) (lf 52232909938767) (lf 139104060407996))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 8560262138234951729288) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 14362214486) (lf 12550824083) (lf 12550824083)) (lf 5704933395) (lf 68726792478765)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 136903761928345) (lf 111830139851395718072385586)) (node (node (lf 125905424130211) (lf 11274616849) (lf 125905424130211) (lf 125905424130211)) (lf 14161584323) (lf 6510338081) (lf 8523751521))) (node (node (node (lf 647199) (lf 3440955) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366241173668) (lf 16643981408) (lf 103366241173668) (lf 103366241173668)) (lf 102762089264516544363790356) (lf 1067481769849749676)) (node (node (lf 1302559) (lf 917509) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 122610245001371) (lf 8523817079)) (node (node (lf 56628540153895) (lf 786449) (lf 56628540153895) (lf 56628540153895)) (lf 55531042086981) (lf 15772459235) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 31339370061833) (lf 109961363914776) (lf 31339370061833) (lf 31339370061833)) (lf 98531217785703672605851654) (lf 130307497681061)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 1695823) (lf 1117020815994978472)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465886920854) (lf 17046683760) (lf 104465886920854) (lf 104465886920854)) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 53328528777241) (lf 12482723847) (lf 53328528777241) (lf 53328528777241)) (lf 12819292319) (lf 138553297944780) (lf 8523833451))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 1044931881915941000) (lf 11274977320) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 44535120453701) (lf 108203214782563847118569510)) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 15301640276) (lf 3959873587) (lf 3959873587)) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 10404224882845128286226) (lf 1089553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178115550791936065562) (lf 53332287332425) (lf 958547)) (node (node (lf 15235113123) (lf 15704342535) (lf 15235113123) (lf 15235113123)) (lf 12752224432) (lf 140202699612375) (lf 115457101795695841518534718))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 119858847760436) (lf 129205167022243) (lf 129205167022243)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 810733704834072708) (lf 3539301) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638464533) (lf 14630518874) (lf 31339638464533) (lf 31339638464533)) (lf 6107586627) (lf 68727060930637)) (node (node (lf 6241624093) (lf 14362001413) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 1794139) (lf 15168323762)) (node (node (lf 125906229469349) (lf 12214255633) (lf 125906229469349) (lf 125906229469349)) (lf 15235342531) (lf 106389051217826615441096736) (lf 8121098337))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 62129453998121)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241058964) (lf 128658162139236) (lf 103366241058964) (lf 103366241058964)) (lf 102762974726248130400518164) (lf 62129856929895)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 16980091061) (lf 990912328639266970) (lf 8523800679)) (node (node (lf 56628540203047) (lf 15435874321) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 15504007363) (lf 3227913)))) (node (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 10201333784) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 6375989319) (lf 109412288176133265261609002)) (node (node (lf 720660063086346376) (lf 3416479) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136309) (lf 999917878962077846) (lf 1144045712696787118)) (node (node (lf 725166411895472272) (lf 688135) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309487) (lf 1826911) (lf 8255266875))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485877768) (lf 131407277777095)) (node (node (lf 46731190509587) (lf 3490139) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 16643981396) (lf 12282405043) (lf 12282405043)) (lf 101553901283135817486237712) (lf 1941613)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 48933972287513) (lf 974931)) (node (node (lf 55528088969251) (lf 16643981319) (lf 55528088969251) (lf 55528088969251)) (lf 12617908384) (lf 140202699579599) (lf 17114579134))) (node (node (node (lf 1679493) (lf 3408183) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (node (lf 93091568025198314593337364) (lf 14630649946) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430134419) (lf 130307900350669)) (node (node (lf 12684861595) (lf 786437) (lf 12684861595) (lf 12684861595)) (lf 11658900734477227884572) (lf 104576584816600607743361050) (lf 8121131061)) (node (node (lf 8412526037914533249156) (lf 13422362641) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 6778806339) (lf 3219847))) (node (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 138550679928886) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (lf 103366625961301253300994070) (lf 69826572574823)) (node (node (lf 10805829787) (lf 139271) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 68725987057755) (lf 7986798647)) (node (node (lf 100617059377319) (lf 917521) (lf 100617059377319) (lf 100617059377319)) (lf 1026930679425286276) (lf 8634112179769926238370) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dac42b4925924e24925dfc5b70a412ef63eb896e9777176c3054bb98dba2e5a5dbc89111ee24425dac2cb05920062172c2c706290b6e16d873905c921ae3f9886a97670d541df4bb1974a0b825d7c67b0f0d224e3f78892975b1b743d54bab882613f4251862e97531edc458890f12552e9e3ae8784974b1dac4a94ba3929e103421e4ba18d0e1e1a5cfc77d09a216bc20984fc973b132c2794b9b86ee0efa5ccc2bf06292e5e1bb87aa972b1d7c3c24b9385620d6c16e4b91855e0c6c0f782e10c6a214c5c7c92711b12e36248806697171d9c1f6860a9713176c3034b878f3a132c3a74b65890e2d925c2c6250c46124c1fe4b7b89662dea5c1c717096602125c0c2570d792dfe2ee86c10d3d2df60fe86830c95239649388e496f70a740424b798bf200621a0c6f715d104e609c8aeb0f222bc41a08b7586ce1eb25b2c4890f510d0609c8aeb0f2e2bcc3c88af10f3a2b5c4f889ad12c2164c2ca806706de0d045ba87bf16ca159c5bbc249069d2dd61d383a501090d061a082cf135a258416680190eaa04e4575879d15ae1e5c57985bb08d615e41a287be868304e4575879115e21e7456b859313e225842ca806706de2dd41a0834a96eb04e4575879707262bca5b9c7150f752dc62f9875696df03a407386b096db287c0638a5896630c0c318886390c6237e47b88de8d6307d40fb86af966200121a0c26d0f5504f616e81bb0c4d04e609e8af102720d04358825113e22584357837100ce121c3d446af82720d04358813d0f562bc209ec3410272095412b825113e226b44b0878f0f262bcc56b847108de11a409e8019010a019c3578141059e0e9c0b6834c8d5f0d0409c825504ae27c44d689610f1e1e4c5798ad708e22d9400c8467828215ca1a0c13904ae26b44b0834108ce1d5409e8ad70f322bcc357839306992dae3f688d296d3038c1824b5f83de0c0a5aac40d143e153c5504b5396be22b2357c961135a04e412b8467027a2b5c357879915e60d1c3de46af92c226b409c825708ce04f456b879315e20d045b344678272095412889f1135a258423386af15e61e3c3cc8af115ae04fc0a0813b010a2d2459f80670d6a164c25a85708d5f119c09c825504a227c44d689610d5e2bc43c98ad7027e050409d8b6516aa2d240338571092a1ad2357c3410f5a119c4f8896102c22cfc1a087aa88cf1abc233857915ae1e643dd8af28d5f04e41a084670af22b5c3c98b6715e1119e1a0813904aa095c128846715ae1e643c98af315e21abc5a98b678d5a1eaa357c6af0f552d4e3de83430ead119e4f889ad12c215dc5b28af30f1e2bc4233859500cd0d0609c825504ae27c44d6896106822d4c579836715e21e4c56b813d0af22d962de85bb01092d8e2fa875696bf1fcc4504b5b8c4e188434481da968700140e48b4296a704e41a0825704a227c44d689610f1e1e645788ad706e2019c233c5930aee04f627184e1003104e64f88961027204f43a8875306a2119c5a98af30f1e1e645788ad706e20dbc2bb8b598b26019a5a9c467027204f43a9835106a61d444f889ad12c20e9c1d28b55010a1ae45b08af10f262b5c2dd857888cf04e409e875306a20d4c4f889ad12c22d4c57983a7074a0214231846f16b504f609c89f1135a258409e8af316c62d5435e846706a20d3c16682cf16be0062233c9ad13e204f45798b6316aa1af435b813912c22d842338af10f262b5c2378085074a2d641a94b63827a2bcc09c89f1135a25841d3834f06a61d5416682cf0032119c35d8b6115e21e4c56b85bd0af12d861b88b3e88cf27c44b0847108ce2d6e56b879315e20dc41b78066827b04e44f889ad12c21e3c3cc8af115ae04f42388b5306a22d6616682cf00312d4e3c78af106e22d6209ec6bb167e0dc42ca83510eaa15da09cc9f1135a258409c815f16a604fc0a08b4916ae2d54579878f16b22bc459f813c96af1adc35e82790912019a5a9c13902be27c44b08ad716b61e4c5a9413993e225845ab814102722b5c3c98af116bb2cfc3d54b5792c226b45a48b5d059a0d1400c8b5715ae2d843cc818b0f7e2bca5abc9f1135a258409f813b169611c459f86bd15e21e3c5ab4b5d92c226b45a489f1069606245ae86b70d7a12245af801916c204ec2378067010a09dc14c81b896c32b5c0a2879302c21eb45784b5f93e226b4238846d15ae02143cc83a515e52d760c489f1135a258414e80850e2212bc579813d0f1e1e645788ad702762cfa5adcad70f262bc409e89f112c2057c1b78067090e2b5c3c987a915e12d664f889610f1e1e645788ad706de11a4033413d93e226b44b086bb0d7217ec2fe8019028204f456b879916af2bcc5aac7130e220212401c8030ff7014c3efc7df0ff52d4e59f8af096a31bdc3184b4f8fb603045a6c7d900092d2e2fd84710d752d262fd85fd00312d1e0648b45800a2d0e02987d9122e1fe25a0c9170fb12176493885c967f1b943718066967b0b041b0834c96771d7c16e4b258ea62c9259cc4230a312cde1f68aa0966b1df43174b3388d60f72598c0710fba24644014b2f900601c2596c7eb12412cae1e883cd0d692ca60fe864a964f03e428e4b258406192a591cb2315f62c143298b1296472c8c57a865b15f12c8e32a866716052c7e58f8b2196422ac42978ab4964314e42948ac6963f2afc568852515dd) (ReplayFast.packedGroup 6 0x15449c82ef05ee0b1406a4099990227440e389d511f6233c45181bb13fa177404c8c9d13d215244f089e50ce21d9c6464c9d8a4627f464389e499370ddc1774c9786ee0bda643c5dd0ece132464984f30c0702e41794099990227440e389d5037e071447d88a3037627f42ee8523130224d404380551272180c64489e9190e27842a789e513e227341f783e70992325c278858d00a61fe43ed87d9000a026406a8c9305e532663cf874e99270afc649878113b1325e4c08935010e02f40628b44992b1e7c15b874e99270ab4160874f0f3e2772648c7a9191f1f545044c81837602540488c8113f231d45028683046d32262a48c88991b31c430247dd92321f72401c80300e1322e07183069903233c0dd89fd0bba28043608653190a18146408c73140932066408c8993c2321e1f689e4990b1d9c4f24c83974a10ea640c09501221a3411b4c7f855e0c1262cc09501260c7c62c40c381860b7a63ec7710f0931ee638860698f331d450248558bba1e14484890b0fe61fa447c8855119e1d3c16f8b3b099e133427380c90382072400286050fb21b2c3ed8c778ff2014a63aca0118e71f5c4f84c718d822802637c393077531b64f88c6b94121f545004c698a4615242a789e9139a319e2648c65818e13c2631ca0918c31f4c4f84c5f87da181262ecbcf0c092d363ed8b4c98b7103427e4c5998a2276262acc551225315e3338a0098ab2f442784c5393b22834628c3990779313e06382de989b0fb4625c60518932f342764bed89b62fb21ecc75707b230fc2b487a8988f08fc122855d0ab604bc09a845b08ae2d12622c3cd090a1002621c1a705e52ece5d982e2815f02bc07f4c41840608d25eac37b17a930fe5b28472987b1eec3df839d16f530ee24883fc98732a8461bc549158d30d624884009847308c6198a350cd62a8a619c6770cd228fa618cac90ca62b2a611cc2315f130ae61386e70dd230aa617ca010f9e2832616c5ed0c4930ae5ac806718530dec3d64c278f521eac1bc8b58984b0c9c01f810e98472aa43388a449843136c2bc85710a4202b42ca814296b316545ac4c1f87321efa60ec37705e1306e2108646981307340fcc1f90465301e0fd8314912323dc4484bf984120c525fbc27500cd1fbe454860d0fde2352112c973180e08945fb4957978613ba112c7350e62089449d80db004600743c4878b0ca2148c2a7854d12a6253c4af89570ed61d9c4a189630cf625bc4b384bd081a110444587f311b218d40f282ff17f1301e604897297ef089449d8c1b12ae008c00e87890ca21e2c291854f17ee253c603895e97ef148c5fb4c1b844a2f7449d4c0990e630243c548b1921e22c2604c22512761e242a78953129e257c6048c1a98332d4c27e4c13924e22b2604c8a30fd230225fccb99128d2f762a6878a977b2e3c4664875900e23bc43a4bbb881a18ba5d8c5ef0ead243640b89171069211e2638520844b08945de480985820d8417747e780e21f9c404422597762434423822512860c9c49f8ba3804600843c48ba317c61944344888d12ce258c3f485db0ed2233c305422581b62eec0718947020a257c5ee839912f60e5c1ca82bf126a1f244bb8377044a0bc40b1819e974b2364493888a908f243406d8bbb01c6251c4238943174a2ff44a582b10042007c17088590fde22a45fb48479776038c4a380db121a007400f8bfd1296211c087819317ba0e641ca897b044a304a423c021003e207441087e90fda2154423889117f2250c1588bb09777255c4868c190f1615244a7895312be008c00e87890ca230744a183270ed624fc5f1868912ce25bc4b184bd177530763c486510f1615244a7895312be008c00f801d183a13bc603c8a30fd222346034c1d8af6162c425897697772eec60284409833255c486878b0a92257c4a9894f1836228c3f48c18983724d40118021003e006c277857b0b1625dc3d687a906aa0ddc1bd83790d7e250c033876b05b61b9c279885712c61d243f688d30c1930663c48c09911a3022425c3770f591fc63f8884a908b243c4224c17979e2e2a5ddc02300422eea60ac39917b9304e4bb87c912bd183e2ed86348c13182439a860e97471944011801d17c61a345d1896697fb0e345fe4bfb840619225fcc023004200745cc81e50f1219445fd821d17f2253a608c5bf16e5303e2118646981b0a6404248738a461e2a1afc87306bd2fee010801d0ca21a345fd4c0b923e2152604c023003a1944603c441097a25ba602c88d1807247c46748239196208a486c9530a76257a3f5c7eb1219209e48b882689ef1a343c644ef89de1cdc27b4c01858e0d9c1a64bf797ee254a112c789126a0ddc15f8b9905de0efc112826f05552ffe1bb83b897fb0b1c1894bfb843a24fa5fbc023003e2fda5fcc43d127e1034101896697ef13242794bf590ae08745f9c7ed108d2fc63a78bef90a6249c47c4bed8b6a11bc2bc4beb8dd2019a5dec973177a257a48ec91f12392fa62f6867b0c8d2f9e17782f306ea03525cec023003e2e725f2c5490f0d2f8e3418788967b0e4c59e4be18fd2236a5efc2bf0ead2f7615f831297b7079418a4bd98f161e24346855290b71fc442d4bd78ca21e225eac37900cd2f4e2798bd18fde22a25e7c4f3179b234c47b88a697970b845e4c8a9178f232c42c4bc5911a2f0e48f88a29783)) (q (ReplayFast.packedGroup 6 0x15404388d90b6e16625f0c67b0e412d8e04b80911303108c340854908a1237606382e0915b07bc318486183de1d3c3188be111f51fce48788608acb243c46e45638ece071c16e8bc117150f663ae8541018e31543c243438bea1ad2043c07700e6171c02c80550b3a01cc03b85c30aca27c465085630b3e021c4c089e513d227c429284c90af6024c0488073130a015449c834300260b0c16480d713aa2764081876b023e27341ec855286871e243a989e90a4a13242bd898512721fcc4fa87670fda0d0c38589f919522784222854f088e0f744e68b6300310d0e3a9807500ae1ef435e834304b11fce328875313d202540498077130a015c49c867b0d0e27e421889e114021df420684bd09fa22b43f9888b08760f7c1ee8019077e0b143d38b5a96c7132416282cb13aa27643b583d998f631a2043c9e51942158c4c289390eae021c3ae876b0ece28144ea89f50be217cc1ec8018926b22d4465886487b31e2434386150aa6033c17940878ac61d5c2ec807300ee170c2b389f11942167c04389f907b217bc4fe893513033264502493593d21df44f284c9012a024c1de83bf0f120e0c1cc839306ee1a244ec89dd13aa27440f7831b0562325418188fb123e217a1ecc9f913ca27a44f885251942167c2bd8095012627d465489e1194a31d450287ed077a0efc3dc87a707b118ee00980150bfd021e3ab85d913ca27a44f8852509922d8c2f68b7913fa27d406c80b701b6021c31d87ed0f7a28141cc83930ee627644ee8501192a2156457891f11f5021e4fa89fd13ca27a44f88525130224d4043805900ae280437787ab06aa0ddc1b389d513ba0ac43cf8789140a1dcc3338c5910a91fb632887ec99531df4264840d07da13f45a984ec994b025c0488ca5194f0f5c1e8844c994b025c0488077130a016449c8433080211325bcc985127217dc5bc4ca18f1631e264cc7d71401306660c8c62991b1e04646456380b201542b18598992f304c4844c938ed6319a646c0e30a0102ae02a89390156035a63dc8a10f02038c3f988ad0a012fbe5f782de87b301dc03a80570f7a1eec3d587a918f60cec12c81b5036e0f6435a4c7b80ee016435c86b70aca0f6c2394c7187da13b23f6c7ed11b11fa63f489f08fdb31b404c89fd0bba1fb463d4c61899213b23f6c0570c02016437787a913ca15ec46987ed114e23343f988f901b227f42ee86010a4601dc03a805900ae015449c84c909da16641f689e10d021a34634871d13aa1eec64982f30ac607740d6c1ad0ead2fbe609885297671ea450448d9985e27c23f7c4e302851fa63e78a008c1b080c18a40d9813227f42ee8523017203644e689e50ece1fa42a6854f13d2278426483ed09e6229c3f688d318e218323f4c9f1140a27f404c80d9139a27943b380b90fde28242ee8523176627a42a589e10cda0fb45c588cf11a61fa43f6890b114e13bc279857b0e7e236442589d4976728144fe809901b227344f2876701721fbc50485dd012a024c3b984c90f9a28341df83bd07260ddc1cc89dd13aa27641588c9517de2eca46ccb950f9a316450647ef8bba1b244f287ef18c228123f7c7610a4623642a789f113d227842c583ed0fde318a06cc0d918d9318e26484f091b327c43b0852319122794306858b11b1315e104864e965b082432548d9979a13ba06cc0d90c02016402b86ef0f550b6e23a857881b327f463880d9140a1d6c1aa80b9013227f42ee88d913aa0cac16d88570fda234c62b860691b30ddc63148a38f221e9206cc105017202644fe85dd0a4601dc02c8055127203644f48c8913ca03543b380150156029c23a88a30c1a234c3f688a709e613bc265857b0aee27b2451cc7113f903664fe8c7101b11fe62ff875681b3321408284f9013227f42ee87890ca2181c46687f311b2154c3288075130a015449c88a30d1a1a0406c80d513a228044fc82e90026029437b8631041e07bc18a89d88fb319a4500409993fa06ec2ee80990fd2236c3ec8a050ff22cb44e881c713aa321e04a8093077e0ddc6364c819402314e3ea89f0965b0254048822f046e0794328868314022d444fc47f98fb228140dd89fd012a024c04887f9165a27540e389d1046e1a0c1de89f90eee1dfc506839913b12cb639d87310bba314c4f4854d191227c464689e506aa0ddc50486c90b1618143d28b2d11a1314e04a80930f021de46294b9b857e0bba451c5490d0227a43be89f88ff306ec5008651012a0244335823713a11f6629180990fd2236c48581bb13fa02540498c630fb227443fc876f0eea314a3fcc75b0bba02540498091045e08dc0f286510f0a0efc1bb89d5063e31644ec8a0d040627e43edc7050c611f6604a8093038e2e6c4ea460386ee025404983be813302645028c9719022744337875b038e27540df81c511f6233c45189fd13ca32744f885dd140a1d6c4f284c919261dcc0dd85230fb2180c27847d98bba13246498523130224d4043858b0b1a282402987f90fb61f6464382ef07ce0db400289dd057a326264bc9e9013228146318c8113a20264502866f0eb6071c4ea81bf038a233c45181bb0a4627f44c08935010e32844e6854b13c227944f883ed193a325c05c84ef09e61634651c4cd099e2d12650cc8113a204140e389d503760ddc6464c9f85860b1400c4c9d8bba1b2c1f78604991b) (ReplayFast.packedGroup 6 0x315632c8c54993b1d9c64e4b938eca2e4a5c1c03d17050a8e04682a28333022c0cc40cd803e03320e5c021039503b601880ec81d700c40754415806a105220bc035082d0fc601183f096fb17e45be4041803a0102260c08f098112fe04784be8087007402140cb803e032a5f2c68717c932be2a68cae987700ac61d4c35805630d2057c039015d10ce01e8432885b00f42164431807a10c2217c03d085d0ffe01583fe809700dc02544c5812e131206ac02701a9035e01380d6855702541554047806e011a024c0370091067e049819e96f700f45bd40ff807203fa080c0390201083601d820c820700e408143fd80560ff20f1c02903c5084601d8210841f00ec107440180561002201c02b0805078601481e083bb00a40ee41df8052077a0edc02903b5314e2428c52988b00ac6224d338d121e32698c045024534be23785709a5b10ac3274d2b833a0efa689cd13072633fa694c46f0bea1c3435a4d27958223de56187c9156923ae47b88ea9a4b011409248e7923e239a691c15b0771200640080709a4309b412d4ca5881a32921f9c43f08820f0c1f94d1f8e92181268dc57f1565344e55e895513ca346c6894d1d855e1e04071831d060e24d42824d1b86ce1eac3d683b7077209cc24a816700cd21463ea8ac08fbf176c55b47dd8fba0012150c2a100a61f7c4284d199586345e3e78ab490ff246443f4d1586ce1eaa689cac11a231f5455a4d0f8d822aea686c7d71569342e022811e90eb01142a781228e031dfc0fa85e70c610e2e380870300e221d41c54d0988361472683c1d71011341655a87d71579340e26d875699e333c43174d018d121e2267fcac319fb2ad467dc7cf157933e63468be499ef089c1de4cf58a622ad2679c4d1156533c63a4850298b30fec3104b5781b60c5a376c3530696057c5ab46eb8dd6019437640b5816a3162442c917110933be101831099db0adc1c4833499d733ac3bd878115a933ae5378779150133a658487791595339e104831899cb018c03086ee99c715c413c815f16ca019a596c5f91659338607185350a05337e2928c6099bb0e5c07a8312970b2e140158624989b176c6264c4b899614dc62548fb91f61d3a66dc1cf0c45303601d8c0c99a714dc2658c70999f0eac3df4cc585620abc5344cb78ed61da455b4b8787da2e1c3028b6b11fd32d61d585c10f7d32260e38c8918a932864e08084993f06342904c958bb6177458048558f02325442a8c8c9003245c4004c8997820b72629c3cd08e92ef63178bbd0c0930863a7885509f930160438c78919f247c4674bb585620b72469c4ed179a182a185c3a306310b6e3be8cd2810f1e2c50082db18da279426489f10a4a0c2c4fc877d010e15ec46c87bf11a60e0c3018c51072627544ec89dd0ed60ac466289cd0a9e27843c484bd081a2de432e89f50d1227440f7831b0c6e218c1814b798ca60fb421d8bc509d92da61578b689693194c30248d38dea1bfc3dd8a0c91a324e44c28c9e914b243c452430b8616021c66f89f086170b6c2bd89fd0616194433d868113ea28044f085dd0d8227c44f2852d09921d9c62647ed979a1812185c30b0f0d1ace163875687b7314c504430d921e2342185c2db13ca1e2433d89f50ece1fb216dccb7010e01cc49c898513d2136c63a8a0518da32842a68c050a420b6c3ab80af061a0f6c18589f887b7261449c8073010e32dc4f48c6d18ea281426d82db0eae30142908ca10a9a02bc186862b196a27c403a80770e3a1f0c61742db93d2021c63a8a05196e136c6028521194215244f0854d139a148c63689e500e6015449c807700b215ec2ec875316f227e435982db176a03542f883db13ea234c61046b3810e32dc4f484db180a148449c8985169202b42bc86b3199d2ed626d852116f227e43a985d90a9227842a689cd0a46279403980551272261403b805905b611d407f80d518422ed44fa88d38ece322432b80990c16234c47b88a709de031c4ea836d05e12de603b805916f217d416d4c0593d231d45028ca10a92278429189e513e2261403b840519b617641eb842f0bea17b450089fd13ea12f43b38c890cd21b0421d8c050c09336e65b89e909b6021c3ab8ce10af2336c1a28cdd11b1338604389e918ea2814650854913e2261403b805907a611d42178cdf99aa30ba40fc90f103d223e487888e90cf21e44334bb59272261400c8bb516e10b6e00a80ad05b5337604387be99b701cc02a8cd98166050a5dac939130a2ed2186c4db0a4203ec16382c9184211c400c430b80ea01dc3ab830d0616193c3df871e99af17b45ef4cd58e161eea669c4fd0c5e334646f88b2999f021c4f887bb185d23d647b88f4999b10345e3c4bd087522a64548bc705bd332e3608cc0999324d41824cc5863a3312663c013002e1392662c0e30f02031c1578c63060a330e42e88a0998317743034cbf8cfe1882180c3010c6d32f61828b6f060520164028070997710342814cb98656180c4ea4cb780aa01642cc4cb580e6261418580ae9193232c4644b4b8d82181a1a4c75508e22d2c1a4857898a302540498c50996707bc1834b41800a2d0441a4cb185820d32657c093012203e409148cf919e2e22656c7d7140932ae37b8ca58bc618ba64cc383060531ee1aa86bf0f5531a637a87bc98b318ec3ab4c558ed2071c5c4408780b2))) (q (q (ReplayFast.packedGroup 6 0x37966148b3f184d2e862a78ba09bc7132456a4de1905a23343034ddf8a96108c28e4ddd841210ac6de422181120234110428987da19c4276874917150a0e141828904310f9626683e509d932be4ec89cd195e27a26edcacd17ba28926ecc3ed0c11375e2a4898c9bab2be437c8af69ba717745664dcf8f561ea46e783790af621645ac8bd1000e002400589590f16148c2a68549127a23fc0638dd187da13ba614c5951851373e3d587a906aa0de404382df16b2031c6e6c95917ba24f26e5ca2117ba2b226e4c35703862ed26e3c54f1319371626485009b8713244174dc185620d6406482de9b7f06141dd4dbd8022003401d4dbb807e11026dcc1c70c11338e3d687a919c615ca6dbc4ad18a536d62f386ae9b6716342c487fa9b470ca41588da289cf0b843a484e70c15328e0de81c319452f2e0638bcb18c92d065a0819898cb14ec6324db193ee26cc4014daf81f2146a6d6c5e91b57135c43d4da983da07a43574da78c4a188413b81da9b4b03e41894da386ae070c59d47db83de1f6a6d0c4d909ae04cc3574d9f803e00841704d9d90de22f462383329b370d5c63b4d998bde1b743d487ab0c4212446cbc16d0b3136561068017034e2e126c9cd91156a149c5504d918a4a14b454d4d8f881a0b6a6c6c3890609362e259842c9b13323453d48158fc620526b3c135168911f66b3847c9b0f064c1de4d85897a10fa6c1cae71592168456c49ed93da0044006800f117536061f88005110535fe2ed85dd15b61c2c56e4d7d856221ea6bdc87111ca311c34f417182e2027c0a681369af31e6c3d08ae488fb126c6b6845f0ce20fac23e86089aef1ea43d6837b167d35d60f2821e9ae70b241074d7196ca0f7424984910f5135be2bd86bf0f5124360b8812f026a066448680ea9ad717842ef85db006a13b463183ed018235aa6b6c035093635ae20b8005111135a62c483ef09d9359e3f088969acb295c2d08a549ac72ad455985a11561358645288bc9abf357c19183291499357e517831f146135763cd87991511356e6ad8d5d15ae16c45634d5d8b4a16ac5624d5b95e62b542d08ae49ab30adc181424b84961ae26abc5bf0b820042253c4a709621142376c2570dd9355637b869e9aa706140cf4d51852e0a6c0dc4d4f840e193a6a6c083095a352e35e898504b135263ca87911521351e25884ad07b9351601e80390a39350e3ea8a269a831e4c3c88adc8fb7178c3bb87da9a7f1bdc34e4d3d8316050a364cc950d92181269dc5dd0c0926d64da8b0b0d922be269cc4bd007e10fa69bc07f0b8d34d6014802705e532a62fe8c8985861d5a626c07d00f2171a600c7950f1e2a625c3c18f020127263a287470a0224d418349c5831e040a4e0c5f70c8d0d061a08aea937b19ac33a8afa93730bc417b82c303b9012e048804a936b1b0c3688af69363001c00482d0935b03ec18949a98f261e5454449a585a200e401d83169343018c0a1499d8052009c17b4999807a00ec32749838352260a4cac1c71725264617982f104ea07724c6c6810f19262623883dc930b1ad413686bc930709a40ed4979838a2e224b8c767170d257632c8c8892631d9c626492d8a4e32a200cc9710031247e4ac891e9233255448c49179292245a487c979121d241e4b08906920b25d4482490392fa240a480c96d120123fe4a888fe91fb251447e48fb927a23ea47cc96911f123be4b288ee9197250446548bf929a22fa45dc95d1175249e1c68c00810b24e404248b9927222e245ac937116900de0128036805b24bc0164877803621da025c0250095011e012804680930094024404181120102021c089008501060178040808700bc021408592620212008c0110109003e0078084801b00340424019937a006248fc9a5003124664d08018922f265400c490f938a0062483c9ad003124164e080189207272400c49019372006247fc99d003123f64c8801891f7262400c48f9936a0062477c9b10031232e4c68018917f266400c48bb9352006245cc985003122d64c1801880f701ec00c407980f2006201ec03d003100ee01d8018806f00dc00c402d805a006243bc92d003101f603e8018807300e400c405390ee014a002c877000920fe43b883e80e323bc03847e391de1f8a440c8ef11011f8648387e090d3241c43447f7920e1fda44ac9191129213648c884c902724644094817922e205a417c90f105d069648781a490f7247c47d4879923e22ea436c91f10d920b6493882c8ffb249c3fe4871924e22e2406c8791019028e43c80a2907b21e4438482590f220921e4c8cb07911ffe46587fe9077232c45f4833919622d23b6c9050ed91d3e481874e906324043a7482f91fa1d3a416c8f90e9d203e47f874e879321ec1e441a590760692406c83d034905f6419817c901720c40be4159905a0562403c82f02b1028e40780a28fff203405147fd9016028a038c80700e1014e3ff80528fcb1ff402940058fca00123f1c7e300091f863f08004970317f45c04cbd8efe32f2623c79f188d2de63b38b78970f17745c34b918efe2e421c5c6ff071533c63be8cf08ac719c42b14c898ed23222469c76711a52ef62ed8bbc989b195c6264bab8efa2eaa5b7c03116dd1ac601986b0816b02cc05a43d986560f62654c767195130f601e8c3c99c31e046704c438592310a673c2c919cd) (ReplayFast.packedGroup 6 0x14fc063876b126e24bc00d84f11c061cfc651885710b2224446f8823087e18c4612840b032a36a2651c76b126e24bc00d82e11b82328a0a8c53f018e1dac1568937125e006c4a48e9303de1dfc3d686310af6236c4708bc31816208c27882df05c230940a88ca292af3afc4a889b112aa13e46e6853f018e002c00480071272259400c867b11f23a8c48787530052017c71886dd12da1bdc2f186891196194470f89491d2607bc3bf87ad0c6215ec4ab88da9c3f3afc4a889b112aa13e46e6853f018e002c00480071272259434488cb1b9e0064328876b055a24dc497801b058e25344b084bd1b7622345e18c0b09e613bc1708dc11c3d373e1938dcc92733afc4a88651000e00240058ea3121e26c44aa876b09f20ab449b892f00360fb46e680c70a7e24e418e8327122e25043418961003223e42ed8dcf0af616342c487a90f5a1afc1aa860511aa235c5e8885b09e60b8c26784cd1685373e25e853f09de229c5e18891118a110408485d70f9e167c60f897c92733afc4a889b112aa13e46e6853f018e0fb432880070012002c751890f0ed60ab449c805b00be3b0472581c712821a0c47c85db0c0a1afc3d48dcf0b31392e1f6876b17160b843a48e4a9d831dac15688d511ae2f4442d82df1bee13ba75fc9b11d7b15243c54ebb8f7a17042df839b01093ae63e380189cab39540854eb7881a2cd62f18b3497df1dac264852b018e2fbc6464eb58016002400386510cf61a0c4b280191996232a4d8c9b11d5f25f44b0800b0012001c74e4e9587da071c46949b193623a54003800900163a8c4878eaf00b6017c2cc85bb0b7a159c04283a50f7a0d9c759c297069d3ab638587bc93633a54003800900163a8c4878eaf00b6017c75687bd096a26c438b8eb3010926c6003800900163a8c4878e951d5e016c02f89b11d6716f42cc4eb183de232a4d8c9590016001c00488f90efa3a8c4878eaf1d5a1ef425a894d12c23ac415680850e260a6c4b689550f3e178c264852513620afc47e876b10f622bc5abcb571b893ab6003800900163a8c756890e9d63167c2d5897d1d5f1efc756c393073226c2755c3930f7d3aa636880189d4f0fbc1f38b449d2b001c004800b1d2a3a964878ea392c2002c00480071d431f5400c4e9f8a4a13246468b5318c93a56004800700163a544be89611d3b1f3c00c4e998bc60b6a74bc70d1a953a5674a8c1f07321e243c587bd096a3a5c74c80f5022a021474dc29107793a660138025062e047c14d819b01093a5e02e805b000e2e1c6a98553062e0ef4346829b05553a563d68e938012001c1bb836705a13a460058009000e1e04071830510ca20cc6e28918936326c4747c3771339316e3be8c5a966b1bdc59a4cc183923302746c6e10dbe019a745c77d0a06334431a4e89974a10fa252c3d5094a10ca743c41108261aba742c37d06fe019a5c6c7ab0f520df41bf8b8c97ef1eac3d4862302da2fda741c8670e9d3a0646d86309cff0d34135835287170abc32985db18aa07bc4668b8f10ba18c4183830302f60e2a73eccb106a20a546904e7b83ae188a724cc0311e1332e3b485dd1c92332a73cc6070e960b7273bc3a3069539d609c87a1151539ce3b383ed099639c672486049cdf1e54736c139151539ae4f8800f001a241a5a1c1c1168539a62f082b310f5399e3b5835b0b0a2f2616f8bc909e139960c380fe850f0c1414383069cc7080c1194e6181760ad416f4e5f8d1601142274b518bc62d426a5c7531a95397600780110071396e04780890882277a72cc4cb0ab9395e2948dc4947f199c51f4e55904a22da729c271055539465e888309c9f132451b4e4d8cd6332e0e38cca9c972f242794e4996d6203a723c02f006626bc0e3821c97d71b9c5f54e458442071c4f947ff89960ac406081350ffd1fd601a80310a0501063fa80409c87178c43d489f80a6227a2b0c5610ab604d4097858316892d3e1588dc91b820b845a78c769c830fbc3698db89c7f0d541dc4e158bda385271ec58309d9385e1648e169c7719ec3114e2b83de35620f4c5e703d218c23fbc7f70fc910ee715843a9c73132c2764e378bd21f8271ac4071c5938ce2f6869485030a0410f4e318c46189c34383fc989f0c9c6274e2f94f6289c56f8e05159d38b626984fc9c57304c4454e29899213f259cc5491671389e19380c31b921fea712c04b0249386670c85709c47189c710c9830d75387e2c48ca29c37138c16587568b03160470d4e1d961a177457d45c58962171270dc12f0ab938660c5857680e3066403888389c2f08141884d85806a00bc6c2899a9c2b19f46074e138dba1eba708cdb3165d383e36e862681870ac41ac80c29b1b0adc6c64e0d93aa0034008800f11f9346e2c58d1a800b117c44c805312fe00120b9c17b02e60432705c00f1195382600789049c0f06f45a244d589aa027c2804e0589b615346d74e03899e03042784e0191be203a6ffc78b0d0e154a6fec4a109f90f9640083e5165d37ee53086ff14b937e652f86f914c137de2bd8df586aa1eb26f9c7ad0f561ba45ac4df187da10f21f2cc7707ca1f726f7c5e10bbe1f726f6c5ab1b89174e57686f915d503b604f80ec851321644118bd110ae22445b580c70a7600fc1f68289184a174c2204deb8bde188a6f4c801165e20143f08c771b660f926f3c1af04b1)) (q (ReplayFast.packedGroup 6 0x246420084c5117630fc3b384cb05e20ab41608d4b117e1bd438587a111f21dfc2ed86531ce621ec47f88db089a18c43468eb092c3006448187cf120d098e1f783e71685006e2ed896100360a0c13149798a06127c280401b971225e400d42639b522cbc10c82630ff50a0e0f682830c6125860e2801b837e2d12005c007007600e415682af0562245c18588be80130e6418b400792c2002c004800700321f3c00d897c875f031c3b4867107da2f3c1d74dcd89a2168427e4d358b72146a042c42f0a41009607e83188037009400d8399183e02140c783129a3b0a341de4085804a006c1cc8c1f06221ef414d80848b6313442d843af838e0ebc3a58b8a99970f8c2ef860a97b7036c5ed45b18b621402651c4d10b421402042c4b50109319e2c58c6096631de46f649c58d06398a4d8c90f120a1f4400c49758ae212d435a496d8e2216ec3e149698532083a2b6c56d08e525962f78e0e89831264260495987c22d124aac7911c8525462958c8c929b132c2c284f092930304051494584aa0e941a941c38386381a4a0c6830f1924f63ce85e3106122a6063852b1152319a2ffc53f1ba10546063876b02a111760f78e80876307bc2068d1c875f071c3388e4a80bf0834327405b813a04da015c5db184100960128eae80530f1422e402790ce0c1a012c025000e002c0048ea4804b00ac3de83af000e00ac75d89c51292016c4a289750012002c74788fd063a24f40138d3512822f8c0128029073608441d9822e80b7252401583af1d76001c4e28009000e002c74788fd055e3aec4ac859f00b6017c3de838307360e7404285bb12c217fc49e80270b320ec43d645ff8a623a421d7c02b0f750a2626585fe846303a4280402b929208c41d7802a80bb1f5c00c402b801600240038ca3073a01fc0058009000e1efc2cf85c1031e06144b08959004e23ec2988c8d116622dc46f886701c61e0437a8025001600240038029051223f4157831d060e0794015894117c6340411988f912ca194434689550c5e10344a8402b8012001c005828911fa0abc02e802b005207bc4b4870b003225b412d8b311d6a30b44b289378cd6332a013c027004a047a2ffc0c71ccd0ebe11883af086f0e743df43af8016002400385bd0b8226c2118c949075e0a5c1cd87130e2e0a4414d85ff0462002c00480070f7e10dc48c423192da2cc46e7800b000e002447c877f00320174012805f0052387c49b86f10c223a3c11888fd1196197c6e649379662373c0058007001223e43bf8019005600a43148651126e25d468088cb10c2389c4878e8f129a23f249bc00b0012001c3e8890f1d1e24dc47e4e1f8016001c00488f912da2cc46e7801900ba00ac02f80291c3e1dfc015800b0012001c0148e8f0c4a23f4328893712ea34044658dcd90c225363b58918926f19443bf85e3128a1d7c430887b1282242c34587851d2625422ffc949075e0a5c38b82910536002c389896d001217fc49b8b311b9e2532598c01b0016002400387910f3e243c75188be929b25940058007001223e400c89491232194c3bf802500521d9c430822f128124de00d8859898e1d5a21bc00b0012001c26584c9126d0ebe4a4805d0012021425a84b3095e12a438a87110422096c21b8dcd00160024003801911f221644b686f50036017402f8dcf075e1bc47518e8f129a23f43cf8b3090b300ac012800b0012001c328865d10b12cc60058007001223e42f187bf0efe1bd40058009000e0e0c59889411a0224144a2875f0e9e21ec43388db12160c14317878501b613ec291851f123d2cc63bf81ef1a6a2cc2751c39306ce0d2a749c54312c1251600d831f128934d600d831b128b34d44a243af8efe178c01580250016002400380290c521944713890f0f560d9c1bb87bf129a23f41c183af045e232c0f7831b0c62218c6ac4e278ca21dfc00d80270016002400380290f221f444ba8d01119621843b282f31289373e0058009000e0adc6e78393117d373602d80071b99387e3788626936322ec2688958886f0214388896d00121c54108800b000e23e400c84af096a1bd44a4805d00b6017c4b286ef136225d421b8dcd8f7e37341c98142886f002c00480070f7e0e4c4a682b70f3e10dc3b08769121e2e5c4a244378d82194c3bf85e3004a00a4430882f10f639c44a088f311b61e24317868d045e254414f84370e5d26c60058009000e26c26e7c01b0016002400382b7055e22fc4a2836106953736263800b0012001c2bc88bb0996246200dc0090016001c00d8ca3920a26c600c87d712c1218637b85e310c1267614882aa89031d74631447f88fe1204630415782ae054c63149578a96146a4aac00b0012001c2ee85db12021c2c4b4493983821f8219fc33f04b124de48f85b7117524be0ff8395062d216622688fe90af06440c5834e8bab063408f401b80362514144c99d00160024003801906ee243c3ea896082a3071c14482e080371e244d884f900160024003893912ca1a244658dcf003219ec47c8ea3121e1d4c014805f1c621b744b686f70bc61afc75f89510ca225543b582ad126e24bc00d8dcd018e14fc01f895707c20fa40a882c7129a1e7c4b084bd0baa215c45088a711562394448882510b61a7c21f8c251c4e090c2058195165d1756156857b0f5a0d5416f8859104617546124857807e) (q (ReplayFast.packedGroup 6 0xb0464287e9141a148c2a6854f01b227a44f084c90ce20fb427988a716d618142ed89f90e162f3c1e98d4a995b025c4e68c7913ba0b1404c8093012201cc08f812518d7153408149dd813227643f48a0d18f2021c6428097139a180403a807300ae01dc7068c6b0f521eb435f835506ce2794779878913ba153c32889e107da39e44e88efb195939e618d81c71b722f045da4c6b8fd231ac506409598f2025404880751dea08da68fc1a903b932e61b687ae992302e417b4bbf89b62efa635c0950126015c02a8edb077d2d8e5e18c0316c530160fd831092bb004c06b43db9806302c73c4097990a27c463583db16d6244404b89f913e2257450285470caa32e463e495d8fd2283460287a90f5a32441aa86bf07b6235c42d809713f201d4039807706ee0d9c6288e0d13ba33145da895d1a3d0f6e1ed8a009dfb0e4c3de43db87b6025c4fc8653180a31cc50287a910961afc04b89f90fd2283403a807300ee38343b48c551712347e4e881bb195b025404887890ada08ba647c013191d324603a807300ee31441bb89d9063a3832647c1a717cd2d8e68f84ec812f31e404b89e10fb31a043c44097812e025404983bc812f1fa45068a0113e20e4c4ee8c8f0fd2283463a8a0518a2276477f87d9012e301403a807300ee180c5f18e0d13a21da401f81c717ea2d8a04bc09713c21f644f88a01195a28044f8809713c212f40f28edd0fd2283477e864f080a192404c89d91dfe1514602807500e601dc34189d1007e10fc4468c0b19221f547568a090726180c4ee8e0d0ed22d8a648ca010c02015c02c8c909dfb1fa45068601180a015c02c870b140232463778bb3992227c25b1c1c7132a2ed46fa8a08812f025c281c9d901331fa46288a0c812f025c50089f101c627a45b18cac812f3bf40f28a0113e22ecc39c874b0e9a32b476e87e9141a28044f8809701222d8c34089e90c92192c298870b080a27f428186c1115e300c78089d10cd6026430283df08a53c0604a809104693bfe190832513a22f8c5024bb39dfa07944f889e50a7631e44f287671dba1fa45068601180a015c02c8b630d0227a4324864b09921c2c20289fd0dde140c2ee88af10f61e445d94efd8f021dd44f48b6314093bee0d581e0995f0c9c6574ef98bb618c277bc2bf06212cc62928b30885f0f4c2174ef58d0608441174cf1881a33c22c7c7630b1e0fa42764ef38126024402a81250246029406b4d73862635cc18b4dfd8cf61e22251c4a31bf9119e27184669de3074417a4eef88e215c2776c2590d793bae6638b709dd30bcc0528be69dcf05041a84ee58da228026c7c75306252d2e2648d8e813327f404c8b4a9dc70f442004c5f8ece19a462f4ee1828215da637c095012631ba1c5c77f07153b7676e85ef13ea32045048c75140a021c3d485f513f217f435f87ad06aa0254048807500e6015c03b88d90c0631441b38e0d03c227641088cc5045e274476fc31b12b93b7602b80591902282463a8a05010e1ea437786110f113b6e1de839307013b661bd8b3e9daf0db4160834a9dab1b0434e4ed3862a25a41894ed1802a0352766c2570d750dae17982ef02d23b321b4c36906d6019a767c2c30be60bcc17786230c4a05a42498ecd84f2019a765c2cd059e245a649c52b192514d629a8d8e98bf1b0462f4ec98be6189a763c4e309c2245a762c49502da019a761c36f0f553b06265853d1d7f21ec4858b949d772cfc1bf87ac9d6b1cd439986c508ae1a72758c2430d4d3abe10086489d4b30447488e8d1d27170421b4e918e2e3a3e1cd87bc9af71e746bd4e8d93b2003c0068011122d3a160588b8691f727340078011001a23ea015c2af0f021da401544a588a612942274e2b94a2298452a865d081a0b6c4eac6f714bd1aa65658a870efe38aa2b6c1e50d1227d434189f90bb619440438095012601d4039805700aa01dc02c86f30dde1eb42b686f50d561aa43018c5106ce0ef44ea89d90422277466287b90ed21dfc00981b10c62050c3ab88db0aea131c4f68e818f4221ea2b6c05700b21a24377868300ea01dc3dd87bd0732084400b81b10bfa06bc35e856d0ead38b61e18e2c971b17d43858646800f001c5c64e67800e3a1272ec0071cb92fae0038bea9cc7001c7464b5d800e2d725fbc00717ed338e0038ce29be7001c6f94de5800e3792613c007184d37760038ddc9b7b001c6de4d77800e35da376c0070dd901ee003807a989b001c6264079800e01e201cc0070071269600389a480fb001c03e403b800e00ea6a2c0071a8900f6003803c9333001c4cc4be7800e2f9a615c00718552f560038bd496b3001c5ac4b5b800e2d6a033c00700cd2cfe0038b3e96c3001c5b0434f82da05841a7438b86360e2a5e7c753179d392e2448474867f09ac19f4e2782be050a6f6c6d1171122ee13482589173001c6f6837700f622e442587ab117609cc24a82ab00ce1bbc0b58e1f83ae0bda707c4950f5537b61bb87ad000e0ddc1df88b91bda2d7400c80790f562fac24a86ef04ee0bdc0cf8119120e1e2c3eb89049c0f21ec48587849bdb0ddc1df8dd186ee059c3d64dcf82ce067a61fc16102892f3e385864e968717d432748bb917624144bec0190fae241a45dc00711722cfc1bf80190dba23bc37186e50d7e00ec01c803d00f600dc03e8b99122e25843d68b5902d6) (ReplayFast.packedGroup 6 0x1cee39d82c11dc91cee02a8efb1d763ba46ae8a99172e3bcc36e8a8d167e05ac3d384950d7e1d0c39d87331a96005c2fe82c319520bd466381bb035207346578a3308e619ac35e86070dea1c4c38588cd1e022a3c5c78f05075618c40f78a689a973bec75d8ee91aba2a646a58e8f8e263a3a6a5c0551df63aec5cb8b3f1dd2357454c816b0f4e3c0c3de87bb03223c042568d4b05e13c0e02a8efb1d762e5c59f8a8515163ba46ae8a991e063bcc36e8a8d1512059c0b586e50f4e1afc2bd87450dea1c443858f01151e24c45418f091d262a1a784ca8d151e194c0b78f031296276c2d08f0d075606347844f0d951a2a3c329816f1e06252c4ed87bf031e3c2c784ca691e12285468589b89e170afc1784f098e861d1416d841108261cec3998c8d115e22cc5e188df09e218c405e86b09e0f1aec35a829704b13c163df8ca90b82331a781c5230a721e2c54a4f0180aa003c0068011117d3bee1bb8efa9dff1ad435c85fd052a096277dc0550f423aec77483310f562eb45ae86e502d6059c7798ad70fae2b841df82f713723bd611587889de72a4c3d08ade9dd301542c985951cce2d7275dc0551d761ea2772c05506da2d743d68edd82d60bc276dca6714c233463e78a588a0b07bc33286348257334428240bf89560f4c23940a38ff61f7405f812b01453b5607d83189d9b00540804dc1830e3702760c67d0c91072e1928a4c82f307bc0fa81ca80b7157c2ad817900b53a7e3eb8a589c0f17747034e87873a0e6c7064e7994ca296473bc7d514c139a60fe82329ccb21ec49487b69cbb11c42164e5787da103432b8bbc9c9b132429389309c83293c15b8a4c9c23121c23a4e038af215c40b081429bdb36f428d4de780c216726e0c0ad028536f602a87bf18e61eea5e3c66907da14dc5e34db18cae194c5544dad80aa003472e4d1b8bb6346a6d4c5db1691275653089d514b9346e31786590ca629125a3cd1b156a161456b412581e6035c09244cd899a07045a34d6d988a15e42b88161092216726b5c79d1a9f38046554d4d83fe0c4265ec4c90a4a30843a784130822219c65e4ced831e31aa660c3a9195932be2df87110f7532b638987bc887714942648653081a0fb425e843b18b5326614e871c990f01540078011001a243a642c4331903113c228848b080131e63ea8abc98eb1f5457c4c73831a2dea637c1c7179531b6022823698d70a6c04ac055012931965838c5f95d231463ea8b028ac31e842b04c4f8992313a1c5c6d10715218632f886082a30c9c0a84bef855e2fba364c6990d912da618e8b6896b7194c5ad4a0d8d9a28324d6c7691c991c6e16589ac8e3301540ae80668b371c64041871a8b2f165c031859a8ac3132c2b04c4f8e6a35aa617c76b1d8121863bf886084c71da473c41518ce20542010c02104c5306e01a8e8697971dac5e54c0d806636a25b1c76716c50a26158828891531dac4544bf58ed63a7a5f7c31d17dd01c6045807093931e044e446c98ec21b225e7c9671b612ece2ee8ed496d31e045b44b5b8ec237b25a1c66b1c8128363b48cc094131da47344a058ed631922c0c7a10b0128063b58c4e878f0f1c6b649fd8f3a36b24fcc4b51a9927d632e8eb693e3177462f44818a5212024a6c763129916c63bc85b093d31dcc72b49e58ed6380a4f0c76b1b8127762fc8d4e93b31e6c67649d18bfa3b324e6c70b168523761638e7681db05d4076442f8526379a19fc4ab085d06d60da833e917706a445d48d9815a3992468c055001e003400888f88de31f54539450398360f3e02a800d0022003c4cc421580aa303204ac00f1b79024e0ed8626810f20944554055812a27d402a89e118ea281403bc6870f11016600981d117cd015e166875680ab236463c80551dba085400a8017079e1d5c628808700ae016403b85030de2212c04982d080ef021c03b421580aa10d402c83fc80ef1ea463640758a161e1a02ac05513e228043eb87891409015663a8a050ca201544f4809513ea280434489d10cf627e44688a0d081a1df44f884bd0a5a3b7403a807711ba189c35f850313fa1c7437b85e31d6e1eec47088e30aca1ef42cf889310ce23cc1c1839905b610fc39789d90e9a085410b830291bb02544fa8a010c36021c5d948d18f9e27c2281c09513ea1b7463640ab858e0e8c188405580aa2802039c2bf01f20c5202ac4f90ca202544fa807500e601dc6398a050d1219ec4e88c871c1a02ac28189f903de1dfc03b807500e6383415782f913e202544fa80551902282436e89fd0e3a1bdc2f18631185e238c4338c990f79015603b807500e638344f2809513ea3b7402b8b5b0c4e004c0dd87e900aa27323f4c76b007e2fd446e46038e0638422b6c2bf17ce3ba40098ed281570c6c657409386ce31ba048c0c7063a0b7a02ac05501ae024c04880731de631ac08f40998362083204bc02711c5025663680951dba1d5c30180ab0132015c3f48a0d18f2021c3d480590c021bbc04a8edd0eae025c4e68093012201cc3c58789023e15342a780b10d26040c06cc3991d5902663f48a0d18f2021c3d480951dba1d5c04b89cd01260244039878b0f12047c2a6856d0162040c1cc8310812b31e404389dd195a0ba404a86bf0f5e3b94504409598f21e2c4ee82c300ea026465682eb012a08344e880b9012e273463c89e511a2))))) (q (q (q (ReplayFast.packedGroup 6 0x118400b8401188a3f040318013028615d47e3857709b6171a7e4c7770ef629da7e3c39b001d3f163468f889f873e3c57e876715813efe00b83ff07fa17cc30e8063090a3efc7e0c191031215d27dfc013001e08540a182950aee1d540dc4fbd87560ea4007415d82ba050a7ddca671f431f3c5304f978c9e06c43ab4461802e3e5c2f9861d1f4211847188f9282470484091816301ad3ee62f186309f5b1dbc7d68ad09f6f2af42648ace9f6b2aec2f18ab89e2b3c5451e4fa389b614627d0cfa31f413b967cf8ee49f673cdc1774fb1950e13245424fa39f2e18742f98fa30102005c00987d30286018c0af87af1f5f38c47c44fad8ede1df45824f97802e0ffc223878b1f251f4e2dd85748f8b1f143e94ce99f2e33a456a47c58f8a3eb458c47c58f8a1f3457847d38fa62c6a7d6c7c915dd054e15781529f3b3e7458a4fab962e2b3c2d58aec9f5317e43ab4e99959e2c5c5818b0b1f4a1c1474c4fa79a86287a7d2cb03081a2aa27d1c3931f433e7c3d48ee499d31ddc6744ee59dca2c5264acc9515ee178c57a4f9f9f362c5c7cec7c915d93e6e3e38f998faa2bca7cbc77d19d13e5656885ab15dd3e4e3d48f889f2332e47c44f8f8ec21d8c55b4cf59f1e3e4467a8a189f2314942958a1e9f1f2b1c558853b14353e367c687810efe2b2a7c6ca6f0efa29da7c5c575067a1eba7c4c283162a2c643eb8af09f0f1dbc53e878115a13e163608f838bba39c2777c4e11ddd3e061c28387165d3dfe0f687090c613d6e0078f5a9a9f178c6a744ef854e0e541de44cd87da300c5e18c9d1716279427784cd09d93df65ac8379071a0eda62ec76718b93dee3ad8c7c9ef3318427684cb1589120e1fa844d09060f727bbc0671e6e3cea734c1cd1cd13dd626885a10a5e13f27b9c75705860b1401e4f638ea60bca798c5ed0c8e193c33f820c839f073c5c2477583a60bda3b7c7750ede359e53d87d714e534b60978d6698e30a6410647718b821dc23b9c73f0e6231c23b8c5bf01291dbe3b98f310ee234b43b74675947a19d45764ed58b8216fc76a820b1ec61d4c1648f650c9d3d8e10583191ec6145c4ee4ed5859600341058ed49a5b307c2df85c11a5a03ec165800d07523c5a696cd2d1aaf0e643de4d2d983e16fc2e087171aae34b400c87d71cd51dc63b88f7195d21f5c5814f6f8f521eb41bd8bea9edb15f45024f6b81f20c5a7b4c1ff062d3d9e1d580f5062d3d96214803c9e8f03f47a34f63804a0c6476a8f4717ce3d8c01c4025875600927a9c42b072e0e547a94f638852193a7b0c38d06993d7e07d8be69ebb11542ad4f5b801a00444814f59872e085415f83951b5a0c527a9c00f1ea51f4e58e87d315e53d16387870d1b5919162e080fd075601fc67386451e8a148426f80789eaf11c47834f55857e33ba7a9c4290856003401e4d2d841217e400787151a593d46008800d001e247a7a7c2bf0c193d36735805d801a003c02e4ddd841637742904f4b82d60352260c43d098211025f3c5f90bee00e20eecbe701aa01840ee4f4984de0aaa7a3c7150e2e36b27a2cd5709ba14823b7c76f15e61f5c58b4f438caa0c7c3c24f4189921de4610428d851a0aaa79fc3b7092a09cc033834f05160aaa5d3c3b707720aa40b38066836f1ae435a81b704b119e633c8ba69e7b0e743de4f3b81a60bc279cc5850abd3cde1ba837300cd3cd635e8985085d3cce27084e311f12f063c4878b0a9e1a4a5c1c79f0f3a2a22592c2030732002418880f50ea62c945c18bfa932b26b45e089949b1719246c5864a8f87170c3e14f31959e3cbe3eb8ac69e5b0d440c481449e570d941b180669e530dc41b780669e4f1eb43d4837117d53c9622b88029e470e341884f218ec21d9452d4ed995de15f4570405580aa3b62762c0551d890dae02a836a9d9f0154767400780aa001a733c0551ccd2fae02a8bea9cc701547314b5d80aa2d725fbc05517ed338e02a8ce29be701546f94de580aa3792613c055184d377602a8ddc9aef01546bb46ed80aa1bb2007c055001d003602a800c802301540084d5780aa355a615c055185530f602a8c3c97ab01545ea4b5980aa2d625c1c0551705011e02a8046809301540244b7b80aa2dea033c05500cd2cfe02a8b3e96c301545b04c3f86a20d2c0c48c3e84cf19543af81c91712099c59d464d80aa02540068011001e00f43264f1f89a2168462d4cbb8a6632ea482c5f10be6241278ec0551cce1eac13b82f49c1301540088e08994301542dd85bd19413c6602a8f190b8216fc0064f1b8b3e1efa78cc0550b8216fc0078d5712093c5e3de8c6b063139ee02a81d71cf61894249836a9e2b29cc0f78ae886d301541b44f1384f209dc17b4f1181a626e2224c0550d021134224854f008d3c3e02a8b3f0d6d3c3628c85210a9603fa784c05506e20dbc19e806716b211a42ba4e0b80aa00447054c7380aa0c543258c730c91128625784db0af22efc2b8835f82c23702141c2830fa21f4c576428395de1f545894261881612ec21f4153863607bc3bf86590bb61da40e3860b119a235c5c7885d0fe2216c77c863506060c1c141821905ba0b84250817b04c2054c400835e9e0b1d4c32589c11e070a6c1064efb8596004c5cc80a513213b9658e87cf15e135762968c5a8f1f1e3c58e879315c91e3e3c7879915c5352e58a878f162d) (ReplayFast.packedGroup 6 0x3f1e0e38eb98992149446943fda03a02cc309861d0d0e38c461d86c900c640ec3ab87bf0f7a16f42dd8fc707fa1c726c9cd93153a3ae45585029a0522b4a81ecb150b162bb281dc7550aee386466c501da0264072666cb0715a62c545788ccd155940e62648e00a06f2c3c5668aeb18ce2aea81ac0951b5a0c5a819c0ad00713e5654b8a8b0b162a126f1cf95163525d66f18ac282b7056c66c42a588de25d213dc2a504f540c601c803b062d314e2b985770b76314a817cae917762a82816cacb191a288a691c861141d320e641863682bf057c691502b94d6316c53b4fcb95d62d445744fc78eaa35447e34cb3957229b46598a368eb33f2c3ac8b18a0532b1c2c58ab087fb1b241fe9007001d277615b8a7c93330f3c4ee8998a04f029401c50238eb62ada80ecf89203730d43d450078d6a0a5c35d432b863e0cac5094fe5854e0eda761c4c91ce1390638b87bc9adb2bec3b48a62849f17f412786ba998b2b4c5838c5b15592cae6628e408e0b062c0ae446195de28a429d8abe8497092c37f86f91601092e5818705161502ce1258d6d1656138423083d1079a02cc2488fe5200e0184761859ca00f2d647724fe589c2408c7f24d6d816612446b690070c2618747185007986a02ca6b6c24b0166406c125901d1ada2cae1e883cd09c21aec7e68b2b068e15e40c890069adb02cc1258d6d204b3b0c5ac4d6d8496407427084611ada1f14811c3a50b7600427f2cfe50af1408653a831f14b511860c884609ba7374c5644fa38b6e3e8a390c2c10e41407e53c86c314f54076059824b186a406e7c48b5906de37ca80cc2ef05ee0b1406a433b8eae32a4162807884970cec125901798563b927d7cb1313631f3c577424b9f5e092c4d850158b6a003a809cc2b1f1126c60598faf002a13844d8501182d605b417a500181024002807cb0f155a2b4c58389f51629403679b8e1e9f5f0cec30e86131f5e02ca805c75f0eba294a7d9c2bf1f653ebe61584911f5d402615b8860a00f12d400850059e6e0bc2800c08307593fb60088ee3801a321c0078ee297c317643278c9493630f340a1857888c302040c48c530af10cf614e87ba8677309c0598c45186a3b9400a814309c215e4125c1910b760e6c008414382c206240a140b38166092c19e861308c2384c1b783710676019c24286ba88c30cf423089b10d0e1f124d8c9b1049602cc19e86131f9a11843649001096a2f843e249b188c202cc19e86130c3a092c77789b108d238c43e2472186d20bd2230c39304950cf612580b308c231147e08ee113623fb480087b9096a0044390833d0d760cec3d7472187fe01f43e286810e41400635a86b90ea20d1c2bb4fed853a2cac03d49b18ae215d43a883470d75092e059824b0c263f3423089b1032227e4008800d07fa1a1c00c8fed0f52321a7f6c191001a1f447044d2f89b63fb24d8c0b30496184c7e684611dde0ff434390011a5e1ea44d84d2f89c634bc0065001831201e4271857287fb1b2480083fca00700440068ee39d4239aa125c461049602ca4d0c75f0eb6296a125cc451f82092c4d087d30ae227e425a8ee300ca3bfa4d0cc45134200442bb84010ea240060328f0684970a741258efe81671ea40594fe5868a1d5a059cfe501653ffe00684ad1dc3138c77040b38f5202ca7fec40d19553fee7fd8ac10ed629927fdc7650ec6294a7fbc5210a32153446c40b381663b927f9c71f079d37e67fb8ac2917f37e453346c9890a0f341fe40b38d9211841cd83991a923fcc30988bf01651aa653786a9147122fe6a484c709c2138c3e98ec7121e240445f8919056e1d8c7c4867b0d12006446888611c1502ce7f983df01661d5c2dd87b90b6e0ab47468011001a321c1e78e6b1ea21e0448088f9123214942c584c90bc61d8c7288c609ff32a5453182b106693fde557852715a93fd65888aaf162e2b54584840d0992178c37b82da8eb31d743ac8ac09fe702046298fc081671d5c2b9857101663fc662983cd00f93fbe15f82f29e433c847f74bbd881a2ef27f7cafd0ed229927f6c5b5002200346a24feb879610b2364c7a90d913fa626482da8d933f94364405f8d06017a7f3c00d00313f961c98ee49d7314dc5634903921e3ae44814fd383de2d42364c4611fa61ea43644fe3857e30727f0c7cd15d93f7e58b8af30fae2c6a364cc451f82110c3288ee5188a31241ef89a10d9131262dd85710fa71384271807c8d933f0c3e985770aea00440068215190e1d4426384db0f72246448f8e6b120223bc32785250b16312436449a1802200344d084009fbb2c747cc8b169fa71ea47e94fdb8ece1d7457d4fd99fb21e6c3cb8a909fb32a643cf8b109fa31dbc7e88b1a9faf1dbc582877716353f56264893682bb029c0ae4fd387363b927e8c77915a135266a48a970f3e2c3a7e4c4c910c13f1e27084e300f5110e22183cb07fd3efe7e48a810efe2c221d8cb03148a2aa453d8a2707622b3a305c75b0c153e2e4da8fc715f9118623080171f7e3e2c2f9861d1f9e3f44007813f032215d4629846904ae0ff435b867d0e413f46166829904a606e27e7c3a5074e003a7c5cfbf08c231147c58191071e003a7e3cb0f0d822c5219ec7510f5e0cf42bb4f8b9f1615d409f800f074a3b927dfc4611f7e3f1c3438f929f9b0a7414a86b69f971d643b18abe9f8f)) (q (ReplayFast.packedGroup 6 0x12cc25783dd00f9406e040807f0e393d5e2f187ee894312cc2504eef9dde150c2388eef20363d5a69fc5e31a7d418e73190629d5300340078ea911dd41ae0e682f6a0c33edc8308a7aa0d30e6c1ce8c86a0cf0aa41da506580c612542ba4f33874e01e42718f32a0c717bc7e686b71176189a76fc2b706b63b7a3f7c79f0fdd418615b887aa04727dc81189dea0bf003c00888ee932f2a8c57a8ab7054a2b224a5cab915622ddc54d44cd951a252c4cb8a4f13b62a4454184cd15093e8e1d487bc9bdb148c58f8fa309b616dc6f64f218b6e06340c4857919e23c82376c3a50dda01ea82ec5b70f75416e1ce85bd0f8126262708988a0b303cc01c5055a0aa3f7a82bc35506ce0b7c1588a98a0ab0dbc7d740218bb60082829cb3f0b2a151e5b087ac80432e2401086048a83151c2a08ab4a0a32d6415483b6a09f0c7c53d4d7d8f3635f2826c3770b262d640e982a9206e3ecc17782c320970844824c299076d40661bb8b590b2a074c80c4ee99dd23aea460c7c715d9164602988c10b2131fe18f8c7ea08f095c0dc504582c605941784dbf832236fa820c2af0f2e176c0e3831b0fb6139c46d47ef856220b22bac5710fde15d281fc4c914d940f60088e6a89cf300c60584e710f540de0e9822ea05f18ec0f1502995160ac452c4c058592301219bc239066d408e047808913ce103421f4c91837632427abc0170bf63d5a483c9190b16241a376c5fd059a1bb2799c2cf1e6540760068e0a9cdb1e6c73649898bf62622709c035006618d268fc2691a3d1b6e1f786db0c0911a623481d916b2384a234c2750dba17bc0e88e6708d23c1a80dc57902c2398a7ffc0f100713fd615f862705e617c42f9904486d7186c36f836a9fe3034c17b4cf18a42111428d43018a6610341808cf09fd3294c18f8a6c850302ec60641ed83da0a027f0c61901653f6e193810a86c70d8c136834a9ec30b1c7b04fc9955a2a6c2c58aa09f272ab42068ad29f230d1423585789dcf0b3c7734f338282119c1a6857902da121c2ce4e09801a3822765c2c71d953c8619f8520810b00446d680849bcf200442782a28a8701946f343fd8a8614e41fe4cb199620d4414a825a8fd30c6c15781ef0fd13b862708011027e15e2763ca3915962b3453781ef1f713a8603d871c9bf31dbc582877f14f936de55a84bd153534f655a8a3d15d63f245394ca5946e07bc5364b778bb62eea0a9c67b0d02100a059c15309222ddc0598c8b1a7a100c3468ca49a7b322c059815316ee12443448ca5984e3292095c77d025532962ce806102ce05b46224c8b984e3b92633cb150ec22be2629ce2b14b904ae652840d02552e9665b8a530ece296a5bbcc271f111f2e2dd85bd1c8200421b7c7cb1fc109461b78b7683bf3f6c8118abe82a7054c27083cd0f5215c40a983cd07a2094405981df174a3b92622c3bb133a1ef25d2c4e118a6005462249238b6a16e400848a3896a1c7a0efc153079a0f441288f9309c202cc1ef86510aee386409d8ee50f7a16ec2db86f518d600446338c831c820a447c58f21192a077c1db868d1a260d546c980ab174a3e3463a8605119a23545b58b8f17a2248c81b88a32052162c8174c7598ea2b9a124c2c10ead077e633801703be1a4c1fa824899070b041b0828b86960a2c1db4c678c3a0fe4124cf2b0492019a622c15f1a79150e54d85431569247e6468a1e87ff29b46458a1884f710342938fe88493092413d43fd8a7a2a82152c4c918b509462708e19054a401c008415381661ea40a987bf1dc9054e1fe8f930f52054c1ff8db71dc2247c1668251207d30d65308aed159e2af438c8a7b17ea289a2b7cdf91fe90ffe05983fd0ade3b941ff891f920e3a84487490395f2232e57f87ed8f9e2b9a2b7c9d10ade0da6166836887ff16f41678141128a3ffa0f1c2cf0ead06a625884b50c9d054e1fe8331035202cc1ef87510eaa138c7c9904112060ffc622868d03c6274480388fd007600e4477802d116a01f403c8f330032232c18c8e8d0716054a0f1c7a91dca3e4c48183ff0d1a10040329041035202cc1ef87a903c6138c26d87550ea2194461a87ec92073e4c82084e309b61d543a883fd01660f7c32886890d0e1b2448189d10d6a246401d88ff00723ccc48f801911961bd42938319081a1df44838ec7097a07bc64149038f523e4c8208687035202cc328890318ce3b9271bcb1714962a046a8c2af10c1319e30e87550ea230d25d2cccd174a403a61ac7bf0f7a16ec6a8871c92073fec27184db0eaa131c47e803b11fe00e44878f33123e00644808319081a1df43c88ec7055e353a47cc07b00fa01e47f947219c6e201238cd03d1579110e8158a6e86d3095c1a942518c261d5a0d4c3fd03521c6461a41a987fa06a4223871907fd06a61fe80b304a23b8465c83df0ca21c841ff844306d21a040d489031f461fb20d4c36105820d2c0d482ee8fdb3f0c48c88f911de00644878907123e176c36885250fda319a390c3fd0e331874404448594da1d8c53f43699f220ff2128c2c1090a31141b4861d069632c439081410e3209441268ff087fb407480d83fc9a6f020c69b5045a04e3b4a80ec3fd203a1a1c61d87a89feb3fd45615043945e22b452643fd9dca40741fe90418cf61a041ff43b195522bb45678a610a5a0ec21fed01d07fa40fe1ff84470f15) (ReplayFast.packedGroup 6 0x41441df8397033d240e48180290d521a347178bbd1ee2085c3288edb8bb63f0467487a30aae37947ec8edb0c2a422c54c8ad5155e25d41588fe6a117345c3e7908992be27bc5508155158d1aa67178bbd0052085c349908709b633c42a480fb06be14641e984ab007a0b2468185fd0d51421e6749085919637947fb50818a9e1e2a7fbcd191fb23f543e78a9914ce292c4ba8b11056224da7ead029147a29645638fd515d538be5de802921021a3455e8af914c22c0c2ed876715262c5c3cd82b115520fb401482f9042e19442ab8f4109f2136c71780c719c615ec2ff88a716d63fdc3024f4195522bb429b8b17159e3eac7d28f40a1032c0c014901920ff3af4349504d9ca213b280ccbbd042e33a45498b17157a2be45308a451f6e1e6c3b385db056220b44668c551fef1afc6134ff587da234a7e0c7690ece294a5dec2170052046c5de4f71961239ae3e78ae88237309c4259019209a2d643c5811b1e2515d67e08574977b00a405482168d5311d403185931b8215ca054cc2718520ddc4258b59178209dc78980a905dd0356344833b17bd02a605480d4842f085c63245a99f1a3b1c43186a888bb0c6c1938a12842f085c7fd80290b521a1c77280850ca23dc45958f8d08ba2c545608aad15a6132420690811fe9117601485a90d0e3b940428f711fc211745de87d50f7e1eec61e839b073a1c444c48e6a9feb35246a78b0e9fcf38045dd408589b60212790c7d5158d3bbe00688ee9caf1df472b433f89b615cc2b8833f1fed3a865678abd15f239345544e89853208426decb150dfe2c72688caf90dfe2bfa379c4950de5336655e8a4515f229ec5138a611723071c0638b90991317cc6444ccd83b23d8c78986268c2b092c37b8b10867718543088ff4841f0afc03f8397041e0c4210bc0290ca216a47f086870d123b9419d8a97162a2b045568a49210241fc5878ad3201e178c37b877d0a4e1034471856510ce23cc60f8a7f056e07bc82d87bf0f760e0c83484af15e20c0c25e8b77042e1cbc35f8ccd0ea218542bc815d1ec53336257862703a23a8462485790eae058466c433b9dca16a47b8833b20fe11767c68d4900521a2434386510f761bd422e8d110ec61f545458aeb1542178c4be433b8b5217bc7b88ee500521a1c66684db064a3bbc3ab854d1ee60cec0578bbe999b3b9401485a90d0e3f845de87bb0e261c4421889890faa1efc1ce8e6a977b30f43df87bb13120e741cd8711001e3f9a5bbce890c5d11765498b0b157a178c3b1845c80b30b0c02c497780ce3ddc069819d0eaa0b1408f833b020516a62d48ee509b600a44bb868d010b1efc83f87bb1e4232bc14e808492ef136c01486930a9233c46de8518920f409c4c8460387da2aba0aac4c90efa0fb42938b77177a236c36a86d302a916a67e180290ca2241c54b8b1515fa2b0456984c904ca1a3452490851dca35245878c1f201229fa132caf115a61494264877d0bb62c5450389c312ee2ab41f6840d097a10ec6668b790b5216b4446888b18062e3c5c5860516ee09943015085920e3b94840c7bf0f761c448344907a07231d401490810d1a3b944838f8b1f86421460f87bb1f1a1bd470587d51542395c5635085959e2af455487191c99420677289071a92194464a8fc3183e1eec7c686f508ba1f545638a73056e34f222eca4514f6418422e4e0b98f22ad2483c0291c161a34772890718e9417e006905e920f1efc3dd839b073a1c44006800f1ea20044754890711fe393448c4e0b9c1640e654987d51515382e63a87950d263f0c01485db1dca3dc47c68651187a1e2c3df87bb088e0e6c1ce86f50e2226240068e8d001e3d4470582b7115a40e448c4f71983e3b92797c833106132461f68c17055a20b446688a1171632442794c1787da0bc417780b90376305a727c1a7007525f651e8ac7156a29cc20684c9210122667278a38864b136c192851a82ab2f0c0aa8c608d1f005407f415582aa13ca192c519067e0d7a014c0291bca3e220bcc39d001e0034008897c81470adc2ed84c9101e1d3c73888df07de0f9c31786310e02104c0fb8b6f01462cba014cf89005230ac34840299f12415432885570d1e1a2c83f8c9503be37b47d6817912e626fc5018a95160a2c3455f8ad115f62c4c577879f09921b0460f8a7d056e203c43d8d4f1ce2237c47588af082610441f78b511a7e07dc5b780290a0222642d687e682f341fc83b8f7118fa1e7c64a8c1f1ace05e47978324a0ef2a4c3eb8a8a82f331f43cf817898fb2c2c3eb8aea82f332542ab83250fae2bac57386c102f10c968308af9121631f47a1832514c2289c83b884a82f30adc5768aeb15ce2ad437b84c9101e20b47388d4f16d6237c475890907de104c5c48b511a7e2dfc7a18029047e05e2347cf8918561a3a83fc7bb20fe1efa2c8c6e70b261ea20aac1550b21416e80d905aa1070c6c5315081856e3804282507f894232621afc57106be15e241fc321060d15a6158876b1a9d05e644c883f02f1093e5ac85690dca093a83ec39b073a38226e1cfad1b862b4283dca411486178c51b8a39148628bc26487eea0f312bc23a4ffd951e2a4c5418a911ffa2a1a7f7c1d71fdd3a8627184e10fa63a8283bc045209941d656586f7159d41ce55b8ab90dee2eca838ca7314da29345028a12a0df296c2ed8a5ca0db))) (q (q (ReplayFast.packedGroup 6 0x31ac11782db037610345538aa30fde23345c44e9b801a004400788ff087623ba6a1c4c905621dac1698d4315da2bc481e8795073621ec3de88af0e260a94550904117423f5463a4d438992149448d90690f121e2c3de86510a9e1bd416d840d1559246e29284c905621dac1ad87950b1620b461087d512363e943d28ba11d523a3c4da494b8b7a16ec2cf894b1bca30a46a98e27207a1c743de83991a863d42713c39b1d361ef205ac577016a389a6a1c8fb1bee3a324a5ccf5129632de5638b5795a61f54567494b85621dac264894b190e41a451587bd18d61c4c6a48b0f10f621544578b5714fd252e26482b10ed60d6c3ca887b0e9e22bc42d8dc501b6252c50f903d191a2804539892f1479252e158876b09921e5441688a10b16324c6a148cf957a42941cd87bd0dea31ac14888511856309c6148cb7156e1afc32983bd033e1e243c5854f023a252c349822f11b606ec4674851956a214455e50af992628b2856ca2d191a2a02855c399206942960068011214942263298aa121120a941f68723115e300c5a450a995f236c46b748758a9e011434684a70b8e063c0c28874a14f22bc6e248ff801a004400788fe9adf2be455483ed054a24b46b788ae9bef2fbc6fb8bf4a14b003c48c50a38dee2aea850c68d0f1135be6018d6f0c09427e00a801705a1427624784c4a137134c2088c20865f0cbc16f41d58552075463640918ed60242828c8eb101d2eae1fd80668b9300a458285c9166b176c8098afa8b9300a458f8aef15a22afc264876b152a2c147d68a0312e62c4c3e78f891fbe307c84e90511856379453e88cd114222bc46d8b23161a36cc5d58b3516a242542088b6f13ca17242804db38ed603242c684f09ad31dac6b48f3f0ff636cc82ec0c909e14146158887b1fa71e7c84d4f3f8daa07245c440a38ece028a0aac76702a91aa63b58fd286031984180408589920212309c0130d510cee309833a9a5f16e46974ed587523b52788c75b1e7d1e9e3d38d1486eb0dd47884f7f8cbe3dfa33cc76f0cf13c162658f04899f0ad426740bf8e1641742fa8ead18221eec2e083cf052a1af47e68489042a02fc32750418d1a40de2a7878c84cf1e04133401b8cb2006a051c781014532f63c08cbc82ab19a40aa4b4f8ed62d3a6cec79d1b3900863b4802089cf1da42734fe78efa3f9a7e9c77f20810c063c083009ad7178c6b54c2f8ede30ba042c5370109035666b80d49d8f3e3476346a985961aa219dc5ed06753e5e76290509bcf02346f3428b871e0a2a658c2c119613b5638b8ed49e8717e47cb4f3f8efe3d0a3d3c7a71e7d3c760328f1c9e2301847884e7d858239f272bc7671cad3aa60088ea899070e3c64148ad8efe22b236dc7610db535a63b38d689eff1dfc7e943af8a7e0eba33cc53d0cf13ce62f18f7e97771df45dd4f058f263ce2282c77f0a0932ee00b8f0492931dbc65d44cf899e25221ecc76f07b131fe3b78c7e854b149c15246ed8e261bb27bdc2a9206d185631586149eeb1dbc7ba4f1f89963db262bc5f918ad3b062f68ec08cab19547bd4e858a5a3c7a6c6c77b1b192e563b78b948f0b1dbc3c2415b82fe056a289c5131d093b1613c8ec4a13b1fbc84dcde51619425e3fd8c77165e425c5a65099819216342404deb8dba37aa84bc70303e618c284ac76b16262c1450189bf16462bec360802084cf178c3ae86551ad2099c5d58c771002424e38481f71f712e462f786dd0c422e4431144698bde1b7423486229b1333d47db8acf144e3eac6c4502da05a29da848c4890ddd423e0898ed2a1172b0c8458b16a11b15343c6508b95fe2b545848af312ea021455750858f9e419657c8a61144e2aa40a88a449c0b381457f4143974a3efc0a18ae8a0334064332865d14894066554865f1469401e67881d71d9f08dc11982a7042133c60e88ece8b532b2c5678a390cbe16a25dec1d117092e4636488bba00e22ec35d43af864e0eba014c0290f1109965838b150ca615342a78264899b2bc44608af2864b2bfc5258a2d1502176c32c8b90842f176c1f6904c82872b9c55a8af314b228f45758a730cb24102014c0291856085a042c40d097a2de2014c02920320c9434680851b262ef410b87bf0f761bd43288c1f184e37941ce8b2b1f1a1afc3c58c951932154c2578cf120ca15ec5ac87a71c960974154827702860efc2bc811d098e08bc0f29085196e13345478ab915ea2a9458083ed0f3e4132266c63111b6133443d879f15ee2aec4988aa6a10b29745298a5b14aa39345284ea19d422c0a725c0b51c9540663498325042e00a43df87bb184e30a46f2839d193212bc6788b590f4e09cc7b8c78b077e153c0cf4edb8f16047c2a94e4b802a138c83c857899e31efc3d48ce50ae9240e2c98b591cce09dc3d54325842e30ac19246a981f63b4a1afca9b0ed6294219fcdf30b22399a192c6a9042e00a4481835f0d1a0cfc192854d00922d642c98c2717aa0aa413b9051045e0efc800818304290d7e48184db0052085c3498cf10a920d7c28c83d30956309c6f28e4a9c0b299c5578a4b02a228b2481c6a9177a2cac10b80290ca2240c3468e051ee22cac7028edb119538165498b1716062af457c879b0bb61d9c7a049038d523efc5de8217210a406458146a980521aa410b890309b638146718e2f96b216542c98bd50552) (ReplayFast.packedGroup 6 0x2e943c4878b076e0ef43288365033e2d2c132854f1f921f5475043a587260d9c5ba859304ab2e9c3d341559dca00dc09c87830146155c3d18c2706ce2dd46148b5904e63df412a8ae9156a257c4f78ae715da0d040a181551f2e2a841df83912082067a12ac255068f233c55e42558f06028c5ba8c2716b209cc7be857b185200dc09c852504aa0d1c8454369949631bc516434796ea309c5ac827306ce30a41db83911ee109565d28367192a0edc1df83830722067c3e78b0316161e5c4b789bb13fe29842d58255166a0abc8208a45063632f212ac7cf14f500de09c87830146379437683930f7e0d1c12a8431074e0e945c0859f16aa0da4008903d214a36b4185858b001a24b45fa803711fe23ec2a781228ddb3794772413982721e0c05182c106c20bc440481d91a0e405c3c58393188a04646284139985621446158c650f06028c80b896d20b60e4c3de87bf0b7631ac0558d0118563fec3c88a5902721bb4650479189921e0c051901712da416c1c987bd0f7e16ec63580ab1f1a1bd42cf8c2b1ff6149464387d514c230d45858a7b055e2e842f187911f4a3082643cd01162a2c3c52485e30cbe2d2c03b8aac92db30ac3c180a3202e0e4c12a83a712da0da48018c869833132460c436984aa003c7e7836884cb099457e4cad8bde0b040e8904698a337fc3c44c498c4e02cc3114b8184aa25b41b488d0861702540088dad1d1a3b2c18549779cfe096a4a2c2c7062121d62068d38874f16f41d387be8ddb0abc53945919be61644794463b8c76386a25cd0250f5110c61a38255190e0e9c1b443a5868e0e941b4905f04ab0954167814112890da609f836908610e961d28fcf074e0044777443180fe16f479984711dc1095638982550dda17ec23886bc868f16ec4b6846f0e222e043e98c490af2150c37983470d7104763ca879b163903967d78b1a8147047458f80e514c63eb45688a952026028c53e82bf1f12212c1bb890305dd028e5828afb0bb6077c55f84c915de26fc5018973056e3e244258de5184e2c4c5918b59161a1afc12e879f0dee028c43d85ad01d2429a0d6c44d032612e42eb411d81ca06b408e8ae91b9625f208ec0e5035a314408e8dcb1dc904762f185db1b961d2c39e87350bb21d0c01485bb0b7a21d408e9069161e32b4643411d8f1600a42dd85bd0f12194408e8d6f0a46167c63a8d010d0e3f840258553086232842c587d5161629ec5228aa91f4a26240f782a5115e22cc5e188df18c618dc05c86f5199a1ef4831806312ed32865768d3d1d1e40f2628c1ad1b9639e25aac5bb0b7a3a1c6568e0c835b06b45748a5d015225f66288b06835b32840548ee5015200a42cf85bb0b7a25f408dc1ad152502a6615811b015125f608e87890f16214465b8f8d0ca2148c2648b551a021a1c71387630f2a3e346a4897d154135263ca87d51a91389e8348a7f1492331455687bd03de22cc20686f511be18ca6a4cf8d20c229ec5228aa91f4a236c2824b558992148c7e18d490f2a389c53982b70b922d546104d498992148c6a44e278f2a162c3ea8e26823b0e6477b811d206935268348c8714fe2bf43de82650e2628ac6a485c89c4f13243be852315f229ec49685c91552153c5134ca194b229846508d698f9e299a650c02914aa29845298a590a4a13242cf85bb0b7a3a1c70687bd0e2638ac6508c291c4e42040cf4ca18faa299259acaf90ece42a22e4c2b71e5e323208ec29b0f79039608e8b05166a047458f8aef152a2afc2e480e516361f3c58940e585623eb4568859f19423e246158fd316462c4c57d827d09921dac58289bf140625cc418882d18422f4441988cd082636cc6e28d69165e03a40728a7d212a33045864f4195fe1b745884d438dfe1eda08ec5c9023a372c6328dcb1a863b9274dc93516d1350e2dd85bd1a86372e6158de5192935be5668e8f1ea1350e2f18fed07361ef43898cff961e2c2c4a5c7d515d521d67da8e8f214904762e4811d15d221d448dcb090f9e2c0a43ac5bb0b7a23441cd87bd18d60a4443a8f8d0f160c5c1db83bd02ca04540cf48758b7616f4468839b0f7a1c4c5808b0315962ae42648a8f15d2167c4a5891b10ea2c1c6158af490eb0ac43b5879f0fde24dc4668a4113e24104552411d8b92047443a8c3195aa2b1c5ecc7cf159d21d608e8875170f2a4c54587cf153121d65c384c90ed60474674859f05a6155c1588bd91dca1e8c6158de5184e3f6435f887b101e22bc5b582a5186233fc3e78ae710ea422267fcaff155e21d643a8ff698631dac7a08af910ea30c25ecc2b109921dac67482d31dca30ac6f28c271fb21afc4078b6b17b2421c57c8c3198aa29125c3c11d19fd233e3e78ac2823b16ec2de811d1f1a1df41cc878b1ea21ef4635829106220c5c1de82cb022a2e1a08ec5bd0b76167c467811d150e2a4c5458f01186206b4615878b151a153c21d8a82986306b47138c29033d06b654587d5152d04762dd85bd119e1dac2cf82d30562252c0828d43159e3d441cd87bd18d60a4438983bd076e2b340ce879f196e30ac613878917aa0de43c58dcb18621afc76284890a9e047481d8a9d0d260fb41178e7103c2131c0d64d438ed613246a18c2b0f121e2c328854f1ade1a4c7ea8e9b20793f563c5854f0a461e243288c270d7e3794615839b1c4e0a9c3de811d0dea)) (q (ReplayFast.packedGroup 6 0x2a32697c41b1e1916b6574865b15d908c62d682308ba71e7c2ee8c20870319ec2f6859a853317d434185d2852b00a42fa87130b7a16ec2db8299052a095c4e686bd0d0239720b2c3b7077a3cac79b827902ca0e02128c39b06ce09443d64cef856e33ba684c78114f5341e5458525150d33be3c08c2099b31e0449b4ccd8bba1fba5aacaeb15ce29644d68a3c8acf36dc55e425196b2159c128457995622af454d8eb71571140e5aa8ab487a717d4281431987a615e2102c3a9040a0b2418c4cb793a639144e7432b8cde29120e5c32b039628421e9c4ab07a625f2650c1d11d91321e2f687568d472c54530835b15251a8635086a299072c3c2ee8afc98df17dc2fc807a8e87179484d46618cb61984554434b8096047a129c2cd001e094c7e7834a8d431d0c35046738ce62a8a626c66915f530162fb85f900f12d2624487ae96671f5c81e43cf8b7616f41e744278bee109c00849c183360ed24c4c3d3138125de1d48e4092c30b247d448f98c7a0c5243ac5bb0b7a00423e9c5bb16e51f2e21b8fec8e1f14c432f88748ddb0e6c7f282a70f7e0ef40b28d528d671f5451e46a9873235ca04bc40d0efa07bc19080e3012e141221bc5bd086d174e3878eae8b3b10b42cd4543840631cc6774153896e0f4c2cd40b38052054c05941dd83ba26421d2ca851f622a0c5468a9107da3e0a126ca931ab229ea09fc13b074e04ec0148393074a3aac72087cb0b763b8a09dc029027609342fb85f90bea167409f81910a851676014824d027616742da85d3001a0e3c4c445d38bf217dc4b0459d805209342fa85f90bee04ec69b8c4d1dca309c1b38d211dcd150e03f8079059e150a201c4910805093609d824d005206444c4424d8dda04ec0148ee512da2dd41c6838f0ace3fcc451824d0962017c2b9459592ea200a2b9c4b1096a191a2b5cb1715fe19a455741538926054a2a1c97706a5119e52d8ac914ea2da45104431957a3edc1ffcaf9144e29141d78aa88723174c55e434987fe2ac212dcac3215e2b520f1caa90df22a9a0a0cdd515fd04ee014813b0106078c3a885f70bf217d403e814108ce15e424383490a86167412d816d1dcd0d2609d81e30ea200a42fc85f700fa05042bc8467090e17d40418f291dce348464541e39dca078c166875716ea15ac1264345895e12ac62b424d859a164c5ac8f29049a0d420f1cb4902761f4c0f187571f2201f209dc13b1dc9095e2cd821516f6192209dcb49005204ec2fb85f907220e3c81e8f5b001a3a7209dcb490052078c1a28017059a3ea4681813b049e095c340842d0722266212bcb4900520d141668fa90276093c32483910429093e14e871e82770b34784824f04ae1ebc1a8813b167d0d160f1834509c210c447c434583c60d243ab86b3068a15e46f288f907a61aa414e82990c9d078e27181e2869300ec27087570ae60d142ca857906920f4c3d3403b807600f432545738ae215cc09f859b07a600f2224c4210891109e2138b32969300a44c4cee512db2f8c1cf49458f9e2aa2491c011001e03f246cca5b055e29d2401cac3155e299c5258a2d075e2bfa3d3c64b0c8e0a6c38f4791a0ca2bb2354c71f00bd174e37c8aba8b73174c5794349967e0d222cdc64b18d6191a25bc4af0956191a235c6490966192a212c5e30d3d0d1e2ed8bcd16910c962648950816b005c6d340a9a07e29ba048cb111c6e299a01bc2af012100a601b80a90b6e3aac01440a98dda00dc05480290b72136c80b8ee5184e30a45ee8d53016a2d647628273077d02d63d68379212202d2171c0c705c5050e4b589b713f6200a09cc963135e27cc40140fd807a00e429040a99dca04e407e803709b63794615839f17ba40bc1c8838f015215244b690150f2102a607e803717ba04e41cf839109b630ac6f2902f01fe0e3c0548b350286101429085b51246003c8528e8d1eb6407482f8e0d11a21aa44804143827202a461580fd1bca050c1a38139166a02a461580fd1bca050c01b8bdd1b96246c5d28cd90f9e0c945334139806e3b94613836716ea2f745ac8f97055204e207ec38d01fa3b941cfc7a716e903f601b8bfd01fa0e3438d8945058e369426d88d9073e301404a903108d610942bc8571027638bc2ce848d092212dc4c4859a86cb03e41b28da498cb07fc11a40578be6015a628c74d075d25b66a280ff1a1123661cf896d073e2362618c0c7021d301e6038a9b0a76285a603c5370a8a28625c0c451089e122c2624b578d12401a5aacae715da2a844f88aea966b40645818a410cee2a924bec5791c2215ca46cc5b50b72143c04a82e48f23136c28d879111b203fc2bc8573010238421e8c44f07a232024b6c5b50b72003c697439f858e0e7c6a6491f94ea29e43608a7a8f23136c28c851b07a623642bc44b981f2301a218d05309710d9610a831482ab00e401d8314806f1e0c0518037158e05541d28b5684cb05940cf4155806e30c209cc3bf0722373a055ce51140900de3c180a3006e20241b080ab07261e2464183b704563d22055c03701523b9201bc1390f06028c1988ba5006e05541c987bf20b61ef42cf85bb0dea31ac38e80ab05223e341d28f8b1a2613241328ae914b226ac4f78ae715da2bac5788a731cae0e2c1578aa1147a255482088af19ea247a132c3930f7e167c4be85251f160e4c3de86f5192a) (q (ReplayFast.packedGroup 6 0x19c07780450d0a39a410083d70072033c45c841d07ea11320e6c0ef0d0a07e2077c3d1010201140ff8377039a111c22282350b6e019c08c81d31ef603bc1198b9b1d1108d61bb8235183a41ac16288b9045e121c5a44235819e03bc45c811906ee084417787530eaa35c2117c7530eaa0f72108c22b077d07360ff83d1008a073415482a700ce00e406780ef11720f5c1fa8ca7089a0f54108875684470e741dc4211857e0bac767403986ee00e40228c1d1a1641ac162819b044622e20e6c1ff06ee011411a81cd1fc6412411741cd87a231b40e98067039a011411a81ff06ee020406781191c9e16f4108822287af0ddc246848f0f5d0f3e06788b884470fd40088419086d084611183cf04210f4601c80d3033a342a1e7c397138108be0228d4d046907fe1e7808083f3074c1548c6c810341040408f888243170c05185c68103020401c80450242033c07788b91a62066c20c8011054e0f5c1ea81f9042a08bc175875683f300e469880450242033c07788b90336106400882a706ee0eda040c0450072048406781ff01de22e41bb808100ce074c7bd82a91f6631b4342904a81030fd422584c3213a12343d740398072020434680e503fe07e41dac37710960ece3d582ed892a16620ffc0d3033a34920fdcb13160a2d4458641f99f8a020207ec4cb09922b12077c1cd0586326a040c0ef0072011407e808101ee03d480381f9002e32120fcc03901fa066c69280ef01ea01140c68ecf05da0ee207ec0ef007201140fc8d250b7613dc07e8dad083e129c20c84b303f6004c16280f1183a084411a83b30f821f1207ec0390b7603bc02282a718da08d40e681ff086603cc20d85150a2e03f20fcc0ef0072011406780d3022207e481383b5089e106420d8dad02060a9c63241f9802e073467881f9001e07ec20f8c80876b409c1fa8f3700ce0aa430140ef807201143428e69040203bc6d684210b76114422780cf204e12a41fb83d117f6303c08140ef8d0a0114734803901de06340cd80791a4a10740698451089e122c119cf3720ce019a01cc54f0072020424183b48073011411986850402044c08a8dad084200e479b859105ee088c32587532009164679b83be807308cc342804500721312100c201054e08d21dac11304661a140228e69022a0bdc2de8dad01de063403c8be7076a1074111864a898b108421bc4c3089900e608982330d0a0114734854f07ea10dc01c448386ee3e22200cadf15da328c56742338466153c089854b022a10041dc839d0732040c21bc2c50b2110061bb83cf8a9e3e22119c1130a9e08cc17b83770f8908ce2a781130a960f3c21b87c51e6e30747f182c5020606344e0822b046610021e7c753079d10de2a787c5039a10dc01c854b022601141bb8c1d1fc61d54081818d138208ac1198482886f044c2a784368803152c0eb8113022a011479b84c5089a100400a8103031a0ee2262c54b098a020431d8103058a401231dc2bf2009180e2de8235076a0c3c10845bd810601fc1538235042a0ed22ddc0451a4a1144227819d091616de79b877500cd08ce022823301e6107c20d80f7007230246d644338422020c03f8432846701143c483cf058a0afc1618ecf02060b9c0c6819b077107ee01c8103039a07ec1194591983a3e22250c0a30f8510ce2198015020510de16283cf983a1f121d3c4cb15c9039605180e501460dbe1b78fde86172b0c3018afe852b0764311425387461efa0c4c011001a003c48040a3814606240148ead0e1617d43dd8295079d06267c48de50147028c26d85b70f761efc14e818912460e4c25040a38146094c01487d31d221f2a129c0a31f1109460cd83bc8147028c129825100521f4c4bb90aa84a3028c1298c1f073216ec3de8c6b1dee028c60f85bb07321ef4185871d04a20a44615825318d618ec6138c29076e0c4470b8bd51d8a40ec23289a484a716f466740a384a6028c01487d3086e30ac5f18e9120be40747468f01214a0034008800f1ea20adc48088b9003213243c0879f126e3832133cd09159d05e6291898d1b25028e61583a702f2094c05181df1f0e37b4133884b06ee1eac5ac8273076e212c2c9890306ee416c61587bb1932392c2578e030eaa0bba0bcc7d31d221efc0bc907c874f094c18580a31856077c7c38ded074e0e6c133884b06ee1eac5ac8273076d099e83b8c7d0f3e359c64a82670fae2be453090611606242c788426794b20c7c13343a78b7a16ec43a8f4c861716f42dd8e9112ad099e8058ae9156a2bac5738a591a72242432a4253827e16446f68f87074e3aac1b385bb0b7a0944129887520be382418590a5001a40f47a888d1116a21dc01688b9120223f4264831f00163c4448589111212300c5e18c0b11be304c84c823104cd0e9e09f87d3074e3a44755895790ea3d3470445418a82286429c8a1e863303dc4ab418989b606340c48319177d37561618d02924700344914dcb8172342a6a2c7031a8935be0d7820c9a9b31b40d3821092f31f9463b87e112f2039c1434d4983ae0bba6a2c1f71df125e64008b4d01ce25e269ccac715162b9c2648ccc947f34e4548432b937a2c4c1958af8937b26f451f8a46989b19cc5898af90cda2aa2339c673189a2aaa59bcab5166e2b9a697c0151a5d34f65428a8b151a2f1c54146738cce19ca69cca8313e2) (ReplayFast.packedGroup 6 0x400410a8f7a80fb08dc33f837705de09dc03e43cf8ea617dc2fc83cf183908de45a823704ee075c03ec07d0ddd08de1bb82f701a6212c24a8067055208dc08b83be916b0ddc45a82c5183a0bbc068827700fa019a45acbe306ee22d417b8e1f05e241ac160884b00f212542db8167077e3394153822b00f6088c82a48b59e96212a43bc4e309c201e243aca710afa29ca3c7c191193d01ee2fa801102a63a5a03cc07900f501f624a884a80f701f403d80108de71afc3688d15163916d62ed860115ca15f42658aaf061614dc498904d0d7e34543c745638636158a10bc767042d096e2418ad504b62d4c856446f97da11bc2da84db0ae2058438685f51a52261459f86f28fa72b643358a3a834f069c106442f885e1af201dc0450d16075c73d8cf1200e30b416283f700751f2e2e085bf00211f0e3be8dcc8f2f13447f3477587260e7a394c3010f111c3e2f786dd0e071ea4310849117ed0eae1d580108bd3428c55e436d87da285a053c0a7027e17a2053c36d0f561eb424a82c100263b745ae80671cfa029c78e45e986da1eac3d68495058230fc1368edd00cd09a6160836d05de0bc409f80d3019e17a413480670f5612543d645e985820db47968ed6894f129c5c044e585820db43d587ad175a2fac374816120220744658437d94f227c453a4301972e0ddc42582d106ee2e5c5e082db97d6186c7f842d184320ee43df81671aa508661ce839b1b9e0efc13982aa83133a3c6578e930e0505ee1be87aa812b2a8c3608aa680bb343c55b40418f3a390a01ec6dd0bde388a016c90910ba1dbc0f783231222237c33186310e960c1c181817b0bca18dc0f48c1317e60c0407180e718362d3402081ec803315f42658bca802340f40058e0900220172007c90b0f0900365cf865b09a21dbc62d840d129216cc36d400b8022003c00680190e1e1e243e18f51007a23443be800f001a004400c8dad012a19443818e0d00160024746818911fe1a34343901d11de07bc18d8769038e00b448782191806302c62a8c7b05b9086642188db04321ca477c402d8022003c00688ef007a234400c88b5005a3aa43ba4189807a23443e18f51081a194405189ed09a2003c0068011003217a416881890e3a1bdc2f187bb0b3e0b6a168c0951b5a002438180a313da00f446887c31ea2003c0068011003240f4090891909ca168421d8eab20be0b445d84703801e003400887ca807b0044007800d0e063d6c3cb87890d06407401e8e0d0f9722e47f647978e063d6c008800f001a36b404a8009122d1c0e0078011001a1c0c00c403d855e1f0c7a887810022003c006803d070223bc00c8095014627344f6818909a21e5a3e1c00f0022003400c878b207a1f5448787cf1eb6153447d89190f863a3445c8e0d014627b478f88ab10b600dc1aa87ad0f5612542cc80610d7e373c2be84cb0a9223fc2f48789077e0aac344868311de24c446847c3a07a003c0068011003236b404a87cf00123d6a3cbc79d126d1dd676f838a8e1f3d6c381c7cf207917a6439800f001a004400c8b331c11134e26985e910f51b6e0738b6f0c6e18d43818db48d5f0ee41df8399073a08b4081811e8cdb0afc73d463b896638e457142ed90962e5c67282ec8c072f8c30187cf15fd180e5ee863b0c0619363e78a2c8c77375c306c7cf155d180e29d857d0ece132c61983ed097a13b445388911b761f3c52545438d060afc7a78f5f0a8517f6781864a8bf7075c30f804708a5170e24890110b3116f622c87070d390f36762816d0bf6189c24883cd00ce09ac35d45bb81462b7a2c8c9eb0146282a24ec793000202747828e59093a117a298c5ab0b422a040518a708a2b1f3c5404447888e1c3a27bc243066513562fc8c0518de01f432640a5932202940ee44c3956a2cdc17584ec896f2b1c2648ab4890725d405180fd890603f455844b3955a0fb457e448b87da3172241c0fd19e5021e043810e88eb1e5c3cc8adc88a31da416f444b81c61e042988ca2824703e409144479116304c742443783b2019a219c40908161aba20cc3c308290fd676c8abe87af2adc56c857d15cd0f465a38ae315e215f456042eb980e2a8429f8a1e83ff0c7c157866d185d05562f5887a8227168415f82eb16160f5c58a857f0226410455483d11579044e1758b0b022617f415f84f90aae331c3ab41138c0207fc1eb8b150afe1e4c63382eb057e0be408284d10b4225bc4dd89910172033c55e81550a4a318c1e088a110e2156c2ae83f50ef2044c58b43f598c6229c5b588a1182630646e284d5093605d40758819112a37bc36d845e87af1e2c1eb82eb16160afc2d084f90aae18042a78aa9157a15f44968b030bea1d5c663899101a62cfc5cb43d785d62c2c15f85a120822aa455e857d07a324b458185f50d06150a175c4f905d62f0c119878a85d70bac58b83d10efa2c0c5f18113857e18043c58c150732044c77b8c4313210f4684088af05d62c5c554852d1946036c60a42eb915e1ecc3bc83d105d63b921e8c2bf20822aa4742852d1606328c06d860c85d71de43ce85dd09a218040ff8377157a42043b3852519222aa211ac767192108ce2ab85230a9e2aa455e83ed0ece15f47bc41ff8ca240dc61141f9896e11d20e9c18f024107360ea8baa81df12442cc408180ce2fac62c40398102153c7c483d1039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340439442d199321eec126c191024104c66ad856e822f2bb405d8763162a1d9c57c876b14c21d74589824d022e2b7c2d082d117ba2b3a08bc59f014e028c0148fab0bda19ec68184db1baa04c423482c516722d6408b86c90ae10b461bb8c2b15be169458b884b1a020b445cb424d81761d8c58a876b14c21d7458980a715261d9c57c87370e620cfc513853b083a194433d86870d122c0c522830117722c5c74c8b0b0f16035453d81ef07120c843ed88630499107605d875d0f122c4a19fc0bb0ed629843ae8b130ec62c540538a9313fe25bc3b38af90e6e1cd43988733067e2ee45ee8ba115be2c2c6c98acf155215f46808789148a194433d8b031f4a0a945a588af11661c1c43c88df1cb2156c31a8133026a116c60643f38f52365c3d5434980c216620edc5f303b50b6616182c500f10a5639a87330d8e08fc34f42818f561eb45f5861b202107b62e187ae8177341405d41e9889a113c84e85550952303a0b9c2c3058a01e415f819d01a60bdc30d8cbb1eca10742a88e2481a30b1406882f482631ba414a40bb957a346455f891901da02ec6fe8abe81db028c7e182ed174902ee55f891900522ae45598951156a02ec67e8ac30f1615242a7834901bb0e644ac40bb957e2ae40148ab312a22af448c85e9156a36dc54d8a370cbe2aec4a989e3133e1cc43c4878b0d26148c30080ed19562d4479c81e90af2102c20481e5194a2f7406a8a1914a600fc19380bb10fa037409880db0012233a098c327021a042c0ca828081bb207441088e711223ad41f940bb8e721cdc4008b4d032a037405d8131021a1ff440d40ed957e254455c802915662af448c85e9156a36dc3c486930c021e2c2918a9b146e197c55d895313c6267c39a873111b62384471886d11ce208c44988330fe2219c75a8e850faa2ac45ee8a19007e36ec5bb826107e60f0c43e88831102205c3b6832712ea05cc076810b021a02ec16c8195181a0872076c2f912a6278c39c873301b603b45fe8a85066a0d641ab805282e707b40b987e692eb28dc55c89e3133e1ce43988a6d19662d7c07081ed100125663df87bd2036255e25a8120869328641a48a3692a334047e18ba5005224641764437886e0bba1a4cca514da0c845368a190e721cc45588349126a112a48cc91910a1058e0b1894587720efc14782aa9233246413a8ba51cce3aec5ae8945123209d45d28ebb1cce2d740b3816b0f561b944dc8ef5077d25260b590a1137125160b582f684eb17bc36e8bad0f5205b40338275079a38c2491c683211924664288919174a248c49ec6e30f522d94248803c92471a24387491990a21b8c5cb42cf859e01e2066c10d021e026c06640b588d6192c6c58feb0169245e00b80131c9e1904311490f95e601dc557890f06ce2a641bb8a6705621dac6158d7915ca1684292857d09f2132c6808dfd19d22c2474288af178621e402084ed0ab62c441ef84550079243e6158ae50b4213e45d68077155e34045258dfd161219942b74903856e3a0c6ac490189be137403c48ff8afa2b9247ec5230f0d23ee27c8ce90ade14041258ba891df132c468cad711732b7c3ea8ae2916b1dfc6a2485799f201223d3caa919a62be23c7cb6710ad1c366638fa88c9b33943d5461d94b22b1c50f8c9316a625422eacc110f7e39042e080108b6b178c157879d0155110e56f8a7b16062c2c157877f127901f609f859706ce345424a8ba7072601f4572836395ae096e3e78ade80fb04fc2cb80a71a262f8c68a849506ce2e9c1c18393071a3efc1b186bf099601f45798aed1cea296453986ff055e1dac12d87b7125624a441780410bb62bac5d68ae684b7132c2bd8d5b19f22f7455082eb1a0224c4573407d827e165c0538d1317c6345424a8367174e0e4c1c68fbf06c6096c2d28d5b1502299c67c82af0ed616d4680807c84b7344c221853b020a04fc2bd8597014e2f8c68a849506ce2e9c1c18393071a3efc1b185d5125618745408a67055e1dac12d8cf90b6a340457f461d89963efc3cc870d0f6e1f3c7e085db1bf629ec306c2af015517564528f1f1f75110e09f85971a2a12541b38ba70726110c3268a268887344c265813f0af6165c5f18d15092a0d9c5d3838307260e347df836320822f746c98d5b088624ac2ea860d1166237c30e892d0e1a3d044fa8b168e1b1e643db8d11175a092a30ec945155d183627e8e850c1a3e922eacbd915a9110e2658fbf014e04fc45884430baa187452882a514a918762658d15055e1dac41787990f3a16d47a045d58bb6178c4cb8bad1bb63a14553436392362ba212acf2b04a90d361a6836302c2019a2dbc52b1caa371206ac54d00b219ec15f856d1da6187428680d48b3741140cf458f8ec6132c29f894d09da163c06280bd12b115062f28daa88c30e741cd8010885f150423043cf802208340d442a98bda19f411bc5730b3508a62fa870b085e273210ac5f501061c34776407d95fe2b9c2d28ad880f70ddc45a807d0dc62cfc372819d01a63ddc17b906b05820b1403c83bf07720a9c11582290baa01ea08bcf650c8e41b43d341119eca193c3c7821480fb22d41e78377022e01f415f82031e9e3d547f18b9b02220844639411786ee028c42584950b3205ac70f8ce480fb22d41bb82370cfe339403e82c1109612542db806705520efc1db81170336) (ReplayFast.packedGroup 6 0x28f43eb8a448177179c43d81a30c69018e1b68a18800f0344003875901761d743b58a6306ee069c0ef81170dce018c31387530501018e00381df0eb2045c373806301a202ec3ae876b14c60ddc0d38fe101de07b208bc0bb0eba001c3b58a6303d20b1416187550ea60a54068800703be045c30c87590dd22fac05d875d0ed6298c1bb816702d6403419d8b1b05d241f462242e980f2351c83687ba83d302ec3ae876b000e298c0d3875903be045c1748bea822f001c3ac80bb0eba1dac5cb8a6281a3001c3ac80bb0eba1dac53183770f5602ec3ae8117000e077c3ac876b14c62bbc0d381e906ee2fac06889050c4a0fdc03c82c305d3404414ac00701761d743b58a6310961d620f4cdeb161a0ddc55582e9097a14dc14a86bf0dce2fac068890500f218941e583df1f6607a41818a4683d30ddc7f8804903d10c0e53e82130cee0b9c58286f71efe23842b2889311e636ec3978a29053e34aa173c5fd0c8d0a5631186290be230ec3d741e986ee2e6c17790070ea601ec31140ef97d61d4c31380ef0f5d069e00380bb0eba1dac531875903be0d7c14a81e90bda075c1bb8e9110961eac7a481a717d6186c235816720fa0eea0f4c0070eb202ec3ae876b14c62e5c05d875d0ed6001c53182bf052a2bbc1af80a315c20b9c56885a1163e0ecc1fa8303152a26fc4b98a030eb2077c08b87370e6a1afc36e86e717d62c347338f3b1af6155446181e9155612f42eb819307322ffa0f4c1d7008e187c30d85ed03d217ec210909c852b001c05d875d15de0d7c0518ae105ce2b442d08b1f07661d643b58a6303be075c52381170e6a2c1414a865f16960afc5558469083a2fac30b861b0c3e3cec5ef80470aaa1292234c0bb0eba001c3b58a6306ee1d6220ec0070f561d62173c00703be02ec3ae876b14c607440eb890105ce0a545ef861312090a5605d875d000e1dac53181df03ae291c08b8b050cbe0ecc1af80a307ea2b843ac8303152a2bbc4df897314061cdc39a873314fa22b446d887911ce0ddc5dc87ab161a1afc5f582951d6a16f434f814b0ff6090c62385a7165d0b9e00381df01761d743b58a6303a224043ac81d7190e335c16280791eca0b9c65d43b3800e077c05d875d0ed6298c0e881170dea0ecc58686f7160a17b420e84691e621214568890108523dca242c0bb000e1d7457786f503be0d7c08b83b3161a1bdc582841d0ed6298c0eb8469034e3b045558537097a17b4324865103a23cc420286fd0df6028c1fa8ae106062a5452389bf0e6e1cc439985a109fa22bc45988b110f2224446385810aba10fc2eb8133007e01c2234c35f073231a41af441d81761d74003811707662c3437b8b051d220d7a1d9c0070eb202ec3ae876b14c62ee40ef435f800e02ec3ae8aef022e1f3c58d433b822e001c05d875d13610c0e00381df01761d743b58a6309ca1d6213ac6510cbe18a40eb8a4681db01cc20e40d387661eb204bc37f0c99001e05d8767000e025c5518ba51f86065c07680d315fd065e1bb8d77172e2d74372894881a7001c05d87670fda045a04bc00701761d9c08b88cb000e3f0c5d28377012e10d4076878b0f122d742a98f3b01a606741ba82c50d5d025e003811701761d9c04b88ca831332bc6608cb50021025e0038ba5031203b2003c0bb0ed6001c7fd8275012e028c52b833b14220c0c52c8d010eea28bc1078a4f08d212141af8197149a307c3c583990b8216fc287831718d61ef2242cebd04e911a62ea8c111d0d065e01f81170cee12f419080bb0ed6297c4a189d3131e1ce439a873114ba27547bf8b7711b62384471840b11ce208c44988671d6a0a546dd8b5f09d63e0408781970ff50cee5ee82748607001c05d876b0a76296213ac0071ff6340410780bb0ed6001c52c830304ea1e2204bc0bb0ed6001c04b430394aa35942d580a314cd09d605d876b000e295413a8a110a561cdc39a867b0d0e314a16dc0e30642323449a8d8c84eb001c05d876b04ea3404517427581761dac003811714b235a405d876b000e2e847fd8d9314b2084c39b8735014635943c4867b14ba38ac107c93d04e906c60d8870c812f299c05d876b19a2045a003c0770f12001c05d8763155a045c328867b0d122c1c52482db1456025c772878b15e2035425e848503de083c7bf8189161d083e190803f0a7e1ce439888e111c6208c44987f110ce36ec10f830309d60a7c1c18d87021d025e05d80070ec62ab416d8a2b0d12292433d8b070e721cd45698097090a0afc19d80591da6083c08080b10ead0b6e05d8763000e19ec3448a49160e194455687350e622f745698527081a0b6c45988df177618d42828dbd03ca121419fc3991ded0b6e05d876300522b8c58387c315e1001e16d878917ba001a174c0170be62ef2003c2e90be60b0c0e8828106fe2fac003862685d30ba43088b9685d30b6c4808757058a01e416282e7067e0ba47a587ac867f0bdc19f837f17d61ea2173c61b05ce1eaa19fc2f71cce3b141fc862685b70b6c15f83770f123f8c3c58d0105de19ec34381d1211e154a16dc33f06ee1e2416d87aa867f11a467a833f0f66029c39b87310e6630ac5dc8d5b095216e450f8a7315160e245d48c8c89531f3c08b4469867e045c227c7cf158d0cfe19f8ad50f12340433d8300867f37f419f441d998e322219fc0bb121e)) (q (ReplayFast.packedGroup 6 0x3c6131815300520da43a9821901e20d4a1b4c757014604ec3d68bd506f62d9481d426382a62f740148be304c50a5e58b80070ad60a5a131c0a319d6054c0f6813b000e05346158c2718461afc3d6884b06aa2cac1d282630676120c12a433b8f9e12dc19b42639846298455e8aa915f229ec52283ed04c50cde3e78a5915ce28f449b8aea852f2bfc1858f8483db371c014415382a6138c01480a3027630ac6138be30d7e33943d6884b19c6011c1aa8bd516ca124c24785771c3240ec0938dc10eae17641a98b2b052e260419d81ed19fa421452c8ae71542158c539429786a6167c5f1833719d62f8c2ca8c2306a62cac003814d052e0e921a9c8f90f110a5e5f182970f110cde22485c6852f17640a686510d0218f418a8007052e02a444c838913b221bc436830d0fe624a423387b70c0e071c45f4297800e20bc43789d906d229d20a9c029014604ec0a982191856309c672903b1a0609e63c4868104b7154c3c542559622299c58b8aff126e292a10cc5f70bf201e20a9c15303f3028c64541538052028c24481530cf61bbc13c87ac82a7054c4c484d503f1054e257871f20f201fc6378152829b0534051813f1fb10536181814d02e2073e6a08619161d05c65ba8d150726125412a40ad858e0e8c12987bd096a406c38e8f17052e23741a98371015a05120a6c47516221e745724123945e218452f407580c624043aa80750972012a03ac54d09be048a031c4df09ba131c3a88063143e2ad45508a59029a2ba42858a3d075e2b9c33d8b851c9e01d4325414d920213740318aed0c2e08645798777156a0bac52c8a1f018e39b40038755098e3b940a681cf0bf62bac30985e30f1614345fe8315151607946be88db16a1053655a8007166e2b9c27985db1142317441686bf1a2a40a2031c219000e24040d084db09ba131c3a88c071f76018c5618ae5145a2abc4bd89c714162c5c2b78f1f1142229c4358b6b11223b940a68b090c2e05c40e78aff13e224c45e38f3f0da62c4435f86f308121eac1f98a99069a0d545b28d791a5a0cdc35d41718432018c58b84c709b63eec0a68b091dca2b0c5728a2d1e3e22ac42d88251142031c2b78a0b138e25ec5578c07000e292c4018327007e30942fd90570216173c58886150a561eac06d85e317fa1afc6bd8a98829b2f8c6fe880280c733ec26d825b098e240410c8fbb180e06843cc857d0b4a018c3248ee50f9e17ec554896f137627fc5138a451616031c78f8327007e22844558871104a216c2ad855d184a042c22d8457029a027c3f181c3169e20ac0b846498f9e0ffa031c57d0f32301c26e8901098e073c0318bd10a163b943e78aa915f22c0c2ed89310eee11a435f8d151525142e4808b7d0a1625020e7c689039d18961578bca86db2bcc5618ae5145a0db45404063980e001c50284ed00c62882144cadf1552289c5308a930a7e0a2230fcadf0f3a2c2a30cc79d15c5185e328865d203236c40e78aa289cb1394575461394e628f45758d5115d918463888713002114267de842b18ad0df65738aeb0d822bb210cc1df043214243c5436d855e0062140ca1d15b62acc54f8a5714e21fa451d42198c26301c308800709b61d443df8eab073a0e6c5958011195e0a0453d8a7714da29c45098a4d14d612f43ea865d018e3c7c53f88a711562dac448885b06fa340451883271b76280417083df06aa06ec10c8626850318443df839d0736004465787bb1d560e0c37a8613180e136c263828114462b6c5818ab916022a9452e84a9151e0c7414488a711562c1c5b5885b13e200dc57a83551a021eac10cc2190f590a061818b2b000e1dfc30b82131a0232541b68789105e20b446d88f10ca223a446688a110a618c425281f709ca0a0430c8adf15b22acc4f88a9e850329841408a5a8c33001c30c8abd156e254c4f1805d20e628642b38a0d08ae0c7439780c3054118662be8f1f0f4e28844f88a1689cb139455d46178efe001c59a85fd0c2e178c5218a2515ba297c1938f1f19862d7a30bc77f10f620b446d88a1115a410c5078f1f1475184e308800709b6131c5748ad714b229cc73a82af0c261f2c74786ed15d62bb44308a3c8c27184453982af0efe136c56b8e75000e131c3df8eab08c22a2c6578aed15d6178c43087ef147a233468085028c231e2c2848c1e8adf23fc561452b92363efc003856f08ea1f3c5138abd161629842958a7a8c1b28946918a228bfb001c55e8a3715762ae44308a6c8bf734042e1cbb9041d16d668085ef0dba18846f58b910d92029c71041cf8be6073a2b7c0071f7e2a045618ae5145a0ba45888a670afa16d2295c5e30c19141647a880e89d71a24846885716ad13965128add1e3e297a254ca2315b62ba47b68a5c894b2a245428a151e3e293a242c77111450b1615f82c51eca0b9a235c4591e4911a63b482b11061108600880f5072e35ca20eca9f09962a6a1d9ca19099628721d3ca6f09a229c21b6cc95060621ea1b4ca4d146229b450983af14d50d7e2be904c816f02dc03c434d95320ac4533434b86d2299a19dcaf31c0a2b0a181cb8315221e8456e42e9874e2b0a14ac34b0aa50a0652889f114a507b65228a3d0f9e292c0efce911822077c2ea41e98f7e077e1ce8010834f0afc1898bff0302166a0d1c4951d8a0d3208bcc1f19ba03be4ab87bc81a3) (ReplayFast.packedGroup 6 0x337c716848104d2039c27c8fb704623dd40d78f89086a04144ff89bb12de01c413684bf0bae231c46487eb0f0a069453080cb0072204452288850cc6105a0d2cb130ede14bc56f85a10afa337c716826901ce08c47ba82f913fe26ec4b782af02ee18ac20b8887111221fc3fd87dd0fce0fc40e4823b03e2313c0d241778ca205dc591426d91362274442826d100101c60cc8071106a20dc442826d969a204c43f87fb082e0ae42f381f50476032c1f881c90caa203448a426989f22cc420080a3162d098e3a9831503663b4a06bc0d71a1507861478f48835f01d45898323063e291401c8a60825701d427c855080eb041403a90810f16148c2a68acf155200a456f8aed0b422af4581857d125a2be4680812a82ef3664221412b955200a456f85a1157a2c0c2be892d15f204ac11981ae825729145819019157a2aa4003802915be15f420687c3115e2f0c66f83e907c222c446388b311be21e43be85a11832132c4ff89bb12de39642ad80bb029e02745a687e1106a225c13181e108be05dc0ba81330d3204ac54988fb0dea3bf2131c06f0976095e0cc85d68467053439d820e83c321e42658e590ab602ec04e87e1181a225c40286370e12117a0d7cb150f2616ec6a541138aba156c0a783c5168901d603a8ee5035e37f457c8bdd159e2bb40f0811315be3ba407841e19b8e37f45f18c23148a2f7403a8fab15da2be45548abd07da2b3c2938fb7000e2c5c024862b137625bc53081c703c22a4c3cd82b102221a646bb8de50af62b7c63088d31142229c2ef85e1182621c45b585011c52156c72c809f08f906be53d8075162e3e745ee80750f163eac5768be3148a148c3c486510fb23edc55e80071bfa2c5c0248acf03c22a4c3cd81ae83c32be455483ed1a2a2dd4134813f0d7e15ec5308adf0f4e2f346dc41af95f22aa41f68a93056e0e2408885f51aee37942bd8adf0f4e22844928c1310e21edc27e855b0dea101422a8f350c9d044658580f10bba0d7c56f407597ba2b3c0518adf09a2044458a8be31b8e2aa474887751bfa1e243c58007157a05e45498ef315da2be41f685a10afa08cc4508c1310e2156c22a81dd04ce29ec27e82b7080a41340d7807483bb0e643de86410e2a3d9c81a415b855e071c6f041118f162af45ee8acf15da14940518adf0b421e8c38c8dfd18ea001c08882670f2613442a782331552228445383ed182621c45b584fd0ab6101422a81af16163e2c0ad41af8bea1c2c74789cd0d7a191c0d7805e82b72f5c69d411181462b7c3d18dfd000e2af457c80d916163e2c2ee8aed0f16153c55481b9148a1a0c59240f381e62f9a03ac5dd161501263b78b13162e1ddc3bc877b16062b3c53d804900b303e402c875517f2240202cc54d1b5e2c9c2158075032201643a9836480eb1c6c12b40598a9a2c9c2158daf03220d945bd82c905960442024cb170ef629ec3bc8acf0eee2c0c0f0876f162601d402c8063009217b433d8f53072e192c11b826280b32c5c3bd8a7b0ef22b3c3bb8b030ede2c4c2a180590ea217b40ad878880b32c5c3bd8a7b00ea0e5c3bc8acf0eee2c0c7a9876f16262af40f08aa9144e14fc0ee867b00b2192c11b890104c70c3c6ee41dd8ede2c4c58b8779159e1ddc581877b14f6150c15f8abd03c22aa439f873d0e622be46118c1706ee3b9203acb170ef629ec3bc8acf0eee2c0c3b78b1300ea0afc2a18ef70e3608246fe81dc80eb2c5c3bc8acf0ede2c4c5768263157a07845548a270a7e1dec53d877716061d0439f873114c2018c02480c700ea17b45f4867b148a2cb4325803f064e369c10583df09e622ac412885b0216280406d852111462ff42da86a284c72c5c3bd8a7b0eee2c0c3b78b1304c609b43c686431ded09b61318b1704da01263b78b13162e1de456781e100c6298455e877b14f61ddc581873f00920ffa136c77716061dbc5d78b1284c72c5c3bb8b030ef22b3c3bd8a7b0a22339c38d8f6484af3d9428b8ce684ab064412b41e183c22c0c3be8acf0ede3af458941e18ede1f6458941b98afa0fb43388c4a80eb2af458b8075144e1e24063853b0ca21a0c3468689160600a45548af90bb61ddc56f83ed0f323c7c2658bd118ba11a435f8a931a2a3b9203ad041157a06e456f84cb0afa2c5c3cc854d1a662be416980070f4e22845e889231606176c3bb882d08d20ab41578a9314f6369403a8b271b5e0e842e241b98a9a34cc01481e1037211bc14c8010849f153c5138f1f15790866539853114dd078626d854d01ee34d2024c68319f2258402489c5188209bc0f041ed81463b920dcc0a301e23b920adc2bf12c207743ab863d1df503d616182c481e303d4078859316b2309c5ea82730275054e19b825482770efc1db81831b9d03d6078859316b215ec01480a3027607b46158c2717ba1e243c58bd5080609b413b827317c619441df83b7023204540cd8f1301ea054c3aa815b03720eb4800909f1a6e25f20dcc755072a386c164842700f1054e051875709c2138c03c82190372082480040f5829a364c07a85d90ea60d4c5958ceb06762af45768aa915f229145678a6107da3f1a07acac316222c5c2418aaf069a2bfc4f88297179a1dca078c0f102a607b41318bdd0052028c09d87510eaa1384271807904120c5418880f504320d140d48c290ae90866216824f1331))) (q (q (ReplayFast.packedGroup 6 0x120637a86810d0e092c64a848104762c2c58b8c6701462b7c576848914f63bf408d878b0a46152483a84830b422152244c4810d02092c207c40f162d1206340847f88e21f541a04471960e2c5437b8b0e81eb03c47ee40b38bea340c16c80f508e210a4059822e801f1dbc3318041001d11f61bb81e105dd0aa637a872b1aea193a049c0650dce024a07bcddf0a9603dc1548518868b218c1a2447595be08ec78f8a6088bb2b3483a85a887970b0c38643818bb60fb45e98468840f11745088321149902d605a8475010601fc103859d07020f2c6d344759b2a02d21b9c3b9077a0dcc155446f8b0a163a233c5e30f2d0c3e3bf82af17e200da15ccc5700f20c3c2fb864e846f031c043415585720552079c4670a3a146407b80f3046d119e3a88b291201112621480fa854b413441883ed1066083e6c18996830f3d6416540158ab61a6c43d4013802a061c0094015a066061c00a418d88c21f2c3df411b950a046c3c48681150619ec54683ed1526001c107818d20722a5c0a28a89099613b44538b6b112228fc5458d3d0f9e101454c80d7001609a4756824d895a09320c6c78902361a0454182a51509040615f820906222e640c68100841f2a14545857d1f2a0514544411b823601dc549811b08922a2c107825a88932a0c54587cf1532002c5488a8f150a1f5454b802915121f3c54c811b041e285429b857d0996001c6808a33007e1ca452784a5064e031c45088ab010e2e3c41281931efe042c53480db0732002468e86a8881f1bd46ab411b82362e1a147c82d114213c208dc11b051e00a42078a9115162a4c54682ed149e420425288a716d626b48508a32881f2a141478a8b081e293c00582691d1e2a1c683859f0892420450a4449951e1df45428029151215f46498df7114229a460983992142328c06d8d72881f065c147c02915122a145468a8f15062a4c207828f150a132c49886c115222a2c213800b150d109e2be8084881f2a0c152c5371515083e5478a93150a00a454487cf15321e246808bdd174219445438a830efa168415288b30faa237c54b8ffd0e52083a1e9c1c107a62822181c40f0605047654b811d014626a20e2c6690daa07146ec406f89961e4c2ae855b093a04dc037845e883f0e641db441787da2d8a207c0a31fb1100e15a80c105c10f4e3a287490e9a139a1e3c6a10d4a1bf437d8720878b0adc3f087dd100a3e0427b4087810e13c21dacaf1097a2c521d6c78112f10e9670990968227007c08943a381d21b6a006c5330019056e3b4815a815b028c05643a18f3e15a2055c76b01550e563c085c886e3001c83d422389f2088a1b7c007098506e63b381b884eb196c13a43698efa1d0a1b2c2d9120d0d7e6808f8881af1c2c06b43538bc616f21a2c77f16bd0d0e3b38cd284631e04118433b89ba34ba0bcc179163d0b8e3b582e2866f194c79f42eb857e3cea167c65311690b363bf909285970afc6d242c98e160d0a162c0a31afd05166f280f081f70b240a2407981f601e2067c0cf00f105161658078816302c403c4015802a05120a4c0150291004e00981448533004c0a440ff802603fa080c01302010a5e20f854b0a3d0a3e2be8a8a84ef16cc07489e884df2b8c57885a115a5040e680810284db1f5456f423b80ea289a0f8c4a91571040e0f881030f1505a660382eb15690596565865f1471040e081800b9d1e09a465785c10015040e03b81650dc2398c36f85ef02063a3c155823a8207154c747819d04d20aac4a283bd02d20e7414a80110206004c4fc42699d1e1eec3df8711073a002a11dceab1dfa3cac6df895682cb1b8436f86dd1d1e0e64155816484531f5455042239f1a40b4815850118b6038c50b41e1877e07841dc41f18dba3b920d7c3df1cbd047608e8c01152d069616682ce82ef0e341b38b750f5605ce24a83b9076e059c1398066825713e42d085bb1f55045e3b7866f0eb6381a06bc5f5130a08a203dc37700f61eaa038c4f900ea2c4c0958f8906de01c453d8399183e045c3de84b502420afc16581d30336088c1de837906f6035c4ce4071957a01d4589836f01462b7c2be85a11f1213e47db80070a5e1dbc08289bb12de05cc1348f75046201c40738497173e126c24c840f16063a44008819b1e7a0e743858bff1616187c530855b055e22f443c882f114a23142f58db31682175a0b9c12b035e0be455e807516260dbc0518adf0afa16847c484f91f6e001c21a852f0ede26ec4b788af10662f0c43c891319be1e14328817314c20abc4f281771d220694585861f13fa156c41884570bd617746c041a58e163cf41e94071825606bc17c8abd00ea2c4c1b780a315be15f42d08f8909f23edc00384350a5e1dbc1348f7501ce101403888a117862f4448587850ca205cc53082af02ee18ac5c6887115be25bc585861f0ab620b42f583c682e7028c03a8b1300720ddc42587ab019629142cc866300c20dd458181731eed032e707884a80e301d47c48b1306de028c55e8071029642641da8a6080e301d4589876f0a5e0dbc0518adf0b4204ac55e80070afa337c716826901ce13e47db82311eea3e2421a8105137625bc038847707de11fc23c8bd515f22eb430f855b117a21e446285d7033220d44428b4d082e0ae42f3882e80e301d4589876f0a5e0dbc0518adf0b4204ac55e80070afa) (ReplayFast.packedGroup 6 0x24c2125caf30ade0ba45728aff0bba2c5c3608a4b03722abc3408b090496299c84081a68497292c57f8af318aa23545e88a050437420451641318ca22bcc0038b17029a19ec344868716123b940148a4b155e0ba42b78131097a14dc10d8a6701222f74516803f064e281406388a71156021c448882510b6064c220810b20ae07844a283df01b61ba413186268437194433d8687005204c4174868914963b94584800716222c5c0a680a702364024540868901aa1e2a080c53f0201078e71488af178631820a9c7bb04aa1ef20a0c90f1dc9044625887ba8203031c24540c58f663e7a02fc789002b005402f40bd871a25b200ac015020203c405e84cb072102f656f86f915b9017e00a8391017a017c0a980c502222892062c015072202f402f81010f66086c45f874b049619ec0a0868103c619440a686f9047614fc062421b817a017c15883090235044600a87b3049619ec0a08681154e1a0c521874b017a0404328814d0a7e0ebc45f80c586ee08d205ec7b50029017e00a8391000e1ecc125867b02821a04341810101e2053402f88bf02a6044458589b712d627ec56e8a43154e28941f6853f0436300c5e1887b038a13cc2ef85e1017a1f8427680c50b061f9210dc01504961a0c5218681154e054c512803f0a7e1ecc33d814107da04040788add1616194437a814d10862234220843d0e561c942028e730bb22f8415481e50642086c53c81bb06bb0ddc5cd4111802a0e4400387b3049619ec0a086810d0604040788651029a1be42ee896f13fe08ec56f8a45155221ec739853f007e0fb444686cd0d96044482684c10b0e227a0a9c01500ea1ecc3e785b880bf00541c8824b0cf61a0434182d300be0054125867b0d061ecc0a6815286130054125867b020208a60788d1506ce055e67280d280bf01d41ff401580be0d941848acb020203c456d84d1054629dc1148ae916021bd479e87bb0242125c7c687bd0706167c328814d02e211c408d89d51656055c45788b3116e21e446f886716d2288c8408579000e15f400a415781e22b6c2688b0316021bf44d989f712ce05342258a232102055c6c8800706ba328c1188e350afa039c4008b2f0fba17ac3f7882f209a22846ce83e91b66366a184c36500be0a8c08086f504521ef41c187bb0b3e03c423889d507ae0c241a086f710ca2b3453c8833074511c607883011a020bb21d1c0f115ba13446ae844b154e420451243098452040402f817102360a8c37b8a79056e0d9456680f115ba13444fd896b136e0d0437a8f3d0f76048424b8f8d0f7a0e0c2cf8651029a2da4512908102ae3644003840d1d0a30841b488b30c5a237c1d1830887af08ec56f8aed07ae2b3a1b2c6f504521ef43dd839b0f950d762f48ab882af0d74554405f8dea08a43dd83650d0219ec34182a302021bd411487bd070603c4328814d02ae025402f840f84762b7c5768acf14c20f5e53d8e9b089502565548a9f154e28d45518a9d012a29ac52884d108e1055e07882ec80bf040433d80f105da194408082a30d0619ec340840f01e2053402f8add14762b645388a570d8217743c0848302b5017e0a68651020203c415186830cf61a04207847d00be29e448f8a3114ea17740dc8a6c80bf194408082290dea1ef479e87bb0b3e0a8c341867b0d0204840418497081e13440a680f108fa14b425883830f0211fc57b89f3135e258c46c8a5b0dfa017c0b8811b000e0f5c55b87ef106220bc6ce904d114220cc0ab835707d208c409c405f8dea017a23fc651020208a437a8f3d0f760a8c341867b0d0204840418497081e13440a680f108fa12c423f8a4314be120402fc5d900be12266638f4289031e04328814d0e46056a23fc78109a214b437a87bb0b3e1bf436085dd08fe24fc4e7898b145e1da41578831105a39c441988cd07c608c42808607100a039c49c447f8bba1b043c084d10372056c529447d95ae28f45758ae714e6296426886c108e317743c0815a881f03c454e8acd14722b146e98ac9158e1b040dc8ab085471bd46ab8228834f0afc0d3847d072e166a114cb11162e103c33d81410bba1b043408aaf0d06292c08080f115ca16e40dc8ac282030a8c080867b0dd607e2080ccff054619ec7c58683090204045718afd190629245568af103722b02080c2a30d0604043598a4482030a8c33d81010bba31d2080c481020208a455441019dca0a8c33d8f8b09020534080823b0faa2b9c3b083d1156a2cdc28188ef11aa2f4443984ec82031bd433d847102021f5456b41018cf621cc7c78efd023619ec34187d515ce1eec23f8a5902022b1c1b2ce910f9504062cf810509f213441ca8a73182a04041b2447f864e2652238caf915be2bb40dc8abc86cb063c7668364881f185458442a388fe0a8a1aecaa50dee2a9a151c24b081e29ec581877f09022aa41258b1701462b7c58585e30ca21bd40a68efd02360adc1518a450d123e2c57c8e7315790a8e37a824b162e3bf408d82b716061dfc0518adf1616178c3838709155208ec4dd8471029a00fc0f78321000e0a8c36785e90996240c41683871082379c10f42a395521bd41258b171dfa046c5858b030bc608ec19081ef007e1dfc576847101462b7c2bf87070e1227fc4dd814d0546132c55e42a3856e240c417882d070e248442088010f4a087c427835d0545)) (q (ReplayFast.packedGroup 6 0xe8c64d8a0681b31d6c33787848027057c009409193fe024405ec0ed1405024604887888163041c50140918122036450140918282042404885f504260cb419183291396275c4e983771fc60dd415f82ef167e337468f80b1017a18fc78740d98282084c4ff820913a627bc2fa87cf1dd2282c134800b1d1e1c2c06c8f3d07960f3a104c9ff13de042418d89d701b207963e7800482830edc50341098212041c501868113be27bc29b89e28213041c501868113be013c028806900d601b40268091027219441098109028232da084c10714061a044ef804f00a201a4035806d009a024409c8651011a022408481e50282087a084c10714061a044ef804f00a201a4035806d009a024409c8651021205064248893028104260838a030d02013c028806900d601b40268091027219441108209041606ec08482f484171a044ef89ff0ca2082c44683a3140e08563d587ad0d7e278c2bd841684170b643aa89df0bea02240478e5b087e0f7c202864f139a0f7400286ab0f8e1eac503420993fe0ddc1d18a068213277c2fa81090283396c1f689e2821302e44468bc3000e278c1f6885909e5041e4ff80ed8fae27ba048c0910cfa277c33d8a030ca203b44e983290212277c0838a0281db024433d8a030cfa277c32880ed020e0422076c67b14060cb407689ca8213280c0468089011e04244888bf31122087c110844103ca06ec1ef89cd12ca1f12076c0910cf6280c19189d7057e0dac66e80bd0c82082410580b100220bcc17881d906c23cdc12c84630d7102f62fa864f1e8a0c52058c5f50c82082410580cf002211b435a40918cfa277c33d8a030ca217d42028643017a05044e980ed080a092404883d5064602c417289d6817b190c31f84050cfa277c33d8a030ca217d40a089d301da02f42028089011e0b6415f842913ae279c1918533087e2edc08440ed94060b0c0764141880a050450140ed8ca203b44e981418652041c044808f087e2edc5ca40ed8ca2022404781d1020e10fc448891102120cb4191836b1396275c62480ec8213001c3c241078a7a278a05ec75712020f5421684ab130a0852048c089011e32b4124890113c6279c2948679176e10fa002c78b017a428456180050a9a2b540a080050a9a2bfc56a8aaf15862bcc05e8b171dca05145f18ae5084e2c22002caaf1586001c2918af3017a25ec4e38a0b145a3b94680814515fe0c2c57282e90ade2c5c048856b17c60d0c25e86991aee2c2445088a71156229403e85db12622de4204840b10e2224442d8a9911a61afc36986d5088235e45cb87ab14ce0d341aa80c703820b7c6968109020e1ff42af880700090db62ed8ac8818b0a0c13680c5123a2f0c3ca835b0eca1e8c16983d10f4a382c63a86d104950316062826d8f4607b2062c0c504ab09b456b424f8ae60952062c7a307a237f43c58f9f07fe0db40628749123a0d6c3ca87650f4a0edc43c8bc305a6317c2f185e70bca12045768b0b00ea093c0058aed08fe04ac1d844818f2a1b6436b87d5129626ac4af82691a5a167c2ae447f9e422b3a062c48b07fe24741ad87950eca1e9435f80c50f163e7c1b68c0b05620b4c23f83cd172606ec31186870902002c1348f8d0b3e21ec1d884d11e41122e48e835b0f2a1d943d2836d056217642f685ef0903407c62f877f10f6132c705447f8a9a120c7c6887a87ff1e8c1af436d818a0db41ad82b107fe302c3b287a31a0237f462f87d515ae28f423f8bdd143e2804428447f87322b1c268877d12aa2bac1348cc108eb1ef4354871103a50ffe5e182d315da11d470542ab87760aac4ce808300fe12821e6c2d3040e28c418e8a0e876f27fc1d1c7d513dd01ce15f807312d236921c8c0a3028a3b921b6cd0101790d9620a849b093e156a1a5c6dd175a1c3c4b287a9079a1a2c61d413d8ea60ab409e43098a8e1ea2154c0fb0ead098e03b87890d0200a4772809786ee065c04b80d2849711d4576421b94922c545328b0f1aa229fa0dcc5ef0c4618844c183fb07ee06e20bbc167128904c65228a2714f60b6c56740bd817a04c434380910e1e3b92098cee5049600a45258aff0262299c0e380bd043605dc840836c82ef292c05e813114ce086c125802905d22bcc2b78ac315fe42041a581770699086e193821a84971f6405e4131817a2c5c04881970261029664780a4817b092c12d824b017a33ac0258ac315e62abc56a852d162e024477284bd121e05146bb8aff15ca356c2b7808506862c244508bc30bea304c4628dc50bae036c0c98edb02d616645ae8b3f00ca121c1b3837712ba3c1a05ec24b09062b0c17c810515e62abc56a852d149625ec4e38b171dca19dc25e890f028a1e2457f830b15ca356c2b78693068602f445088a71786046c6098871112223146bc85811cb22f1c2eb8133121a04d420381991b8a20d439e8b4d037e3ae2125cbdd155e2bcc5258a2d0a8a2b0c7728145162e0244572856f0b8619dc25e8aff06160d0c5e28dba82a331440a841b98d6e1aec25784728307184c574416582ca3b1a098cf99163902460488ac281eb0ddc1db83bf030637440cf40918f1203d4588813115fe177458b86c115e6001c0a68ae505d21f5458e82631496092c0dc8a81155e1a0458480912012029c08d426395e615bc1748b11162e04c457f86c10d061a345848aaf10e6) (q (ReplayFast.packedGroup 6 0xcc4d98be317ba261c01989b31bae266c04489af005e00d44c586710f16148c4d5899f07da054421e898f111a300c4dd89f1136e02fc0598603134d02260198dfd136500ce01980350112268c07b80b10e7a1ddc3bf89c713262f744d5898702022f94680899b131615143328789137636144458b8f00160a8c3194101935e04044c5865901ee02c43bb89c71356028c4d3808913461e2c4cf85490afa266c1a18bc50221040607b80b10eee271c4d580a3134e02244d18bdd0e7e00d467c89bb02d2266c25e899f0afa2de2058c0f717ae02244d180f7006600d405885d90bc6176c4db89af0206040431b86f5021e1ef43dd8fcd0f9502c607b80891346384c47187f102020424091898b0162391c193908d130d048e7098101135e238444980f70112268c67c899b022303dc0178035022104267098101135e23844498089134603dc0178035021233e44cd81118f16267c2918df0821303dc4c78e13020226bc46d8c0311c602244d1862b131604244c9878b022215240dd899f1716266a084c089134603dc5ee898710ce1fc4019802f00620c84183821d056e06ec091410191c6219c3f88089134603dc3158033005e00c4080898f1a02262c084821d037604444c98307056e048e404811a82232f742b641098112268c07b8bdd130e34044c583210f121e2c06a899282032384411899f01ee02244d18be5133600bc0188bdd1a02261c4c580c70a7e3f6a07bc0f7137d02f61b082c11d560a2c3e54089817a02243c440bd817a26fc32d89ba817b02f44d384d10efa00cc018803501ee26fc08089c3020e141c45788b310f2237c30786350c6e26bc2ec85e30dea26dc0818108821f271c37f89ba82131e4c4d586b50afe3d72083c5a11355040607b89bf017a269c2688089006600c401a8107136e178c080410781ee26fc05e89a709a202240198031006a1c3c4d785db020323f474540f7935603b63eb89ba817b028c4e380bd137e1f344d540e58f9e26ea05ec0a3138e05144dd87c7138502264dd89ab006a00cc328877d017a26bc30788e1106602244df862b0062039428385a10052269a072c4d1134e028c3e789c6817b02244df86510efa00cc01a86871376266c4d5852d017a222c5c78c130c6a1d243fa40bd933614b46c240b18ca218ac4c586931c8e0c9c8408986811302f4058898f0ebe1e0c07289a709a219443be8033005e00c401a87f51d16022445985db0652224446f89af131618dc34589bb13361c9c21f40b1816202f629789aa81631e0c07289a709a219440198031006a3a2c2f185db136e26bc5dc89c30fa226ea044c785192e1fd2036ca6102462972035c18314b101a6558857d158d01464d487a115c5013e34180438bea1c2c323811102a50076026801d0fee010a026c9ff009a0424505404d8112273c0838a03076e281c058806d00d601a4028804d009e34043c4878b02721944346852313be02f44e9837708e2002c10a888d204502f604489cf020e280c1db8a0713fe1e2434689df00d201ac027806d009a01440588bcf1a0204e42ed817113b61e2c2918651028a27ac05e854d0016278c4e5814309961b0408040bd8f4201a4035804f00da013402880b1179e176c4f390230efa134444984688163041c501808917c6273a048c901084603da047c1a30f5502361cc8c1f0f7a094425a895718d63daa045c2c71e4502264ff80bd011203b45054089876e281c4f1808d005227ac26580070112277c034806b009e01b40268051179e27fc32f82130116023c0b8872913de276c4e985370afa1e8404889f30b86050c80489d70f16307c058859f118e175a084c7cf13dd022604683b7140e084c4f780ed1416164484087291396274c19380890116001c4f184cb0afa14ec11b40ed93de1f3c4ff40cd818e14fc61240b1911e207c04680890116148c811854d1396278c1938c30812301a4035804f00da0134028808d179e176c32c8e950a6e27ba046c9ff017a023408489d2811b02c41568753009e01b4028806b009a01a40488143011a023c16082bf0606275c06681071406371c4ef800713c627fc02f867717ba37f407689e702721cbc3c084c90bba1412066c9ff017a27fc06689ca81db1afc36086c313e6281c33d8702819b024402f80b105b20f0416980ed009e01b4028806b009a01a40a1897f011a02240458933011e1e243c58dfd0ca21a04291813913be1b040a0872f037e23cc186881f13e2043c08680cd01362052076c0b102be274c15f89d701da0c844e540ed8162057c4e982bf13ae03b450189ff01220534156804f00da0144035804d00d2050c6e389df000e278c33b8dfd17ba04e44f385dd0d820fb43c08ec282bf02c40768a030213013c036805100d60134034809102861e246fe813913fe017c360810881db0ca419189d3057e275a058c0ed01610506027806d00a201ac0268069028602340478221108a23cc4ff805f0d821cba076c04f00da0144035804d00d202440a181410272177407681bb011a023c3c486510d0227fc02f89df0d821cbc479830d1716278a0a0c1071bfa280a076c0b1009e01b4028806b009a01a4048814313fe03b435f86c113e617b471d40ed8122017c4ff80ed13a61e24084c04f00da0144035804d00d202440a1808d011e194433d872f027239244d640ed93fe) (ReplayFast.packedGroup 6 0xe64412819302160ef41dc80db04e20a3418b42c385863bc2141c12b15d9030606080c905e908be574822f1595095651e822f147109465758acd045f16ac2d08005014600520dbc7a31dca11fc2cf87bf000e0a0c2cf8eab02360e6410c82b70f0209a405180150b422bac26881b715d2255445788db045e0f745768f7f214228f2117c26915d6028c00a84d1081a27d4670823a836f167c1cd839d16e600420aec39d04a100b6331802d0f0904864d08d6c81431a4c3c44015845e0954571836315ae005451d80a115b204840a48a5702ba35dc00582691d1e2acc2bd8ac501fa167c16e8ec506f22f545b281b705920b14140830114e22a7c5fa908114390b760ae825515c635dc00a82998f56034c0bfc1670069057612a8ae301422acc0ae835502af055c3d5415d81422b6456f8015045e0954571814914ae28ec56e89ad11ae216c090811b0562071c1e382dd05c60c6c50e878914e205cc4bb81dc82930a2c0724101895a035a03fc0bd020201fc1ce817f06e504060ae829902920b644c840bd967a3aac05e81011df90d8e00a80a10fa62b7a009cbfd071a004c7b043018a6e3a52145c37701b23aec0b380d2810b1f24002401586022b7c55980850af6084c0508ad912b61e245ba8d7717c61944346811b029a2b7400a8c95153e27c436088cd18062394478869d16fe2b5c23d8243047e12f42c6828b0e5d0c061e8808595660c0450e9041153e2b7c56b80a115b22f8c5ee8adb010a2b12180cad717c62b6c56f80a115b20c04562808506c50c0612a8ae315be0c0452b87cf0f120014005847086c7428454f430181422b6406390a1153e17fc4538b6b15be27c456e81050f16154c56b82c180160792126c7bd049a1ad2140c00b1d1e0e6423a40a19a0237f41178ad70142295c3c4830111710286468807715ae34043c182e5014108be1b1800481432b8456f87cf000a37f405081738732307c3c587bd12b21f2c287829b0011028657082d315be1f3c0028dfd15b605cc08d82b1000e2b740a68a3b153e19dc4ad8a71063640240f78f7f0efe0d1446d88e111c60e0c1c383851786302c449886712b237241838bdd014228746038ab3050200fc06181bd04c20b020b9cae102432b7c1ea8ad681ff08bc0d24083810601fc09040218f561eb40108e91069e052c07f8417084a1ee40b9442581463cf409084b109123cc220bc39902e5052e5b9814a869f304478c814ba0fa1efa010c021161a1eb43d58b1301462c140b9839307322a546fc80f315de055c37b85e301462b843ce857b0d7e25cc0038beb02962afc265880f105e23ac45e8d3f084a0444121823f0b4e0bb207fc7ab0042028c0ab40bf81fe1a3c3fc40218f5a15ec3d586bf175a2d7457d814b02ce02fc531837f164600841c9834f0d5a1ef2010cb050bb6028c5708abf0996001c54a87a107720e64230838b195e2c7c46688a113ca00821bfccd51d5a0e4c83e8361895a12c406b40bf81462b8455f84cb0f5a2d740b0816b175a2bec3d586bf16261cec7858b3d1d1e0d8458285f500f61c2c05f8cd51e7a0f3c6638ca886c3001c31585db0ca60e2c4668b8903760bda178c16b06fe0bc20f5c243047e0bb20d3c181062503d61ae80f50456069a0f3c1e703d60d821ffc05311050f9608189d107610efe1df845e868b0d147bf43dd953e168455042d185a225621eac17103c90f2e04c8756878f295c3b48ad8825704ac56743c594ea1da4526433d8242004419e87be877f22540a843ab87520eaa1dbc6271c6618a21d8c5ef1176189a1d6cec502e5033e2f885f3019d0e965868a5f063e29e21d1c889110e0cdc0e08053025a06fa1c5c0f31bf220b21bacaef15a2378c2d080a315c10db66af8a47210629f21b5c2af056e299459e8a968373040c0dc436182be050a1a6c20910550cb658185db15f10c2e37f8e6a85cb366434485c284bf1f7c55c421f86da2b2a10ec1ef007e0c8445288450aca087410f870104be0b9217ac1530239088e0a0811c809b07bc2068223142e13ec41f402f805e01341e242f3809a00bc1e342ed809a00bc2354113805e013408941c3809a00bc0e142e9805e013421942e5805e0134237402d805e0134016400d809a00bc00642df805e013475342c7805e01341d642c1805e01346f442a3809a0e92150c02f1b010a2e02682a080430134017802084e701340178f8084b300bc0268d2c849301340178cbc846f00bc0268d7a80370134017801a844300bc0268560842b00bc026838a841700bc02683e4841300bc3f141bf805e1f720d1c04d005e36720bdc02f009a36820afc02f0fc1054e0178b4c82a300bc0268b2e828700bc026880482830134017880080a701340294139809a1f92091c04d0ff504760268c76822300bc0268c46821f0134358410994f61f3c5394107881a149c60c41018316255a07bc14d0e760142079c9dd152903b683f878881cb028c176405180a20472058c2d9016103661bb8945006a05ea059c37701a61eac0ce80348163033c17840898f061e144de8a4501b22be201ac3bf04e62512019c9170c9500c634284230a9603ca017c9ab005e03b44df402f806626cc01787d9133500be4d5802f01ca271a017c9bb086a00bc4d18033136600c401a80a3134e26ac26881070a5a13fc45988911b0a19dc5f1898a805f))))) (q (q (q (ReplayFast.packedGroup 6 0x28c00a879309961d8c01b84eb148a2cd40f781b102360adc005805f1616178c7008fb8806f06e4554803700ea289c29d81371606070c04280a3002a132c2c58af91262002c4da405b88be016a0e1c137004a021405180150f2600dc3b181b703621f540e141dd94d62a9451a9009154d040e13481030bde09344ab87b9033603520e1c11b014600542658b03159e29ec03a8a270a4a0e543c4878b0bb6154c3438af8836301bc05e808480df01bc0ee8137004a02140518015099600dc3b18bdd00163e9c78f8bd10faa110a037ce77006d006e292831b0035013605180150996284c511893b1422283c1e6801b144207bc157836910f61d3c417882d1842413442f88af117a2284206804d0462156c4f28db300de11e415081c3144a2034120823d05d9006e15783690bb600ac0e3887b101e1d3c416904d0826210c45788db16d6216c45083ef0462100c6d9801a826f06c409b827883bb06dc09b8025006e1e8c3ea8c348363077c04240d5877a0ee4138899c80b306c4638405180b2255c3c486411ecd009609b8051010a03540f6802503ba1f020f6ced50f95009638a87171e8e0eac0088ce70c8a240401284490a4107761d585090856240415c852081ab09e4028c08501aa04dc3c580510aa506e63ea803680a342840284137806e1f5403a40d58f16035404285490f12307c34987cb0a1e24ba089c3ab1e2d03565ee80771a0200dc04280a31f4e1e24045878b01aa1f545308289064e2912042c085006d041e338830081db29440638a16817702740a78136814b0c840e3862480df028c34381b8806f01bc03b803680df00dc3d187890d1a1a04266806f017629cc15f8c15067e2f0405240bb80de00dc3c48681005200542658ae715d2176c3d184cd0d1a39bc3b1878b017a03b45e08523186e046c0db8395143d01be01b87890d0200a400a84cb15ce2ba42ed8b470f4613343468a3d0ca22bb43688e6f14b201bc539877f02b501be57686d1006e39bc3b18a590176041c49087a506b601ba083ca59061a315467c8a3c8177132c57680371cde1d8c563877d0176324c8408a1e8177176c36888a1114e22944168b6b12422d6c16a87a480df022c08d403780de2bb413687c715e63a3c1348b47020e2b9c3688aa10cd22cdc01b8bdd0f12364c56381b701761a0c0ee8b630e1617d453988af1e7a1e0471483cf080a1222037c03700de044c5638d930ec61e8c59b85030dd623545e88c6103f20f4205dc02915d22d1c05d411397ba00da083c03700df01bc4608004806f1e8c0838aed006e29647378763099616143e38af30f161e2405e85530236002c57581130cf6084c5748a732012340451e41138a062f341b74037943e031c16981691cde044c7cf80a3002a2d1c4a688a111562294438885b124207b408d8efd01160e4c7558a730b3e00dc30e855d06aa1f2c0938eb281173bf4129808b17fa12d467641ed95da39bc3b187a306b60ac43d28a010da228f41af8ae682271e8c265810783da005205dcac7036e24b2037cba115420414737895f0ec6028c5ee8789002a2d1c6fe8d9301fa2b1c0db865115d2316c3be840d020e08ec45788b303c621e446f83df07c20fa42ae855b13ea02ec04e814f08aa2bac104815f02260f942f781031056225c12e8f07066201ba109c7a304260d7c51e42139bfa287c550803f0cee084c0b48e6f12be001c5748029168e2b5c2658f9b0f161e24005839901aa017c5758a5916da086c3618327010e24840c98e3f0f49086e6808a3d17ca2a845ee8a1f02d216142658007114a08742788a7316da1e2c06a878882c73b440308162839f1dfc10b410182d2285c50c8a210766287c2be8216802704fc1b38012819b173c066404f809e3b9207bcfef1da501fe1498d6e809f1e240278af10146005434086870d1a2c1c5248b1501ee29fc03f8b0f1efe23844198bc1145603b410d407f8146002c1378ad30f16028c00a84d1009e1a345248681160e03dc53f81ef0efe1a1c57e85db15e2148c2a7800707a22b045158bf5064a038c1908a65115e272403f836b10f503de02780dd8d021a3434380ed00a303741408268809f2ab457880a3002a040451580f70a8a2bf4027805100163e2c1e88ac1099624c2028c051020203dc57e804f0bb62c54556866915e228ac2a280a3002a09bc5698f9309a214d437a8c691dfa0e6408d8a7f000e33ba028c10101ee2bf402785db162a2ab43348a2b014601440e7874500160e4c1378ad318d214d2027c04f160d0a5672983b88437112c569404f962a2ab408080f715fa19a45788a2b0a8a0ed4051800707a22b0431d84b3114e2dac44889f11b762c3c0278a4882032c545568af10146001c1e88ac10a6e086c5838dfd15fa18ec4538b6b112227c45e38b0f080a09a43858ead1dfa0404834421b8146005456084cb155a2bc429b83d1000e0ed458a862b17ba1e2c1378ad3198a10ec3be88b311622bf4083835f11be231c05c900f0bae09a408185ef0326093425a81d3052903de5158b151a0229245568af10146005410d8a650f1237f405e878b01ee2c1c08d844715a6002c06a8b0f000e2b0453f84cb2011086e5788aad145615146808a49007e2c5405180151bfa2c1c2238ad300160534524832705a62bc40518015000e0f4456084cb1e3e031c10d88ab010e) (ReplayFast.packedGroup 6 0x33a41318029000a0714840878b088a356c0bf8197006a0de41bd828d00ca25a400b8cc703660aa20c0c01302360ac47d0902880cb0c4c0c083bc806b01946bb87b1006a33940cf8397034d019609d828d00ca0d220bfc7530eaa03ec6b88bd507e6034c0bf87ac832f33d401480fd002a0c4418a838301b6065c0f585b1089e10020f5c02902ca22bc4588bc3125612a46a181ba832f00a400a800702ca004c08d8ab104be294c158808a82633af40cb81c50d02025c0028013023605148408be302f21e1c07e8d5b02621f3c61c8a1f05b628f20cbc0971d7a001401480fd038a420467a8d5b03c207ac1968c95032e35dc2bd87cf0c3907ae0148d5b01fa0014009811b012e0e2415b8ceb000e059443d8e65115e0c2c6c441e1805203f400381650026046c5588a1904be0e520b8c5db14450076071878117de2fd4063858906ae0d6400e85b682cb004c08d87830f421e6c0b241678f763e8c3e54165802a028c0c841618bc602aa0a6c40d09a2308209fc0a30029043e00a8a230efe0402078c78b0312154a070c69f03d61a7206fc2e5009d029e0fa81f70cba178c3bf80df01c20ba40878cab09ae116c1f183c911c101ae15b819501c20e1c09983070fe6202a02bc35304c2224c476401383da01ac00980a703f2015c7c68167029a03c40b8839f00be00540028d5b07060f5c3db892b0aca059426880070f9e060a05ec21103c1029e02b81f902ce029c772839312b1029e053817114b20794530407d809e0094705405780ae059c114806b00ae07e400980970662013c0128abd1a4e2ae451b8ab7017a0854529406b9a260094027807d16e9015e6808bdd027e005400381f902ce0534009805f03de132c012804f014e0d9c3ba839f1a2a01ac0b08be5000a3efc1c1838f00c6169402b87b71a4224ac4948351114a0ab40f8804109c907be705804f0eea07ba0adca6116162b3c1338af9148a13442ee815a820f29545648a391ba6041a103c47d158d07e66898025009e04fc0b383671bfa055a0f7ccfd0009059e0b381ed809e009468941679a2a2cfc1848b6102ce01f43728944815f1464290854d015d07a63e4804e8117134479785008027022c7cf8012830306040cf41c5809e009447b41c394b22ad451e8aa1075e287a0ddc24b1579004e009804e8373046c54a4191800a2c6a0c7c45b08ae0bd20c6c1bb12c903de15f8e6705d610da067c5f30bda033c7ff80f682c33c9c0b080d2830f242442e890b0ebe1dbc1578c7f10f6036c42341639d222dcc0f4415186ce0e4c75587bd0f1e255a090ccaf1d1e0632084c6dd175a2f545b283fb0761036619d905881af0e64004818f01dd005656f8ad7002a1f5c57040cd853a064425a801080e701cc07c818705963d4c4808d470a4100ee34581d702c619b401d40b3841220e2054c4a30dfa054204bc10901ae29dc04b80b314da009453f85c314f2178c02f8233146202a45098a730a7600a443a8a710996001c4a3872902e22934103907114d22cac06388a111562f24055882506aa3e343d58be50d7e29ac0668236812f035c53b8a7514da009453f8a7b14e602a40148a7102421f3c5408f8d01b2176c43a84cb012e05c4526907114d22f443d0846882433af406cc0d70166028206bc12114f629cc06b80b30de21f3c53f8a81073a1efc0c280d914e61f3c54080d70de229fc79e870b14f20e743df81850dea05c45348145074e29c410c8a6f02de02cc51880a91426251c5268207165606e453a867b0bda29b443a8019115206ec1aa86230dd20aaa0dcc7a10cd617743608769135a233446b8c0311ca21c411b885b11e22dfc5d985810ba23724397827f05d9035e0598a310152251c53d86f114fe04840a28a7304320e9c53887cf15020cf40b8871516e612b453484b101ae2fa453c805f123e29d40a485dd149a081c1e281c7135a233446b823710b615ec6fa8bb4824329ec752851514e502ce5f18a6d0152284c539853b005221d453884cb14ee34043c5878914ea1a340848a6b0aa624c4005891e8153251c0038a6d004a29fc5398a7b024229d43c587890a46153c2a6865114d6086453780a907da10ec53b8be314621f3c5408145016605c453888751ef2293453488a1114e071c74a87a110e22dac66585e10aba052e0e28b4304b104260848a8082432e845358a6d004a29fc3c587891bfa34042e1854d0ca229dc53c805f043229bc2f1827a81df03bc60f4099813200847c4409987360e6483e80a3024217640dc8b0d1c3a178c582814b1822093c0d4867f041a026477541b9872606e483e4121872641f40908b0d03731c447c48bd506f201542318efe82430d540518ae107262a543d0839901e60e6c1c18aef12e604841a78df9000e2afc1fa84cb037104861aa80a315c20e4c54a87a1073203cc83e849707062bbc4b98ad106ea3e1c2688f8917aa0dec1bb847714c6070c5f58afb024211a43a7883b107a16047fc8333026608fc121822283872b843d08973000e20bc0d1857b0f5106e61c5874f105e228441e84cb0f3a0cd419981a3025e04cc09a823f048609142d185cb041506c60038abf099601020b1c0cf1ec504de1578286816b115c2c1855a810b0bdc177816305b101be10383cd145d00de2f6867b016900960e18ebd004a06e453d813716061dfc0e1806f010a)) (q (ReplayFast.packedGroup 6 0x28dc50c832715722aec55e81730f7e025c1c18344807f00240138a53007e012463c804e809300d455e82c1157a079455e805d00be2aec01a8bdd1432007421a856715722adc32b825f0026046c1588953000e00540b98157012e0d545ea877f063a11dc025804d1ad618bc26b804911b5013618e877f003a195c009811b05620594205840908720124738860511b613645b58fb90e020b3417480a702f606541c3817c80970c743bf801d0cae004c08d82b102ca015c5bb84090092207442f88db11e23ee439780a7053e0c1408683831b0d01266018c0b07b6283473080c303820bd201fc009004e294c01a8ab9002a007421a804918f2013c5ee8d0105ca159c02f8b35143228dc01f804d02e6025c3bf804b16ed01360048abd03ca009a025ca37064e2aec00e8435166a017c55e801302360ac455c895302ca025c2fe8ca5115a0d1426c806b11c60e141748245037a2032024c0351f6a002c00282e503d100d6009811b05622ae40038015003a10d40b280fd1562364c6b18c5b0efa22bc020887b018a2aec06f825e804f2ad4004c015003a10d40b2801302360094265804f00122bb452c8ae9205219740138d93158e1df420683a115d60b946bb8ae70af6085a013c01d004a013c0048aed15d21974009902914b2001c00a84cb086a059408d8bdd02d2287c5b68027000a1ddc1c08ae71a02170c51e818315d600fc19385e30fde35ac020881b080a236c085817f17b63f2a013c01d086a2f740b48ae9000e0594009811b001605cc30980971a021dfc1c08ae68013001c00a84cb003a01240048b03037629844508bd118263a14567800b02e6110a004c025009e012400e8537002a15f400384cb086a059401380090e8200d40058bdd02e6055c04b83550efe043c52e80c7063a2f2201ac01d086a3e341cc8789183e05cc07880d701de1a4c113815c8013009c00e84bd009200542be8035009609a4005859f0012295452d892d14b900263c5801d086a154c08287890a6e0054009811b0562013410f8ba300d2371403280db012e0024113808c80d3007429b857d000e132c0b28013023622bc4588bc310f2231c276834313ca36cc72c85d707c22bd409981990bce02ca032c21f003a14dc00a857d099610d4009811b041e38d46e282310686178407388a11786082443888c51072160412b404d803a14dc00a857d000e132c21a81650549012e024801d0a6e00542be8007099610d40b2801302e63254595887b106241344578bd107da083c2788af514b62f740638100806b009c00e84350141009e00e84bd004a013c0248007002a132c21a8165002634042e18b3500be05cc04b8b2b00da013403282d1006a256424b8383004e012c18d8a391482119c521404b800e132c0098b2b02ca025c036801d086a012c29b857d023611740348b9d09e213b44f280b907c201bc46185d70326047c06d8cc91b8901be42e8c1306e2356411881e680d3001c00e801302362284455885d18260dc442d83051ab238d41188d9f01ce079a013c097004a013c003816500260f34306802708b90196012804f009234042e18007002a132c00981731656059404b806d003a3dbc29b857d17ba0f3430680c717920d5414c404d804a013c0248d010b86001c00a84cb002605cc5958165012e01b402f801d0a6e15f408d873d1f1a1dfc5ee8967144629040f88b01079a00fc06388a11792021c472835506b206543d586bf01c1012600a8025009e001402680291a02170c3e78007002a132c009811b160606ec0248a6116163d5c450404d800a007429b800709960594009811b0f9e2c0c11d8a61018e01241c040298f9e2be200ec01d15422aa40f2801d153600940278065001600a43c480e51bfa11c2014c0650016007454d8025009a05a450b8013023600a415b82f9009e051400a8aa10afa1074554800702ca2944076831d17920d540ab8d011bfa0772032c01d04b6013601482f9003a2a6c012804f028a05940098bdd0f121944026839d067a01946fe868302c605241b0809480cb007454d8025009e2f74026839d067a125c1c18145153a0f743c486511b26004c08d8029056e0be420e801515522a844a7800702ca2a940288aa31a02040c0ee405186d21e042be85db011621ec4188249209a03a417f88db10760fbc1678b51077e156a026c029003a2a6c012804f17ba2a743c08d930f12004c08d82b7028a0054550857d083a001c0b287bd0f7e12d44ab81d303360ef406a822d0d06340408f8aa5154602e42ed828e8053025c1cc8789183e1ef425a802917ba014407781d30106035c0cd8cf71ae500a600e80970f160e6407885530baa05ca00ec029003a025c06e8788803b01dc01487890d1a1a0475e801d0e521e2c5e0804f0a4600940db81e0803b00a43d98ebd090601dc3c486810d1a001c0b280130236019403e908119ea007401a804d14aa28448378394809b33d400387b3090600d40f082f91f1a004c08d82b7014600540348a1f143615f4026406985f23e340138068806b004c08d82b70b3e09a401a406995922b1c03480a4804f0be419280e31bee22dc78a8026803b004c08d8a3d147209545078a2f003a28da032c2f9210201ba026c2f902ca37dc0268171144100d60b2859f05060954128816310c208ba014c077026242843c48ebd0fb2) (ReplayFast.packedGroup 6 0x178c3ce8827110a0504029855f08b6007c20a8059195600ec32f808480a71e742ac8eb1017500ce05c813f0afa132c3ce807d0ab63964093809d029e063c0d0890100e600cc07b9059016e06940dc400380ea013403684f9086a000426585e30f3a20c441d857d0dee01f42e5855b1cb2116c22c83f110fa220c4428053082a04a40968639028207cc09740018f3a178c265882f11d220c441d882d114215f437b807d209a13c407985a70b46030c000800308b60f0c2af86a70c72053c142820a81870f7c025807d07e221f4441888500a610540648cab01860162079c4cb0f3a156c72c845b0239029e041805f0afa132c003804d00fa019406e80a7010e018c0798369117a20b40828e59114210d4278811d87e2053c1ff410581ba01a40328d93029903de09f857d09961e742cf87cb1cb2156c2c0827d02660bb2079c08700c64132067c07f00d6052c02585ed0d7e033c075c67f0e05033e0678091032201fc035814b009617b409f86bf1ede00840ef8bd50922189c06cc093035605945b840cf80fe01ac35f8b96816317cc66d40918f660252019c033009a17c41fb841b01e6188459380850ca222b40374073920236bc28d831901b100ce2f6867d012238542118032804f1b1c362811c802b052c025802702ae05ec06381b90562016406782bb056e0af402f8105055a020c03e83771fc60d7407b8d490172074405883c107f206fc039881900ca037403180eb027605240a2801481d71d043a687390e8e15f463188a1182621c46e2855d02ea03aa0abc6bf1a2a002a013c02700de0abc02c80c70d7e055c65c817a82af009c03782af00b21afc0ab8b9700d5055e3d18169027e3b92013c17b055a052c02586bf1a2a06e4158805906ee1ec41ae81d903ae07447f1837705e2009c7689027051a0c520a5c60102ad051e0c58146802b052c382801482fb10441f381e282f701fc035415780ea01b4360804a80bb017455e407f80ea1b0c036401780fe083435b86bd002e1b8c256815682f3298474f805882e706240a88108811f0ab45958367011d00963a4802480e7005c03940b58f3a02d2067c5f1019d05c62ab859882d3155c2cb41658aae331a0abc55708e5051e2ab8146802b15dc00a414b8ae200520a4c465002905162c98014827721dc00a4135924e002a012c74b004900be3cf802e81c31e74070402d864600b2077c76b061d03061cc80ee816b132c05a401f803e0302098c68b0399008e01182de825f008c15040cf85b2033a08fc7ab0015032e1bb80ca82371dac201410f85361212086c79d06a5042e34581d4820f1da419b41038b5a020a080d021009503f67f4805e81eb19d404140d181a20212079c3f71cbd01e62f885f300f1026607c8f68800b001404c40f1800a06c2076c00507490396002836c81bf001419540dd800a0dd2010c0050041035600283b681a700141c540cd800a0dfa063c00501e503160028e1c8187001413a40bf800a313205ec005085d02ce00281fa815f001433940a7800a370a052c00520f9028e0028df8814300147eb4097800a3f4204ac00520a902360028f86810f00147d64085800a291a041c00515dd01f6002897280ef00142aa4075800a2c32037c00514f901b60028b1280d7001458c4069800a2aaa032c00515a1018e0028b1e80bf001455f4059800a298a02bc0051451013e0028694809b0014582404b800a2bea01bc0050d2d00d600286908053001459140258bbe1784163401d800a29f45688a95072a28a2009c00515a22aac55f8e4d15f5002e0028f88801300144b98a95161a04d4097818e800b002403e83770f12051400280d3033a02f47f840058012004c012804f0f120ddc0028d01010a186c5cb4005803a10d40048013004a013c3c58553000a002c0724005800a00d40148ae6806b00240098025009e1e2407a8097000a1dec0a280150996007421a865106ee05a40b282350bb6177401b87cf028a00245818035161500de0a2800915d22bac01acbe30515004e55a8009003a10d43c18abd19fa06443c587890aa6002c3ea804f03be11c2004c01d086a00dc0098bdd028a00540048be3006a00140c08cfd1bfa132c3c887cf0093070c5734013801200dc5f18145006a0014003801d086a004c08d8d931ab603f46fe8c230092025c6758389081e345c3e78a5915ce28f459b804a8093002401b8be3003a10d46fe8c23028a03f401a8d5b1b260014003878b0aa601d468b8049158e2b9c51e8b370ef22964025c95f028a005400e81650026046c15881c7126e2bac6bb857b1fea3de42f085df1142229c4388b6b0296396201bcee5006b01f400481631d22077c01a8be30146007421a878b0aa6012c1ce8059067a12c44e6800902c6077c5f18e91003a10d43c5855300960e7419e84b1019a00d40518059070601d401b8c230b3e03f40bc80131656025c00a800702ca046c3c1820702ae0d545f0804d0afa041c3c0808b105e413411281a307da2bda026ca53156e28dc55d8cd91561012e3de803f0336255a01ac00903be00d2024c7830f9e00d40c8403f852a0ef201ac7890732058c3de864101ad009e09d87b080130e4400e84350f060054004802714a600d4439803f0b3e16940c8800b009230f40b987bb17ba406c03180af017e1482024c00b0026046c1588d0117ba))) (q (q (ReplayFast.packedGroup 6 0x29ec1578af90006001c09f876f03be058c01b8aed164204ac5678b0b09a21e742ee887b1842022c485840501c62e545138651017e011403884a68063010c012c7d70052000c04a800702f204fc3b78ae714e6257c55a8ae91cea0abc26585db004a07fc43d882d105e13e409088db119a214c474837d15d60d041678da9020e04340188c9d19561c0420c8887109a048c4f082468087000c04a800702f204fc3d981df09061f5c012403782c6077c748870b008617d40a88f3d0d0a0044258803713f100965908ae714e6257c55a8e7501022b1c33386990049026e3eb808196421dbc5738a7315d62b1c73a8667055e1774040405b86aa2f5459d83fb031900be0038abd16162c0c5498a61148a132c1588015001d009e15b84cb0ede242c4848913178621b443c88e709a6055442e8c13013e09dc02d8153037e009c054802f0b5e1164350823f044100be0a98027037e057c15b802f028609cc1ab813704860ce40c7809a80b7039c3ff40258f0a2424609827712162f0c04f809d10ba21e46058c03055e1dbc43d83d30bbe00940e486d516760b8408d860906ae13a40af80b31052225c2d7805a8187414434f40b1978602c44f2834c8177013403780a3055e03c205bc6d307de0d1c04e40b3978627945e184cb09da0f9c504834d0163132c5e1887909e202ec72c40678dba1ea45d6816d0bde1adc35a826b16ca019a011c1c70f3a132c2ee8b95022e242c15982b518062f0c506860b0046027e265858720b9027626583ef1c79026e04f817505e502062688ebe80a32a4c6668b0a80770194046806f055e308201bc9cd0e1607f401b864680632bac73a8ae91aaa2bb2015c7cf0321004e036866909a21a64000879d00da01f43e7819100420d541b381b905621fbc23485d3126e022c46688531076101c50686070b0204e40e0886902be026c073832e8007000c005400582d60012001c00317aa004c08f40058a960114092809c800702c40728003000a0114040857b091a124400380fd00561a140188201089a1314032808d01ba018c20280111832066c05c8d0b03a6058c04a402b810203f40a284cb000e02c4002808300da00ec02c82af00fa028c02680b3016e06e43d0809502120484080802900ca037403185db011600ac17e841300a102de0098d14816702c402680a301fa051426580070af611dc041803b00b20abc00980ed00021bdc2f1879d105e20b445e88e91a7e3454004c45b0f3a000434f88a1099601f40dc8245047e0444004801f0b4e13c407085cd06b20562057c13f0129020600987a880ab1f3c0364005812a0154058806d002602040268d150009020600980fd027e02c407281df019a02340768001010217b40754081816201a401d8059055e0404057897080d717b465f4005827e02c40dc87a100aa004c07e806d010615f403485370996001c01d8059055e01f43bf865d039e012c7b7802106aa2f545b28491076203b407886f70bc6236c318882f000a0bec78d81a280ab02c403540138026000e01d81cb00060162009c0950166023409f808100aa02fc05880690076016415781010d7e03f44b88075019a0134009857d010502ce09f808100aa02fc05880690076016415781010d7e03f40ef80a312e2048403a406b80da01ac3ea808280ab02c402c808102022e9435f803b086a025409f808300aa03b406280b709f2077c051802900be01b402686f70f3a0abc03e84cb0afa03c441688310e9e39c46b588db119a20ec1f783e706ca02cc3808607110e0bfc1d184cf037d02de04a813f00aa03b43ce80b101020314072808300760164157806d02022e9435f8065011a0374268882f101e20b443d88c716d6228445780b7032603f4031857d09e2175c16b872d0c0d02de09f805f014b13442be85251b8a13c406d8dca80ab02c40408095010604fc01d8059055e01b403e8101174a002c59f805501fa03340ce83b9099600a40268383014a0e4c09084970372019406e80630f420142058c03b063e05e204ec54b1a61020601d809502f20c7c005807f97d60dec01040738a96349201dc06f007629ca029c19d027e0114085868b1ede04c45f58067010202c42468453089a34543a887530be2046408a8c3d028e02da01dc1790fae413a00ac32901a1000e18e8056800301d4067804d00da1b14363814b00fe01ac2f18091032204fc3ce801501061afc02f857d014e0004034853700060134036865d027e017c265800700ea1bdc2f1879d00422e5c1b38059006601bc05180d301e2353c45088db081213c4380801e8067307c1cc8167021e3daa001c13f00be132c02685e30f3a020c03e805700422e5c1aa836700b203bc0dc8f1f00de228460f887101ed00060a580150122064409f80750f3a033c02685e300da1b1c36280a700fe01ac35f80010146000c02b8c1f00be04fc041807500fa2e5c056805903723c7c6b080f68007152c07c80030f9608141d489010a3a106c07d8da48007152c07c8073052e081438e83ab0f81000621a80910322052c00a813f00ea1e74067804d0bc601b436386c5014e13e4041805f0afa132c00386f700fe01ac025807d0d7e03c44168831105e236c450883b11d2000429180bd000613d405c80330b3e169c2d18073034200ec01380c900b2328416183fb1ccd00ee21a84cb0dee) (ReplayFast.packedGroup 6 0x644006806f004601641578003027e1e74268806d009a1bdc2ed800700be02ec6a7880f0e9e39c446d841116d6216c1f78701141a007c22883550041008e006837700410076006806f0096004c02685db00520024032807d00da008c0488191027e0544268808301ba018c003805f0372031c05b857d0f4233bc0be801d01a621ec04584130072233445088db01d2039c02c8107013e0a8a011c00d009a0194036806900be020c06e843a802b1f3c04140138026026404a4013801a004c00a8075018a1a14006806f001203740418065000e017c03184c90046064409f807b02f215f43ce82af007602ac43d8831209a101402b88af118a2f441ef8045035a0292011c0550105004e006806f00120374041804b00ca01b405f8d9300d200540008075018a00ac09f807b02f213443ce8ba5055e39c404583eb01c6004a00ac0370129002604a80090132077c051400980120046006837700420252004c00d00b201b40418095027e001c04c81df024201bc026800100ea0abc2f1879d0dee00447b7805f004215ec2658bd506ce20bc4168477117a23a40048d3e80230034036809503be013409080750dee04fc3ce85e300b2026403782af0002001c041804b0052017c265857d018620bc4168d4f1ce208e445e88e9080a0f7c1f78d3f0012115407f8ea2801f015c4508f1e801b003404a800501960ddc425813f02e201840bb400d812a0014065884b027e05c404a800510962e5c1d6839b073a00441c9837705e205ac3a98e1f20d633944fc86110f75001604a813f0f6605e400380231ede00940028015004e2c84241802f006200344b78a4516062b3c53d800f005a2c2c37a8066805f0e6406087bd20361c3c0b9804e801b02540bc8007004600940028015004e2c8401a89091826244446f890b0f66120c006813e804f02540bc8005002a00940118f6f000e04fc0908041148a2bb45818abd161614e4265802f001e02b40134041812a04840bc8005002a00940118f6f000e01041cc8c1f0066059c3e585bf0b8202f46e78291006a0eec485835517aa3b146058491027a044c03c85130ead010604a8121000a00940118f6f000e04fc01887d714e628f45748e75156a2bac2658860800b009404a80231ede15ec0038179027e1ecc3b78099000a2c842418031008229ec5768b03159e2af41418bf5144e01c40238b0b0f3a178c610904d080a06bc7d240478e1e019c308834b04560572020c095004602643d9800509062c840018025000e05e409f80351216244448488df182600363eb800c80632cac013c393011d0036605876f14e6257c5748e75158e0abc2a08027001a2eb402d8aa0800b02540118099000600947b7857b000e05e409f876f024200140188a7b15da2c2c5818abd055e1e742f184cb106202ac43d8bd1144e242c2788b95017219840298072800b3dbc29180bd07fa014c0028d24806302540908099000600940bc8035006230f43df8eab07060c0c3eb8a7315d22bac2f18186806b2e543eb81028063025401180991ede1f2c1cd808f02420094003813f0062132c686403192161dbc3eb802795d201045754025812a3a440ef8163004a0e6404c80c1030a00fa012c095004600940b1859f0f66077c2418b210bda3a447b7857b000e05e409f876f000600c401a816f073a023c013896f14f629145858acf157a011c457890b09fa2e54202865105ce192c0b283ca808f1e743b78bc3181621e40aa89fd18c602d400f8da30161009e04a81df0062000c5908179004e2e543eb80f4806b04fc0088957079e12c40b28f42804f025409f8179000e008c7b7857b03be1ecc24181630b3e009400187d71212304c4858b210ede29cc4af8e7515d62b1c55a82af02aa27f413b8027016100c604a8163004617b47b7867f049e0eb438140258e16019a011c035012a009401180ad07321ef480d8c1f0062001c0bc813f12ae00cc05e802f002a02f404e40358062009401a80950046307c1cc87bd096a1bd40bc801501be001c09f87b30ede06246608b2109061084044804700ee244446f805d00a2346c0248405094e10c2028cae7156e0144510404981be017403b8047006a1dbc68d8405094e1f5c024405d95d22ae451180518afa0f62012c0950046307c1cc87bd096a05e40188015000e04fc3b78e9103be3ab40088b210316022409a8909004a2be456784d100a1009604a81790062005400381df164202244858c0300460e64756809a804702540bc8031002a037c003813f0102009457c8a4515da2c2c55e85390045009602e8024813b02244858c0301371f5c5aa408180ba02540bc8031002a037c0908151004a2cac57c80810bb62c0a02ec09502f200c400a80df000e04fc0ef8b21002e026c1be805d0fae2be452280231615026e06f809b14f62c2c3ce815a8137005404d401782c63a4409f870b0bea3cf400b81a9002100c604a80310133307c1cc87bd096a010c04e901b0e3a255c04c82a709de099420f409d8732307c3de84b5031233043088d7703a606141d683131b1e0ee40da86bb090e2f52021cc1f03be080c06b4031812a04fc018800302f229ec157804300522be458185db01022c2c3ce80070ede2bb455e853909963afa040c095000e05e409f87b30ede04842418b2102a22e545498e811215010e04a81790062)) (q (ReplayFast.packedGroup 4 0x2ba002c011000a0034001801b012a007c0038075002e1c3c084804e800f001402f8095027e132c00d8f6f000e0164006806f055e000c042879d00da008403f886117aa0de40268491002617b40ef867d01b2035200fc3670041006e002805f000e01640418003010a0034037807d0096025409f857d0996007c00b812102a2013403280dd03721e8400d401f827e00140258059001a01bc1578003010a01d43ce893700d9004e31081db0c5100360088013001a020c0018059012a04fc7b7802100be15ec5ea836709962d9424881b9007a1e841588075003a077c019804d02c2015a00ecf6f001a00845ea8491183e0e643de84b5000600bc0e985ed19ce024a009c00d0106000c04280df0096025409f8c1f00462e9402c81c70012000403a80c50c0e233446a8bd10026019401980571e3e017a009c13f09f2134406087ef031604d40dc4009983e0e643de84b5027e1ecc0418003010a330475681210842120c02f815100ae15f40dc832705622f2a001c0090006023404b8043010d000e004800d00da019400186010122064409f8f6f00fe008c003802109a202640188bd506ce11dc2438491037201ac1d887a1009a000403a85e30dee030c11f80a680070034001809101320642001c00d0096004c014800900ca007400080750122) (q (ReplayFast.packedGroup 2 0x1c001800503be00740464007800a1dbc03680150321000e002876f00b2000c042804b038e001c02b800d000a1dbc05080a3010e0024019400d800a1dbc0038057000602540ef8e91011a0e64060819b007d001e002876f00be00143b780590006021402581c7000a1dbc02c8003010a0c9c3a080830032) (ReplayFast.packedGroup 1 0x58011000600143b7805900fa1cfc39e805f000e02840518087027e3dbc00f83990242059c2bd808303723c6c000807500661bd411b800e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h64 h92 h96 h106 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R Z4008 u120 120),Z931,Z931⟩,(R Z1744 u106 106),Z2541⟩,⟨⟨(R u71 Z312 71),Z3637,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4076,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),Z2681⟩,⟨⟨Z522,Z3840,Z522,Z522⟩,⟨Z1339,Z4153,Z1339,Z1339⟩,Z2193,Z2812⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1532,Z2333,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3436,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z4025,Z977,Z977⟩,Z1778,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3707,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1184 u32 32),(R Z4105 u112 112),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1977 7),Z2723⟩,⟨⟨(R Z577 u92 92),Z3876,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1383,(R Z2222 u123 123),(R Z2857 u120 120)⟩,⟨⟨Z792,(R Z3958 u106 106),Z792,Z792⟩,Z1572,Z2383,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨Z1017,Z4042,Z1017,Z1017⟩,Z1825,Z2627⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,⟨(R u121 Z1249 121),(R Z4121 u106 106),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2035,Z2754⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1462,Z2239,(R u57 Z2922 57)⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,Z1640,Z2427,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),(R Z4059 u120 120),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,Z2655⟩,⟨⟨Z480,Z3791,Z480,Z480⟩,⟨Z1293,Z4137,Z1293,Z1293⟩,(R u121 Z2107 121),Z2786⟩,⟨⟨(R u70 Z668 70),(R Z3924 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1508 96),Z2302,(R u57 Z2951 57)⟩,⟨⟨Z896,Z3992,Z896,Z896⟩,Z1695,(R u57 Z2497 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z4012,Z939,Z939⟩,Z1749,Z2564⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨Z544,Z3858,Z544,Z544⟩,⟨Z1348,Z4157,Z1348,Z1348⟩,Z2197,Z2819⟩,⟨⟨(R u71 Z726 71),Z3944,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2340,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z989,Z4029,Z989,Z989⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3713,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u96 Z1200 96),(R Z4109 u120 120),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u71 Z1994 71),Z2727⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,Z1390,Z2226,(R u64 Z2868 64)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2387,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z189,Z3514,Z189,Z189⟩,⟨Z1032,Z4046,Z1032,Z1032⟩,Z1846,(R Z2642 u123 123)⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,⟨(R u121 Z1257 121),Z4125,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u57 Z2067 57),Z2758⟩,⟨⟨(R Z632 u69 69),Z3910,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1471,Z2257,(R u57 Z2926 57)⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1661,(R u64 Z2438 64),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3583,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1886,Z2659⟩,⟨⟨Z493,Z3805,Z493,Z493⟩,⟨Z1301,(R Z4141 u112 112),Z1301,Z1301⟩,Z2135,Z2797⟩,⟨⟨(R u70 Z676 70),Z3928,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2307,(R u57 Z2955 57)⟩,⟨⟨Z902,Z3996,Z902,Z902⟩,Z1704,(R u57 Z2505 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4016,Z950,Z950⟩,Z1760,Z2568⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4085,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),(R Z2695 u120 120)⟩,⟨⟨Z554,Z3862,Z554,Z554⟩,⟨(R (R Z1370 u92 92) u123 123),Z4161,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,Z2205,Z2846⟩,⟨⟨(R u71 Z732 71),Z3948,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1563 96),Z2353,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1797,Z2616⟩,⟨⟨(R u65 Z409 65),Z3719,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1223 57),(R Z4113 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨Z593,Z3898,Z593,Z593⟩,Z1428,Z2230,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z832 65),Z3966,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1616 96),Z2394,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4051,Z1039,Z1039⟩,Z1850,Z2647⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,⟨Z1263,Z4129,Z1263,Z1263⟩,(R u57 Z2076 57),Z2764⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),(R (R Z2270 u106 106) u112 112),(R u121 Z2942 121)⟩,⟨⟨Z880,Z3982,Z880,Z880⟩,(R u65 Z1676 65),(R u64 Z2449 64),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4068,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1895,Z2663⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨(R (R Z1318 u92 92) u122 122),(R Z4145 u112 112),(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2140,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z691 7),(R Z3932 u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,(R Z2323 u125 125),(R u57 Z3001 57)⟩,⟨⟨Z909,(R Z4000 u112 112),Z909,Z909⟩,Z1716,(R u121 Z2522 121),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,(R Z4021 u106 106),Z973,Z973⟩,Z1773,Z2579⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,⟨(R Z1374 u123 123),Z4165,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2217 u123 123),(R Z2853 u120 120)⟩,⟨⟨(R Z760 u32 32),Z3952,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1567 96),(R (R Z2377 u106 106) u112 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1803,Z2620⟩,⟨⟨Z421,Z3733,Z421,Z421⟩,⟨(R u57 Z1231 57),(R Z4117 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2011,(R Z2750 u125 125)⟩,⟨⟨Z612,Z3902,Z612,Z612⟩,Z1454,Z2235,(R u57 Z2918 57)⟩,⟨⟨Z840,Z3970,Z840,Z840⟩,(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2421,Z3257⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),(R Z4055 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1866,Z2651⟩,⟨⟨(R Z473 u106 106),Z3784,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1289,Z4133,Z1289,Z1289⟩,(R u57 Z2083 57),Z2768⟩,⟨⟨Z656,Z3920,Z656,Z656⟩,Z1487,Z2291,(R u57 Z2947 57)⟩,⟨⟨Z889,Z3986,Z889,Z889⟩,(R u65 Z1684 65),Z2488,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4072,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),Z2667⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,⟨Z1322,(R Z4149 u120 120),Z1322,Z1322⟩,Z2170,Z2808⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1522 96),(R Z2328 u125 125),(R u57 Z3011 57)⟩,⟨⟨Z925,Z4004,Z925,Z925⟩,Z1725,(R u121 Z2529 121),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z4009,Z933,Z933⟩,(R Z1745 u106 106),Z2561⟩,⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨Z526,Z3841,Z526,Z526⟩,⟨Z1344,(R Z4154 u120 120),Z1344,Z1344⟩,Z2194,Z2813⟩,⟨⟨(R u71 Z720 71),Z3941,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2334,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1780,(R Z2589 u122 122)⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,⟨(R Z1187 u32 32),Z4106,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1978 7),Z2724⟩,⟨⟨(R Z578 u92 92),Z3877,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1384,Z2223,(R u64 Z2861 64)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1573,Z2384,Z3158⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,Z1828,Z2630⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,⟨(R u121 Z1251 121),(R Z4122 u106 106),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2038,Z2755⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2240,(R u57 Z2923 57)⟩,⟨⟨Z856,Z3975,Z856,Z856⟩,(R u1 Z1644 1),(R Z2430 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1881,Z2656⟩,⟨⟨Z484,Z3792,Z484,Z484⟩,⟨Z1294,Z4138,Z1294,Z1294⟩,(R u121 Z2109 121),Z2787⟩,⟨⟨(R u70 Z670 70),Z3925,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),Z2303,(R u57 Z2952 57)⟩,⟨⟨Z897,(R Z3993 u106 106),Z897,Z897⟩,Z1696,(R u57 Z2499 57),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z4013,Z942,Z942⟩,Z1752,Z2565⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4082 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨Z551,Z3859,Z551,Z551⟩,⟨Z1360,(R Z4158 u120 120),Z1360,Z1360⟩,Z2198,Z2843⟩,⟨⟨(R u71 Z727 71),Z3945,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1558 u32 32),Z2341,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4030,Z990,Z990⟩,Z1789,Z2594⟩,⟨⟨(R u65 Z403 65),Z3715,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1212 u120 120),Z4110,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,Z1391,Z2227,Z2869⟩,⟨⟨(R u65 Z826 65),(R Z3963 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1579,Z2388,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z190,Z3515,Z190,Z190⟩,⟨Z1034,Z4047,Z1034,Z1034⟩,Z1847,(R Z2644 u123 123)⟩,⟨⟨Z442,Z3763,Z442,Z442⟩,⟨(R u121 Z1258 121),Z4126,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u57 Z2070 57),Z2759⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,(R Z1476 u125 125),Z2258,(R u57 Z2927 57)⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,(R u65 Z1670 65),(R u64 Z2441 64),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4065,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1889,Z2660⟩,⟨⟨Z495,Z3806,Z495,Z495⟩,⟨Z1303,(R Z4142 u112 112),Z1303,Z1303⟩,Z2137,(R Z2800 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3929,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2309,(R u57 Z2956 57)⟩,⟨⟨Z903,Z3997,Z903,Z903⟩,Z1705,(R u57 Z2506 57),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4017,Z951,Z951⟩,Z1763,Z2570⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4086 u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),(R Z2696 u120 120)⟩,⟨⟨Z557,Z3863,Z557,Z557⟩,⟨(R (R Z1371 u92 92) u123 123),(R Z4162 u120 120),(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,Z2209,Z2847⟩,⟨⟨Z739,Z3949,Z739,Z739⟩,(R u96 Z1564 96),Z2363,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1001 u92 92),Z4034,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1798,Z2617⟩,⟨⟨(R u65 Z411 65),Z3721,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1225 57),(R Z4114 u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2003 71),Z2738⟩,⟨⟨Z596,Z3899,Z596,Z596⟩,Z1450,Z2231,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z834 65),Z3967,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1621 96),Z2395,Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3563,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,(R Z4052 u106 106),Z1041,Z1041⟩,Z1851,Z2648⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R u57 Z2078 57),Z2765⟩,⟨⟨(R u6 Z650 6),(R Z3917 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),(R (R Z2271 u106 106) u112 112),(R u121 Z2943 121)⟩,⟨⟨Z882,Z3983,Z882,Z882⟩,(R u65 Z1679 65),Z2450,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3598,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),(R Z4069 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2664⟩,⟨⟨Z504,Z3828,Z504,Z504⟩,⟨(R (R Z1319 u92 92) u122 122),(R Z4146 u112 112),(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2141,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3933,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1518 96),(R Z2325 u125 125),(R u57 Z3002 57)⟩,⟨⟨Z911,Z4001,Z911,Z911⟩,Z1718,(R u121 Z2523 121),Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z974,Z4022,Z974,Z974⟩,Z1774,Z2580⟩,⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),(R Z4102 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1971 7),Z2712⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R Z2219 u123 123),(R Z2854 u120 120)⟩,⟨⟨(R u96 Z771 96),Z3955,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1569 96),(R (R Z2378 u106 106) u112 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3481,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1005,Z4039,Z1005,Z1005⟩,Z1820,Z2621⟩,⟨⟨Z424,Z3735,Z424,Z424⟩,⟨(R u57 Z1234 57),(R Z4118 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2016,(R Z2751 u125 125)⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,Z1456,Z2236,(R u57 Z2919 57)⟩,⟨⟨Z845,(R Z3971 u120 120),Z845,Z845⟩,(R (R u96 Z1637 96) u128 128),Z2422,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4056,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1869,Z2652⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨Z1290,Z4134,Z1290,Z1290⟩,(R u121 Z2102 121),Z2770⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,Z2297,(R u57 Z2948 57)⟩,⟨⟨Z892,Z3987,Z892,Z892⟩,(R u65 Z1685 65),(R u57 Z2490 57),Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3629,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,(R Z4073 u120 120),Z1105,Z1105⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨Z516,Z3835,Z516,Z516⟩,⟨Z1327,Z4150,Z1327,Z1327⟩,Z2179,Z2809⟩,⟨⟨(R u7 Z703 7),Z3937,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1523 96),Z2329,(R u57 Z3012 57)⟩,⟨⟨Z926,Z4005,Z926,Z926⟩,Z1731,(R u121 Z2531 121),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z4010,Z935,Z935⟩,Z1746,Z2562⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3642,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),(R Z4079 u106 106),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨Z527,Z3847,Z527,Z527⟩,⟨Z1345,Z4155,Z1345,Z1345⟩,Z2195,Z2817⟩,⟨⟨(R u71 Z721 71),Z3942,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2335,Z3076⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u96 Z1191 96),Z4107,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z1991 71),Z2725⟩,⟨⟨(R Z579 u92 92),Z3880,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1385,Z2224,Z2862⟩,⟨⟨Z814,Z3960,Z814,Z814⟩,Z1575,Z2385,Z3183⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨Z1022,(R Z4044 u120 120),Z1022,Z1022⟩,Z1833,Z2639⟩,⟨⟨Z434,Z3759,Z434,Z434⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z2061 u112 112) u120 120),Z2756⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,Z2241,(R u57 Z2924 57)⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,(R u1 Z1647 1),(R Z2432 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2657⟩,⟨⟨Z487,Z3801,Z487,Z487⟩,⟨Z1295,Z4139,Z1295,Z1295⟩,(R Z2112 u106 106),Z2788⟩,⟨⟨(R u70 Z673 70),Z3926,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),Z2304,(R u57 Z2953 57)⟩,⟨⟨Z898,(R Z3994 u106 106),Z898,Z898⟩,Z1698,(R u57 Z2502 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4014,Z945,Z945⟩,Z1754,Z2566⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3653,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4083,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2693⟩,⟨⟨Z552,Z3860,Z552,Z552⟩,⟨Z1362,Z4159,Z1362,Z1362⟩,Z2200,Z2844⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1561 96),Z2342,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z88,Z3451,Z88,Z88⟩,⟨Z996,Z4031,Z996,Z996⟩,Z1794,Z2607⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨Z587,Z3896,Z587,Z587⟩,Z1395,Z2228,(R u64 Z2876 64)⟩,⟨⟨(R u65 Z828 65),(R Z3964 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1586,Z2389,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,Z1848,(R Z2645 u123 123)⟩,⟨⟨Z446,Z3775,Z446,Z446⟩,⟨(R u121 Z1260 121),Z4127,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),Z2259,(R u57 Z2928 57)⟩,⟨⟨Z873,Z3980,Z873,Z873⟩,(R u65 Z1673 65),Z2442,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),(R Z4066 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1890,Z2661⟩,⟨⟨Z500,Z3808,Z500,Z500⟩,⟨Z1312,(R (R Z4143 u112 112) u120 120),Z1312,Z1312⟩,Z2138,(R Z2801 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3930,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,Z2313,Z2972⟩,⟨⟨Z905,Z3998,Z905,Z905⟩,Z1707,(R u121 Z2516 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,Z4018,Z957,Z957⟩,Z1768,Z2571⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),(R Z2698 u120 120)⟩,⟨⟨Z560,Z3864,Z560,Z560⟩,⟨(R (R Z1372 u92 92) u123 123),(R Z4163 u120 120),(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,Z2211,Z2849⟩,⟨⟨Z746,Z3950,Z746,Z746⟩,(R u96 Z1565 96),Z2365,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1002 u92 92),Z4036,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1799,Z2618⟩,⟨⟨(R u65 Z412 65),Z3722,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1226 57),(R (R Z4115 u106 106) u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨Z599,Z3900,Z599,Z599⟩,Z1451,Z2232,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z835 65),Z3968,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 (R Z1634 u92 92) 96),Z2419,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3564,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4053,Z1045,Z1045⟩,Z1852,Z2649⟩,⟨⟨(R Z469 u106 106),Z3782,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R u57 Z2080 57),Z2766⟩,⟨⟨(R u6 Z651 6),(R Z3918 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R Z2272 u106 106) u112 112),(R u121 Z2944 121)⟩,⟨⟨Z884,Z3984,Z884,Z884⟩,(R u65 Z1681 65),(R u64 Z2451 64),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3610,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4070,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1901 u69 69),Z2665⟩,⟨⟨Z506,Z3829,Z506,Z506⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2142,Z2806⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1519 96),(R Z2326 u125 125),(R u57 Z3003 57)⟩,⟨⟨Z913,Z4002,Z913,Z913⟩,Z1720,(R u121 Z2525 121),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z4023,Z975,Z975⟩,Z1775,Z2583⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1973 7),Z2721⟩,⟨⟨Z571,Z3874,Z571,Z571⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R Z2220 u123 123),(R Z2855 u120 120)⟩,⟨⟨(R u96 Z777 96),Z3956,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1570 96),(R (R Z2381 u106 106) u112 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3486,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1011,(R Z4040 u112 112),Z1011,Z1011⟩,Z1823,Z2624⟩,⟨⟨Z425,Z3737,Z425,Z425⟩,⟨(R u57 Z1235 57),(R (R Z4119 u106 106) u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2028,(R Z2752 u125 125)⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1457,Z2237,(R u57 Z2920 57)⟩,⟨⟨Z847,(R Z3972 u120 120),Z847,Z847⟩,(R (R u96 (R Z1638 u92 92) 96) u128 128),Z2424,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3572,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,⟨Z1291,Z4135,Z1291,Z1291⟩,(R u121 Z2104 121),Z2784⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2299,(R u57 Z2949 57)⟩,⟨⟨Z894,Z3988,Z894,Z894⟩,Z1687,(R u57 Z2493 57),Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4074,Z1110,Z1110⟩,(R u6 Z1915 6),Z2676⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,⟨Z1328,Z4151,Z1328,Z1328⟩,Z2191,Z2810⟩,⟨⟨Z709,Z3938,Z709,Z709⟩,Z1525,Z2330,(R u57 Z3013 57)⟩,⟨⟨Z928,Z4006,Z928,Z928⟩,(R Z1741 u106 106),(R u121 Z2532 121),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z4011,Z937,Z937⟩,Z1748,Z2563⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1940 70),Z2687⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨Z1346,Z4156,Z1346,Z1346⟩,Z2196,Z2818⟩,⟨⟨(R u71 Z723 71),Z3943,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,Z2336,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z984,(R Z4028 u120 120),Z984,Z984⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3712,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u96 Z1194 96),Z4108,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u71 Z1993 71),Z2726⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,Z1389,Z2225,(R u64 Z2867 64)⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2386,Z3204⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1839,(R Z2641 u123 123)⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,⟨(R u121 Z1255 121),(R Z4124 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2064,Z2757⟩,⟨⟨(R Z630 u69 69),Z3909,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1468,Z2242,(R u57 Z2925 57)⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,(R u1 Z1653 1),(R Z2433 u112 112),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,Z2658⟩,⟨⟨Z490,Z3803,Z490,Z490⟩,⟨Z1300,(R Z4140 u112 112),Z1300,Z1300⟩,Z2126,Z2796⟩,⟨⟨(R u70 Z674 70),Z3927,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1511 96),Z2306,(R u57 Z2954 57)⟩,⟨⟨Z900,Z3995,Z900,Z900⟩,Z1701,(R u57 Z2503 57),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z4015,Z947,Z947⟩,Z1757,Z2567⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3654,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),(R Z2694 u120 120)⟩,⟨⟨Z553,Z3861,Z553,Z553⟩,⟨Z1365,Z4160,Z1365,Z1365⟩,Z2203,Z2845⟩,⟨⟨(R u71 Z730 71),Z3947,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1562 96),Z2346,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3454,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z998 u92 92),Z4032,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1795,Z2615⟩,⟨⟨(R u65 Z408 65),Z3718,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2000 71),Z2733⟩,⟨⟨Z590,Z3897,Z590,Z590⟩,(R Z1400 u32 32),Z2229,Z2882⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1615 96),Z2393,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4049,Z1037,Z1037⟩,Z1849,(R Z2646 u123 123)⟩,⟨⟨Z450,Z3776,Z450,Z450⟩,⟨(R u121 Z1261 121),(R Z4128 u120 120),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2269,(R u57 Z2929 57)⟩,⟨⟨Z875,Z3981,Z875,Z875⟩,(R u65 Z1675 65),(R u64 Z2445 64),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3593,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1892,Z2662⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨(R (R Z1317 u92 92) u122 122),(R Z4144 u112 112),(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,Z2139,(R Z2802 u120 120)⟩,⟨⟨Z686,(R Z3931 u120 120),Z686,Z686⟩,Z1516,Z2317,(R u57 Z3000 57)⟩,⟨⟨Z907,(R Z3999 u112 112),Z907,Z907⟩,Z1710,(R u121 Z2519 121),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,Z4020,Z968,Z968⟩,Z1769,Z2574⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1958,(R Z2699 u120 120)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,⟨(R (R Z1373 u92 92) u123 123),(R Z4164 u120 120),(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,Z2214,Z2850⟩,⟨⟨Z752,Z3951,Z752,Z752⟩,(R u96 Z1566 96),(R (R Z2376 u106 106) u112 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1003 u92 92),(R Z4037 u106 106),(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1800,Z2619⟩,⟨⟨Z417,Z3724,Z417,Z417⟩,⟨(R u57 Z1229 57),(R Z4116 u106 106),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2005,(R Z2748 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3901,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1453,Z2234,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z837 65),Z3969,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u96 (R Z1635 u92 92) 96) u128 128),Z2420,Z3237⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4054,Z1048,Z1048⟩,Z1860,Z2650⟩,⟨⟨(R Z472 u106 106),Z3783,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1283,(R Z4132 u112 112),Z1283,Z1283⟩,(R u57 Z2081 57),Z2767⟩,⟨⟨(R u6 Z653 6),Z3919,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2276,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z886,Z3985,Z886,Z886⟩,(R u65 Z1682 65),Z2457,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,Z2666⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,⟨(R (R Z1321 u92 92) u122 122),Z4148,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2143,Z2807⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1520 96),(R Z2327 u125 125),(R u57 Z3010 57)⟩,⟨⟨Z916,Z4003,Z916,Z916⟩,Z1722,(R u121 Z2528 121),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,(R Z4024 u112 112),Z976,Z976⟩,Z1777,Z2586⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,(R u7 Z1976 7),Z2722⟩,⟨⟨(R Z574 u92 92),Z3875,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1379,(R Z2221 u123 123),(R Z2856 u120 120)⟩,⟨⟨(R Z787 u112 112),(R Z3957 u106 106),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1571,Z2382,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z161,Z3496,Z161,Z161⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,Z1824,Z2626⟩,⟨⟨Z428,Z3739,Z428,Z428⟩,⟨(R u121 Z1246 121),(R Z4120 u106 106),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2034,Z2753⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,Z1459,Z2238,(R u57 Z2921 57)⟩,⟨⟨Z849,Z3973,Z849,Z849⟩,(R (R u96 (R Z1639 u92 92) 96) u128 128),Z2425,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3574,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1875 u5 5),Z2654⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,⟨Z1292,(R Z4136 u120 120),Z1292,Z1292⟩,(R u121 Z2106 121),Z2785⟩,⟨⟨(R u70 Z667 70),(R Z3923 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u32 32),Z2301,(R u57 Z2950 57)⟩,⟨⟨Z895,Z3991,Z895,Z895⟩,Z1693,(R u57 Z2496 57),Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4075,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨Z521,Z3839,Z521,Z521⟩,⟨Z1330,Z4152,Z1330,Z1330⟩,Z2192,Z2811⟩,⟨⟨(R u71 Z714 71),Z3939,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2332,(R u57 Z3014 57)⟩,⟨⟨Z929,(R Z4007 u120 120),Z929,Z929⟩,(R Z1743 u106 106),Z2537,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
