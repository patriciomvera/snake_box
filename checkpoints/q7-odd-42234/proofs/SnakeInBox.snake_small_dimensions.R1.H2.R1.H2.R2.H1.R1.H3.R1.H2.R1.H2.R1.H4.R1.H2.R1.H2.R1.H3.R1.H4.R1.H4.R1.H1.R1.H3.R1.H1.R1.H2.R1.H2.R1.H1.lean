import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030076833871) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 3260753) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187741) (lf 116561118134336) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253)) (node (node (lf 1433745) (lf 2089147) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 1089543) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268019740704) (lf 136354877866086) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9150593986187708924056)) (node (node (lf 118209782161559) (lf 141303956250849) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3162407) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 128653061865496) (lf 35737953443865) (lf 35737953443865)) (lf 7315529805) (lf 129757741613220))) (node (node (node (lf 1089541) (lf 140203773452495) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 126457259802696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 118761685827734)) (node (node (lf 1450129) (lf 17249050813) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 12885426181) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 51133398294605)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 10200743953) (lf 1482805) (lf 1482805)) (lf 8486466154191170060422) (lf 9371954918371161129118)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 128654135607336) (lf 106115288703129) (lf 106115288703129)) (lf 1695823) (lf 66527500754985))) (node (node (node (lf 1630343) (lf 9445818464107209818288) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 3441003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 119861129461846) (lf 69823216705567) (lf 69823216705567)) (lf 53332287332377)) (node (node (lf 29139004497941) (lf 141304358756543) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 15704342533) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 121510733455565)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366241058964) (lf 14362001425) (lf 103366241058964) (lf 103366241058964)) (lf 119311039013063) (lf 123710025212113)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 16107601972) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 16040960235))) (node (node (node (lf 1417361) (lf 8658034745) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833775) (lf 139652607492186) (lf 140200551833775) (lf 140200551833775)) (lf 119311441666201)) (node (node (lf 6641530511650192507012) (lf 14167680482238421270592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 12080021511) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 16912449553) (lf 35737953558581) (lf 35737953558581)) (lf 58829979639883) (lf 9445746397716005191840)) (node (node (lf 106113677893785) (lf 3490115) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353737) (lf 139104127639781)))) (node (node (node (node (lf 548883) (lf 132507192090855) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 3424597) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100906021045) (lf 125357211287616) (lf 139100906021045) (lf 139100906021045)) (lf 118761551593620)) (node (node (lf 1695879) (lf 1144052859522465978) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 1089553) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691421857) (lf 136355146301546) (lf 106115691421857) (lf 106115691421857)) (lf 52232909840411)) (node (node (lf 118209782210711) (lf 9482770506747171700960) (lf 118209782210711) (lf 118209782210711)) (node (lf 11215908654132681342992) (lf 15435874311) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (node (lf 94300641436780481776779288) (lf 139648178307096) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 100344827939109294114947140) (lf 7047274535))) (node (node (node (lf 565253) (lf 9372022478413690945710) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3490145) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (lf 53332287348821)) (node (node (lf 1812111379) (lf 141304224653533) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 14227767301) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476644) (lf 12080021521) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 48933166964805) (lf 53332690051105)) (node (node (lf 86441664369572614550798358) (lf 3391797) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280857) (lf 139649252048936) (lf 136901614280857) (lf 136901614280857)) (lf 6375989323) (lf 57731139051561))) (node (node (node (lf 110512261243017) (lf 991335) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3285391) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691405487) (lf 128657222615126) (lf 106115691405487) (lf 106115691405487)) (lf 66526963769417)) (node (node (lf 83418980732527781374738436) (lf 1153061708313116862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 16643981317) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 15033171985) (lf 3691307031) (lf 3691307031)) (lf 119310502109321) (lf 141302345490649)) (node (node (lf 35736342732825) (lf 3309887) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881812010) (lf 102266795671606) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1712209) (lf 68726792478821))) (node (node (node (lf 1679493) (lf 141303956054201) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 3473789) (lf 57727649128485) (lf 57727649128485)) (node (lf 9371810785588751548574) (lf 16107962464) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622493337)) (node (node (lf 7822230220957885309060) (lf 141304358969585) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 12482723847) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 981886983818403986) (lf 3244315) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558569) (lf 92369177608216) (lf 35737953558569) (lf 35737953558569)) (lf 120410282221763) (lf 1876069)) (node (node (lf 7084274890716363292816) (lf 3260743) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 116560715481146) (lf 68723570860077) (lf 68723570860077)) (lf 1744981) (lf 132507057823949)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3359063) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 136352327729216) (lf 106115557138589) (lf 106115557138589)) (lf 6376054807)) (node (node (lf 927837191354318982) (lf 1711438235534458972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (node (lf 106115691323553) (lf 16913399932) (lf 106115691323553) (lf 106115691323553)) (lf 1558296054712582170)) (node (node (lf 7896026205551489900678) (lf 9482761497348356702400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607919) (lf 1966087) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3506473) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 105564391079976) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 15973802182))) (node (node (node (lf 1613957) (lf 141303419363537) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3391845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348809)) (node (node (lf 10403094675) (lf 8658083951) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 14630469637) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 3211529) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608667668) (lf 12482723857) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 57729796874249) (lf 70925010313297)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 109963242962996) (lf 136901614182553) (lf 136901614182553)) (lf 100949364644900102929465414) (lf 61030211084363))) (node (node (node (lf 237585) (lf 1040471) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3408249) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691372703) (lf 139652339056726) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509781)) (node (node (lf 117108257235091) (lf 70927023841345) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 17046683653) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 15435874321) (lf 101717107859607) (lf 101717107859607)) (lf 972888033719779464) (lf 123709890961617)) (node (node (lf 87045020344130017658339344) (lf 3440961) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371814563866) (lf 117659958689846) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12396576851988690042896) (lf 68726792478765))) (node (node (node (lf 918828892453732484) (lf 16711876792) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 3383707) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356260913) (lf 126459138850916) (lf 35738356260913) (lf 35738356260913)) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 141304358904001) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 13422362631) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 4093878299) (lf 3522847) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 105563317338136) (lf 66524279136297) (lf 66524279136297)) (lf 1053955576194228418) (lf 1603340847951945764)) (node (node (lf 8265006124671490523280) (lf 3490121) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311925) (lf 125356808634426) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456747122756) (lf 139104127590605)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3359067) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 117661166649416) (lf 139100905971885) (lf 139100905971885)) (lf 119311441649815)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 12214255621) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197728441) (lf 139654889193596) (lf 141300197728441) (lf 141300197728441)) (lf 1810525)) (node (node (lf 48930482233367) (lf 3219847) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607913) (lf 16912449543) (lf 132504104607913) (lf 132504104607913)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (node (lf 101717107875993) (lf 119858042454056) (lf 101717107875993) (lf 101717107875993)) (lf 14832738501) (lf 130857387475110))) (node (node (node (lf 581639) (lf 132507057660081) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956079) (lf 16107864148) (lf 69823350956079) (lf 69823350956079)) (lf 48934106505241)) (node (node (lf 15944596496403) (lf 17249067247) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315234853) (lf 15301640197) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 119307817394313) (lf 3244301) (lf 119307817394313) (lf 119307817394313)) (node (lf 103915996881045) (lf 13422362641) (lf 103915996881045) (lf 103915996881045)) (lf 99135754527527676485861384) (lf 106390194929471084095537184)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (node (lf 9150418326558640242840) (lf 123157382692916) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16040730831) (lf 1630363545496281162))) (node (node (node (lf 368645) (lf 712759) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 3506553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911309487) (lf 128657491050586) (lf 105015911309487) (lf 105015911309487)) (lf 123709622509769)) (node (node (lf 99516339658901) (lf 70926889590881) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 10200743943) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 9298167940976811344076)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167352037526) (lf 1966097) (lf 101167352037526) (lf 101167352037526)) (lf 50033081294923) (lf 141302345441489)) (node (node (lf 123705863954589) (lf 3547567) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349)) (lf 132505178595529) (lf 13429788191944442740780))) (node (node (node (lf 647199) (lf 2072795) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 3539327) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 138553766936676) (lf 70922862469153) (lf 70922862469153)) (lf 9150593986187843240136)) (node (node (lf 100615582834835) (lf 141304224751809) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 69825364451415)) (node (node (lf 6241394717) (lf 3391779) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 119856968712216) (lf 66524816023605) (lf 66524816023605)) (lf 5167996997) (lf 130307497435301)) (node (node (lf 1306066984232058915) (lf 3490125) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 68723570810909) (lf 136351925076026) (lf 68723570810909) (lf 68723570810909)) (lf 12544200349672429617172) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 286725) (lf 61030076833839) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3342673) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 117660629778496) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315076)) (node (node (lf 1695889) (lf 1925339) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 1106053) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228420168508112928) (lf 138553901154406) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1794139)) (node (node (lf 100615985488019) (lf 141303956250817) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 15033491552) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 16107372568) (lf 66524816023593) (lf 66524816023593)) (lf 6241755205) (lf 129757741613220))) (node (node (node (lf 73733) (lf 140203773452463) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3375457) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 128656283091016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962077846)) (node (node (lf 1712273) (lf 16980484317) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 12885991488) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 68725718605909)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339638464533) (lf 10201735192) (lf 31339638464533) (lf 31339638464533)) (lf 8486466157489704943750) (lf 9371954918370892693662)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184565) (lf 16107503656) (lf 136902151184565) (lf 136902151184565)) (lf 5436465227) (lf 57731273269289))) (node (node (node (lf 40134926082057) (lf 1153054011731607728) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 3457387) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96114251527134608588390430) (lf 123159664394326) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 66526426865737)) (node (node (lf 46731190542357) (lf 17114718431) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 15704563818) (lf 12684992683) (lf 12684992683)) (lf 42336097181763) (lf 139103053766869)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 14362484822) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912455614601) (lf 141302345490653)) (node (node (lf 35736342749209) (lf 3277117) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 136351522422836) (lf 34638710399003) (lf 34638710399003)) (lf 16040714439) (lf 15906726059))) (node (node (node (lf 1679505) (lf 8121032793) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3391869) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833759) (lf 125359358771296) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043033)) (node (node (lf 7822122132367603810436) (lf 141304359002361) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 12080701492) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813353) (lf 16912621692) (lf 31339772813353) (lf 31339772813353)) (lf 58829979607107) (lf 9445746397716005126304)) (node (node (lf 123705863938201) (lf 3195205) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 139650191573046) (lf 33539064504365) (lf 33539064504365)) (lf 8265082710607389065360) (lf 130307900350669)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735787) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3473749) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 126456722931776) (lf 139100906021037) (lf 139100906021037)) (lf 120960574849172)) (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 828755251310133384) (lf 1187973) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197744829) (lf 138554169589866) (lf 141300197744829) (lf 141300197744829)) (lf 1558297154291458122)) (node (node (lf 6715326495144419672198) (lf 9482770506747171569856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 15436144742) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 7449927751))) (node (node (node (lf 1122437) (lf 141303419363565) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3514795) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244535) (lf 139651399532616) (lf 35738356244535) (lf 35738356244535)) (lf 48934106603593)) (node (node (lf 1812127763) (lf 141304224653501) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 101715631349911) (lf 3547567) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337476628) (lf 12080783412) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 57729796874311) (lf 53332690018337)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 6198790635083801870468) (lf 991319) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3482023) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405471) (lf 16107880534) (lf 106115691405471) (lf 106115691405471)) (lf 53332287234073)) (node (node (lf 83418980840616371454885892) (lf 2105473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906250925) (lf 16644087928) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 123709890928845)) (node (node (lf 50031738740763) (lf 3358995) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835849238) (lf 15033573472) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 972891882211819716) (lf 123710025179297)) (node (node (lf 53328528777241) (lf 3350935) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371881811994) (lf 105565330604086) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 53331750412365) (lf 59930565189709))) (node (node (node (lf 1417373) (lf 17181909208) (lf 1417373) (lf 1417373)) (node (lf 57727649128457) (lf 3506557) (lf 57727649128457) (lf 57727649128457)) (node (lf 9371810785588751483038) (lf 136354475212896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136903762026697)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 12483354682) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 69825498701915)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 98966247473176) (lf 35737953558553) (lf 35737953558553)) (lf 120410416439491) (lf 57731139018789)) (node (node (lf 8264866511433774596240) (lf 3408201) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (lf 51133264076869) (lf 132507057823917)))) (node (node (node (node (lf 1204359) (lf 132507192058063) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3408215) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 138551351017536) (lf 139101174472885) (lf 139101174472885)) (lf 12617996333166656798742)) (node (node (lf 1187857) (lf 1711438235534458940) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 11275378728) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197744817) (lf 17047617662) (lf 141300197744817) (lf 141300197744817)) (lf 1558297154224209946)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 1966215) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719529) (lf 109962437656616) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133) (lf 15973802150))) (node (node (node (lf 73735) (lf 141303419363505) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3424613) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356211759) (lf 125358553464916) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769431)) (node (node (lf 10403111059) (lf 8658083935) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 14630821978) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 101715094446217) (lf 3227913) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447589) (lf 12483436602) (lf 103916265447589) (lf 103916265447589)) (lf 99135164195684672269221896) (lf 53332555735073)) (node (node (lf 10671579287) (lf 3359031) (lf 10671579287) (lf 10671579287)) (node (lf 7084382990303170461848) (lf 116560312827956) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14027448523) (lf 61030211084331))) (node (node (node (lf 368657) (lf 1040439) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117047) (lf 123159932829786) (lf 140200686117047) (lf 140200686117047)) (lf 119311441764553)) (node (node (lf 99516339626131) (lf 70927023808609) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 17046741118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 87421711769747) (lf 3211543) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 15436226662) (lf 105015642742935) (lf 105015642742935)) (lf 972891882211819656) (lf 141302345474265)) (node (node (lf 87046201075363972919820304) (lf 3473729) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819341499) (lf 119858981978166) (lf 12819341499) (lf 12819341499)) (lf 12396644407632502292496) (lf 68726792429645))) (node (node (node (lf 253969) (lf 140754200232120) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3408255) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356162593) (lf 128658162139236) (lf 35738356162593) (lf 35738356162593)) (lf 123709622395033)) (node (node (lf 47832447000599) (lf 141304358772929) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 13422878792) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 69825498701903)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 109961363914776) (lf 66524279136281) (lf 66524279136281)) (lf 1053962173398221003) (lf 1603338648727093284)) (node (node (lf 1335331) (lf 3539273) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 126456320278586) (lf 68723839311917) (lf 68723839311917)) (lf 1531274456747122708) (lf 139104127590573)))) (node (node (node (node (lf 1597587) (lf 140203773485287) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3391835) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 119860189937736) (lf 139100905971869) (lf 139100905971869)) (lf 122609976533143)) (node (node (lf 663569) (lf 14020102025498287898684) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 12214902838) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 53332555817045)) (node (node (lf 48932092846103) (lf 3227907) (lf 48932092846103) (lf 48932092846103)) (node (lf 7084346957107568115856) (lf 16912539772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (lf 15906480325) (lf 66527500755045))) (node (node (node (lf 1122439) (lf 1153054011731837136) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 3178857) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956063) (lf 136353669906516) (lf 69823350956063) (lf 69823350956063)) (lf 66526426882073)) (node (node (lf 29138736029715) (lf 17249067231) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 15301910628) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442524836) (lf 13422960712) (lf 103366442524836) (lf 103366442524836)) (lf 114912455614661) (lf 106390194929471084095471648)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433495704) (lf 125356405981236) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 13893198023) (lf 1630363545496281130))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 3539321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911309471) (lf 16107913306) (lf 105015911309471) (lf 105015911309471)) (lf 136904298930391)) (node (node (lf 117108525703317) (lf 70926889590849) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 10201653272) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 1966225) (lf 855785096552431766) (lf 855785096552431766)) (lf 50032947060803) (lf 123709622460577)) (node (node (lf 106113677910169) (lf 3391811) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 128655075131446) (lf 35738222026805) (lf 35738222026805)) (lf 132506252353743) (lf 132507057873125))) (node (node (node (lf 647215) (lf 2072763) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 3309953) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288241712) (lf 139653278580836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8265118743802991411352)) (node (node (lf 118207768879251) (lf 141304224686305) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 43435608825923) (lf 52232909938719)) (node (node (lf 4093878293) (lf 3424547) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 123155503644696) (lf 31339638497305) (lf 31339638497305)) (lf 7315497035) (lf 15839568068)) (node (node (lf 11208532131) (lf 3440975) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 138550948364346) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510599237829) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548869) (lf 69826438324303) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 119859653066816) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573102740)) (node (node (lf 1302663) (lf 1925307) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 139269) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421881) (lf 139653412798566) (lf 106115691421881) (lf 106115691421881)) (lf 52233044189211)) (node (node (lf 118208171532435) (lf 141303956119745) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 15301640199) (lf 35737416605737) (lf 35737416605737)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 136349643374616) (lf 66524816023577) (lf 66524816023577)) (lf 7315497029) (lf 1892455))) (node (node (node (lf 172037) (lf 8855513644349823500462) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298010295745849426076) (lf 16107765832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060220711062)) (node (node (lf 1204243) (lf 16980484285) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 13422362629) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 51133398294557)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661720085) (lf 11274616849) (lf 33538661720085) (lf 33538661720085)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 6375596055) (lf 3309873) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 136350717116456) (lf 101716973658265) (lf 101716973658265)) (lf 5436465223) (lf 66527500738633))) (node (node (node (lf 79790579942186610048679940) (lf 1153054011597390000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3309933) (lf 96218610196643) (lf 96218610196643)) (node (lf 96114251522628260181950494) (lf 125358687682646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 48933972287513)) (node (node (lf 46732801155093) (lf 17114718399) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 1966085) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 14630469649) (lf 1499191) (lf 1499191)) (lf 119310502125705) (lf 123710025212065)) (node (node (lf 53328528793625) (lf 3244351) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064422427) (lf 138550545711156) (lf 33539064422427) (lf 33539064422427)) (lf 16040845519) (lf 1071986469458493610))) (node (node (node (lf 1286277) (lf 8120901689) (lf 1286277) (lf 1286277)) (node (lf 57728185999399) (lf 3416479) (lf 57728185999399) (lf 57728185999399)) (node (lf 7084410014100092207262) (lf 126458870415456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622493385)) (node (node (lf 7822230218758660702340) (lf 141304359002353) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 12214255623) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 1826911)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813337) (lf 17046683665) (lf 31339772813337) (lf 31339772813337)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 123708011454621) (lf 3227973) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (lf 8855378520966094717072) (lf 130307900350637)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3490133) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 128655746220096) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573102740)) (node (node (lf 1695903) (lf 70926889492541) (lf 1695903) (lf 1695903)) (node (lf 828759099802173576) (lf 10200743941) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115691389105) (lf 139653681234026) (lf 106115691389105) (lf 106115691389105)) (lf 1558297154291458074)) (node (node (lf 7895918115861830975622) (lf 9482770506746634698944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 15704342535) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 7449927719))) (node (node (node (lf 1220741) (lf 132507192107217) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3539297) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 117661971955796) (lf 35738356244527) (lf 35738356244527)) (lf 66526426882133)) (node (node (lf 1234000593027235859) (lf 1153060608667254972) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703019) (lf 14362001413) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 68725987057749)) (node (node (lf 101715094462601) (lf 3383707) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387139475112755220) (lf 12214255633) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 57730333745223) (lf 70925010329681)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184553) (lf 102266661453876) (lf 136902151184553) (lf 136902151184553)) (lf 6375989319) (lf 13282196222757367775272))) (node (node (node (lf 7379382255801213173892) (lf 991287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3252619) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117051) (lf 136353804124246) (lf 140200686117051) (lf 140200686117051)) (lf 66526963769369)) (node (node (lf 86321931657363) (lf 70927023841401) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 16912449541) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 15301640209) (lf 105015777091751) (lf 105015777091751)) (lf 7969930299079227113608) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3375425) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 109963377180726) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750412361) (lf 59930565189677))) (node (node (node (lf 1679517) (lf 17181909176) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3539325) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9371806279240076607646) (lf 138553498501216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311307448473)) (node (node (lf 30238247673875) (lf 141304358969537) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 12885426183) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 53332690034719)) (node (node (lf 2214830107) (lf 3522845) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 100065759117336) (lf 66524816023607) (lf 66524816023607)) (lf 129206509461699) (lf 59930162274341)) (node (node (lf 8265006124671624773776) (lf 3424585) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 119859250413626) (lf 35738221977645) (lf 35738221977645)) (lf 48933972254741) (lf 139104396091597)))) (node (node (node (node (lf 1335431) (lf 132507192058031) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3424599) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 139650862661696) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991)) (node (node (lf 139273) (lf 1711438235534327868) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 12080021509) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115557171377) (lf 138555109113976) (lf 106115557171377) (lf 106115557171377)) (lf 14967087323)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 16643981319) (lf 132503030833321) (lf 132503030833321)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719513) (lf 116559507521576) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277) (lf 15503769766))) (node (node (node (lf 188423) (lf 132507191877809) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 126458065109076) (lf 35738356211743) (lf 35738356211743)) (lf 53332287348761)) (node (node (lf 84672462880915) (lf 8523735103) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 15033171973) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 119307280490633) (lf 3178765) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 12885426193) (lf 103916265447573) (lf 103916265447573)) (lf 99135754527523827993837576) (lf 106390194929471084095537232)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594024) (lf 117659824472116) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14027448519) (lf 59930564976683))) (node (node (node (lf 630801) (lf 843863) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3449251) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117039) (lf 125358956118106) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043093)) (node (node (lf 117108525670547) (lf 70927023808577) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 1187847) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168998) (lf 15704342545) (lf 104465954168998) (lf 104465954168998)) (lf 972891882211803272) (lf 141302345474257)) (node (node (lf 88521357631641) (lf 3506497) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325083) (lf 123157516910646) (lf 12819325083) (lf 12819325083)) (lf 114912858317001) (lf 68726792429613))) (node (node (node (lf 385041) (lf 2089213) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3441023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738221944865) (lf 16107995236) (lf 35738221944865) (lf 35738221944865)) (lf 136904298930329)) (node (node (lf 84023517546408279781031942) (lf 141304224751857) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 14227767303) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 2214830101) (lf 3293473) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 116558433779736) (lf 35737953542185) (lf 35737953542185)) (lf 1053962173263995074) (lf 1603340847750348836)) (node (node (lf 2617548835) (lf 3162443) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311901) (lf 128655343566906) (lf 68723839311901) (lf 68723839311901)) (lf 1531272257522401300) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3440987) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 123158724870216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122060287959238)) (node (node (lf 1187977) (lf 17249050861) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 12482723845) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 68725987057755)) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 17046683655) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 6375612447) (lf 3457325) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297241) (lf 125355600674856) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405) (lf 57731273498697))) (node (node (node (lf 1237127) (lf 1153054011731837104) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3359083) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705591) (lf 138552693194836) (lf 69823216705591) (lf 69823216705591)) (lf 53332287332425)) (node (node (lf 46730922074131) (lf 17249067199) (lf 46730922074131) (lf 46730922074131)) (node (lf 90673421238059478307651620) (lf 15435874309) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 7969714099905612644488) (lf 3293453) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442524820) (lf 14227767313) (lf 103366442524820) (lf 103366442524820)) (lf 119310502125765) (lf 106390194929471083827036192)) (node (node (lf 14966841503) (lf 3440955) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405299277976) (lf 126455917625396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14966972619) (lf 1630362445917274154))) (node (node (node (lf 9887797121271134814212) (lf 8658034793) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 136354072559706) (lf 140200551866551) (lf 140200551866551)) (lf 123709622509721)) (node (node (lf 117110136316053) (lf 70926889394241) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 11274616839) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465886920854) (lf 16643981329) (lf 104465886920854) (lf 104465886920854)) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 123705863954585) (lf 3424579) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026797) (lf 16107618358) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579145) (lf 132507057873101))) (node (node (node (lf 9961593105864873607174) (lf 2089195) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 57349) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 128658296356966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9150562459341049888920)) (node (node (lf 100615985504407) (lf 141304224686273) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 125354526933016) (lf 66524279119913) (lf 66524279119913)) (lf 5436448837) (lf 15839568036)) (node (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 139650460008506) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237781) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 286739) (lf 69826438324271) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 123158187999296) (lf 103916399665309) (lf 103916399665309)) (lf 120960776315028)) (node (node (lf 1433735) (lf 1794235) (lf 1433735) (lf 1433735)) (node (lf 828759099802173604) (lf 1187845) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115691421873) (lf 16108044394) (lf 106115691421873) (lf 106115691421873)) (lf 51133398212635)) (node (node (lf 118209782145171) (lf 141303419248833) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215841098488869093392) (lf 15301927012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 98531217821735768159698950) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3260711) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 138548666662936) (lf 66524279021593) (lf 66524279021593)) (lf 7315628109) (lf 7449944167))) (node (node (node (lf 303109) (lf 9372026984762365821102) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 136352864600136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1777753)) (node (node (lf 1543675923) (lf 16980353213) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 13422862408) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 68725718605901)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608667668) (lf 11275477032) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 44535120453701) (lf 1843297)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280873) (lf 138549740404776) (lf 136901614280873) (lf 136901614280873)) (lf 6376005711) (lf 66527500738601))) (node (node (node (lf 79791760605864921497911300) (lf 1040505) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 3342701) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691405495) (lf 126458199326806) (lf 106115691405495) (lf 106115691405495)) (lf 66526426865689)) (node (node (lf 46732801187861) (lf 17114587327) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 1966213) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 3825655831) (lf 14630920282) (lf 3825655831) (lf 3825655831)) (lf 119311039013061) (lf 123710025179345)) (node (node (lf 53330676293663) (lf 3277119) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (lf 8781650092566125297862) (lf 1941613))) (node (node (node (lf 1417349) (lf 13872528070709319761976) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 3441021) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588751548590) (lf 128657893703776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930389)) (node (node (lf 7822230220957683957892) (lf 141304359002337) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 12214919222) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 981886983952629915) (lf 3195163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136309) (lf 17046839422) (lf 66524279136309) (lf 66524279136309)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 123708011454617) (lf 3162439) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (lf 8855446076609906966672) (lf 139104396091621)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3539285) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 16107700288) (lf 106115557138605) (lf 106115557138605)) (lf 1761367)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 828759099802157192) (lf 10201636888) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 106115691389089) (lf 16644964472) (lf 106115691389089) (lf 106115691389089)) (lf 12765570287955624935450)) (node (node (lf 7896026202252887867526) (lf 9482770504547611443392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849705) (lf 15704580202) (lf 132503030849705) (lf 132503030849705)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 102265856147496) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 131407143297191))) (node (node (node (lf 1351813) (lf 132507192107185) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3375461) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244511) (lf 119860995244116) (lf 35738356244511) (lf 35738356244511)) (lf 48934106603545)) (node (node (lf 10134659219) (lf 2089087) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 14362386518) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 53332555767837)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674136010772) (lf 12215001142) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 57730333810761) (lf 70925010329633)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 105565196386356) (lf 136902151184537) (lf 136902151184537)) (lf 7449731143) (lf 1925227))) (node (node (node (lf 7379454313395251101828) (lf 1040487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3375481) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372719) (lf 138552827412566) (lf 106115691372719) (lf 106115691372719)) (lf 66526426767385)) (node (node (lf 99516071190675) (lf 70927023841377) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 16912523388) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 15302008932) (lf 105015777091735) (lf 105015777091735)) (lf 936859236700815496) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3408193) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414163272302936090) (lf 116560447045686) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 53331750395977) (lf 68726792478797))) (node (node (node (lf 1679533) (lf 140754200232120) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3359103) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (lf 136903762026649)) (node (node (lf 47830433718291) (lf 141304358904033) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 12886007872) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 53332690001999)) (node (node (lf 1946378261) (lf 3408159) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 102264782405656) (lf 31339772715033) (lf 31339772715033)) (lf 981897982156300482) (lf 1603340847951945796)) (node (node (lf 8265006124671624741008) (lf 3457353) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 123157785346106) (lf 35738221977629) (lf 35738221977629)) (lf 51132995510293) (lf 139104396091565)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3539287) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 116561655005256) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943)) (node (node (lf 270353) (lf 14020102025498287898684) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 12080685108) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115557171361) (lf 139654620758136) (lf 106115557171361) (lf 106115557171361)) (lf 999920078253801626)) (node (node (lf 31338296188951) (lf 3195139) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607917) (lf 16644104312) (lf 132504104607917) (lf 132504104607917)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 130857387475110))) (node (node (node (lf 319495) (lf 141303419347153) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3506533) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956087) (lf 128657088397396) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882121)) (node (node (lf 1220629) (lf 14093889002892771967038) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 15033475168) (lf 4094009381) (lf 4094009381)) (lf 1450199766641705027) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973625493) (lf 12886089792) (lf 101716973625493) (lf 101716973625493)) (lf 99135754527527676485877768) (lf 106389051217826615441096736)) (node (node (lf 14966579355) (lf 3277113) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594008) (lf 119858847760436) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14966989007) (lf 61030076604459))) (node (node (node (lf 237573) (lf 843831) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 3473785) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200686117023) (lf 126458467762266) (lf 140200686117023) (lf 140200686117023)) (lf 119311441764505)) (node (node (lf 117110136283283) (lf 70927023611969) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 1187975) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168982) (lf 15704662122) (lf 104465954168982) (lf 104465954168982)) (lf 1663051) (lf 123709890896033)) (node (node (lf 106113677910173) (lf 3522881) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844155546) (lf 125356540198966) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178595533) (lf 13429720636300764741676))) (node (node (node (lf 647185) (lf 2072811) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 70922862567457) (lf 136354743648356) (lf 70922862567457) (lf 70922862567457)) (lf 136903761928345)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 14228185172) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 52232909938767)) (node (node (lf 4093911069) (lf 3359011) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 117657945423896) (lf 35737953542169) (lf 35737953542169)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 2885984291) (lf 3457357) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 16107651130) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852) (lf 9298240007368016167084)))) (node (node (node (node (lf 873787397950718084) (lf 131407411994799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3490139) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697964) (lf 125357748158536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060287959190)) (node (node (lf 1319057) (lf 17249050845) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 12483338298) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 53332555816989)) (node (node (lf 84628054252200188107210772) (lf 3260675) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827497320592) (lf 17046757502) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8486430125394151096454) (lf 8265145767599913156766)) (node (node (lf 2080595991) (lf 3522861) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 126455112319016) (lf 106115288703145) (lf 106115288703145)) (lf 8707854109071898132676) (lf 57731273498665))) (node (node (node (lf 1368199) (lf 1085498367919390896) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 3391851) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 139652204838996) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769429)) (node (node (lf 46732801122323) (lf 141304358887647) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 15436128358) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 123709890977949)) (node (node (lf 7969822190145161576596) (lf 3326221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167217803412) (lf 14228267092) (lf 101167217803412) (lf 101167217803412)) (lf 110514274869385) (lf 106390194929469984315408416)) (node (node (lf 8191210140627843104918) (lf 3506491) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 128654940913716) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 1630363545428901930))) (node (node (node (lf 1286289) (lf 8658034777) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (node (lf 140200551866527) (lf 138553095848026) (lf 140200551866527) (lf 140200551866527)) (lf 136903762043081)) (node (node (lf 117110136348821) (lf 70926620958785) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 11275395112) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 120407194820755) (lf 3473689) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 16644186232) (lf 1515577) (lf 1515577)) (lf 50033081278531) (lf 8302034753247350751392)) (node (node (lf 123708011454623) (lf 3457347) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 136351656640566) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353741) (lf 132507057873069))) (node (node (node (lf 1302673) (lf 2089179) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 1105925) (lf 101716705222823) (lf 101716705222823)) (node (lf 96718788228421268288176160) (lf 16108011622) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9150593986187843141784)) (node (node (lf 118208171548823) (lf 141304224555201) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 123710025195735)) (node (node (lf 85837127663781805736280084) (lf 3309861) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279119897) (lf 126454038577176) (lf 66524279119897) (lf 66524279119897)) (lf 6241787981) (lf 15369535652)) (node (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 109964048269376) (lf 106115557187757) (lf 106115557187757)) (lf 119311307415701) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350e3d18ac5154a35064748d3f8cbe21aa69dc1cf1a731e245504003955a000c08c811701d6213454c8849157a009c0128d391522211c5688d3b1542114c69e8a95065a00a40138025004626a44d789231252262c50682730bea1eac6884d3d87160d5a69dc1c10052009c0128023039e2ad43848d35155217d45038923131609cc3d58ac5154a23bc32c85e10ec934e60148027004a093c6988a95065a26bc4948a0d108e17d45688aa91a6a2ad40e78aa11a6f0e4c229835a9a6b1944384861e9a6723c425549b1863212b24c3c6510c3d260e46d800590ea2b32001c0eb000a000c0798a99152208d44258ac907360d62490c85515790d2649589b085bf0eb4120c319051908fe20a8070800700145488235022e067c07580570006000453e8349153203d44a98957123224844b38987029e08fc12082e505be34c454a88491592345c4d3892d13720f241ed8983154134c61c683589a5f17d4696c929141934ae2fa8d29946a292c5054d27865a34965068d23945626ba690c9eb1a3f29945034d1b874e21c2683cccb135929be4808ac493e329c4537407b8e26189202cc69d1129001608c811701d6016400280f31532212c56482351a3e33f454a89f1134e26bc4968929137228344c18aa1039e0f6c03d8ab4930733f454a839706b610a443683c911f20f9c566407b879200a4012843115a223ac43586671a0d00160028059046a045c0cf80eb00ae2a140008a7d155a260c5648349153203d467e895312aa255c54a8919123a24844b38945130e053c68b89a7125a26e403d807d05ca0f241f383db159a2a8468cc8f91a130e5c436407b953208d44c18ac9000629f403d85a10486346c3d18aa1158a2a940e7865f19ee2ad251ecd0910d9260e3d08a3d1579001602c8235022e067c0758027004600140798a991a322b244c182771316248c4d489f09a3f2a741ae845d1a27214456849f199fa345c54a4983846a2a6468982d919fa2a5402b8027004a000c0008a7d10aa0cb412189a7130624b448c89b912ce053c4f883c89a3b24b44dc49e993d20d7268dca8714fe0e5c1ad8451089e024268cc84b000927a65438a7f08b6116404849c587160d62239c8110f2d001602c82350232045c0cf80eb00ae009c0118003000229f41a48a9901ea254c4aa8957123224744908967138a261c4f4814f000a2b2467e8a951a2e269c4d4892d124626e44c5827705b227c412183c9109e11cc2214d17804e00941964d15872e21ba689c42908e60d6c1cb8aa093e30c040e083d908ea0f9c5508acd072e23e42564005955a00a40138025004600140018a7d10922af4121807b05b2141c13b898b1322248c4948a0713e217d429a8d119552343e5528d0d8a263412685c4eb0aa934261d1832d15291e264818ac4864f24a44f84059846a0b7c02c8d0904761e2419349998cd621aa193ca99033e26641e2811701d6009c012802304ee262c49189a9064e2a5467e88491591342602c819f05be26641e283c7046a046408b80eb0052009c0128003000229f41a48a990486261c490895701ea212c5648cfd152a0c9c4d489af124624a44e78a0d10a217d45688aa91a1221b443583970cce2a840e78ab49a13232c476847b1541340e4258ac899eb0e8c679c90310d928f63d58aa5130b144c3ca4059833e0b7c4cc83c50232045c07580570002098c67981510692340c556885515320b7c11a8059150a009c012800314fa2af41218983130a246448e8997128a0a6c03e856110962b2467e8a95064e269c4d489ad135e24b44918927125228f44f58a35141a33d40148027004a1dcc2fa8ab9155213ac3c9877b0ffe1f1c3dc4d0395320b7c11a80eb00b22a1401380250006000453e860f01ea254c4aa8957123224744908997128a261c14d807d048615844248ac919fa2a5419389a7135226b44d7892d1246249c4948a1913d628d45068d0319eb33d45524d038052009c012865f0ee617d455c8aa909d6340c30186990d15341e2fa8aa89a0b194c3104d038dca1ba430f865115693406408884299eb00a40118cf499ff104c2564cf385be259c48c8953130633ca67ec39106b133ee0e78ab5158a33e632d8cf7920221aa679c34919e533d629a85a50a7133ce001800114fa03d442a82429333016402b80030002053c14c896b14922662678c3e7065133be269877299db23ac33a886e99d7035c3034ce9881e01c2673c6550c3d339616b829899c71dfc3be859b0fd601c2670c77f0efa166c2774cd38b86334a66fc8230b86024266ec2490f29336e3e487b899b31f2466887b919af298466aca711479334e17e809099a30fc44688892999f2dec0628bb8997732ec0054ccd816e0cb2665c927146933264918a070be5330e005821319851b1e36380709287250c663c05d126f246449b49139226002a662c00b198701744898a5d126926ce53889b299830fc44494cbf8a26187265ec4d3183932ee03e891714be250a65cc94300f932de4928a66996b04043104cb38a2632c61278794995f086419f4cad844e1dfa655c379179532a65e58ca787062e32652c6271936180c2758ca39946310c3248c18994718cc31b8c1c9943327c5e583791755327e1b3836d175d32766478c750f3631fa64dcc9b193a30b43198c30993b18fc3168c42993730ec626862918d5) (q (ReplayFast.packedGroup 6 0x371e1f88d129b332ab4075885315a2366442b8abc9b8b0cc46e1cd91112936b66c78ad09b3b2a541f8847d1b560cc2681cabd1a22361a02bcd2b19dd000e02b80031a053636275877a92431fa442249198fda36b21e1c4531a79000e0018057118203cc54c80eb123210a46bf8a951b1a2a841cb8a6f06b62a741e18d4306f624845484d91996e26aa6c6c3771a860f0c1f88d31953a21ec566491980ae03cc54c8003118224641af8d3115a2363c4364921849e24826b6ccb7141134c642880569a273674566491980460094092895d124a274448c8d89152a256c49189a9004e0cb2537c44706ad259e12787929233246455088ed1a252466465847d10a22b444718d8d15992306313863b0c6a2b2455a8a6f10d5045e3b98a311315015e001819f01d6015c0008a7d022e0d1407a89531232259c0a788c11b2234c42148dc50002015c0cf8a7d068a03d44a9891912ce053c1e18429155a000c0758025004604946e18d4312b62a544918d3d140e2a840028d6d15a134c66988dc69b93170c4214dc7804a008c092895b12ba248c49289a913a2345c54a8dc71542341669e84531a09371e4238ad110ea2b3446d83e108f937161af83569b87000402b819f14fa0d1407a89531232259c0a783c308522ab400180eb004a008c0928d4312c22a544948d3d14b20d5c5508867071a35b45488ad10f421eac55e8aa5158a37064088dbf8a261e42698c38706fe2a4454a8d31049e212455e4dbd87ce01626d0ca911b27093c6984d919182362e55680eb1b2234164238ad09183015c0cf800114fa045c1a280f512a624644b3814f000603ac56488c108520f0c6bf8a951a0a350c1af83771b162a826a1c027004a008c09283311b5e256a682c0eb022e2b2446084291afe2a540008057033e29f41a280f512a624644b3814f07862ab401380250046189c08d83311352248c4c58d0510de0e6c1cb8a91154235b45688d99157a350c139823506b934160008057033e29f408b834501ea254c48c8967029e23041e1802701d62b242148d7f152a009408d83311356249453381510d062ab44658d05154235b456888e711d62b3402c8ab491832b2402b819f000229f408b834501ea254c48c896702a2053c556800301d6364c6d0835f118221b26ddc2f9012136e61af886c9b6f249451348c19b421e244658029004a2a841bb8381152a2a446bf8d5f15a2238c47588c1159a2ad467383e10d3a2aa42fc8da5941a22544948a6a9abf357c4278abc9b4300a40128023024a256c4ae8923124a26a450389d1144e345c54a8cfd1afe0be46d08db30cb6195455a8aa90d3617e26d0c8cb1b42114c48288f915a22ad456686eb0d3a1ce26d0c8cb077e2a8423e83e1159a238c47b8ad108d62ad40de86eb19ce1ce434d8aa89b272b2402b819f000229f408b834501ea254c48c896702a21a0c0a78aad000603ac313811b1b260e5c4378d05872e24144768da51b422a945548d0519ce1704390845106ad364e3138ac9155a364c4354db3872221ba6c9caa10c4e0efc4658db31b6e2a5468b83db1356364c23e4db799fa35fc17c846b1b6b06f430f4db39196239c6ca8acd1afe0f8454a847d1a2e36ae6d789ce822f2ab454c81171b562a82002c005156a34d46ac8aa8800b23640024db1874621ba6d7ca65135136ae0018dab068d28f601380251479367e37f861e868f03ac0148027004a008c42b8347109a214c55e8ac915a23664092895b124626a4503832d0bea2a5455483a31ab936663138d9f0c4e34d43108ab50a263662518ca65146136b63f780709b5721344298ac911da2b426d4ca591b4f28ac4b04da18c8e19046d04da58c96193c6d0cab5120a2b2208bcaad01d6045c54c8aad1b42214c6d28ad09b3f2aa43208645156a2a943848d9e9b4b36445648da38c4e21aa6d0ca99155a215c4268853157a2b2456888eb156a344632586411a21367e28986229b3b23d45624d9b89ce180a6ccc64b1549365e4928a5292cb29744b24d958c4e230430f4d9394aa27426c8c6470c9a354e5548d351569239e47388e3156a1934564411795320dac0018025004604944ad8923140e045c4268ac9005200946a94117909a2b2408b8d8f91d22b126c6c3e111022a7208bc85315a1000e00180f3022e2a8454c884b15920e5c6c5c78910d9361618c84aa9b070ce43c04117839e2ad400180f31532046408b8027004a360c5648d85159a361c6c48a951b160fc41984d8b935e24a45068d591552199c4354d89872221b26c3ca6f1569361643a8d129b07212c0014d8189da01c26bfc39106ad35f61f088949af726b4139898f924e263a6bcc8ef158935de27086029aeb1fcc0384d73875a21b26b8c6ad0bf135be0fe82a69adb067c02b800114fa10c421b814f01ea259c52f89529ad72a446b4c24f1acf0e4c1ad4d65909a2b226b1c5190c4935865288d5594ca298a6a5c65b19f724144354003955a000c5648119022e009c0128d55153233ec55083971ac22a5419689af125228346ac8d4a9ac31e246a24d5f8736356a6aec65510dd356e12783589ab300a401285f49aaf1c2c30f4d558052009c012885315a2353c55a81cf154223b46a28a95065a26bc4948a0d1aa717d45548d518caa21aa6a7c65b1a9b23ac4354d4b9552352632a88709a8f23b46a2c3a310d9) (ReplayFast.packedGroup 6 0x21b271bc859168538d63b48b5b10a221545b388e516a538ce05180a111ea2112718c85316cd245e52f89169c5f144c2a74e2d839e120a715c1cd1287250c03e48e5814602840318061102223943fe883e9c530adc15984829c4f0e9c1474e258f8e2112711c0c10655388606285f49c3f0f6c23e4e1d8caa386e42a8b429c330de41ed832891cb028c05088e51a01385e4208b5a926b24d402e4d8f9092363a70ac81116b5384e6fa8b5e9c2308446774e0f912a3836533892513560caa705c44d09513826127884d165d381e1278dd29c0b03142f94e038f4a134c3b74e0196be37fe4238b671bfb23bc5ad4dfb87e20caa48ac84b16bd244e48a89129bf3212c5a14df7908a2d6a6fac84716cd37ce22984aa9be30fc446d88949bdf21245a94ded818a0caa6f5c7c91bd3134c6f3c76f1bcb34a42f84de385260a5c346868b029205342b1855d1989378610889f51bbf341c3b849f5818a08441bd832c884329744fa441f884201ac20f4ddd83f60d4419f49218bbe24826edc3931bb3093c146423f882e08fa6ebc5970b261dea6eac81504a61e4a6e9c39306a937460f286d30ec1285628d8a149b9f167403886d30ff937360ab86969b9716642774dc78a3237143c88625102a204c08480909b8b007428c87910f2a205412c4dad98c6196c6224da39b42307432d8c189b43197c3388c429b3b166427a4d99902a210a6cac09f01462d0c5a5865b0ec9363e5ad881116a5362e030806301461ff44224d8798561ea463d4d659aca31d26bcc02f00622a9c3d4877f157535c61bd8043024935ae6288655187d359661287a91745357e6af8c210f522e7a6afc79d0f3e2e4a6acc87510f2325c3758c5c9aaf187c2a086249aa706b40dc84a88d8f1b243634d4388aa20644644d3b902e17644214d398756079c0a14d318ce61d92697c4130679344e28887909a2320443c84d0f8cae1882682c7070eb92aa642282f110752a96122828a93df292c4f74a918e0e28d62878622942b204c3c84a118f8e1dea4f4c2350f3126a64d48866938f20443c949b995821f2455c49a99a3e2942460c3a910d9000656488c1000236e24c1c23506b100064608ac906be000454688710cc627a455648c1959223040008a8d13062ab44d4886c93070004546866310d525863bd88a90c05230656489611b0e34e446588c1152a000454689b90cde2aa44c18d12937321c40008a8d13530e7442c8a9893070fc43568982924f28d449389ad065925865568ac900022a34331896110e1260e01380251b8925860008a8d0cc6230454a80eb004e00941ce83af15322a8419689ab124a299c6c3861f1196214c56888e30e262b3455883f100b124b652a8a14925329c450848c180022a341d4886d13d22302491c3a910dd23065568001151a1e261d480058cc621c2001c9471492271a000c7891592212c556878915920004075800306fe230454c89611542343c5688453124600145068929135e345a491c029004e0094424832d157a26a44d789231252294450688670bea2aa44968d6a92c30dfc4238ad10052009c0128023065a26a44d789231252256c50681250bea073c6a940038f122b244608a9900062a840758d05152924b63d087ab1521000e3c48ac9070a2ab44608a99152a000400180eb005200940118aa51a1e2b444b08125039e2ad43848d351552212455e85f5140a24b44dc8ac510222324214845d10ea2a7456683e1079525864c18960954b1e245648385155a230454c8a95000203ac01280231196343c5688961024a073c6bc8ab492c300a4012895b12c2248c4948849140e29642fa8abd10ce2aa46868aa50f563682687c789108e2b22681c39f1b0926c61cf89b09523343c55e4a85805200946b84a7d87fa0cea460cd650f131e24460835f13d221b251ec3e7079527a64288dac91831e240798a9901d60004460886b13d2342455049e9804e00944f481cf156a199c5548d89152a349c6ac49e99b122a546a189e907b634c2460c8c11b0d27a61f88d4291832a6446088691a7634e40118025024a257449289d106ae232c214847d10a22b44471845d159a0f8454e48c19a7634e454c891d152a371c6a1478981d623046dc87891542363c568836b07022a646af8a909327281c5328a2491832ab400088c114fa196c55a8655155227a45508029004a264c2fc8a0d125226bc51e4a7f9a5e26ba53ec8c110d527a601480250046073c092895b1246281c2fc89938d5a1a6c56688791561263625c851e918334e455680010052009401188c10cb6195455a898d155123064608dac931b073c092895b1246281c2fc86ad1a2524761c888709183000401280231182009c012895b124626a4429832d153221c41c88a94918304940e78d868003230400048e78fd201c21a3c34714b500060008d8b15910d1e13981a39256264a08cc7db107d0006556862700022a843c48d1515321e2408c8346800300046d1411b94aa2632000cd9915322ab408d811901d6009c012800114fa232c6818429034635fc07a8a9512aa24744a289e915a223ac4738ab5159a19041f88aa90662339c4d58713124a2ac4533805893d3189c5438a7f150a29f421c843100fa2a742d089e9109e2af46888257156a355c0484d039196009c0128d0315a236544738d7f1b3a2b32681c84f1a05))) (q (q (ReplayFast.packedGroup 6 0x21127adc301051d3d660f284a88007000c03e4917922e002a49bc05d126e268a4f2ca4d13c93d5e05b832a93c727fc52f89e29eab19dc4394f53809204ea7a8c69d11213d3e32f88729e9b080c1944f4b8a1618727a4c1ab030207aa7a3c5150c393d162b684be9e87241c2f0884291cf13a43bd47f78fd6239a3fac7f500de1fda4f3ca5d13cd3d064818c389e7f093c1aa4f3b9e76214c79ec85918a13cee5e88f3990a22f8a79bcbc910b22faa79ac84b109a2f42799cc8510a2311a798c25506b93cbe036806b0ff111a60dc81bd19cd119e234808b08cd3cb65338a270d6622540bb87389e5714742da85c3107d3ca622d8cd29e4f0f5c44282f7054d3c9636b86d500e13c8e36886d300e13c86036806f08393c7e0de846a9e3b23a44354f1b8c5217c278cc33f0676063c0714f1788a203f41ab4f1590fe221c5fe4f1398c222045f64f1197ea0f846064ce199c200c43bf4f0f8b2e178a786c8dd1d95379e31e8de69e17086c3be4f09977a215c5d54a0794ca281c2f84d218be2348429a4dbb807e36ea783c30f1032210a77fc2110c7a3bfa782c02d00621822781c63d1ced3c061088eff89a634a277ec85718e13bee32a86069df316544204ef584223bd46f04ef7837218924a0ca5d12813bd668383289de712ec2b84ef198ba19ac60d4eef90aa3112776c02d0062182a771cd951dc62d7a694c5f11a521dca775ca6711313a0e3e488909b2b1b8c6ca8e828233028c05088090231342e3358d0a9d8f35b42f84a0994aa28226cac6e31b2a2d6c4748e6e9b2b36545ad4a3394aa28ca6cac6e30146028442188111cdd1b8e45188790dc5257652a895c8dc73b8c5af88a30e4a2d8c37188cb1b2a233c7634ee991da21ba773c85716a53b96481886a8dc7228c3718e531d8d298e4818db08dc73b8c5af87250dc61c9c73e8d948dc72d0c7718b5f11461c9402f80630d321b8c32a8ce70c3a041c7728a631d8f21fc5b34a6396c619547578b2316962cdc0e78a6310e22d4c02f8a8b15ae020c1c8839b165603845938ecb0c12299c260898d14aa342c5198b4f0f3e39fa531c8af166e020403f8a8b15ae146400f8255110e2ccc2358d7d07c210c41aa8a6306be29947634ee58caa0e5c72e886e93db29544f64ee39dba37d2770c653197d3b7e5a586b9167d389605180a11c493b7643f88a29cc7006c28c810b0c49228e4518b5f1ca23b72451ce63114621aa731ce631dbb1c9405188a3013e017c03186df0eca380673e8e009db7028c05087c70f9220fc4048b569db3193c76a4ed784921e4a76acd6110cd3b4e32788669d970fc444a4e7d92022d6a685c0a3013a342a719cd2316b5363e7478b669a471f9c71948a38e4a017c0318ecb0e4e1d4c73e8b431b2a19445af86e11146363c6fa4a0d941a348c1954e17898217c2451c0a30142228c70b4e7d9cfa39ba67fc0a1013e0e8c67f4e7d9d96018c02f884b16be199c73e4ed187b60caa4a2c94500f93b3e4088ecd88a62322765c05f00c61b6c36f8e5116be19545a188751cdd3b263d5886694a7073c46f873914a6219a514ca2b14513b1e4e7847c9d8b23a45ad4ec389ca1dea760cb2f1d7f21345af47258e4a2d6a750c09f013a0ea43378ea09d7b0d0410187709d7323b4050809f08a60e5c255474387ce2252392c7250e862d0c75c88e912293ae63928743168636de05180a11086204474147258e8636dc041807f0e461ae43924eab94da0d241944ea181ba05123a1cea11d562d9c6db86e50d32211c429884f16be2cbc5a986551d362cec7578b231d721d0c4354ebb834609da75ccb6316ce2d2c467864b16b621ac438890307222cdc59581cf1d6f0fc475ac7391d672254758cd5514493abe04f809d02023ab61ce81429d5736dc041807f0d861b343904ea9816e3a1a753c11b144d3a960808d0e9d470ed406e83ba9d43017c03187090e2621d436f4e87898218226f0c2110ee136de031805f1b6e378438487130db537867438db7167e2d9c6f08b5a9d3f198c4914de1814602844238853109e2d7c5978b5311ea3a6c435886d108a39d459d866307221f1c3f38b2716462cac5a787a91bc13a7605180a111ea210a74dc0a3013a3a66289865f0aa53a5e32f88709d2b1904749c1cf0e713a46062832c9d1f213c5a949b594aa26d2746c2110652341c6774e8b82020e540a14e898202050a743cdb700c6017c37186ff0dc13a1609b812f01693a0e42a8b529d03289439c4db7810601fc031805f0d2a1b8443a872494a736dc5294e7f84221dca38fc71f10fe1c8a73ec8750dc139ee05b80c5067a2caa73cc62f018a17cc692835f065539de26985f09ceb028404e839b1bb139ce6fc8b5e924b249450485f29ce30e9c4364e6f90a22d9a736c2550f3139ae12a87949cd321445a14e6791f62d6a732c84716bd275e7288b62925724ac4eb4e6391ea2d6a730cd6d1131397e0e780430702049272ec90316b5396e44c8cb7996e28ca72cc0a1013e21644288b2f16ce114c47684aa9caf0e4419d4e55814202741cd828e9ca7214c5974e51908e393e43a8b669c9b2134597884916a60d7c1c18b270142027412782849c970e2c256426184c211ea724c4d10edd391e26384fd0a69391643c87249c87236c71e4e4191f622b271fc6af0be538f63e488929c7702dc19f4e3991ea) (ReplayFast.packedGroup 6 0x33127edc66f1fa93f6604d80970e7927064b589c10ba13f5e6318c450dce31525a3cb47002e004c00a89d89fab0ebc4374fd3933a33546f187ba82db066c055816d029d3f4661f8fcf90a230b27e6cc7b10a231124a5c7cd12953f2e1ce886c9f93074448f89729f8f1aac7e2c4d50be13f0e43a8c4e9f832edc3738bb49f7f282450e4fbd9f7a0dc41be8baa9f7b2e2c1b38b8c9f770f6c5454fb99f723eec62986f918853eee37586f118813ee66378c510dce31826accd5918d53ede30484b90c413ed6635869d18b93ece38d871d002d3ec62db85c10aa53ebe06f841106793eb65ed87c917ad3eae637869d18c13ea663d87a717513e9e0d881ea9f4b1fdc03884ed0f013e8e17b82fb04013e8612987988b7b17042de84be9f3f01a403286df1dd93e76020803d0c413e6e0e7873a9f33214c7cbc84f17b13e56218843d17953e4e7c48f91991a1f2463d4f8f90a62f727c4c76f18f53bd63e4876e963f214c5e44b1b990e1f2463a4b17990a215c5f1472381161c8a589c02f005a0cfa587c1bb02192c2e5858b0f0c92193c5bd4b0f983a19345b94b0b98d62e143258c2695ef13742a64aeb95ee2baa027c09d009d2c1e5838b8d06d62da2583c38106d22db2581cc630d3a315257bcaf7188618ec5bd4aff8c1206443014afb820e0d5a57bc6330c9a2dda579ca1f0c662932577c9d90d3a287a56bc01915ad2bae6358c4d0c6a2e12573c041007e1e6252fc1fd14bd2b8e5b5839d17552b7e1088cf095b72f5c1ce8b7c95af035c567c33f067a0b341164ab389e2180a545c375150708441944a718cd621c2532c1cf0702120a52fc2c1045529763cf8ef494ab23ac7c4401f958e007a526caaf1499292e5558a4a94932a8c5244a2b953628aa510cacf1441287e55b8a1e94372b2c50d4a1995a62862500cac3140127ee55389fa93f32a5c4fc49f7951e27da4f0cabf13c1277e55d89de93bb2a4c4ee49db953e276a4eccab313b10246545809093972a2c4e5403b805600ea027c02b009d012e015804a809b00ac0264045812a0112023c095008d01160198044808f00cc02340919506024200bc0170121005600a80908027004c048401f9626007a526cafb003d292e57b801e94932bbc00f4a2b95ce007a510cb1b003d287e581801e94372c5c00f4a19963e007a500cb0f003d27ee579801e93f32b8c00f49f795b6007a4f0cb0b003d277e583801e93bb2b7c00f49db95d6007a4eccaff003d272e56b801e810f021c00f4085810a007a020c041003d00fe01f801e807700ec00f40898112007a01ec03d003d01764e5805c80fb288403e4975944225d249dca491275247e524891e8017292400549c19492280248dca4d123525f6526897c92ab29344aa494d949a2532499ca4d1265265e52f8996932b29744ca498194ba26024a8ca5d12a125be52a896e929329544a4497194ca25c20fcca6503f126ee5328a1a933f29944dd494794e2251a056ca71015926765388a18857b276415e41a993b206a20bfc9d902fd25ee4ec89c092c727644b14977945625da4b6ca2b12d925e65158a1e8b13292c2c444b7949612da4a5ca4b129516c64fd85b08b1327dc2c4497793f2162225bc9df096d25c64ed84b692df277425b496d93c212da15ec99f0579252e4ce82bc83f325e40fc494992f607e24a3c97703f106a64b881a8927f25bc0d4417f92da05fa056c94b015901f64a4807c9277251c03e405d927e017249cc93900b9247e49d805c8017247c005491b9236002a746c7a91d1937a63ce8de89b8f005c6e34dc5802e3712795c0411e55398e00b8e62994b216c6524d8b8142362a7c6c3b11ea93ca60208f289e2f0e5478b4f8b8f3e37826a1c8f11a85374647f8dd099bf010466f430981320c22183c099060d074604b81d083a7025c0e940c9804a0322065c02501950856013821481eb00d407a4243806e090a283c0390a0d136601484d889af00a426b4045804601122e9c09b0ba5174604d85d0808f008c0234cff91f233fa787c0a31e1d3abe3318eae931b01044c64dcb8062372a6cec0311b39148e02085228a3b010428e45218082148228fc0410a3d13ce01884f2809f00ec02745e38146178a2f3c0a30bcd179605185e481c300b407040e5805a0392071c02d01c5039e01680e6863b028418e431b81420c6a0f4c09f03d107be04f81ee809700ec02541f1813e07c2026c03b009933961568ce483d7027c0f54cd38082334a085c03d0215043601e810c822300f4088410f807a043a12cc03f04b1044e01e811289df00c427740e9805a03a218fc0a1063d08ce017823283db027c0f6425d807e097212dc03f04b513d601884f489e300c427844f7806213da118c02f046108b6017822c845f00bc117422b805e08aa7a4c09f1e913bce2c68ef29e273c547894f898cb621ba7c3c1cf06ee11f2213c06f084d3e1602481429f07146c3cc4f818ec61d740f3867c9eff07842564f7d8b8a16dc4214f7b907a16e44224f7989721e52521ca4b14853dde13e854e9eeb137c3bf4f73809205127b8c85718693dbe112828e935729544d54a3f94ca28fa7b6c4e90f053dae2ef87628fbf1f743ef80709ed3146c2e34941928201f27b3c70d11913d9635983f911293d8e06083f9065524f602e8a2112793d8634e8c2e9ebf21646164f5d8eb6)) (q (ReplayFast.packedGroup 6 0xac017919aa34f17842aa51a59096286a8d1c84b155d46864238a1aa33f460c526519d838204ea8cdc319051d466640c88170121465e32d9195920a36c28c9c7910f2a205412c519190a62b4a8c7c011001e003400f518d80ca00b40158145028203fc0f6473384221ccc196518b80ce00ac017918985160a3c176831ea30f0ec443751858022003c006917ea30700b4015907ca303199c782517f9202007a8bec145028206b40f6517b8c5245e60e78e0522ef264c39c5173801e0034008917310d945d626a84cd198945ce481801ea2e32144557516f90a22b4a8b6caaf22d7216454d51698276459e0d881eca2cb216455751638faa0fcc44d51618ca2181a3f2c2130ee11f8e3f287e300e1457e06e833ca2bb01b403587fca2b7106420d8070a2b31a6c80f51579a3e17d28aac62f1c41454e31780c522a328342fa514f8bc2154a8a6c4b90a45452e3178e04a293182461f5147844e1df28a2c21121e5450e1fa81c9090515e60d881e889af15e426b4a1f969600540098a1e9987082c661514187ee1f54449513f87220d5289bc039198e44da89ec3e70d46417289dc8ed206144e60d9810aa26f16b489ac1a7197144ce127839b051544c605d832aa25f240c6844d818c0e18240c98d8099d33ebc674512d802a005c01e512b83ce0512894c4ef0f05449e4048792a24b080c6784d058bb63412891c621224317044c6511f8c9e18e4626511d8cce345288dc4ed0ef5446626090d6a22f177c3b3511583ce0e540a25113897213ba888c317095141ee05780e0951b0c5c4204001804a008c0008d1720f62a32887c9051a294436164831ca043079c810510b94c22674345497b92f629b2884c14d02920322810c3952041441e0f38760a20b0ddc6f6510383120382880c70b0e0e40e287fc033006e2c1487ec21104e543ee0628d70a1f3027c05186e30ec535d63f88d7483a741441088b4c8337066c0e950f394661dc2392c72521e543de016803115561b343064725813e028c3928766a1eb1b343034e8b83ce197474550f3813e028c3b250f184ee09cc16c8308a1df017450150ed8d261a2c0a681490d423312836c3e520d943ae1be8375182132fe32c8cbea1d30e0484f44b18c9612c2758ca271e5a403449a42e79d62224216ec2dd05ce09d2873c381039e1202872c60321c712ec2c684f0a12f10c484b50e19d621cfa86fd0870e8543764818c92a1b713ac3bf50d991ea324a499c9331271435e05b860aa1ab194c30150d38cae181a868cd910e85433e1bd8deca19b189c43850cb89d61822864c98d0c1142e66738efb015e42e2863c7431d621cd2862c377208d430e33b88709d5b04043318eaca183197c65f50bf933a288a85ec37b1c460f8c66350bb8cd641e285cc6551df6180c85180e109721a5c03688830b7615c285bc7db0ef525364a680c8a16b1f9c3be50af8d3e42ba859c43121630f6c7c350af82921a32856c0430a6925ce0db80b483a3074449d89728aff1cf42bf8738a157095c3cc50a981d60482853d01116fd42961288354a147060c05880e0a143267c4e744b1808614dc25885389c470f9471143e987d2224c15883c88a0317342808536a13f10c484c509d8b16178a84dc4c50be142661f09097839e11f284acb2b0026005c00a89f89ec31ab47b04fe38c4e3f8a849c18d028942462e685010a65423e3cf8772a11b0f2c19589ab1379422e00a89dca113005450d508794d628a439c500d8d624032842c3171089420e2e6873ca10319543378b76a0ff13ac3c1507d8202050283dc9af1b4e048283cc4eb0c0541de19483e320eb0814662507389ca180a838c5b5107541be4b28934a0db031c197506b8cc64042834c0bf0be513264a084c91971419e0618124a0cb073c5b544c9926a132448b40ab815603d2399c9af1b4e34b44d689ef018a190402184d31cee35c43998538a0c713043bf50618f22146467042a583fe0a92823c3db208d417e60a842b17c5417650685f2a0b7198c7ef50598202415282bd05304aa18943889038a0ab19842898620a0a7095428d9038a0a3025404c8276899313242f84eaf965e2c8c7578b42a09f0ebc1cb8b6ca09b134c2fc504b955e2a3c818c3af2061412633b886aa08f03147c390459b560caa821c3db038e11f2820c3e5207f031c195503d872a2e1a81dc1b1095140e600b8013007d40de3ed877ca06b010c29c503390121e42818c66310dd40be26085f4a05b0df41f1502b9a4a17e2814c4d3141217c2813c0c51a4e407a812c6ab2019408e3d48ceea043040409f501f8c82381280ec0c516d1406e0919019928a141e4aa80f4896312c4283501782023432294cb511612250a293c5290a4e1cd280aca311b5e1dcc754832ca027195c808c1010c3d08e611c82371975403e05b8ed0a01b173c39a500b8efe1dec167822aa013375c2f15007872a4016080835687c70f8c801c20d0651400613b827503ea090a7ffcc5b0dd631a27fecbff072e2f327fdc9bd143a378c1e44ff984b23fde00e81fb19c13fd67fa8c310c5630727fac6290c62305a7f9c69b0be53fc62e689429fdf170c28e4fed90b22f727f5c4e5097d3fa62da85e29fcf110421f894280170324005894e9fcb24dc1844fe390de0e5c1ce8b709297083c1ee83050526252a7f0c66f1fbf0e744374fdd829a) (ReplayFast.packedGroup 6 0x27dc58989f9154647f48de8abb00d200ac017884b149a2bbc21483531be228841f88f8713a2365c43387a723c537c621491fd237a2aec0348011001e00348958f051dda27643298699154e1e944338a5314b61bac4958ad3216211744ed4aef801a00440078b1324322adc4fb8aa3039e487452c8a2915de28848958eed13b21a6439c86eb23b52bbe5288d55001e003400889f91546486c5778df0a43b47f48de8abb00d2219c42487a7157e3cfc549521b87e246f455d8011001e00345288d551c7a220c5005219a432195c8d1521980d2460c8d152179be22882908c66f1e0948369088068a3fb0d7c008800f001a2c4c4fc91fd13ee0dec1bb8a93238a29228fed20d15a647f4565835f242b01a4008800f001a214452692118cc6460a906c00f001a00441af91fd15962c4c4fc921115460dd41bb8a93151e480c4f0921300d20194016802b08c648541a9813b241a050290ac02b005e0a2a909c06906ae0404904521186be47f4565920f91da21b2906c67503d9482e47c886ca4132154557520791da35ca902c011001e0034373887f13b1480e034802b005e44ca8fec35f00d200ac0178849157e47f4549824f051547f690180690022003c006838323fa2922901c06910922afc1af8011001e003479f835713ba0e1c547884b02022932900c069005a00ac2148353233a11fa8ffc06923fb114c8d651fb8f320d4c31251f985de0c7a8fbc395020229ba8f9c1010cba367a8eec46108c602428ecc1e90ec9475617c825aa3830044007800d0c4e470402189fb0ce219ac55b8aab039e031408f51c18242048c06281cf20962ada8dec031005e1dfa8c8c893231b35544e74af384b60d7254dc6270022003c0068aaf15e618ec8de8a8e83eb07d419445a58b4a174a087c73f0b4e1742034ca9b232201a454b802d005e0d04087806700ca21d44408422a2d71a8c44a516591ea21aa801c6a30be501a654d806922c933b61f69002936b0fb419482b3856611ea095c8dd0d5a1d0a034d1d5151e2a6c008800f001a26d408791d5151e01a409580ff00ca00b40158933827a459c30f412b9536464443a812a808b24cc022412b821e01a403281ed23aa2a3c54d8011001e003451091f7025626d633191c084c3331c4a9412b821e01a48ea8a8f153600b40158011001e00348c6813d01d647040878aa307e201a455b88dd23aa2a3c54d8011001e00348eb83b1155627743568f0d06c2299c53689ab136a24ac1948261069501a603291dd23b22b4c0068011001e45ac526870923aa2a3c32e8a9b00d247cc4268acb23ae23ac43f8ced0dc204ac3b051f7821e2a8c54d8011001e003421591f59102276a8f9d1d5151e0034008800f22d629348ec8ad323e31c248f7c65d0c3d47b61f888d108f541d61069074a07f0fbc81f51eb838204f270fc3610856387a8f4cac713f6479e018802b234d47962aa85e1003d475654d8011001e00348ea91c0a3c70a2c54951df83ea33128eaca9b021e2a8c1b08011001e00348ea8ab723ba28848f091df149547861f880c50d5a190482e51dfa3be2a6a8d8d1b1156d1bbe3779082a3bf475c8b251dda3b2476e43a8ad2a3b3214c54d51d78caa3c128eaca9b23aa4592506c0c50c5e283470251d58cb62a6c43588eb2321474e47b886aa3a30044007800d209a27ec8b68ac6a09b191482651cf90f6276a087ca9b021e46428e6c2111bbe0cb2399c0c50e65472e55b916d003d47264818872a38f084481151c5a352007a706ce0d1125470e4028940a37f02a40a751bd87563e7a8b6c0310056178432c8554a25700c401686c30c1543de008800f001a196c33a8671155e27dc55384d322a5412e008800f001a292c33390f69f3f00b4015912a891f19d4895412f867e12141a0410f801a003c00888751536043c8e0800d001e0044476812f110227e454f887f237a123c3849164891f0034008800f13b204bc4fc8a211f3e2ada087c10f15360044007800d091e270e43a8a20891f003c0068011138627e48258ab7091e0d9c1b28acb237e2a3a247d04b156e45b4464800f001a00444e189f910fe47040068011001e2764445844d153e46fc4fb848f0c4e470a247c065006200b4034860910de1b842478760a387199c0b48aaaa37f0ebc676504ba2da003c0068011138627e482591bd86be0d9c4368acaa0971c9c445916d1192113454f800f001a00444e189f9109a2b2c43f89d91f3f3e7c55591bd0c52190482551bda27a031454783af10d9270e016802f067e0d048de848511910fee48f89c307f546f6016802f067e12641a051bb808e04828b6c011001e00348de410f95360044007800d10ea220445c887f14422a7c4ec810f156e3e7c555916d0c1e2134565904b0c8204bc4fc91b986ca05a6062913c825f00b401791ba821f21fc032800d110205a446188b910ea46e422b808d153601a40ef81bf237e043c09786e10cd23c12097c7630ec219cc09785e5106a12aa8dfc00d0022003c43f8875118622e40328069237e1b843b0865b2383213450d51bf8ca23c128dec8f1003d46e68dc8011001a003c40c801ea3770e8c19f51b98122003c008800d102e007a821c42f208546de330861ea36b092c227835aa3670fb419451b18022003c00686990d5a3bb452551af901236fa8d6c84715a546ae42489e0a353)))) (q (q (q (ReplayFast.packedGroup 6 0x299c66051738122111455f832108de349c8de8abb23fa0044007800d1b2e45cc8b8ca1b10ce212c3d29171149945ce8de8abb0022003c006920313ba45146bc866b1e09349e8de8abb00d20044007800d0f8e1f245638a011012259c404806900ce00441de91d720661e4c12b831b107e3cac2a08f04958747f4008800f001a02440348a49072e286c8de8abb072627743d3886714a228c46938ac32359349e8de8de1157511ce8de8abb012247f40348011001e00342398a49072e0e4c50d89dd0f4e24c64338a511b5e27d2239c0c5237a2aec1908115012247f4018802b0022003c006846f12620fb49048daf139e294423989dd077a0c145328d2b156e27ec33891e4926303148de8abb23fa24c41088d27018a45cc2fa4d2b89a634ac8e35173a37a2aec498846f01220c8408a825f077a0044007800d09a627ec70292170ce22adc8d8869b22e5485e8de8abb23fa24c423780910642045412f83bd0022003400784d313f600c40158555158e178455b91e122ca2882909c0310056144c32f8550a37719c44354931888a2afc8fe8a9308e6294452c8da7126111ce008800f001a01a4048839b1436111455f824f23fa46f455d886710961e945268847158e27ec289847315a524c606291bd15762a24018802b0022003c010800d1b5e0cb481f820b22ae135426984cd198e27ec8dd8931149a011c28981250aa2073c32c8ab6a3772a245408021126a331c489893101de46ea904c3ed04260cc2222c011001e00340348091088a0e6c8d051ff806200b434c860aa3bb04248e2c7150c3d2a7e008800f001a1a643669216888b2a7c9044003800611120d4c14b085e06a28d1c305041e09ba54fd1a3110e01a4008800f001a277404891dd238a2a8c54f91bd157647f490e91fea3470044007800d13ba468c54f9213243b213c5618ad289ff010c27f5213a37a2aec8e28aa3012247f40348011001e00348ff91dca40b0f641a052018392030c0bf51ff87b629728eed1dd152d468e0068011001e27648de8abb13ba1e7c04891fd00d247fc4fc91a3135e36bc6968a5110ce2b2c1ce91d713ee2aac0629003239d47fe0068011001e024403491dd872246828d1c011001e00344ee91c5154602448fe91bd157601a410891a3073a475c4fb8aab018a0cc41f891cf90f628828e2c09100d20044007800d072e46828d5c069001e022c0848af2a3470044007800d2343212450d518f82120d728b8c9fb0ca63c12561d1bd15760044007800d10fa21d456187c914410c961fc80c10661024619291fd237a2aec0348011001e00348d1809115a6114c8b889dd241e286c90e8a511b5e22045898a9f15be27e28b8d18f06490246008800f001a007c04883250022003c00691a12392197c8b851a3864a0044007800d144221d4569920b234145ce4ec887914410246192809122e62b2a8c7c011001e00348e24091864a0044007800d012247145494091812245fe5898a9681232a9c8c791fd237a2aec3d2886714ae263c5288a31064a08447088771237a2aec1088aa70f4a01a4008800f001a1f1c8bf8ac30f92288447e8849157e47fc1ab8355046a095c13783011ef612ac0d68090a2ff0034008800f237a2aec55384d314961e948d58aa700d2004440490330f2608d413782730602010c7958a8f0cae460a708d1bd1cfe2aea577c4c70ee50c96008800f001a007c9028a9f1546003c0068011162627e41ed917f143646f455d8aef155647f4034832513f638448d1921d06ae0d545288daf1f760cac54980c50496473c54751a3801e0034008917f143646b48ee80689c230044007800d22fe286c018802b0bb2153c28791a2864b0044007800d22fe286c5778aab154647f48de8abb00d200ac01787a509a6219c5288a5b146224ac7088a930516093c14789e1060233bc8ab80c5064a2a3c9009212a43f03ac4c152198bb620ea90ac1cf023d4816008800f001a45fc50d88812359473e07e809089ff13fc29a4e11a37a384455d517f8022003c00691cf156e45fc51088f710d945fe8e78ab7001e0034008917f23fa2a8c5778aab239e2adc007800d00222c4c4fc83f121ef46f455d90f710e5473e007800d00222c4c4fc91bd15762bbc5558727239e2b4c9028a8f241a487c33b8aaf154e134c43a8a210d5a3c6c5048a67243148168e78ad3001e00340088b1313f22bbc5558aa323fa47844e151cf801e00340088b1313f201a45778aab15464814510921513ee48841ab8429001a004400790c5239d48860e780c523fa0044007800d01d6047c4ae89d12166473a90fc065005a00ac8be5205801e00340088b1313f22bbc5558aa323fa2144526920d23c227da577caa30022003c0068b1313f22bbc8eb9211155e27dc9028ad310da461455b81cf0de2463c47a8a2123623ada90dc0eb08520d5a902c011001a003c577921113ee2c4c4fc8aa31dda481451088e310d9481655b91d7155e0044007800d2362481490cc74323e948160e78a6b1452481439c4eed8cce23ac4374aef806200b45778eed23c719443044eed8022003400791a3143537c621d894295df0044006800f143648644fb8aa3156e2bbc8d1800f001a004458989f923fa46f455d806906ae0d642148df114420fc47c389d11b2e219c42487a7157e093c5494aef956e0044006800f2432) (ReplayFast.packedGroup 6 0x17ca4fbcb23002a005c00989f69a4f063c0704ce990b2215c623400d801a33a2671c00d22b5330e0069100962700348964ae7801a35d23f1c00d0fc52b4e0068d80959700348294ac7801a40e2561c00d20ad2afe0068fa4810f00340434085801a021201ec00d007902260068088807f003401f4abb801a3e72020c00d00812ade0068ae6955f003479247f7801a1fda555c00d1e451f7e00687de954f003478c4aa3801a373a48cc00d123108fe006823e8d8f00343634a9f801a338a038c00d00e12a6e2cd84f0952f0b2418f4a93830a058a547c18909512a260c681ea93f308b419d49278b4e44d244dc33d06820e9c116406987e2226a032c4d5099a330a018c5e10a9d00be1078207198900ae1c984471e7d0086105832c802303cc08f400d805e45bc43a800c801f206412d400d80420044007800d1442019455188db11ba2b2c55b80310cce19c4555802b154d00c6007800d0022008451080651546236c56588dd156e249c553802b2302292a015c011001e003403480211442019455188db159600c41cd89dd072227e41ce89f7005646f455d8a81818a34aa493c021001a003c0088a2100ca2a8c46e8ab723ce2b1a018c021001a003c0088a2100ca2a8c46e8ab711b62b2c58989f9124e0ddc1ba8a8f152619d40184927801e003400880211442019455188db15962c4c4fc88cb11ba2adc4688ad307e23bb487b8aaa80cf19c48e44065801a003c008802f124e4692017c021119601a403380650022003c0068a4d005e2adc5448a2111b223744678acb14922b4c1cb84531626483454081eb094e22042124a89801a00440078a4d005e2adc0108a891546235c8ed4a89801a00440078a4d005e2adc01089271436234c8ed49278042232c6848068805f0044007800d003e01a4008800f001a00bc524892715260e4c8d44a8180d21144500c10906ad249e008800d001e097c4938a1b235a003c008800d005e292401088cb00d21c242298a01235646644644a01801e0044006802f1492008446580690e123b3a493c011001a003c034802f14920084465865b1a2900be0348021119646f455d8011001e00340178a2111b62b2c8eb865b22da2aac6d98aa713f20fc401889dd088b0dd474640318042232c034839b10e500be01088cb10ea2b4c46a8acb005b196c435402b804201a4008800f001a189c0158a8f005a286c0178a4d23060e5455188db11aa476c510402f8022003c006802d143618b4222402d80562a3c313802111963f7c034402b8022003c006802f155618bc3228641149a472c4fd402180d20044007800d0042189c0158a97005a0e441c78a1b13ee191c7828a4a805b45fc015c0210c4e0044007800d00620d7c0158acb005a2a3c9088aab124e2a044fd8ab71f3e2a8c1ba8a9323ce462a016c02d155e00ac56580690022003c00683770c5e18d45248a4b156e17ae482911c805b00ac565835f0c4e0044007800d23ae483455589f715020ddc55b8a49120a21ca015c35f0c4e01a4016802b0022003c006837906fa0dfc5248a93151e41f454d40318042189c0348031005a00ac008800f001a28042f58a1b0c86191c31f862d13f62a3c55b8a4d020204f45448abf0a26188c3a7854c95130044007800d234217ae50080210c4e01a4008800f001a2a0455b85eb15260e6c49391e8950301a4008800f001a19043148a8f149a0e7490645eb8042189c2f5918510e5249e31380690022003c00686450c56467c54745eba37a2aec1088a01004201a4008800f001a0e744fb86450c5e03144fd8a4d24262784493908f0bd60cb44d78d2d23a12806010800d0022003c222c02f149502468688cf0805f189c782402180d20044007800d01220084547839d143646b40068011001e46f455d806901220084547838f13f20e644ee8211072a2a8c1ce8a1b23fa1e9c4338a511b5e38648fa4021812201a40108a970022003c0068391143646b443a8021152e00b40179205088927664ff8473808640d42d28534888b0044007800d144202440348021152e0e2c55191fd0722286c8de8abb071a27743d3886714a235547218a0100ce0194016802f0682221421143ed8faa0fcc4494021822a111455f8011001e00342398a4b004227644e88a6715022a8c69383ed14422a7c008800f001a480c82589dd156e0c145324a81a37a2aec034809123fa0044007800d072e0e4c50d89dd0f4e219c5288daf205a276c43d91411441276604891fd237a2aec0348011001e00346cb89d914920e5c1c98a1b13ba1e9c43349d9935646f455d8021042647f48d94021801a00440078473149646f455d8115088a2afc8fe8ac31a4e28844ec8a3312ba046c4f68d9722e20034008800f1496412c55b801f039e46f455d8011001e003490189dd0422475c5578a89150200848b2866b23822a9c6bc80f1008635c4708850104e609dc06084d105b2250a4ecc00d0022003c2398a4b022a2b0c6938a21225627645138a9f23ae412c5578ab7039e1b9c8ff8738953f0044007800d153e0f6c8d889daa39f06cc08651b1801a003c008811508e6292c69391ce953f299c4e8800d0022003c2398a4b022a11bc1908069088a2afc04891fd006200b4015802f14360ef412782890602120c0e78ab7153e182a8b9c82d0ec5349e2378321088a2afc0488d2722e6)) (q (ReplayFast.packedGroup 6 0x329270ecec11b17362c70e8b530caa2d0c5ad8d011cdd3b1605b8ea19b4e04926c5c871164e362c5ad8f1d1d423b9459b4ea196ce3a8459583911ca53a8659187031696073c1af880b169e342c59d864b164e010c6ca8cd114ce257409280b70c0d362e6ca808100fe020c750866f212a2d6c78e8b6713f22cdc66883f106ea299c4d590f90c0d27e64818fd491cb23b47ed480b93f22d9c4728ec51b16202a915c663022548a60fe822ca44f2d0c08083c291cb2d6c4fc8b6716be1da44248b5310fa2392319c7031696189c31f863322b62cfa912c24f244704041ac514587e24514910ca6711254606050809f00c2017c8c084aca43b091c1aa52178032039a405c80b16b5484e43f8b46a423073c1f8920d88fa120c16d8306a40b11f42418cc705b6268c1834d8b93f2393a405c9f916ce1da405180a11086202c6c5520387b2382a8f2c811107d37e62898df89d3b1c0c5a58093150e1ac43598e8f923e253c0654e3596b634064748d0099ff114c6e94ab3938e2d6a4fcce651d3a33fc59f8d9513f22cdc3b4805f00c638d455986071cba479271ac9f9166e397467f8b3f0caa2d0c7478e3516b6028c0508809108547967ed8db101c12ace00d8ab29db7006c0704e9d99fe2cfc33589f9166e39744354cff8e062d2c4278b5319fe2d8c4678edb0d5a22445338a091d3a2cec74d8e689d3b1c0c7818b4a99ff213c5a989f9166e020403f808311f233fc6b99095164e2d6c74e886d1012480c3d48b3b1c6a4792901c70316960d7c1cb83af165e2c8c3998b3b1d3638da8f4cb3f0d5a22428edc66f10e1420e15a82bb0905405e2c385810e7d3b8e3818b4b0c7e19343248b3f1646405c59d4e558de6420a4fcce5313f239a43b480611dc647a45af920316a61e7c593839b1caa476c1185203a3d22d7c73a8e9b164e1ea459d51e98f4e1e6c3d28b2716a632cc59d4ee3814202747718b5f0f4e1e6c5938b53071a3762771c39110e2197c59d879d0f522d4c73a8b2693f3394c1a287031696235c23788af010201fc423884f10a22d7c5a98ee316863abc73a8e9b039e2c9c59d83810c9627e4235920316560e449028b3f010201fc04191e910f6221c1e98a6716c62d1c73d8a09200548161c88d48a4071c0c5a5864b008608443998b3f1df6195480a80b723fb256c09249f98e062d2c72983451d5e2d0c74d8b3b0c9639d459380430702073c46b876900c2480c075812312b625746aa89d123d22ccc8fe90b3212e0d4412a8b2b07b227e2901c0430e062d2c040807f010635fc1ae9095046a08443998273167e262c32a9014a3ff0ddc8f051e990f647a45b151fd8e062d2c46b846f115e020403f8b3308d642cc89f8b2a9db73b6c5ad51f58f9238f43b883d904060cea8f4c7031696020403f8083110a221c5ab8b470d3a3a0a8f3c1fb0459479674d8b42a3b7028404e828f03f60a328ebc28f051a07ec1184db7897a147a381c7031b6d43e605b832b01ba2caa73ec937060d1c0e73e870295ab331c56a47258032058a381c703167e1c9433386511ce537fe1fa86b71129245635a84cf0be11c0e48a8b671cca37fc3814e45813e027402f8145028602bc0734dff8cea39f43924dfd873a21c248acdfd21f21c0c3928675122936de5af884b1bfd1c0e3818dff1b6e475c5b34e0192c604826dbc8cb1b6e2d6a680c0a301423402381cdff164639145b180a3013e38048eb8b67109621645af8b2f1b2a3ae43b18b370e06476c5048a671afa220459951db8c5e38146c48b2aa3af21446ff51d181d635fa8e5c0c506612b5656a8093087210ec65c51c184420d028c1c4c10ef537fe5a18dff16be39f48c151bd94ea29cc5048d55236717c44488a11898228428d8cd6d2005399e10182729bff37fc87c8df49ca30f8444943f387e611ea722ce670146027c8d887630e4a01fc0418e5116be196c43a8e44a3631af445151ad867e02bc55351ab856a11ea76fc0a3013a13ac2a7463391461b8c319862d1dbd46a63e48770826f04dc07450efa1de17428d2c9ff0ba11c0e040807f01061ab43518b4b0e062d1a8d0c6a31121467e06b860aa333463423e4e339c662d8a8c5c6ad0c7a37a28c2cccb14d22242705c0a1013e382a8c1c65b0e4943e65a1870921f14606255844d084945fe050809d049e0e64146517187e238328b7c145028602bc089516d841633128adc0dd0c0d453612482889adf154c8a6855485d7111c1c5806b226a060c0c483d7094622141758d6f067544d61c5833ca25b0f845e4512b863220f26efc7a90422377c7dd511d873621b2880c84f17f943de1ac91d506ad434600d80e2a0af0cfc19d818f20ad423e19d8405880a101c038507d867e0cec3be877f031e166c82bc2d100e1414e1d383a90095412e32a8602a07316740c98070a05b204c38385c69f4b2cbc28986590bc23e942a98dbf142a1e5440a8f050e16188c07f81050096092401d4fa5803a1e4430e8795102a330a7cfc8ad0c161de41a04f9d852a1efa792c5e10cca1d72791c24d0f2539263e98e489e330c5c2524177a01a1cd439c85cd02ee250a782cb2f002a004c00b8a2a9ddb3b8468681bb02153b3e7088c1311aa3262708c8cd11b630526e7c5e1120e1d9a6c0c029004e1dda6bcc7930f22143412a80409aeb017452387d693d31ffc4f449939326) (ReplayFast.packedGroup 6 0x73c1c0804316ae2744513909f10a22ccc5a18655110e2d1c7b086eb0e712d5e4ae811b0246487c1394ad59bea2d7c2998b5b00c6384c4748ad516cd2a1e6fa8b5f0a662d6c0318e1311d22d9c4eb8b37150e0ddc56ac8511d5d2a1e4eb8b371a462d8c1f88533165e37d45af8b5b00c6384c4748b6710162d3c3be82031b2a1c0c5a5885116863abc427864b039e0ca48f08b53135e2cfc73a8da71df62c9c05b8d708a6737d45af8b5b00c6384c4748e3088e30fc4131c361065104667bc84ee8127348c5b18df516be2d6c0318e1311d22d9c05080a310162d3c41f87ff0efa080c3818b4b13ae2cdc46e805f1c6a1304049808100fe2a1c041885110a6213c5978eaf16a639d432581cf02322c9c5ab838100861f3c3e88e2b1666221c5a386eb0d3a11c439c823504c6289c5128a23145a1e544f689bb13e224ac27c868b116e450c29985a315a938ae6918b6300be202c5a78b5b1bea2d7c0318e1311d22d9c4278b5302322d5c3e8885110a63abc5978e75164e010c4eb8b3707021c0c5a581cf0c961df410188dd07c2425c4e889cf12ba26ac6aa8125024633c444a80a70d5a3a72238c8dd0dd61a7439c8a27144a288c08d8d5513e209b444a8471116d37d65ad8063014602846fa884923ca2d4a691ce4f10162d3c5ad8d231cc93896450890c9bef071c71549d79c5e275c72e8df69c27028c05088449bef028c0508df693af2d7c4eb805f1c262d6c4788e249ca71f3c4a14e4d96b621144788df49c8b010c1c082769c6b202c5a7877b1c5f018c5ad4e0b8e062d2c040807f01061b9c9094d8f88ba0d526bdc101071e0d62699c01901c1018e4058b4f0f8e1f9c0314d01808635ec74846e3954e46b400c90f680c72d8c02fc05f00c61b8c5af8cf516b51b8e02f8063013f028404f884d108e2cbc5b3838b08a634cc5ad405f80c61b8c59f870316961ab44058b4f0146027459b88dd1a02363c5338a091b2e017c5af863f10ce212c4248b430be22d4c2608cad164e1eac7178b3a80bf363c533895d141234043818b4b00c61b8c59f86ad1116018402f8e0b165e0e4471a8b430c5217cc05b833d084622047374e35965e0e4470e8b27166e1c0c5a5806100be183c74b8eaf167619040e78043024a048c73d80eb08460f4c6bf4e0b966e34046c78a6d125621645a18e310e062d2c46e8881166610ac84c8b5b164638263318f1c9b1f1c0c5a58b3711ba1b8c8f44d018e062d2c59b88dd00c61b8c59f86ad1116224459b880b169e34045af8383164e089c7264d0194ce28241af8b3710162d3c3818b4b0102018402f8e1d164e0e041b48eaf165e18a42f980b7067e0cf4110842310a22d9c22e83551c6a096a031c0630106020403f9095014202746808b5f06fa0d9c1bc8849164e2cbc59b8ddb16a53406041808100fe42543718d0116460ddc1b28b371dce2cba680c35f0106020403f90951c16391459b866306ea0d845a18b27165e215473a8b5280c7020c040807f212a1b8c59f870316961ab4445880b169e01840318e5316be3b745998d8f203e2c8c7048a671356382c59b83f10652080c8a68e45073a2cbc429885910ae2d9c5a18b531a023a6c830881b0ff61df28a6c80b169e189c7134e0b875e391472c8663168538263718b3f0e062d2c3568e0921f2224444c8b3716ce232c9014d8f8106020403f90950dc62cfc3818b4b0d5a222c5078a090692299c70490f9166e2d9c6c788ed164e382c8c083d9075e433c59150f9919e2242773d12f16b53b767298b5f0106020403f90950dc62cfc3818b4b0d5a0f9c44c8a67141226ac1f3832b018a1c0c5a58edd0c7a18a459d8b431d5e3b8e74d8ee69dbb33c4101870316961ab44058e27169d394e041808100fe42543718b3f0e062d2c356880b169e236431f8e5316663b7c5338a09135617c46788ec189823aae101877e9ca71b8c59f8703169618fc46c8083010201fc84a86ad10162d3c4488a67141221344258b2f108e21245a1901f0be22d9c5a98b23098211748bf81011e62402a713d0630be1386e1f38e0c9c2b03141b2832a9c13237403448a380be039c04f809d00fe228a6c7ce1d11da0eb48c048a39c8a48ac09d46e39c2a2d7c6ca86e316a6228c77d8e1a914738545af88a31bf238746ca86e316a6017c0708d8f1c12386a6c7c6e31b1d38764058b4f014202747134e158dc637ba652c0dd15670e9419f46e39146202c5a78ca51ca61b8c00d84e5195a2acc739805f1dba180c305865701c12ace6ca904b1d811b8e7298ca501061b8c28e8e1493970fc475546e39146394c77189cb0c1e1b8c7048ab316bd385670a87909c13387445d8d509567228c7298e0915653b8e4058b4f0142027410d914c9ca72d9c451884716be39d47294e27844e389a76fc3e711253b064058b4f01063654760860b09ca272c28e8cdc9d83202c5a7805f1d8219bc2ff8cad01c13b0602f88711a360ec40704e1d9df602bc6734df98cde362e1d88870994b202c5a78d0b1dbe144c73948a390162d3c59388a3194a2d4c6c58b5f0f562cec6fc8ede994b202c5a787a10f462d7c6858b3a9147362c5af8def1b1638745af8b27114621fc6fa48a38e062d2c46c808100fe020c5a388a30d3a22445338d97194a219c1c3837d0706211c4258b2316562cdc9138b66994b202c5a787031dc6))) (q (q (ReplayFast.packedGroup 6 0x2aaa3efc05f0fbd371e02f8dc69547017c551491980be246211fc05f047d1b1e02f86c699bf017c66f4a9f80be2a7a025c05f0095013602f804c99a7017c669407180be01c21fdc2bb07f5492e40992498a221e5a923c8511931491640889c70f2214440414e8987323a22360c05f0d8a1b0403852438cae1822920c18b22bd003606e800ca47f21244258c831dc6313a91ec875247721e46304243909221341215239859a08c291bc05f050a2614026523587324012919c377226148c61678340a113017c00b9088a45f17042e28e6c9437017c50d871d0e36004a50dc05f0e3a1c6c00a8fb3143548b602f8aaf0ff548ae02f8227228e1dfc2cd9056a44f324c21b8c0ea43f240469f440580be1012006c05f22be0cfc0069215859a484e0c98422a4072d2c8c68e50a3d31ab474151e580be153c2a58677009527761f0864711b6017c4238ba910922e7c408884b172e21345c6887f1b7e2e645c986a322d6299c50485f30be202dc26084d3173a1e4c3c8877b04aa095c28c8acb0fee277408491e182a602d28e7c61d0c4a19840855173905645ca845c05f002e422a6ddc05f06b21e546dd87929d3b3a745a151bf991e236463451b591b6303a8c0c0af0215140e28185cd0a6d45fe3d587a1185232446e08c82a2f30bec12c514d8c0e182c33284f0a287017c36586cf00e144e67678c94a2372f9446a8bf8a1d3017c27590790ef61dfc57f859d059e01c2859c3ad2391427e2dd84bd0add4276083835ca133086c7d150978036043271bc1b31c6d42463b088370ebd40b628d85db205941860c481e8a057143c30e502586e62eaa7bcc1e70ec93b9e180828c9dc7146c8fd41a18d221a2c0d091be9dbb1d142544ebf80be20f441d83170bbe2aac11f88ac9d7304140424eaf9ada2242141c05f0506012a74ed18d1af93a6e2d9909c9cf70afc18d4e7590a62eaa6e9c24b1ba5281e5038a249ce721445da4e6f84920a2a734c65b0c39399612b87929cbb21645d54e598c5637a2727cbf104222e3a726c1b908c938de05981629c6b0dac2158b429c67017c0098b1294a730d45de8a5318c938c68ff8b829c5f3d8461886a318a538ae4748c909c3b03fc30f4e138c8245e2705c24b06a937d60628377242907be0f681ef031201240a04a2180be005400b8013144137be2a885530b2613d26ddc1b919a536de10890269a4701241474d0b80920a32676c2fb01012d9e084861e96c72f2c8ff8b6c8103017c0404b5f80be1c747d9801500263c1401f803d06b9294e5bf91ff18151cce1bd87328fcb193452946dd8f9a1f9236cc6d900da1b72399c7a90e6500be013802e80cb009c0324239806e08e25adc8d721d12d3e46b90969697237484f4b4391ba42620e8c09703a12cfe6df90608a532af42944a53870a294a377c6310ddd2cee1ba8cec966f1fa488d4b3391ae42ca597c63d204914063188500964f18c48484b23902a3c8a493c09b124d2b564688eca958f0e4c8da44d78ca243d20cfc4b309ad02ae0cf80aa854b0bcc1524a498b7636da451c0b32271202e2a885b50aa91c0e02f80150026005c4f0453380be005400980171491028e689809c8143017c4108cdf01061e5204fc0b3239d027602f8013002e005455b4093974a093c640408380be36ea040c015158d01fe4288c4e80bf017c6918b6280c3258c507405f8a66017c3e38b5b167e0184591807f16be2ccc593917f1bdd01fe0498b3b00c70e74861406180c2020c040807f013e425438191ff1695018659b80a316be020c040807f013e4254030806316460d945978eb916ce024c59d835f1d2e39a2031c06106be024c59d80a321862d7a030c083010201fc04f909510162d3c0498b3b01462d7c6858b3f166e1c0c5a58061075e2c8c32080c500c62d8c02f86ad0f8e1df43bd8203098240ac7484061813a028c5af8b37014201849058b6280c3020c040807f013e42544058b4f01262cec74b8b431a162cfc030805f15aa1f1c507877d0692080c1158e910032228c59140a1966e028c7738b5e813b202c5a780931676028c5af8d0b167e2cdc1d680a1013a0a3c1018083010201fc04f90950e062d2c6b988f921862d8c5918b538d5a409a051cb37014602840318b6300be1f1c7264b3380be1f1c04f825f10162d3c030877d045607ec425884916862ccc5a94b5b81262cec4058d8d169d018e59b8b5b0146028403188fd108918ce275860a813f024c59d8633166e027c1d18e971cb22d0a6cac38b08a60d5204fc09f16bd2cce04989851675027e319809f166d275e1ec80b7067914ce2998b2e8c6718cc59789d71d7d2cae3568f1a95ab017c3e380931676202c5a7877b15aa13ac59f49d78c662cbc71b8093167618cc7718b2e8c67275c3138633123a2d7a319c703169619343198b2293af275c5af809316762cac423884916ce2d4c6e08b5a965739cc4ebc80b169e024c59d87031696342c1c88b3f10da3a5c86188cb16862c8c0e789d7144e28247198ad590162d3c3818b4b00be1ab43e391831e352a1e00c8221154d275e3818b4b010201fc04189d70e721ab434d8b6310f22d1a4ebc70316961bc47058b668127202c5a787031696020403f808313ae2cdc5ad80631a462d8c46e8df516be384c3be88e904062d9c0498533165e2a1c5958e1d07222c9c438862715aa) (ReplayFast.packedGroup 6 0xe1c6058b9f1c162c4c38d8c7f11e24af4464492fa5864afc95985c7020e09f4424892f18160e2c1aa8f4b11e24af4464871b1c660bb425284ab258f10440f5492f90924acc5f9827d16fe4afc63292c7085e10b4023c1cf10922fcc3268b51161203ac43f8c5710ea320c1f080590d3a299c5358a6d12ba365c514892b0246219c39c873f09061ba4298826b128224bc02352cb87c24b2602c869d210d4b1e42492b317e64afc632827d16fe21fc62b925d258b21d464152c390924acc95f8c6504fa2dfc2e3810708c22c4c91fc71b1092114c60588df070a11745f9842910ea231443f92c3247d49761f0925d16854b0e1f08b4318ae497692e89cea57f171c083827d0e123d2c47792bd110223242308453069e2c4c2ed92bf10ea4b0c19e82cd0846062c0c98762a58741843b287630ca24b060c880e2a57f46b419f865101be476295ec819102e2c4a2d2c5350b4a14e27a5c849256631fa128ce33020e09447a5803c863f0a3414582c7063d382e1c68e0aa5674a749598792a5774aec0c8914301c54aee95b80e3257301c42768602a56f01b40c485e50ebd4ad67178894a5674a742e392b184ae2b2c3c852af954e038c035822ca55b35547a84da9870e010c4338da902414a7e4b18a6c868f0e1c021834710cd171e424884b188e4a742e392ab18321c5e3c982570145171e13e884b16ee4a7c60185c71092311c94e871706a2212c4248793188d1c5e37292631c661c3438b8c4318821f9434e8fc2a53f171c13e810d015e212c4248c4716ee216c2298e07071634bc5cb9263189e0e1c719870d0e2e2bac6218c4125321a744338a51252f355444a83d906790c76163831c8b8f212c4248c47253a4a5c2e38c0308a64a7a94bd29d2556306473292970a2238ca955c7a50f5631145cb92a9871a48aa2e3c27d021a006c2e392ab0b764aa428e52ab90962124623929d254609f45bb8385021a02bc94b8c191da6295c4c78799046a0d441278b970086399c19f52a99096212462385111c66095c94dc9c71895171e42585c718322124623929d253614447328e32a537212c2e38c191092311c94bd29d2156028a2e3c84b1092311c94e827d021a006c29285c70f2249562da851c8b8f09f44258b771092311c94e92a3070a3b4c52c8da710b6447c08680af01d6171c92a833ea51b494462145c790962124623827d021a21f46248b77253a4a8c1c28ed314b2369c5288d551462149423780af00364a34931833d1c660f6416685c6a51b216c88f838501d649561c6834f172e232402181231896073c92a45c78b8e3f0c8fa8893188a1f1c625822713530c6c795427d871e4a3413e89a9252e03f494e926316264a6c04482550f254a9e33491430c0d4a96101833ea547236c7e152a184420cfa94dd29701fa09f41c7928d1352498c589851725354a7e46488f118954a6e4d4928d252e03f494d929d9042208c719529b8f2226a294cc8d91f854a5e4d4827d251a0e3c1ac835704aa118c01f8083252b145c9485293809e050a947cd1f1fe529267d98624935321244258c47251a0e3c802846308c21c0c38d9013186a114c60581011af609f44d490110c4a189c330865d0a2a29246108c65007e237c12381fb173e013c1c187ab10ce294468f928f016e03642f981630d321a6c34b8c56a51f0d0c09d818b03d909f694689a9071e006407c80cf06b20d5c231929321ee02d4947827d067d4a4e94689a9071e03e41ac835708c6020c12780cf016a4a3c9498511009d4a4e07c838f06b20d5c2318083252320843c8528f8276060443f8166a51b26a41c78849108e212c6288c85200a35ec0808257049e0954945803f019e416405a804f036a04ec561846b03c2059a945c847109232144258c510202146431281bd010645a62e2879093530e3c4248847109622046288c85200a35ec0808257049e0954223845b01062b0c565928b175230546308d0f187e45a450c90590c42189461586270cba16f43d58c6f0982237c34d89a90be145a66bd838f200a116c12b8acb088e093c08080cf20b2188431280b5009e19740ac9168a5170d7c6288ba9200a0e0c2238c14a5132f543288f34a50f0bb418e51c3900e470a942c39514dd4a0e3518690a50310442078070a4ff3bec825818f0b3601c293ec0db00e149ee23d92799b560ca293bc9031a7d49d61ce839b009549ce32a861ca4e319ac937c39b10e149b6424884d17b10dce1b98b7106da2db21b9c38506e62f2a2bcc7670af21d72935c66b1e3936f646e8dbca4d322045f95267849e33fa932c2c30551498e230926184ae0d5292fc21b0efd49766aa8058a4b7086419d440d8f263fbc3ca42a385460052200cc47109e31421ffc40107fe01c2205c40d081601c292cc4eb1831495e2ae8942a4ab23bc62152539022312a928c8ef1895493e2238354a49b21545f551ab90a2312281cc2bb23550ace15b82b28f43178432c86210aa603ec025479b8f362e743d08c708f371e6c3d38b9e80bf017c81c505380be414a82bc05f20ad423e02f908ea0fb017c83e4ce380be338a661c05f19852c4e02f8b1295cf017c57347e380be1f8a569c05f15a52b2e02f8aca9587017c5614abf80be2afa00ac05f0029004e02f8012802f017c00b4fb380be3eca557c05f155d1fde02f87f69e53017c7944aab80be)) (q (ReplayFast.packedGroup 6 0x210c3bf883f18f62274269890b0ca230fa135c27d1092171c231871902121c741e1835d06ae08d41af838d04d62bb459a8b7118162e44798923f110223245f288cb10ea21f430f86251826303431384f90a32144c55b8bff014a1eac02183471da6080c5288a571aaa27bc29b8535098215f43bf8c091c7a131c1f5802e84d7171c231871902120d5c1c6835f06ba0f0c13e826b10ea212464884630e3a4064084808b011a216c43e8d6116fe20945cf8ed9122223226b0c1090e3a189443f88811922118c80c885b247e144c46489111a6a2e0c5d18bf718b6309461c83e10f563b4c6b0916aa47f1c74084878f0c49406646d89dd90ea3242135c5c70e321c74231884910ea09ac46588db11922044641426b8b8e118c38c871d10ea04241ab838d06be09f4424826b16d22e7c5d38f311022220443f88c9171e2e64477861f13ba0f845cd8dbf0c4a189c5ca81cf0d3a01645c9851914ce29ac5368ab71b2e28a449580d710ce1cfc24180b50f4a17241808153173a141e3fb883e84d7171c231871902120d5c1af871d04fa141c13586270c3d141e43a884911de232440892cd16fd09ae2e384630e321c7443a810906ae0d7c1ae823504fa212442d888104d62dec5f78c6518da3cc440883e110fa187c6df862518ce1a0460e85190f563b4c1a3808514a2080c06b8d55016a0d0471e8185153e318a135c5c708c61c6438e887502120d5c1af835d046a09f4424885b04d62fcc5b78bfb1e62204443f8bed0c3e36fc3128be70d0214643d58ed3068e0214528820301ae35541a083d900b109ae2e384630e3221d4084835706be09f4424887f04d62dfc5c38b7910220f8402c8a671b2e36fc43387ab16e509ae42485c708c61c64084835706be21d443f827d039e141c135803500662c6409183e1253e0162283c4630e3a21d4084835706be0d7411a885b18ae317c798881107c221f430f8dbf0c4a316460d86810a321eac7698347010a294410180d71aaa02d41a08e43030a2a7c62a426b839e171c23187190e3a21d4084835706be0d7411a819710922134425923f0dd209ac6418b6122fe3cc4408886714ae29644c78da71b7e189461485190086021413a8123014a0c0c80c426b839e2124426884b257e0f8492e869d00b23cc4408842d14ce29ac536895d1b2e28a449588670e7e29946df86250f56026c135851913f6251409180a50a0d48fe0e787190b8e212496584630e3a21d4084835706be320c8bf8f3110221f9443386990d36295c61e89ef1b7e189461484f90a32010c29a80850982467a38cc84b1f86171c231884b1092311c38c8c031a7a06ec625901b902223c446447199096171c13e8b7710b6236c91f901b0dca1c3c38c8aeb188631040e7869d0e7228946aa8d7d11022faa91fc84b1092494c623501b91b609f44258b77070a171c2318849188e3d2c5cb8af91682065c42688c9110221fc5f58c4107c248fc216929110c64aac6258c1911de35e462180a5039e016434e8a6714d629b44ae8a2912561ce424186e904d6406a948c84b17d62ddc1c288db07c2216c62588ef15d6310c946c8671ac2016291fcbeb24ba4a327a5c38d1e7d171e13e88491096171c1e18f4b08521174230923f16ee2ab46238b4115f2300c5f58a4d070a16849518875189e05e4948851118324aac769417987c2294452d8d55133e24ac6be8e5107d20f2423d847d02f2161c16b81c3128548fe91f8f4b08c211742e383c304fa1c2496c92db0c4a4b7628c851b0026010296dc255002a20847c152d98e1221245bf8c0b17e61c0c1c292c3a586189296bc18b03d14b0e2148cd30b6a16ec96152d591de31fa961c84910ea320c46d8d35186a1c2442483e12586273c23d830118fe23bc42152c387c235544cf8d7d22d60f2c34c8c57028e1a5a91fcf4b08c209f4424884b25862dfc6238c65247e1c0a961cf4b08c2117421485c7078609f442592c325aa2ddc6018c43070a4b5a526c0170026005452652d797d621d4627887f24ba310296ac5c71e96118496b92d525a14b5e4638f4aa5874b0c96a92d10e363ecc50f88df0a654b56669882110222924969c013002a007a968c6250a360272961cc0311be310a7a5c5c707862124425835d2586232c9688f4b04ae020441088c90e364a6462152d191963d9c605887511b6320a7b3c257010220847b352c38b8e0d5c1c6835f06ba0f0c13e884b25864b4412b808110421c3446492cf24a14b464248b7f18162e7c43a92cd99063b66424884b188e34d461a8709110221fc30f8bf318ae19641f086a3184222543d58ed8a587171c1ab838d06be0d741e1827d1092213442592c3259a2dfc6238c0b173e31943898c5710ea220495f8c82a59b095c04088210b821e42961c5c706ae0e341af835d078609f4425885b2586095c04088211102232443a887f12224b3c5f58c41172e4b346278aeb10ce365c6218a6700b20f8460152cf84ae2b2c31252cd8f5628540518c18a5872124426884b16fe302c5cf8c6510ea320c43f8c5711024afe34e864d039e2d445848bf307c2497402c842f085a299c5358a6d12ba365c514892b10ce1ce424186e904d62514091812512aa4af605380f4a567205c67645c790924acc95f8f4b1102171a7a5cc65125f236496245c790924acc961827d16fe171c083892f070a) (ReplayFast.packedGroup 6 0x6d412b8cc3259d032e4248847109609f41358b8918a2321406586e50486171c27c851b0c2a186c28c85131576364c6158ba90c9e1eac0218387130610a40de8a9b01064b7460a835908b217bc63786ff056e232c7678c930c0a02d426b8167187e061c0c292b1115a1f9c63d4605908e2124642884b18a2144c61587ab0c9e035c19b80d3187e2464958877d18f50ade4238c6117fa0e1c02187ab0c9e029458e8b6515a221344258ed314a2295c52c8a5b133e26ec4c789ef1b4e24ac29a8537056615f430280b5016e035c6d48125187e072426282b68c0b15f40a3816707a21a4c0b584b30b4624d42108913052e15922f7c64f11be073c3f28ed30d32295c52c89ef1b4e14d409284c1016e17bc3028c3e9307186c6c98ba9070e144c61580430f56193c28c861515760d7469e8257198630545658c6f11be073c0db8ed3016a3b1452c45c7908e09ac4258c510486032c3728849190a09f45c4832113063d2c5d489891432041c84e86211a7a08d412b8cc30c4e305463788df039e171c6868c3f1d1e004c0db8715016a318405b869b22ee17ca4c4c26b108e212464280cb131206ec80091691c654006642825710493a3e2e28dbe9313211c424826b190a212c628824313063d2c5d480cb0dca09f45c4832106ba188469e823504ae189c60a8cc318de237c0e787910b8a005c38a8c610b8e343461f869b0fca1ce47d48a2509be26ec25f85570d15171e5c48c6f039e237c313838718561eac0218ed3068e296452d8da7125604940918e29014e171a4c1c84704d6032c4248c850486260623a87908b8f30ac5c48ed314b228a46d3862716ca2b4442d8c6f0d02073c3f285e9024a15fc0be8e8e88eb06f42e282fd07ab004c00b8a188487032c423884904d632144258c5104aa090c6c98f4b0c360e1613087988487211c424826b190a0954065884b18a209f45c48ba904860e14615864f008639ac27c851b0c2a186c1ae8359037a005417a82010406088419b8c7b07aa28dc19385350982134c8a443d58ee633bc2609148870b211c135884b18a2212464285131cd509862e281bd05fa0052121c7ab1cd6144c61540cb908e21241358c851096314413e85c72556146c2898c2b07aa11d45d487ab04d6211c4248c85109631449558513185609f45c485c70a360f5423a8ba9008609540f98a9b182a0e1432784f9130610a45b28ad1109a219c5288a5714b6267c4c789ef1256032c29a8537056603ac2be8981032e116c5fe824304020a441e883c9015605c413042438c9e219c52b898f008607cc4238b1d16ca212c628820304420d1c13b8c7b05b2090c2698989187e01f44c385cd18dd26064238849190a2546669879288eb09541c68d93043206e471982ef246d032e1c2864f10ce296c4958a591b4e295c4f7898f163a2d945688c510642010c6d485350a6e048c05b84c10afa07240e78c6f056624d448f894f019602f48f18c3e8197244c26280ca85670acc182827687ab211c13e826b1712171c4258c5110923214955851b153630541c285131856193c28c84f9130610a458e8b6515a2213442d8a19014a041c6c9861f17521eac021886714a2295c52c8a5b133e263c4f78da7145224ac29a8537098215f495f8c3f0d02131439385d3056e36a409180b7016a051c0da83d525ba2ff416a83cb07ba11d449a89812001174e0e49066856f010c2e9847b04ea391415b91de8ba70c1449a805d12a2280c07a80790ba54afe0218b1d16ca2b4432880d718de182c0e790e70b9a1a6409181250e7211f41828303034a05ec4a152ab908e09ac4258c510c4a211c424826b190a4aac2e35019820e18924c1c5c7108e21241358c8513062ea41c689c5849e36ea4c1c84704d6212c6288849190a171c80c886110be2174465827d1712271495f84f90a3614642898c2b00862a6c60a88df18de324c3f3877b0efa13041018221045214d450c8aab13e6041c45681a30666260c13949c5908e09ac4258c51109232142e389c5257f1894955c1b9156e324a4e2c26b108e31ec4258c51109232142e3901910be217413e8b890a364ac461f89c50d9a31bc46f8c151537114495549c5909609ac423827d1712232c42e885f18a2212464285c7203231ec9588c3f0a2630ac021851909f210a458e8b6510f231844e284c1153614d445689eb07a621dc5fe92bf1919271628c86030c16186432880d718de286446f8255138a305295fc99f14621dcc3b787c70f9622b41ec83cb079205240a687b512e200ba958c847109232144258c510a2630ac02184f9163a2d94269853513d628c468f8e0319de17c42fa817d0b0e02f4017923d10ee25c42b18c8ca557020c1c5844f254738cc1ac50199d9e11442278c932032146c948c01525b9406655b86249ac3095450c4ab786a624443cc4825956e1e622e3c84704fa09ac5c48849190a212c62885c7104a35843c78ab706b93b6640f881d1c6535863128ab79926244640988151c652096423826b04fa212c6288849190a1e4c5c492b10b8f3d2c5d4808b021234f41ae8f310c3e189460a823509f21464289878f143230ac2e388cb1d9e237c6378c930e321d443ad85df037e338c0a9891911591c66421883b05960c6a2e3c0430f56189c1c3885b068e3b4c1018a57131e27bc13a85370a6a0c042e484c11926))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c5c4864f1da6010c1a38a57040608444f78c7b20c614d2099c5f30d5a1a6c91d8c98822f14643cc40e9908e324c08b81f910be232c4238849190a212c62880cb0266326476788d918de03a407280e720b20e540f38e8b031e12b418c804e81d302dc00c801b020e066c074806b04de090c28987a084df0e4c6ad4243985630fc5e38ba9045634ac2e3419b820e090a099c847022e30fc0fc80b710c2217c0658bc7109232144258c5102661a640c885f301ce03a4507801b020e41641a4832d0406338463d821117520e646ad4133908e045c61f81f9016e218442f885d1196032c5e38849190a212c62881331752238445683d9031e0cac07380e9135a26bc00c9059199634b461591c70bea31ec260900a8267211c08b81f911962124642884b18a2032c127826f04fa28641c2909d07320e4c0748c150312063c46f88ad18de1e4c23a9172822f07e405b886110ba232c0658847178e2124642884b18a2045c60a8ecf11be324c63786510d9a21ec3018bfd09820f6c19589ad1996066c5d4824f026622b43e387e71f1104ce0c7841d05920b341448287130a04cc026419b978e02dc60a8bfd07b60cac4d68ccb11c222b40c7841d059a1df473f8c7a822f07e405b886110ba232c0658847178e2124642884b18a2066c63788d9192632643028ba90fca0e5408b85bd11c222b46938485213923863e387e7239a31ea2dec1910bfa038400c8107213a1884228844f25b9045e3f28395171218145d4887910ee02dc5e3823504aa23841a88d0d1856010c08b80d5123216f445685fd155e187c18b8fa7095116f61ec823f06562cdc4d68c7b131e43f208bcb891a1a30ac0218bc701c228640368519022e189425f85bd0ae51f963f288e1200a2bec69380e10312129a470c25708a2223650a80808fcb0d641aa8109089e2adc28d8e328337211c4248c85109631440cd8101048741641ca8e8b1ab6013a0cdc84b108e314432881f91196212464280cb0336093c1c98243070a381c1ac80190372113c0708015031206443838760870b0d640838a188337211c065884b18a2212464281f910c2217c42e84771752232c1c28c2b1712194405b8bc7142a1f943ca879309f2066c4048c99111a2384301900b0efe087c8a148e198f63e448e6488d9012010c05b84c10c0214d44f589f3146236bc4b18f93065a35c410181c10efa20b43b3419b80861c9c237888b0d9a21ec470860317fa29ec26089750a6a27ac4f98daf12c6388c6b8819b02411f9612b82550102330c5b34477908e324a1c2c5131a1a3b8408487071c66095c3ca41f9908e2124642884b18a207e45d4838508ee18161c9824f1b76381a23bcc151d9e237c26b8c6e870b211c4248c8503f22ea4127886101962f1c4258c51187e09bc13e8a19020e02d484e8d5b028e10a41cc83931712305476780c510f62ff41ed908c84fb211c61f8849190a093c4258c51130a09f463d82b78436338213ec847109232144258c51049e2614615886110be232c0658bc709a609f40758101171203142fa8a0f12c60d2408f832b03820f6423b8c15072612b418c8c9284fb211c4248c8510c2217c0658bc71ab63cc41cc83931712305406285f5141e0d24735896706563ca41ed8bfc84df211c4248c85049e212c62882438a321e520fcc86110be21740658847178e2124642884b18a2097c12180eb020204240838b89009609f411a835306a2095c12a8081159628640fc8c7b04de30fc06282b7097e16fc3c842b78982137c2fa8c2b141e010c700426f89ca402a0fcc4af163a2d94568821104de28c46d787730ee20ca419684c10b0a223415d817b017612fc49a8c990ada244c64681f910f60a5c5fe426f9196256c4c5827304de010c1808c2b056e30fc062811f038211e42558c14856f3b8432985b715ed09f6423884b18a2090c4248c850212324c48887928487097c4238849190a212c62880cb10b6090c13e82b7182a0ef446f835918de095c12a8cc31ac6286215bc847109232144258c51056e09547988451089e005428d83850c490ade423825f048609f45c4886101962f1c4248c851096314450c85190c4a188415b835d046a095c6618c6f192618146868c3f142a005c38a8c610d36409c10182111eea31ea302c84718de236464c884b18a2212464285191712218442e885b18561a04021887710f2045c2de84bf0c16163c2b941178982139408b42b79096211c6288849190a14644c0411798f6084408b827284fb211c4248c851096314482c804f04fa0e541ab83592516358213ec8cb182a3b3c46f8c9318de197430f8621027a1c1c385851903c61d3c50c89191e620054130826b85de2102121c25f108e2124642884b18a2006405a824320b2013c1358c1511be31bc32e91f30c3e188409e81b725ba078c12b816708b24272135c39504fa0d62121c01904be211c4248c8510963144065824304d642740da844f25ba406423a879884d7211c065884b18a22124642825f0032090c5c4801b10c2217c42e8bc7046a09f413586250c3e4b3c289878f02a630ac15b8987187e03146808d2b0bdf080c2e3cce118f50ade465885b18de1a0446c8c931932246441e8317092a2abc456426b84ae06dc135801284fb095c1ab81b501064b3c135cacb22d1090e42d8c15077a237c1ab835918de) (ReplayFast.packedGroup 6 0x499c9118b708f4301ec1bf837901d221244258c4718162dfc229923480f7212407482ad1096311c03d810116fe191c16b89748c8722044984385861a0a1216bc87501d101ee4258849055a311c07487a10fca0b5c03d92c485af406438e838480f7212415680e91096311c03d8c210c861e844c08c650d5a236400d85e910b6147c2d0871b0c3e22043408bf3246a0f9c3a1842908a6299c5308a6d181628244d58d1d1256245482089b50792410c23d82d70a512606384861f0cba2dfc43a89759102320c498cbf302d2218643f8c568f432124156807b1842190c4258c4701d21e84231871d10c2278431284b903360d5c91a827b07262dfc60580c510ea320c46d83f11c1a0cac3e38daf0f06294463887a510cd2186123819a8f432124156807b1096311c07487a10e1221844f082471a6e0d74605845d08c22fcc961801491c3086c6384861909621241568c4701d2209442ec46104960d723d0c84b1092311c2f480e910b631943d089e1104a11841258ac706b6302c1cc88df16fe1a0430f86e50e26384c34d8c56904b005c28a8a488f43091c69b835d06b2302c214845d0732237c5f990c516fd01ee4258849055a311c07487a1104a27841238d3703360d741ac8c0b08ba11841cc8bf3002a2dfc1ed871b0a1e191c062832b0c4601ec4d7865918ae34b47f98c64904b212c42482ad188e03a43f288250e3a187c32c8c6508c6212c42482ad188e03a491a8afb16fe0e4c60591ff25892096009850f07091f96230824b21391e864258849188e03a428586210c4a292403d86610cb21b945638c5716fe3194605869b11be384a2f7c82124910ab6156824f01d2212c94d45c788c611de07e835a855b0ab423b45bd818a2f9489e8c12899f1464020448582124a7223bc24f01d211d60cd832d08c24b743ca4385a0321c6c009432d83360d7484e929d022e00f2156c24f01d2066c96d88230f2509f6323864316e5066e231918e826f131487640e9908e2124642884b18a2066c0748109026e095c565808122d2187209bc0e9108e2124642884b18a2040408480cb026e216c13e82ad0a3638cc1aa83bd1646324a156c847109232144258c5101d20424412427d869e36ea074c19b108e2124642884b18a2187c074835d065a1e4a137c3f108f904ce1cc804f027903a64238849190a212c628819b0c42144c61585190c3e032c5e38137182a0de4074885b04ae093c12a8acb19862ea450c81bd036e31bc3d58357016a192443383bd016e29440688d1f026630fa0cdc0cb108e2f1c09b8c1506f203a44248c851096314442d8627033614642898619185609f45d487ab10ce29446d7838504ae09545658a1904de0d5c1de86571d0a0574156426f84de06d45fe900f01690e163138bc7182a0de42898c2b17521eac4338a511b5e146430c885b06b20d741de826f0cae0ab65fe8fbb0bde386213ec847109232144258c510336144c61585190c32189c0658bc7026e30541bc80e916ca2b4412f824f1ab60d741cc8429171209bc5fe83db04fa11ec858847d18de07243288c3f018a0cac4d389af1a3a34b41e485f5055a0b5c2678e7c84fb0f6c1bc884713a2273c4d5899f1c320cac1e583c9040602dc0a38291016a080450c426f8a363ca422c845b0139066e0658847178e04dc60a80e9109232144258c51033603ac0808617171209bc6588ba884df189c1bc884b108e31441378c2b0f56010c4338da914b203146d38c3f024619440e78c6e84df189c1bc8847109232144258c511dc2196461f8c6f018a37d44ad8d1f1b5e17d44fa8e9109823aac63d419b8c4e032c4238bc7026e30541bc80e9109232144258c510c4a066c63d826f185619846868b89187e09f45d48fa9126109be423819b18f6212c62886250c4e2124642826f04fa2ea2196c26108e909f61278e6b0f2e11d41ae426f8196211c5e38137182a0de407487a510ce2944518884b18a2216c12f821104fa33bc11a8c3f1a1e0ef41ac419b9096211c62886250dca189c0658bc7026e30541bc80e9109232143b48cb11752066c82c8d0f0cba30ac61f8c6f0f56219c5288a4f14b2347c6aa8daf137628a459d903f165e324c50a90330f2232343ff826f19da1e52137cad116ca24f4522893512ca1b9458e81970e2a318434d8ecb20d21a343ec8fd3029d066e4238849190a212c6288625019604dc42d87951cd61e4412b824f198611d41de8afb1432402c26f84e50d0104de07480cb108e2f1c4248c851096314442d8477033609bc11a8257049e09545d4837d142a40cc3c880811e2e04242288b890c4218941ab8627198606dc38a8c6f065a402c09b868109ca17fc05a8a18826f31845e38d0d09be30fc50c869b016a409c09b820300d6063c3be8f270fce2222196c0cb108e2f1c5d4837d109232144258c5118f63ea413e8867185629446868daf13ea30fa13ec0cb108e2f1c108837d10963144433834714a22e2451881011a1e33bc61f426f81d211dc0cd8847109232144258c51048609bc13e83d5102a1e6213ec847109232140cd88130f3109be3cc8813102a0052121c10908a20d720cdc847109232144258c510a3614640fc8e071752066c1ae909d02122c4c6ea8a1883f3146c228844f2521066e4238849190a212c628851318561eac0658bc706fa13e411a82571596)) (q (ReplayFast.packedGroup 6 0x8d4313835f09f21464289832d0ab22e9c8bf8bfb1852219c5288a571b5e27bc2af8e19068e40f4609455f98522e9c101821118f2402c67084c1202614d40218b868ab3032c074804700f621d4440887f119622f445d81090c3e189c1ab835f0c4a144c1968f31099e156453389ab1b2e219c2af83e719e20cac10180b7016a054c3218b9317461e9454f8b9c8c871e9c3d58c25153e307a2afcb8f0f562f9a2acc0cb01d2011c03d8875110221fc46588bd1176042430f862706ae0d7c3128513065a211c2ac8f130abe3b2c5f2901b17ed157e351869d17d234d45f74559819603a4023807b10ea220443f887d119622f445d81090c3e189c1ab835f0c4a144c19685191e62216c3a18edf0f8e156458d900b0efa08ac03784ef1a6a156e634869d18b5156680d88ef077a404c717432d97162eb45db8bc517621eac4338a511aaa0cb4351869d176634d45dc434f81d201ec45c92db25ba1e42196cd7d175e406c5e042d78d463b2a157c25706ba0cb430d8fa082f3004c12b909c80f703a406588491096311c0bc807b05ae320c63f869910fe315c34e86a318ca30d447790131a6a19448b0810722061d820fbc3e71dbe069e4bd83ca80f705e40658849177a011c5cf837d1096311c07481a718ca01ec465885f04a22dfc43a8c8311b6302c63f84531a8623243218817186a1c0c0848d3480f7212407492c51092032c5de80e903ee01ec52841f79092069c6328c7f02f2032c4248bbd008e2e7c1be884b188e03a40fb8c0b07e23b2c53389ab151631c41288b7f219e30d469a8651020e26042758c210f563b4a128c10123dd07de4778b9f08a6350c4648881200e205c5f98b7f0e061d0c1f3810914ce34d44d590cf1869069e42480e9125e21244258c4702f207dc0658bbd008e2e7c1be80e9034e2dfc12888670f561e6c61088751906190c61a82ad8ca643a20d3c8491096311c0bc81f701962ef40238b9f06fa03a40d3886704a3294403d92c4834f04045cf87ab034d07de313864d214d069e8db8c2082f3032c4248bbd008e2e7c1be884b188e03a437287090e3a1c6c3898c650e06315c16a846105ae320c46c869d00f6273c512817916fe401c60583f11d96299c53089ab133a2cec19583290d1a1a2c054816f040a49a45a88b09157a410c0d3855f0ab241da0d3cb5116122af44a285290ab6246a0bcc64d0e721cd40e785c9181631fc40c88f10622210a03dcd550e8649a2023c0e901962124425825f055a2ef46238abd16a2011c37287090e3a1c6c3898c650e06315c230824b246a33fc5bf8c0b258a237c1f8869d136a2252023c84b109201ec1568c35188e032c5de80e910b6404c0238c210ca6261c30e861f0212041c381825119fe302c43a8c8307e221f44c08c7d098214fc2758c710f92390c5338a331dea1dd464e8203061e0a22023c975109621241568c470a4a011c04681090a3e1892023c84b10920ab4623807b186a404c2928b7f0c9e25d407481790a3e1c0c16a824b19fe21d415688491096311c03d8c3520262dfc30e865118ca302c0e788df0c4a032c5de837f01d2320c440887f17e6315c34e925d008e069c86f417982f22124156884b188e01ec61a80e903ee194430e85c325aa23220fbc2ad01d22124632892f10920ab463280e924d20ab442480e902f2032c5de884b188e01ec61a901316fe097c63f85a10c9e0dfc4248b51157a205c43a887f1192320c62b88f107ce1a7402c8c0b0122299c5358a6d136a073c92e89ab145224ac376842d1c461cfc71485cf0a5105e60658849055a2ef44258c4700f630d48098b7f06fe097c074842908ba1184229846317e61c0c60583db130e308432781790ca2319446f81cf216227444e789d51356365c6aa899f14520ca47118867079207dc1574179855a21244258c4700f630d48098b7f01d2118c2308703130e3084327804d0b42114c605845d17e610a40658bbd06fe25d45a88b09157a187c083834f06a6278443a8c8311b605e443387a511c20a2a157c2af12fd261e329902a92ff237c4248b51157a1e9410a887512fe320c49e9017198125d6424807b055a30d44258c4701962ef4074898712ea10a422e846108a62fcc7d98a4918160f6c809861d069e0d4c1bc8b7f0ca2194c632804d11be42c44e889ab0652080c1454975930e12bc424807b055a30d45a88b09157a212c62380cb177a03a44ba8b7f06fe21d4440887f19062fcc62b8a4f0c3a19443298c651842236434e8989012231c410184e50efd293e156884901d221d464180cb177a22045f983e710fe315c4258c4700f630d44ba8b7f16a22af412f86e50e123ecc632824b11b233fc02c8c0b136b073c46f864d06fe299c5358a6d135628a4495832b065215fc71480c1240926261f387a506fe3b4c5288a311aaa36bc72491411c4633c4898916c930f032c42482ad177a03a44258c4700f630d428a898312ea2dfc1bf850b184212e400d898110ea18643288c83110221fc1ab835d18ca23645f98c5704f60f9c3bf805918e2299c3d28d971da5260e2308463002d26063048aff01c125d6080901307323ecc498c24b06b5171e1cc85c68fcb219c3b786271d0d1e868a18607256e038203dc0e9019601ec4248bbd049e271c5e0407b81d2212c03d835f06f20dfc3d0824f0fca33fc60147e5849e) (ReplayFast.packedGroup 6 0x58a7bac5bf1081328e6518c27189a18c46354f67a17249ca763ce8f192e3b1c64c4f35808e32044278c969e673b5461c40e78282050c0c480e69e5331945f98c0b177a42c45bf4f27808e3b146264ed597ee303c5e08c69218a2e0a769d2811d9f0e2c19d4ec791b231ba762c04710aa320257bcaf7186534063b98ef5177e08445d044019a021002747cec51d1e3252762c8cd11a631b2755c3a122bd3a8e42f91389d1f233c6354e87808e325a742c3a724b539fe1d3833a9cfb215c5f04e439932313c3788c6c96272c4c6224e1998ca1bc46234e119926312c3788c689c0f312c701c85518fd38064278f329b53324c4678c689ac3324c69bc8d1181d349e6938c509a6321645f04d2798de2cac61f4d0190aa3cca674cc93109e31fa64ecc4d0de231aa5a8d1ff16f92cbe3568c6896271bc46314af78d5a318a55ec85118952ade12a8f3a94f729ec55b8b750c6a30c255bc6290c5e2dea53dcc43185a19045bb4a5b99d229665e8885517b1295e5f08a5190b2313a527d1bf192129263568c069457011c5ef89e190b231324e4c047191d26d62a389898b2613ba4bfc06d00de10924bac21106ea09ca497c9071ef107160e28739034a048a1eac01507a923864839116911b164c2cc876690cf113c2554863894a12a41ca81ea90bf384460888d1192d213626d854f0b1612fa423c2191cdd206e2f08d308fcb199487447ab820a18923cdc81b1b7d1c4e32b915a8abf195c0e880dd0c0e16645578ce30887088c1a1407b8c3a187c28d80ff1c6501160e681cf0089011e426804700f62f7203ec07d1392110a0e8c0dd248503a60a48fdc80f721340238f35108e2f8c936807b179603a480d8d4308ae285478240e9909a011c79a884717c649b44088dbf179a01ec5e588f10dca1c2438e871b0e262f547828bd30c920b541888b23110221f45c68bc90f5603a48048d9881d3011c4268bdb108e2f8c43a8be10d3a23645728b2d15322f5c7d68e8314ce29845358d97133a3f4c51488670d1642bc34685ab0e720e1c0a581d080f7211c426804717c649b44088f3501d201ec2af885f0fca1c243898bd517a621d45f08dbf0f362f344318f5090cb0be412c48638c923b52424c88117911f96023884d10922e34936884717c621d45f0885f0abe01ec5eb8f3501d220444408bc91b7e2f343cd91451ca22eac5338a331b2e380c7698bcf16da03743f24849909a011c936884717c621d45f0885f1092157c03d8f3501d22044124886311022f241f08865020a187c313886714a235543cd889290cb133c3c848639092011c936824d111a3cd242fc047109a01ec5eb926d1e6a211c5f188110f4a36fc5e646438e3a190a425cee11a1a1c7438d8e329093011c9368847109a271c5f1479b90fa3eb22afc847109a011c5f1926d1022157c3c946438e3602022afc047109a0e0c5c6926d049209341bc8bab08de0dcc432807b17ae3cd44238be301d220446df8791179a4b74267871d110203fc06788751792187c05a8be107c2195c32e815f179e38bc95a832d89a63b1a03dc84d008e211c5f180e900f60d7c1bc8383175648ac5c640e991b621d45f0407b808e49b479a8a15108e21345f188111b7e2f345728b2d15320cb403d86e50e121c743898bd5013a2f4c32482d510ea219c5f08a5114b21a746aa8a290e72224444a81c7057605da03dc32d008e49b479a8a15108e21345f188110f2636fc5e6887517c201ec041887f119222045e988ef17922f541f08649251901ee0238f3524da211c4268be310221e4428c87931b7e11bc42d807b145609240fd80e9175641f4670877d07763a8c3f5865715a60d02074c0471e6a211c4268be324da20446df87930f22146403d8a2b0492013c0fd8881179221d45f0832d179a11bc42d8321076a1df454f87c71982386c53380b71b2e3b4c5b680ff03aa04ea03dc84d008e49b44238be310ea2f844088f3511022f241f0808b065a1e4428c87931b7e006408282590c3e189c07488671756294403d8daf17aa4a24195865d179e03145b6432d808e3cd49368847109a2f8c40887910a3228543c98dbf179a218c3d58b8d164609247828a2b0e3a220408288751792187c5f080e9175601ec5ea92890cba2f3c5b6887f02d22f4a074ccad044e338454f85ff23c101ee4268047108e2f8c4408bc910ea2f8403d89ab14ce36f4065c87f17a501ee4268047108e2f8c93688111e6a28545918f0511022f2443a8be107c21e4428c8793049228ac08283290656080c05b91e1153d011e196807b01d2212c06588c71176011c94c8c4318961c3c7b389c6808f03a406588c300f61e4c3c8825704aa170404e870f008d032e196884b01d201ec929855f01d22324465832d00f603a4425879304aa4944023c84b01960cb45da80e911022fac43a8c4f07ce21fc6208047172e0df4621869d00b2024453382111412365c622900b0982190c43385f10f564964616464390b6189c65190e91935157e425832d01d2011c03d846108a6118c46288bd149a1e442da871918950cb603d80e9065a0d1c1a7855988c2118c4628475a5a24b6c1a98474869f2324242835d247e4b3a1a3c71d0e36231c46182af01390cb6074807b11720cb4732834e865b03a4065804700f622ec45e88cb10fe220443a810903363cc430f83570c4a))) (q (q (ReplayFast.packedGroup 6 0x313c9ae8c031afa2faa9f1c0fb007919366038d7d17dd019605f80648c8f19343238c30a7c3302c1bc8bbc870b40446bd90050e221c540414245848a0e129efc18903160cf29eecb6f16e235f45c353db8cda456a9ecc7731a0e098a81dc1bd207510563f784151159287e00b8a1ea7af0ffc22484a8a7ab00640714285873e088c142533f8726487457d933ea7a730643788c1ca7a3026c04b873ea79f026c04a8b410a0a14da65bc319073e241c94084a48dbb1b7465b9140a79b1ac43e98890a7972efc1f38bf4a793224476f934aa78f0eac0f384aca78b2fcc6be8c0aa787241c0ef89b0a7832f9c6be8bfea77f0e045a74df1887237c29dec45b08b24222240c09701321202845c01321154eee2ee859e87e70c141f95229858248a26f8cdff1be14ee626a87d30edd100e0f3881a8357100c4564181835606040f453b78bc219643ae53b5842246a2327c50b008109f613e8b750c9e305a9d2ca9b06ad03e607c803c834b037c9d2419d834a06729d9c3e707914ec61be838716d506760ce8122a75f30a49d6cc170d5a30729d5c81710814ea640b88c8a74f116c22c8014a74b1b0430550898026422297ec6bb25f924be32e892ea71b11249c64947928226841844237840a08dc4a353a3951a01c29d0c3a3159d4e7e60883f117854e763788c2c9f2b3e5482f43b5809e0ed21adcf1706b544468888070a737011c640939990ae2f7a9cbc041007a188a9cacba3192231d45fb8bc1170608441bd809082c7058c7bc8a9300d6226a9c9cb2f26a94e462e28826a71f2f543568bcea6e34dc4633538d862212a29c5c87f08014e2696f8c9918de237460a53878c5618bc5b95385983e30cc3228b7c91bf0e3419e48d586320e4c25148d391a6325c60888d718d5234e46f88d511a6301a46fcc6f11be30529c1cc03270321546054ca9976608445ca437199520db41b88b908b6f16dc2e28840a6ff213c632537d863621029bdc1cd24194c2e40c88f126154de6642937790aa3142986d30d174d3e064838f80a6eb0ff4755537398121f2460653718d5a30da9b7c853179d489e9138bdca68f4d1c0864723811e1c8a9b6c87f19d14dae8f390ed06754da66d98b16a5374a6c30f536798e22e7c6058fbb17794d9665b876ea6c7302c2158bd8a6c32154625535f8c5234a28e6d1e119213fd67fa8c19239a30b2995d32b18694d769998c4e965f30e45978c90a6574cac641535b912a4b945fe8bad15aa2f929acc89525ca2fbc5d68f0d17c94cee972933b17594d5e07e8e32a6ab2fdc6be8c0e8c77401437146378c6e447c31d8c18a6a72f9c2188bfe86b70204719835aa6a3170428f534f867e12541a0534d86ce2f02059c0b30079417e82f8bfca6972fec5f786ad17d14d265f9843118154d1e0dd9346993b327464b534783661a5a9a2c74f09514d0e1f38e74a683036c953533f807a00fc6b3533d871a0cea316c62d189a30ec3178b848c5b18b4616863b16e90a6e1e783cb05c20a6a99dc3f117c90ed61da813aa67330d499bc85518592a3e0c78a8ea66b3f645a4533398861ab46165331981e10ac5ee532da65a2f3a997c0af00794cb62158c00a6571ab4632532986ce0dfc5b65327842e0802992c15f01094c8e111833a8587087410082c306814c865f2843717914c7e25484a507422a2298ec1df1b9d4c6e31080af157518de5bb863716e54c6640a83111f514c5e6358b850c8230ea98ac85317c14c4e4298bd6a6232fec2188c12a61f0eec19e530d84222f12985c31110813c4697188951d063c42984cbd706ce2eea983d30718da325446f8c12a60f4c1c60888dd18d54c1e46c88db180d4c160dc8e32a5cf4b94973530391da36c2980cbf90e862f0a97fcc9318d2235c60752d9a5b2324a97ec6bf00e14bee97b8c3ea5f30bbc14252f7909e30d297ac19103260d02979c38d067d18b6323862d16ed4bc65e0874317ed46d664791b519214bbe1c7833ea5db06e4975c1b5016a0212974c3e725cf1d0c4bd83c8a5cb0f9c1f08baea5c72fc46be8c08a5c34a0419e426b85fa09aa96fd2df18da235c60952df91a2233c60352db91f2345288bc317222d4b6660788d5191d4b564488c90a59b10141a052cb90aa1c0a962cefb0caa02bc31052c397ba4afe42b8c7ea56f44045f952b187aa213c38152ab8b1a12ec277529b9c6e1a5a94cc98d0c494a460238c94a51b4a041a0528b87962fe2944c0d3016949b61ed83caa4d3213c6055259811e1192929c3d510a63c12655ccab1e0949461ea8851149942860238bf9182231ac5c283cb21422d3a727ce4f17594926627923b90aa320a91bc38b159d48d64818d14a4471c4400b80131575481630e8e33020e145402051f3808e47be5fc8e1b1785419e8338c98a3c712e428e51e1981e237463451df874a0cf28e6c63d188545fe0098047211132ae42c8a4c993f327c5ef83611821327e64f8caaa2db324c64788d318d14526632913990aa310a88bc8fd1081440e0239103192d3de60588f78a207214462650fd98f630fc6158c99190a3e448c58c6ea1db01b40378422962f3e6458b50b997ba429e42c8c4aa11b185428e5067909e320a81ecf8f1925405e743900f808e214c5ef4d619ac23242800cb1b19213f766d48c909f53241c4204f93837a06d434b4f8988c6118400a4f798306) (ReplayFast.packedGroup 6 0x31c2f94df191a237c2908c8dd24214b9e19092e6a4ff0064a2152238e2a488a011c09700450abe23082aea4bb23441f6455f874a157a7ecc05f24fd0bae20382ea82ef3f640bb521186ee48427aec9071eb9480e46e925c928f233c90140458132251a011c02300890abe41182ae96bf1c6c5af44ff8f4613fa540c64515010ade00e82b6826704cc09f4df58c8237d275fc9071d7d2b0e12b8ac2870b0e3c1c2428586260a1288bc7ef222d49fe168927ea043197481054518e120942916c59d24592b2e12b8aca9f2b0efc7ca542788de509a20ac8fd0829374e2278dd2993f0c8464f544b871634ba31bc85b0c6d42362e0908ca88322bc700405f85a2017a691c3ab1a4550e604b8099090550a60e38738a83b0c1c23f429b81520a6a9a9d353183a2ffc5d890c516e5505e60e8bff17622ccc5b94f6d87b6098a455c8ab1eda338aa0ac12921ed3cce6498bf7181e10c479953c597122f1c8628c14a727510463d536d908a3dec2f1532b97722ebc46b8bc6805b21e401652fb97e641ae42b8bc8a08f2f3c5d58bd5208e2db2016d38b005a196c435890126d900b6016906b072e5052972cc31119e30fa91ccd7d231a2d2a835d06b005a0e44a0a506ba0d6324491c887f271621ac3318a52a0d741ac9c5886b0cc621fc9c492b79eb6294c5fd94391879294e5298f5aa47321fc486506b91d200b49c5932b162e41ac4278f5ba5ca30fa016c86d005a240c63f887f10da00b44819428893b12741474e31984a1e8c5d1402d90fe419c43f946110fe4adc016938b10e2198c74b804d10da232c718887f25f61ab491c8c0b190a4d245bf944b278a0f840e7838114da2e7c4958f5aa473213c016938b10e2198c74b886d119638c443f92fb0d5a189c60a8b89185635f40e78a6714da24ac71a8be3245650745d482030f460e040218b569eb711fc1138f5a9c6321b4718890319224e2c4368e311206232c4388663247231a43568bc125e2299c504901f170548e67188f419e8221b2718d38b10da232c4388663247238c4972939328722fea9c9d2e514a7213c52952e5982a2f1ca288c989c6321b44748c91271621b44749239119621c43318bf717824b949c98a671c6226aca0b4e31978238c46075417980e44145bd5239986a505c91c886ca8cb088483e54638b321deaa2fc675230d3b06062862f141226ac7108ec10661517633a8dfca84f515c1b58b6aa66f0b1c42252498442338291cc8e91871469e1d8886ca1fb0ea486144458762430a016d0fd005a111432d8cf719211116924802d888a31fc87e8445005a23aca14402da34e00b487e4fd5920a19d47ea51a7888a31fc9b08445a1fa517422283971a96296a222d0fd120200b487e945d2472240452d839107360e742228bf117d62eb45c78b6f0c5e2a048dd8be6888b517452d9275073a0e6c1c890fd24724b942228c71188e2ef45cf8b7f0c5e2a04a138c21098219c48d344459dde43f4480886b28ba296c1c892e5073643f491c872710aa11146d15239920221ac61a865b266d3d7618c828d051e07ec91c8231095a0b3c7ae545da1fa2404436545786c20d945b850fd90fe43f2a24ca6d125638d2a1ecc01265a51245e74b5196a22eea87ed0fd18fe50a487ed45721fa1004995945d28bd4cae1af932b287a512aa2ec40121fa515c8338b17109e41ac1c8945ca8c33194a2fc84f18dd517661f945b982a513c5e350fda8ae4e2487e8c83186a3214638932b278a299c5048851188e21c4313865f1cee308287ec40110e2197c44190fca803515419e833f21da5002a2cc2cd00e1515e6798397162d5156058818301c5514e3cf91a8a8a331bca27d1ff171151365ff8b71018a4132a25d38917e6320c6428c6518164d245bf93c5231a2d0aa24c36b1685511e2ce8595108951163d18b9ca86b2e8c5fb8bc1181e4ff41ba9434a887041c87b5227a5fe3b5661c92271da951065e38c2b17521ccc5c44fdf8cee3f7a8e8c42923a150fe1b1837b16d950f68358b16a8772fec61e8c99287331b45c38c13178a50de98890c4a7e74fcc5c35435989630e45068b82a867096c89f54318b161792a0ec391283950be9978acea85b134c615542b858e0b241a05429909e324a4efc01313bd38ee1018e3aa84f0dec8a94445972e300c2228bb4a84b19d47ef405789a60cf419d80b70406015aa11c1fb007d50864288b96a3eb28c46aa91f4a83f4d948f4541da0d61b8a87ec84f21f9506e42a8c4ea833213c63d5417909e30faa0ac87f162d504e0dc94118036042aa07c2c7059a12a2a06c3631785502e21590c480cb031c032508988aa115c84441a787c2394421581a6a81330045d78e9116e1501e2df8570a80b319c0e78b80a807089c9795259811a4962a00c2cd030a01c29ffcbd5179e2eac80f8b6ca7fb303c1ed8bc0a7f7170c2df84bf01114fe60d781b902854b861cf92e0a7ef115422b8a20a7eb0c4c25152d3802e4b4a96aca6725a94fce61e8c4f22962f129f8cc2d188647a462749df802a005c4ef53718c162b3c19f821d0d81322e9b88c8a8023304c6368be1189e00445c353ef9dde31c2232c08d011e205c23288c8a7db3c449a58af726e21f247288c0123d2301a008c1cf00214fae0f28762a7d30eac25553c1a5ca224a0d2c06b03494ebe61493af27814f9e39c864ca7cb)) (q (ReplayFast.packedGroup 6 0x1ef2ad1c87f207950b661f942d18f55686ac28c3aab3f0dac5c2559d84521df2acdcb6f1c2a2eb2accc6bf25fa41061128a9e842b0f6c8208214a7d3076c9f45597802e5502acac81121714796286953d23c90d2e21583610695564e0628e0eab2351246be558f933e49b2323c7eb107d18fe3238b750c7e2deaac6c249138d46de07f91b6ab174d8c794551180265442858cc3118022ecc8588b74ab13348c0fd825ca69b4d345ee47fb8ef653bc3fd5587819e500a4c1c4631306004ca584cdf85820a9a2e3ccb1049e259c2e38cde8f4f323c3d38c748f4b323c63a87a51849561661384d318ed32f66188cbd18c5560e42c8c02a39f006c8e7558197de2f542158c06a39f142c8e74ca7953e0894038436d86da329a1eec3dd198d55fe25284ab07fe4a04168818b084955f63569358aaf7011c60855798722498aabbcc6311b231e2abac2c7107d17be12785eea9cb095c4e3532987320124a4841d39652074c59247a78f4e2e8a716cbef16de38b45f2523180be48c2650cc9f19422f0a812d329204a2daa7c2c3ab1f0945be110878099af335c66d4583a9ca32422bec5830afa1cd224fc50d097d126624c849f22dd55ce804883ea20f19a48834f6f86263dbaab8c31504460a3aab7c855189155b6027813aaad7087c3be556990ae31f2ab3c3a5245524c6230893085a70c4c251827b05a53fc62e78ff0aacb322463b87c91929558e0238c6aaac309343cb555f839a11f2aaed5572171556e25e8790aab314743c8555791d221b2aaac37516d1554e5ee8bc12aa30fc4a76554f83da06240c68606a97317eca7754b5a97233b4a5a554d8cde0ea4438554b988621645ea55498cd6346aaa3cc6511ba302aaa2d36717e5550e4e78e34a59754dc96555418a3a5412a9fcce1201608ac03784eeaa7b093c1cd8dbb1e7d54ee2dd84bd2a094abe9578aceaa731f1c3bd9000aa6f204404e5509874e5422a9ad3df03d954ce28b8790825b04b402554aba95621b2a98cdd500294f5e3a793d6aa5f1f1c3be51698b8245a2a96c2f105da1e4aa95c7470e9a21aaa94c2f305ee1e4aa42d4851889549ea378c50aa4b31d45c18ba315023092a91c51b1cd14e1e9c385f0a8e330fca388c50aa431d44435551f8f1e20faa8ed51d1879109e0368426aa3b31b43148c4eaa370ebc8614951aa0a020c4a85519807e01043ca55178a224792a8ac8f91ae5544e70a8b7aaa23005c00a94e0aa1f30fc6158bc717522e245408c7aaa1b1e543c882fb104d542e1268794aa1321c42a2828caa0f0e6c79f55058f2a33b43c845bb8b7e16ec3c855038f26170c3ca402d90fe00b2a2fc90128bd00b695884010dfe221c016550194661dbaa7fcc03288b21645e54a97952e0a3a6afcd5f288a307aa7ec85518e13d764808f5d28be0132a22d44518e153ee61e8c7918522f145d38a81170d53e61648844a9ef0b3c11854f5803a402aa79c04d051d53c6a77877b0b2201c2a77c77f059e1deaa76c3611c1d4ac643f92b0a9d7240c1cb94b31df24a8e04092a2a5634ac458b54e9a56e3192958c38519d24e2c4819031110e00b438a8711072e3be495854e787ce3852a72cbf707ce2f02a57c0c5065d3be6188844f295d2c362ce8ef895832b045868b551285538e55c8b05169a250a3fdc59d0ff55386020803d0c491c0e42b8702a9bf0d9474854dd875a33caa6dc25d051952ce080839d29664012a48c30f27cf092c1464385870a2c5a529c6ad14a64f7295bc85717a9294e0e793e6870b0e149c58887005a1c5438883912976185c4384385962e4e2c443949110f24adc833838500c6294a1c2d0672716013c529866307094adea6492b6a9b3211441d82f10635535e4298bcca9ab1f245df54d3821238caa68c8951126322c3e48af6a89b513460454cf91ea4472a66d4cd182e19045b954cd8c7a192c5ba54cb8fee1deaa64c3b10009531e2a985510b26179aa62cbfd20be30fc9e28c6ea9872fbc6188c0716f62ee41ed9104a9832d3c5b554bf98022dd41b58bcea6a74d4c5f354bd873a0012a5dd4bb19f90e161c28101073a49fc07354bb810635faa5cc081063d4e4e61f939318dd3d3e1cd8f4ea4471c4438a8015244538c67188c7e8d931b243638ae7296f08943be544fa89e3052a5ac2f1051952ce0418358a96300f401f8358a95f12ac252818b03d5015e3ce8056a95b21aca55c3af0cf552a61138e7ea94f23a473854a588b6040c6bf54a3a62a3262a50c0cf01ee02d2a4fcd8914b552763f488e6a93701b403587faa9332154632549780d608a454f536fa6de30faa4ac3a72455423e202908f067a08a406c8070a927018c5bf549190f24e22a27d44f1931523e615806317c552364288b88a1c34384034548b83961ce2a44c67110e1521e2e48736a90b21645eb5483839e421aa40c7c7107929267288a49112151fe42a8bb492630e64498547d875a21ca7aec3ad1eba42caa3dcc15220a2e22554c9010bc22aa2a3ccc09220a2df2799d2ff1e6551de4218f0f9e1e20f2a3ad087112151ce1d78677239151c68a58b88a8df21645f149fb8026005c00a89fa80170d84131832b0416002aa36c3db220a3eec5b4546b91ea469aa34c6771e39519e2cb85e692fb300446e8c30842b24d449c891312fa02fc195832f06ea0852a30c42f24d938fe0638e3ea887) (ReplayFast.packedGroup 6 0x4d443104dcd8a3213c26d2ce870a4a50b461f8c7b141237346498da518de3d4c1088e849ea7282463d8c3f0a4a50b46e68c931b4a31bc5198cef1b0e3a165d48def8bea17c406286ad171251ac64c4da5992614941908da5182a3d747ea950e9b9b324c61f8645171218f46378da51faa30526d2cd390a4a30fc63d846f14663694a2f8ba90422361c6774da5935651ea69cc3f107b6326443d8bfc9a5f1fdcab580709a4753746494d0b845201c2563c8f505e24db4456886d058e0a0424a831a954b43644354a35803a28660fd840c91cf1f9c6c6464f9356441461f454f9ae20c140608cc68a471a7ca4545099c5e317c636869b18791286a668c1d0c8a2dea24ccbbb18aa318c34d8e128887244c1f78934861b14f4277851d0bfe458204ec6971b9a056c04e82532a310b4e2dd857085830a341458313046109764b38cb108a2334a122c50d09be153a0f0c07115ce239a07bc049075656bc18c82411bb6348c04081db01ee0b3c16082cd05a64fe422b86611e7503de02480f706320eac1208d23049207840ed807104620914a11850d09be153c12e93e9095a06e40c7813a84bb20c43c842458756033487341e180da01bc2ee823109d21fdca8f854e81ef0eac02480f703c20914ad78847093201c418683190482348c221808103b604ec067825d0a1a508a221c5dd24ce204c2cd883e861b091402483ab2b5e0c3406790e70146012412283ab2b5e0c3406790e7002603dc6c988211f1e2862186c24507560124423801f03c212640388049109a09166d2824483c303dc1d580d903c23d4a142c3ab00925624146425d87560124ab880710756012418c85dd1a16153c26d803e848b03dc1d58049028234e412e8f85019e076c1868443048a12841428509050a110c07b8f8503b65412284cd6f0aa2531c2c9957100e10a1607b804907560504067830d1f0a076c221824509420a1402044a18c46142c9cb4443861a03dc51a844304ba012428885530baa01c424cc2230626348a221c08f01ee3e140ed83ab00923c9c9378f8d0932128474294da861b01247d880f71f0a076c02483ab0282033c69c871f048a193c02480f71f0a076c69c830c848b08641228014861b188438f4285802e14345638a5a84bb0eac06c81e11ee5049e1428070822747442f940f7822603fc07b80fd14b5044e07b92410226110c68d81271c66143c7934127a482110c07b83ab00920c34691828d0432092c29180fb0a16186ca70411381ee49041d5804901ba033c06c8127154a4cbc12e85510a12142c7198113061a4f9a552c01d0432519455280151a5e143c6f7425da65e136c94080710626097207bd24107560124ad780f71c6614442218553019e16e44b38dbf022503de1d58049108e490407b81b903b602147b9850d01b2154c2a8859325024fd403852418cee19849209102ab5f0934186828ca4cf14442ea854ea4833694330867724ce28aa8e8ce2f0d36317a6d2c6610cee3c9a12ecda5051a128c1a9825c9b4b023c045830d051a020c2514443875601247b985530aa207842c99281088601c2291c25d011e022c2914d2f807a044c10c82470515148e291801b022528661d58049108e34bc50c850d25c2136c2a785dd192534be87e83ab0092439c697833d25c232641ec91d1049a0f542ea85110aa6153c339866d0cc213046378ec7187e349c3568da4a3a3090464950e781ee076c7a9484d8a1a21324e2c9c51e7d3cf6181842d21cd28b6516866b09d62bfa516c0df00d630ac9208b892b6a3054516891d17c60dac79e8341295208845d480430c0e1a6455791430d82061c63795b90c96073c57f84e50ef2286443580b5121a03ac091895d144e1ce439f86e51f72172430e810510ae321448892dd2a5a20fa79eca2d123a2f8c06f81931df63cf2516d5b5182a49045c48c2b01be01b431386670caa31bc0e795b92b6e2f8ca01839117520cf4ad783810086338c2028c611f7232645fe869d0e72289c516895d1256048c8e88b42ab73037c035806d11964e246718aaf1f3d56be43c866718de17a46b595b524822e24436890d2b5e56caadbc5e910b235aaadaccf5192556ce42a8c84ab5f183c615864b01be56bc3bd877d09ca088450c8f3b228e33d40358391067a061405a81032a82244404789a90f2156be67a8c15039e183c39380df0f8e1f9c64c93892b5e1de40d28c611f721a7442c873917c628941c88d55067a0f6444b55af80da415c1c8946ea48337e4027853981be0ea4337924102890bc6a88877b011e0bc429c883aaa231dec7bd88450a73151c80440239416347c4f78a250a72008c39f54c5842234a2a18c61f01fe54424d9c90119250d2e438811f87620eb41cd83a72b5e221ca62839b075a56bc443905f182a0e9c5e38be3187e0ec45c48bfd07b644144d38d1d10b231449368147135e369c69689b3005a03141af86ff1b3e548c65f80eb18560d2c32282350be617d408f8699098250b40e0869710d61e4c3af877b105650c2ad7c3a7178e30fc1cd8be307622e2406283ad182a3184ad78c6f23a632641f886a329da56c6465886aab5f56bc43554c5a98a3d6c8b292feab5f2f1c60a8b89187e47fc86c8c98ab5b38e4649535b91ba0fc4237832100b24d6cad5c87f17d956a61bb83f10d462832ad3c87f0e221854a8655a58532)))) (q (q (q (ReplayFast.packedGroup 6 0x214c5b655c78f122c1c7db8509013a48e40e78853179e24dc5e486410e7228946aa8891110a547a9cbd5c319ea3edc79d8789110e571ca519397179256464298bfca72f4e249cb8c1517c656445c45397a3a24e245838853272d57266008b75187e52fc91c8be8ab8f33d444395c31f6e4e2404e8f3b0f124d2ca5186ad287a30044e783e11aaa534644194d0ab8b214c64c543d8d5a50f45ba55c39f6e56f2ae0cc31197a12842f855bf8c9a3a0c4428c66ab7b31bcaddc85317a956e66198e83186d56de5e588531829565e5b68853171156267fa8c4f188a4ccc6168c19065a4f92990d389285a30545fe8d271ada35f27dbc90119f236247388fb7003a3cec48088110f26096417c856f2a562322896cbcb225a2f827dbc9011ce233d467c886b0ce23edc503c51d24aa023c503505f8f52134c9b24fb79f6e1e427cad05f1f2a4c82ab9cbe511a22feaa8fcfad17c13e467c88c98a9b7315462f87c918b1529680185f5224730a42698c789f6f20444808d8919f23cea0eacbd3086e301204ec1d50f22204404e946507220074110877d10563cec6a88d3f19c107560ea809d04421dfca4a8dd5003a33d4435853d19c2354492a851d140f204c38c41d5813a08843be946507222a7c97a88e910563cec59f80df1df5027604e801b140e2404a528fb7123a0e44a9e91230f221e4c6bc85190972145c12b867b009e1decacb81d50fed448e5038901013a20ac8914fb7813a3edc28c94da9f6f1e447db9192a9b7281c4748f3aa94b281c04e9497166e1394038877b15fe037c43493bf8c16017c19e4a07813a33d46c48e7110d637148c9850d0a2e281c33390090ade4efc38c528996ee310c7498c02940f02747388d891b8a4a2450353bf90223cea944c09d1ce236248c9850d118221ac6e2867b04b21e3c17c856f2a56232479d4e9d98261a8c6004105989e2344601409da92a02740828d8910d6464c944866b0ce23a72944d2550a3a15bc12c95029d3b52540828d89232621ac460809d0cf615042b78259140f271c79d456faa5a3662283cb87174e304c9df8bfa83e30e4479d415f940e1ce2082c8e9013a5464082815f2512040c79d415f820a022c04688e911ea0274a8c9495292e1fdc038877b09d2163428e90330f2a0964a52815f1111041604e9519292a525c67a811103e204143fb80710ef613a48f18f2b08cf023c18d41f18f26540c40a801282231e444099504820b5464069806d11d223d404e94950f1e04141c883a904b204440479529016a05640ad856f11121f6c3e241058f1e034c03688e911ea5254a4b8cf510e20cf42028185242602d408290fd0146044417c9260820b1474846808f0b761a5c18d88890fb63caa04ed519142a07c408295050026254467685132a5a54a423387e70fee1f6c3f480d305a633e4a3b88cb11d202744348619067a061405a409d99f2034c6768acb0f1233d4438835f0a0e228c30d84071112027434c939710a63a729fac3e1112d3a7664c8c151e2a31bc5c4905f1d394e5e5ea8bcb17c62f845b692391791101e20383d68a0f02d430f815b0e41119e41f883d12024022082ca15292a525c67a808b020a0c6c9cb8337251236fc804850683e3546467a87930f2a1ffc40888150a264b740828cfd066e4a243fb846703e14a260a99288866f1c2c32d861e83e31dec2898a150f125254a4b8cf52012536447a81f1066e21c20f8c1050caa21a430a84ef00da07c40df815d2801119e0828789292a10a42338469037a06d443d88870c3e02d4313865b27124fd4a6d94e190a631baa6dc0b7077e214c6158c99182a3c4c61f8ba91712010c0e78b072917400ca35c06102494fd62848bcf17c62f8449b91bd116d4e5e082878f04b24fd43d551238ef620544099147292e12e426f84e3002e1e54027807104b224741c893df272e448c6e3810927eb06f46bf539781fa4e5a9f3d24118dd075607e81d5272f036409d524190a2310a908c5ff25d9448e76184df0cf5057e081815f1afe02d47c980d30b3201c2822c85118dd3ede738882b228d3b4642c8c42866f1df450a8221066e54644b995050026144c40a952d2ae525ce08289730c3d37ee384875c99ff092c67f493797aa1bac5e945cd8caa3b4405b86070d324d641f6d12314d9038632a80e10c0e18242cc84f1003612e47db810b03761872070c65507da1b949398ce7015e260407084b900da13c21f6cd511196195443883ad06be3d4c92083ed193231b45c38be1178a304c0e78437208a11f21f6cdfb1356299c4d78a291ea61954438835f075a35444659241126e2b4458e8b65182a31bc63d8c2b17122f1c5f183f10c96073c7c3900d0e7a1ce421a84330b9a1acc4a083ed126924de6a888cb0caa21c41d6825f1cea4c4c8e8914110a633447658a99165a2db45ea87d30d6624dc9084dfb9ea61954438835f075a02dc6fd91d11ea61954438835f075a02dc6fd8e75208a0caa920c0b713a226ac6fd8e75016e27444d58dfb065641148e8c853179541161f893149bf730545e38dfb19313b4682289d110a626ac5d58bcb1da22f227a9cd5111c61954438839b1ea640f2891c92b208b214c8734e1f87b6411470f50e797aa2eac5b68bcb16662f2286cc69920953e1699180709ee719548918ce69ea723d46a84e858c122604057801b19ce) (ReplayFast.packedGroup 6 0x4a943ba4d2199321bac62f4ac39f221baca6d432d813a38e4391886d119621c4313803f1f6e33d4561832d1862300461e8c2d0f122dd40e78739144a35546be95b9110a2fa2196cac3013a38e443688cb10e2189c01f8fb719ea3c6c6908c631886368c6d08df1065a19326f8c7891f6e0274631872310da232c01f888518ce3a0c6b695c09a4333d404e803f10e2555c43688cb0e462b0c3138d21182a31443c4865f171250b40afc1cf02bd348667a809d1f6e00fc4388e3910da232c3918ac31e36189c7598d1f1412289453387390e6a43e444a85811be24f949718f110f1240cc52993dd10a644b44e28d21172137c667a809d1f6e00fc4388e3910da232c3918ac31e36282453388950576189c68f8a25266a28144ce89f1110e40a43c4888529b6411434585611d061ec45828ab9181237c445b5045a80a3032814ca0914ce31149f8888518913ace67a809d1f6e00fc4388e3910da232c3918ac31e36189c8148c45208a221c2f8811309a602dc60c833d21fa0f647599288a08b4f945358a292b1243f4944502999ea02747db803f10e238e443688cb0e462b0c78d86270f12197c2f89029110e435c2698c0916fa411462a50d797fe2dcc60d9045839e400c39c80b7252e2892814d02909a62ffc5b99483275d40a66048b7d29064b8a78dc62718da304c63c8c4f0f12197c5c38c29039e1ce48148a26958738e4aab9247158643f4307809d1c721c8c43688cb2aae00fc7db8cf5208a214461f942d26423c6c5048a672b9e2242561d5571f6e411467a9557158600fcaab8e3910e2189c43688cb248e2adc39c81cf29192b5e9258e32956f027443688cb2aae00fc5128d551afa214463d872d97fa3a0c4428c8c8e47555c43886551e7654f443886552aae3edc9f38cf5013a3edc01f88712aae21b446591db14e219543918f3b1f72189c55b8c4518062e5c8408c1925120e0402181cf0f521cb255bccf52aae2adc561c85118292ade04e8fb7007e21c4aab886d1196476c53886550e463cec7dc862710a22ea46c38b8918560e040e78a9380861ce4396ca2712ba2d5c71d81248e4721c48ed95571f6e0274391872d10262054549801d002e2b5c32a8acf0bfa4d1c79d4a9394e2195456b9519156e1032396cad70caa29c439687930f22508c846851d0676023419f8887152617f434b472d8caa00743c887930972145c396871f15ae4dc42fe888702c61a5a396cad70caa022c12c93470bfa4dc2391c8710caa29c4391955b0b765562391c09d10e2476c43688cb1c72555c7db8cf5101229c48719371016e221c8fa403f9f6e027467a86990e5a24741c88d892aae38e4465872323b629c432a8ac315ae00fc046935d110e220c9a391f51de6435a8fac62726d631bc60a8ba918f6361c64c8b89185632341c081cf008647d48fe536b8caa3f344288c4318062e5c8408c4f18922fac1c087c9128d397e5c38ba718da304c72f8c28a68f4d1c7c98d7ea6bb1cb41c88723123a195471c95571f6e322c4288cd79f563262645cc43189e1a74620403f8e5a0e4404e872315862b5c48e865523b60434a5d835910260954a99803e958754f439647238e5a0e4471c95571f6e027467a87232a7a14244438391123a322c09483591afe2b0c12b81b508d5322e87e891d0cc60e4419f8a35159d2b0e48e866326ba14244438d8911960e4434c83591afe095c12a8f1f08d61a5ca5088830aae00fc25e87910ffe491c6458af719ae4fb2391cfb70e5a0e4471c8509110e555c48e809d19ea27149b587230c2e1c545618358a6d73edc34c872d072238e4284888719ea50044e2809d0d2e220c2dd943d06b20954957801b05a601bc9b5543d8722027494d953104aa06e489f529b959e02bc957472387221c8c78f913f1afe0954a17801b161d1cb67db809d19ea1cb41d38e71294e346c71c88cb2536532432a850922ca221c9a59597287a220c9f6543d94da24ac429943d18dd565e7db872d074e38e468d929b0caa4594a5395c4a5371cb4a538f3aa2cb4e3c5f0472d8d323edc3969165253623a46a88a572a9621fcacb529b8d321cb48b294a31e761a6439695bd2b861a7443883a9013a371477d904b01ae037c55d8eed21c62854a9895c7110e1c5494d55bd8e5a56de32a8f3aa32712e48c955978d3a4dba8b2c09d19ea38e48b288f50cd6565c20c8335114a338ca6c85930c15565e47a88ad0fde24643f680df0c16226c00e84f0a6df2f4c42c8c408e5b3edcacb872d272e21e49b7869b2b8d565e7db95c30e5b21fc43a8508896b280c2d242b39e764e5c8b2865f0c4e38e41af809d10f621e43c48fb719ea56dcade959726de073c15988d7163a2d945d48c7b18c2361c615942d008617c45028a0b141e267466589ef12c640d429a81250ba61cb42e780bd0d1612d40178cee85670accae3cc611fe3214c5e942b3839e3e5415986eb0e72289c50485f110a64c4c2698bcc85672b4458e8b6517522ff46c38c2b285a010c2f88a0b141e347c4c789ef12c624ac51290350ba63cf415981c51fe14e5e79d878900963edc04e8cf52712570c9cb85092946571c60a8c3f171219040e795cd1afa22445fe95cf910a3e42ae6cc3f14ce29ac5048a290be21cfca1685c91d31571e67a95c723a1348627c851317fe010c3d484d31a41571e3c495c72b97)) (q (ReplayFast.packedGroup 6 0x23d44808a2123fe287a01dc015002e004c52592a3073638cc0408cfd212a01044fb80c507aa293469f8015002e004c525908b1c66020467e9095007627ec695953f13bd0f5600a80170026292c4e1885107a9276e338914e938738cc0408cfd212a14cc02089f706ee00ec00b8015002621fc4408b4713b605a44e14041873a4a8a01dc017002a004c8bf803b13ee01041ce94b08083004c00a80170c4e2aec655403ba5a6004c00a80170c4e2aec5268041007618e431a89fb229e287a8f2d39723a30e9c19651798c12166477d50e39e3a528a675c1bb19d6043286bc1930dc1427648c80df09ad426661f86ad19312126a3b88490e31411607f80fb2a6200f2787c56f2a5a205478750298c3606eca824fad98562ec45ff872716e64d4c4438c1b0d361bac7094f1b818617ca776c3a3227e34f4773c25525350ace196803f07220aca759c3a91d5a40140d795349cbf213c62b4e438f2245e43ca4911a0aa36fc07f89109c7732c428c824f2a06259c84e95191e624264a694d6f9ade02347d88df18eba1d946d1c18d03d120062b088010f713686482867128f92cfe1d791da8b532d1443f8b648013002405492830d1a16a42b240cb8de21b9c0658be295873bec30484ed0dbd1cb687992208e471e4428c8dbf167e07ec13d953e8c9b0cb41d483a7072200fc7db809d19ea19343918c6318de2f545cd95bf11d23c745618a6714d6189c3728a33145221649448da11b4621f46a887a918ce32f477a47238c9a0cb41c887230dca2b0c5f188590e592b0e19683a707223edc67a88e91e3a20444648d11110249644a8808b0e321504a3b88498bc601bc18d472d90921c8c372864d11160cb41d3839106be00fc04e8cf5272e305463d8ba918a2073c7708ce7185603ac325804302461cb44ad47238c9a0cb4829803f013a33d439188491586305463d8c51039e37c4512872d9aaa35f43964df18e721cec32585c91d3230aa561ccf5013a3edc01f832d07521c8c4248ac310fa22047884ac39e3a189c4748a6714d6282451487392512073c69f8d5118122ffc73b8c009093193419683a9007e02745c48b7d16ee21244748f1d14ce34fc6a8862714122dcc73b8b748e470cb41d483910e462ade42c8b6c90930cb41d4864d171202745be803f1d0621f45c04723865a0e4467a94450c6a19341968391007e073c39c8a251aaa35f442c884917c519361968391115e193479d469580d61b7a326c32d074e0e4444588af272e193482983a91f6e3a6477085131a1a3bb42ec81bb258a1a54390464d865a0e447db95bb19ea027401f832d0722193444383a91f6e2214ae58853179624dc5e68fad039e192ca3a464d865a0e441d4835f1f6e33d432695bb156e1c8c58f4ab7807e027467a88831e211c8e536892b2b9622bc7ca8b4323a11936196839119ea0ea41af803f1f6e56ecae587230c9619343758c0524722fb2391cbff24722f9a326c64d14d628a439c8853039e2f2a326c88b112a214c8964507915e3cea196c03f1f6e027467a887110da555c71c862711961c8c1968ac30c9a141c7dc8d210f12197c0268ab70dd62de46028eb317d92ade60a8b8917fa073cae68d7c8a0f33d404e8fb7007e21c4aab8e390e462b0c326886d11962adc3c4865f009a390c44185071f22305463d8c99171230aca168bfd27ea299c5198a090eea38ec8264507956e33d401f95571c7221b44658723013a2b0c7db88710c9a1e2432f804d1c863b9c6098c79170e30a48919311039e397c78d8a0f1be224ac2834f1b8c4e39da6f8ca0f1256214c23f8df117c1397e31383d9067a02dc2fc8a0f12c6214c72f89c517c10f761ef83dc9dcf38e45618ab7110633d401f955710da232c391809d1f6e21c432687890cbe013472186271e22299c5048ee7181239dc5ff4ee7813a38e43918cf5007e21b44658ac3156e220c7888a671412555c7db88710c9a1e2432f804d1c86189c7738be71cee2fc2773ce39158633d404e8fb7007e21c4aab87230c9a21b44658ab70f12197c0268e430c4e35f45338a091d662df473b8b729d67027471c872310da232c01f8d7d14da24ac5338a0907c210c467a955715863edc438864d0f12197c0268e430c4e073c5ad8e3508fe0c047598bd71cee2f32759cdd9172639dc5ce4e43980230fc61e8be92b922dd46be843107c248e40e78a6d070224ac5ca847f1be3093c7734ab799ea02747db803f10e2555c71c8723065a2b0c3268ab7273a30fa55bd557158638e47db832d1c8633d404e803f10e21c8c326886d11962adc87e93210de2562255bce392aae3edc1968e4319ea027401f88710e462b0c326886d119619ec6f886f1182a2ff46be8a6714122ada6f8cfb710e21c8c71c9557065a390c67a809d007e2b0c326886d119631446018beb16ee48e41b5838117a254f45cb4ab799ea02747db803f10e2555c71c8723065a2b0c32686e510da232c31386f1165617cc60a8b89098202dc0e7885917c62adc19f9401067a1cfc87682cd242617244e2869723ca545c44185708c9b21b44658c6f18da1934533924114121e2432f95c095870cb4391886d119638e4aab8871007e3edc04e88871f72183c3c4865f110a2b0c6f88c6c9587189c5618d211122299c5198a091d661bac6b5942d0be13ace6178c1b18aa2de482684d3016e) (ReplayFast.packedGroup 6 0x1df447a8d0919ea537475f8cf9237620547d8880e91ef1f9c3be92a311ea46ec67c8fb71c720ecc407825504560b3416388ad11ee2112386c70d298d5426805886d07664124721953f0a2e478aa7ac4b91c85179e122850d0bce16e43c854cf8cc630b2a63c70f003d52ee4bc89be9b93147492a8dc8a96b17040dd801ea96327141cd8e8688ef0e6423b5083803a10327d5c66719ed0dfe88e890112063054a6785e9073621c46b586550c4e0454938804d11960dfc7d591332b653eae63781cf19320fc49388c2b21061acc3588faaa10731bc44a8a6714d626ac514873929623ee27d5cc6f039e32641f88b65163a2b447d594b1135e36bc4d58a29139e299c3778f8709060b6c4438bfd20863b7c4a09083126952c61018cf11e290dfe1bf836506ee325c5f18c1512064472a55c66b21d1203ea818795081a478ca7a480d901a203c00f54a1a95621aa6bcc0191cd635e42e18826a91b06bc0d6835c922f19c448644cb922e132c663548398a6233c6304f83903a3e0aa3ac4a11a7e29ea8e5c3f1239551b628d916924e55116046808f08d550f634d8c60954b50f461f866b154950f62f495ad0736047ca19c65f1e75508e19690fd1b263d2c12791ad0372088c23591f905fa54243cb540590d2047a9f8ca27144a28246aa94a513ae45aa9f5cc251e0631d27d6d2ff09324fac7d6449996fa126460453eb9782134c5c18c0f22ef03140e791770bf14f9e2f980c5234e2dea9f2d15917814f7e362802c81ab035404253c3a3624682993c39121ee022c0dc9432a62f4f7c0f550cd816e0cd486685f2a2171a748858f50a5af241c9f5509f9106427c3e252bb88ae115400f525f89124b5a18fc31f011652d215fc4eb24bd085e10b82bf264d447e28684dd0a95207e00f82530546207c17f50578a32354e30e87070c731884814861c8c6f18dc6268b850c72309a162d3210c4e0b1459b949700e243a49ce8b0a858b4c8431390e916164e7495c82290efe4aec5c28627264243a4613911f27ca2c2c9ce92b9045201bc27293af27860b1416582d120ae035c98b80851a6a080412a82490776042c4798d52a7cb189c99090e916164e7495c82290fc61df295cd14325714f760d6875ea5774c8431390e9161618dc9ce93af0fc64f0c06b93170e1234d430e84cf0a36088495d877f00de18042f2875f0eba06b447981e8a787181c918922ca75f1df43bd822909da01c29cec0df0d9e181a98bc627264243a45859317010a0884a32877f09da3e8c3c887930a3609541248253003e17941dd870b251a077c300875e9f473e8c9c888270b86187298bc01d09ca3e1231fc63f262d4c8631393210c5a4e5e30e862103764daa9b8c2cf04594dae8b49504a6bb21445bb53218c5a144c13ec27d170a30ec3228c26a5c71bac618519f98f6318c3758c549cc3400c3518e60a3370924100444b8896007a7c2c4cf0f224feca864ef78c4a187c2898680811306f477b4087873e02242cd85910b3a467c043887508260cec10c8085097e145c2678f851e751fd647c8d44810f02242cd859d233e32b41cf808704920864100849d0f861fd224ec319050d021e04380890b3632b42c8839f010a127c25f92e30a2e037419c804d1f0a12748cd87f510fa405a24ec39f093a35127c2ca9b1e95021e1cf833d0676035c10c8f85010b02140434f85873e0cec10c833d01ae457c044859b195a16742c8849f097e180c0268517099e56bc00f8f850fea21f49909347aa7a3cea990c0890b3632b41cf915f0b22127c2ce8603067a035c19d8219097e133c02695af0a2e007c7c287f5262321f48814f85873e0cb49e1867e81130e7c7d792811f09021e0448087003d4b8e1cf833d25c2017c2cd860aa5a7427c81947dd901201bc3ee883f0b1622143e282a5854a449a965c24f224d4b1610883631d22341c8e352a586c63a32951c67519ed4a5e61d86a318b94a0e40a8813003d494e3b187610bc219f2661ccc30c494946328861ca4432ddc5cb8c19185a2a04622521391da34228fecc5b18962f045c18c69192218d437381cf23eb1a7475b51d98e361c742899561003d474e1c79004a2ff4c1c43a88d2a29f37ec69a87090d9e04248ec509581be01c207dca150c3a187c07d80ff2a62133a845c8ef0e1223226d1c5e10e12422c6fd87650116368a845c5e11102196438484650c3e1d940d6801ea04f1f9c8a34fb183f60962782c0dd0cd243d2006d15b03a216640064e89982a21fc60245ef88c2118c2f7801e83df012480881011d1206c40f74cd392ce38ec1278cb119a606e41ac4e338e3a1c6c00f4e2190a2300a6c2c3ab1b0934ae42a8bd09957196c79d4b478cb6474a55dc64509a63882526c463003d288619083db06522884a368ca8949730145cc8fbb18a92886a3c8c3291ef23dca904a1f8b36180a4fdc4d316e527de1c8833c93bf10a445b49c38caa144c770893f9f62531a381c1cf0c961cfa299c57d0be10f56223835c857f0afc14440818d36409a01dc81128ed007e009917e802f0c647a140158296070c21786fb01e2563c49f4013802a004c00b801f00763c1404095370e05020601d9252808319ac772403ba25e004c00a80170076010452692cb0026005400b803b24a2010632a8aba807701044fb85331c66020467e9095002e00540098a4b0076))) (q (q (ReplayFast.packedGroup 6 0x4cac5b8955516d54cae995837b06ee2e42995cbaf07022e2a971cc0116e22ffc32285bca4af147c2da808d1be148f66008c07203e2dc2913cc13170e2f845e28c6d187a502c5fd45bd98022dc45d785bd180933a634d93ea863f50f461f4281863e0a0400a831f223a238c67450e7816e500a7b6c01525853b56a139457175d398e00a8c3899bb005463449859a7e238c55247ab8492261218fc87b2a2a53245a38f53002a0c7c3ca87912a1632c466e90c1009a21dc71c923d0c4a398c04287ab253a489a731ce63011a21d4a86431f9daa146c3c994c90a26013400a831f07363d4c28c8ce1044e2d1c43b8c391eda12845bd8c0717de530c5ea95811772319c06289a7135e0f6c68e8d2d07920f2c149829729c230745808b49156a21fc4718c5327ce17d435084c501d13db600a8f53168e5324289851919c2080c1138ed50a361e4c026831f06be0e6c61c925721ce50247b68e9117813db65b68b6b1eda2dba92bc0151ea62d1ca6485130a32338410182271daa146c3c9804d063e0d7c61c92ff178221fc62d80811705439e00a8bf7002a30e443a8daf139e3e549e2885321cd3b562898f530a32338411394c9168e0054127827b10da482c46588e310f63b5291ec6432721454e6098c01180e4e24abe504f8ac2495a7dfcb6f0c962fba72ec95d0245391642a8c409c4351fc5de4e01909e2f8a55dcabb16d137be7df868a961f0d5c1aa8b0f0032096a69cc6d1047d260e7c48982924719d449148f59c423052283d2e3185d0a0643a8b1683e32eac5c68bcf16da2a045e641039bde2f4a00ac8f510d6040c32a8015223a141c140401590ea23d443581030caa21b40f880148a0339745da401591ea21ac081865510ea21b4ab68014850321d4a93401591ea21ac081866f0cce19ac32a8627050221ec43a8fcd002a21445f58c4316ee2ed46018dab172d005643b887b10ea48f46158ad1163a2d945e38c6f18a232345fe8b89182a2ea43d480150086073c7dd8ddf042226b44d787cb131e27bc6d38e450a020c0c47bc54f1971040e47a886b10da21d408186632b35040e47a886d10ea040c1c88e7111ed349642b8c56820723d44358d390cb63804313886d10f621e443a82811a4a4d4c0818397209d37be62a8c1b17322edc5bc92c5185d040e0818ffd1bde314c60d8b99176e1ccc5bc4ffd976630046188b9517d22dd46d5cfbb1b562cca6f7cdef173630745bd8a81177137be1d983452a223ff4375869b0f52134c2f88d291a3e0844512932b16d53496435862710da0d7c6b9911d1f2a37bc5e38bfd182a0f6c6924d399c0223d4436835f10ea0a04a1095b9178e31445c48c3f285a543c8a98d731a723052adcc8f510ea5624a108e01050256b64289221a4422ed2a10ce0111ea21ac33d886d10ea0e447db8b169c0323d4435886d10ea197ca1083911ce20acc7009526a84323d48dd886b0cbe21b41af887910ea0a04adc9421247a2f1c63d8c6f17122ea4ad68c3eab7321ac32f9588a8430d7ca1055afa2b22ddaa10c8af1f9a39cc45794211fa221441088c41188602045bb55ad842202029a9c2810cb621d49c94ffd982e3ff446b9352ab370e7479d54c196e22ebc5408c00a8f730142188bec950726ac541504797722eb4a608bae816b02d40424def90a62f2c5ea8bc911ae411a692cbc718de30fca16947b1a4a37ba873d0e717c5565e42c8bb4ab1f2f24acd8be8ab13447479d556d872e3ceaaacc81114b5548622b84a88933384c5bf410398c6467c6198c0911ae126201ec103007954465c88b8b171e2da45ca843111ae4312a19c65f0c1e2ee45cd8c1d1b5a301c6ef8beea09f413c429950ea09f2eac5eb8b8d17aa413c5e68733179d23de1598b168bf70e9c19e4547aada19ea140c8f510d623dc2a387e70efa0b1c3bd88f510ea5484436828104560bc400e8397092a22b42fd94331b9523de2a387e70efa0b1c3bd88f50cce2aac456952110da0a0424a822b29b200744da45478fce23d441e8547102a2064435951119f210022a3c7e711ea3dec41e884510ee1dec43a952110d620a42a395110cce1d4447b553785f60bb441e42f1aa220bc43be532b97722ebc9958e92a183197c28990c10b8a18e2242c65f1a7e144c48688bf10e2188c242929d01fe0eca77cc085003e028c26f93fa99d7079c48384ac8e97022c77c474588a60d543a2870d1192406c40b8ced04b6077c0fd84ab1da61b8c41a86cb0ec51d1622983c30622350c22190a5094a1c243a7874b03161d149858ceb0fee4dc48d652938622115425552499aaa26ec44a868d07b248260a383d697432e843e48b9c90cf079c6e7929288870c44433402180424824221833093f727ec5ba4e418d9a39028c4c8ff11593f065da8fc10de221fc5e34e39874e089c8a3828f059638e2849c87110da196c48640d981b2424a71cc227231124fe49f861c9b8b00749244ac789c601c247bcdc511ea21b443587e70ef61df443d88ad1e422b1c27788f7097209ec3ca4dc591ea21b443587e70ef6342471c8d73294254446e284951b9622b2178c2f12a6b0b1c18d5521a04e1f9c67a88f510d6525c523951105e20c6aa8cc31b107d545e31f91d31935291e47d8aab29b222b42ef8ce28fb3291c3ec40d381a602123f9c7f32b39531e6eb94d8931314ec4c44e398fce) (ReplayFast.packedGroup 6 0x213c63f8851189614640bc8c3910a62f740968047191e196c30c8c691e6235fc5e08fad2a7e5492279cc93109e31fc4288c4b0a3205e44298bdd025a011c64784c109e638ec67082030f3618647988d7f2a7d1e6e0bc8c39025a30943228c9310a62f740238c8f10e224741af8bc1018a29fc74844cf84220dec80a898b04e50986267861b1e6105e664988511896213c63f8047191e19544298bdd04c2041c3108ce70b8221c41cd8ba3025a30941ce8b8300860e5c607835f123a2f04435848502f21c2c4b98c69121a02dc32581cf10f61e6c0924485837a2542130cc9310a2312c0238c8f0caa214c5ee884f18fe51b431c84cf04aa1e4c2428ce704c23cc2242cc93109e31fc4298bdd10a2312c0238c8f0caa51b431c84cf04aa1e4c28c8871073a24744c0839b174604b46128b8300860e5c607835f178221ac07581090c363b647d18485043e1e84634890d0c96073c43d81230f372fdc4ae89d116651216278806f046504b609692bf192504b60238c8f025a31fc42a885718962f7432f879b090a24745e0479b808e323c0968c7f10aa312c6a78047191e1e6c4cc52b58d3a275a672c88126a9275e1f88f0d13873644545479b98d221fc62d8047191e238c648869d11da303c465812d18fe2154625885717ba197c9378ba3123a21c45e0835f07e23c347078a67016e26ac3048a8b09d631d2096c8af0a4a011c647812d1386197c3cd8d3f1a9e261468d88cb18d232445e08ce5090a43a480049c3825a011c6479207181e111485c935d24e2447433889d6825b011c64792b50cd629c46a6935d138604b468652b5808e323c43f8c5b18724bc485c9213181e4d7433b867118d21a6c4eb8d89110250d24ebcc4b10fe316c63486e718721a6c5c181cf0c4e011c64788cb11c621a48fe87391922289c5128a091aaa400c4eb92b4a6bb011c64790b92426303c43f886b1a9a21c448e88cb11c60e748fe52f1808e0fb464744858642011c6478c3925e2238c47688eb1922303c63491ff17064d7422284851b7d4d760238c8f18fe215c0318bdca5e3011c69f8c8ea57f011c647884f10a231fc1f68c4a9bcf1a6c26987a91bcd3eb6a6492bf064230e46498727170603147d6920b19223f74597935d009a500462d802d110e160c9788a671c1e26ac1b294af17ba44ce1019132a8030c848ac8a0914ce4bc4427885318fe00ac5ee535da57e3a5a7d6cc39170619041908c930e4e303c79991ff110e324462d82811d2e3eb295fc39b207933966128b5916222b1412f832110fe316c34e8f5114ce29a45368a091356290c49592bf190e4d741af83b1075a0e6c5c18c0f17ba554c8ac81cf07e238d413180c1187209bc24182031c5210d4219830721b6413c4d08c75132a082c67287bca6bb21fc62d8c251ea2299c504935d10e14afe43f8c5b184a3d445338a0926ba21c443f87270642222c1d883ad0736303c5ee91fd0f364afa9aec6770cd62e0c8ac8c38a5c303748be52c18caa346a8e2c87f1925420e0b1887910fe37e4423866b0cce013465791d11ce20e9c486903d092737642498f4a8583420c1604caf82c637e4423866b009a195465790830a8a5382860d2830f2d3e16a7b823100de4db22a2c39b0a8932be4238163049e32ba76aced516da2eac1bb8bca9cff0a341459083062a08c2657c65529c1032e5ea80cb17a1226e60a8bc71f223302423c8710736211c1f694e0908f058c42388710736346c6fc887f01c21bfc35c8f66908f21fc07148278cc603fc8e2448b8cea21c20b1c0af2992058a1f6d0c11b7d058e016887f1e7602bc1d889c4815f058ca6e887f110e00b4057848b2a7a058c43c8cf927123d6ca1d83ed27d9151689985451bb1122e057802d10fe122c0268f3b0736093c8998dd9210615161638230891721fc43c848b119646ec9c4448b90f202bc245816310fe221c2a287498ce233da2b4c79304fe210a2a2d43b26ba3f444288c43180647fc5da448b90fe0d2c3388f5a82c700b4a9e95a281c749bc79d40af805a21fc8e88d1b074e02bc2b480e322d2569ca86867b0a8a1434423808481c702bc071887910fe00b48e88e710ad224341d381630d2e4b043a4801d138a4b842cc8f851e75038e01691d110fe209c245806d01c61d220b1c0af28aa058c3a4ccaf0109058e057802d074e474443f8887003a27140b1808d1e76133ca864569874e00b468d8e7123a2221c43c87490ce21d4c482804d108e021424594010d2d122e43f8569104d02be1d3802d1a3639c48e8887f110e21e400d80af0e9219c43a989050cb6500434b85bb0a3a5432057c02d23a221fc649802d1cfe0064245889b015e364c8e88f8e891721e443f802d23a239c4486848b1e9640f273fc3a7005a346c73891d110fe21e403782231cfe4a04164890d051e19c40264a89895a12940d78a88a9c321fc79d547f802a324a952cbb918c630749528bd483e3214c0f88bd6995f0e9c6574827904e556c16954078a321e42413c5bf104e501c045953aa8af063c1668339083947ae05b91eaa87b31a443588e929c13eb634d86eb1f59509e7179421a3623b2aa05cd211c2550266378c3f18c202045c453eb97d22dbc5f38b8f15022fc24fdd4cd203e17c44fd8b7ca7cf316c6128b8317822fdc32281689993174c3528cc912b54f163228c24a6a7)) (q (ReplayFast.packedGroup 6 0x12929f6c4d322a907be1cc866103dd446e237957322364d5600a8bf689971dc43b7820b09951f8e3f193aea53b036c573877b09da13948bbd17700e148e63be93af0452037c30386d70d8222228cdc21b233525ee76f897b2765137e26f849ea397077c3b151938a2619646a95177aad603424e5c08d13963ae2870c03d2033054c05a4e31a8d617ca70fc0430c96299c5358a0912ba046c51490030be2071405b80bd098a0cfc11c8e668b8f00942e340e782f2039a664c0c319912d5e9389422944311bc5104afbab162fca553c88b27d92a5e3209176950f23748704a55919e48e24c1c5e928e922ee1b08e1e870b00748c942b386ee472a0b2c87f069505768e882b281af21fc1c2408581ae02120acc1590109054e0a98084820f057404240e5820e0212066c0cd010903460688084819f033c04240b181620212052c0a50109006e00d816480330064072461b80320592085c0190215043600c810c8aa32094543887f14aa1c2438e871b0c864c5c041898324c60bb431d835715f6012c10186170c36021443a88bb110236cc2559517152e137c2a84a97a60e2d5a52ac82510fe2a5c4c18aa704063be41ab8109003e33b49318881119221d4465901914aa38c447888ef11d22d5e2848047182232045d28bf9170a309c64a8c6b1afa073c1c087a300862d5c5334e31904a29540238e3094ab09f452a84a09c6320945c18875192238c443f929714aa38ba718ce311196323c5d18c2514aa23b40218c6926aa303c53381cf07022d5a80cca971df22bec43e8825150e021443f8e970a16137c25f8573293a272277cc46301052a9e8d686e306ae118c9674983844e092c8d6898306ad2a5e4128a87011a023c54b850f20323be4553822704b52a5e047808d104a2a1c54b8107235a0214113851504b64a743c850d796ea2de48b58b869d3b3a746024a97904a0134047808d150e0d5c1e1861f0c4a4b3c22e85b521ee089ca01833b20c2435ca538a96a1af089c19d83d9280602dc313887f0d0221d487690d70ec6232c0238c5d187632548d8916a904b474c0808d7b08c611844128643259e519412d95870109542e28786610c4550a634d9428aa13036c36784eb0c1953b606293c2a967317c63686e7189d50ee0898b82894353342508c30a86b044c8fe540182260eca7d9cfb30c394fee6368c13039e2e1a9cbc8ed1a2947f68e691fd181d4e4606d866f02794d8632d8a5aa6bb10ac9014b07960e2dc45c8836f17954cc664892f198d22fdc5c18c0f2662480c62d420184420802977cc3d185e2fa45ba8c01240630c295fc75f10d21d8a957d09918dd4a3e356901ea4ff21fc3ed84f29f7f3efc5f3517195f64874042415b82b602128abd4651f47034c19e4a918cb22a42708c60f0e4e1b9c7d18e109fef021c8a34113822631fc7fb866326c13fde0898c7f10ae37f45ee40e782020e74027927f1d66039a7d6c0db0d8a181a7d1c87f18b53cce06e92ee998b04047b94ac38296250a2e3c68d0d1605bc2598cc48227044c27945279f9621ac8d390490cde2304a848ff7101d044e08985268a8f19bc43741139f9622040894527958642e2089c87f18b6238c64888eb18d21a745618c4b0dce23b460788cb17ee3ccc313867710d219bc6128c391afa299c5358a09125a28a42f881130e72149c05b81c12172184c2e380eb0a8d3cce5618871073a42e276cc87509e52b0e279866315863896471886a9587198c43594c90f122f040bc8bdd19220fb4279887f18b623b4607836111d631a434e88cb07e2370c10194ed016e198c5d1821118ea26043be8ce1158621f4a4d4dc39b860ca24e5c5190c71260600e85191c8525ce101879b93963b2a279c047191e0226649884f10a2214c63f8c4b17ba02240bcc39d0cc6404465a817904c32bec13041798cc632d428d9011037a52ca044c1791926214c5ee88511896213c63f8047191e13cc04487a10f36042422d83371e651e6e4a8950322d21e6a3d0c1f908a21e82044cc9310a62f74279808908a22144625884f18fe07e43d0c79526d61e6e1a992ce8113324c4278c7f10a62f74279879b0112095c17e87928f37324c4298bdd10a2312c0238c8f0cb62472044cc93109e31fc4298bdd10a2312c0238c8f2a7a2e8c5c18c0f070204b4612804309e605e461c864518d2073c3cd846b021233f412a80890a324bb46c480b7121a049443c895b251e316a3cdcc9310a62f740238c8f072221ec486886c89e705e461c812d184a2e0c3228c9310a62f744288c4b109e31fc0238c8f09e61e6c32d8c690f420e44a9e8d7f227e2bec8d69261174603ac0848255010a0c74021801f262e4abc3c8822927f6362426084e300e225cc6078e250702073c19e8123016e455c4ad49738822128a3d0cc9310a2312c0238c8f0f36196c63484f302f230e40968c25170619144298bdd109e31fc5e08973018a3eb43c88ba31cd61e54021837b2016095c26085f5141e258c1a481211ae2433c07581cf0c4a303c9c8839714de21dc2c1479b89e6324c4288c4b109e4e5c63f44f39926214c5ee8047191e1e6c48e879b170613cc0bc8c3919262f0406287a112e7011c6478c93025a2f040bc8c3910a62f744278c7f2a7a54923d0cbc110a62f740238c8f10e221ac3bd835f072e232c3e3889d181e45c4648479b9926) (ReplayFast.packedGroup 6 0x53a5b7c59909e12a766dd835491ef197465a47f383ce241c6c245e7818a509a2bec39b19a5159603187f3072248ac0f09465009601b420d85e71f45153e0048bf68843197c69f8513120a24fc02583fb875a21c2004c00907f62f9467b8f1d0a9e2ff45b78853001237f45e443fb9dca0026004865f0cee2dbc338854f11ee2f92004c00908422f9c2b286750cc62fac2be8bf114a6149c47483fa94a7240ca50457d97de00545fd842117d2134c5958a0914ce15f42e8c3af19e515f65f7801517f615f40048be50ba219349ac4565802a2fec2108be90afa00245b7804d0aca3edc32d8bad17d6452c507834914a64fac7ae8be526760acc899958e94a700242b28fb7175a15f45b7842117d2196c5f5914b1412299c5078349002a2fec5298be526760acc44c82032a5d294e2b2865b11ef44bc79b456596de2f9c313801517f600242108bef0cf6153c5f28cf512062eb42b288cf17fa2044a6e93eb10da1c8e39187928acb153c5f288f714ce10845f4800919ea2eb4062890317de00545fd93c90f8e294c5058a0f19960d242b28bf123d22fd4404912b238e2e3a2b2ccf5175a10845f4912f0aca1df2529c42117d215f42fc904d09821dec5f848f788422fa467a8bad018a15f450489ab0bf241342608bf1225e1dfc2b2ccaf1791153e5f7801517f610845f480090ba219348ff8bac884315f454e8b3115d2294c5d68e6916de3f1c5f2837708422e3c5fb801517f64cec7d58bef0ba2073c9ad8a6714d629b44ae8a29125638b47c383030aca189c335873f0e722f9c2e7854f124d15967e38be508422e3c7348b6f14a62eb41bb8bf71f562fbc2e8801517f64cec2be935b14da24ac71683031f0e29ac5148a6712ba073c0258565153a2cc45748f1d17fa10ec7278be71f7e1c0c72a85cf11ed393e43584eb1a83363441b855488434d547e38be51cd22dbc5298bad0afa2fec99d8d4117de17440e7935b14d629b4514892b1f0e2fdc72786270caa1ce45f586f10dce1082727d26f1e3a3e522b2cd411f8e294c9aa8bfb2676393c5d68e6916de2f942be800917de17449ad8a6d12563e1c2b292711f2a49ac5fb456597f615945f84e4f94a6393c7348bad16de3f1c5f2837720d60d249aa8bfb26760ca2835ca6d26aa3f1c5f28a53175a15f45fd8ad526b62fdc5fe8bef0cce3c7267dc66719f53f1e5fb8903225e354479b4e699cd23d9e1ce91da9d77370c10190da9cd32f24337885317fa3c745fb4a538012294c73483a317ca00245f785d117ee00543268bfa9cd300241968bf69bff0e441aa8cfd0372425a6cfc39104aa0d5467e8bed837204322bec57d17d22fb46a0c66719ee2fda5f6cd4117922fbc5fb801517f61a745f6887f2b2135065f78bf7002a2fec34e8bed001200fc2be8be90d32350432a81791ece1c5491192831cc935065fb8bef002a2fec34e8bed10fe2ff44288bea97e707ec115457d8bd215f4393935526952c7e75d8a3894a73edc5fb49c181de02f4030c5f500c204822becbef001215f45f5865b1a9e2d1c82b8bfd17f61a8c5f686ff1b3e548c58f800901ca0424a988bf68afb15f43518bed10fe0fee4288bfc8013294c5fb800900c651a458b4009938200b45f68be9002a2fec3518a5307f62dbc5f98bef0c8235048978be50ba2384c0048bac9a83294c79b865f1e3a3e645fe4bf38e92294e5f98d4117ca294c88d85d117fa2fbc6a7924c94a7294c5fb40e78cc6039a6f2d0e70be5294e97d8d4117ca27040168bed17d200545fd86a314a62fbc4808cf928ba36245f58b6f175a452c6b68eca94a74bec5f98de514a636226f2cbe713822fa431e8727005a2fb400a8bfb25f635045f28bf3175a509c0628b6f10aa0e740028bea9a832fcc5fb912f20d532be10194de93832fdc5f989c117e63c748804a5391d244024f1c8e92239270632a924c8ba323742be45cd8caa532468d94dd1daa33e42e645a38dca339a2bed35517f515965fb8be714ce011c5fc8a090e4e1da42be8bed0d3a15947818fbf1bf22fa22bec87f195e2ff49658b1e8acb299c0238bf914d628a4504869d1e062fa46fc8b6f039e1ce437386eb17d62ff44748d5089b3079c1ca84aa89ab18ac6f244cd849e0d72210d5ab17f905ee32f8d1b009634fc74c8513127e1d3473440098bd200545fd864d005a2fb4393801517f614945f7869d153a2cc40bd864d17e600245028d1f141226745128a671e5a1a2c39a8895112215ec2d182bb21dd05ee4658d3f1b123cda004c01517f62fbc34e85f10a4a00240bd8a6114d62674514868b0e6a15f425985a309b2278c2e8417b97e22fec5f7869d2365002600a8bfb17de1a742f890030bd22a74598817b1f8e13345f284d51d0637fc8b1893512ca108400489bb144a294ca34910080131a343458009029e01e42b244d597d21a8c5338a6114d628244ce8a29200617c426984d517ce0fec346868b015205bc6a08bef28521cd40a785a31381350690f924c87f70fec5f7921f0ce22fac78e86f917f90fee37586e717fa35045f5417b97d219340168bed0d46240c0bd8a67141217c42698be724ee342479b417b88de1a8c1908a9d166222544488e830fa62fd41fd817b02e217cc502899d0d1a21f45fe86f90dd62fac8cb8bee9a070c644788453078651ac68181ad258d51ae22994238726)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c0948b1b111613d4286919e93b7276c8d6804a89eb2a6c6ce84f4a367041c1eb51ad92023f7a6cec0631553222c65744f59536222c27a8caf1f8e04a46e78b1b2002121c057854f11162144446c8811f2113d68b1804b16361f1c44585e11b3a011cab28aa90ce224047d5801f0aaa06c444684f49b3b2c6c8b1804b111632bc2f0867112023eac2aa8d9d0eb9467e3c8917d9022392a7e3cb1b0a2639ac8be81091f8d45f644585130c42197c657516391161f1c58d8543073632ba2a1c24f24963cfc6ad81b9003e4a0c17794912ac2150c41f4241809a0902506c129141a4fba899c8f12755446e22991d31a05382638a8711003d190e44580af195d085641e8f7b105102be58d821526e6240c44580af0a8e0c843938e091702458c43f864329b6446c89981291536354432581691845458e057821526e638245c08b1b1206222c2a383e71f22233c42881291aa2308c35695929c132c6c481888b206204a47258c73875e483a10ac88b015e151c5d083e70e4e2c6c46e917d29b61a7402c8dc314ce298401382b9042208144d5899d18e62c145a687cf235a458c61182150ac61a2c7eb8e09233d458e8d68b1b0cde3c748b151ad8e4e02bc445917d29b62e841f3854711ba1a746e1821100b2299c4d591ad06422e04510864322c546b6237888b0a8e0c8458d83bf2a8a2b6ca0c8a2111d2446c6a88128a2fb222c43f8f9110a2214c094951f22c645f28d5cc710f9231f28bec46f0e4e308c06b91ff02f22e028b1c88b1f2202bc429951f10a204a42a383e70caa21c41ce8b81166629544e8869913563d5c77d40af9636222c1df917d1f22233c4288129015e4dcc8b194db02c6431e32a926f0b9902be445917d1f22214409488cf16361f1c18c8903216640c44228d510c4e172461180af0d5a536c37590c6a2fb2c6c8be94dd26e545f6445887f29b62c6c8b1812910b2278ca8f5163a992458c1bb8b80a2c72c6c44583bf22c62a6ca648b810c9605a46118d510caa3c7443888cb1f220e6c2e651638d3a0f9c1df865f22664dcc46e8e0f22c6308c0628d8b1701458e58d888b24d649c42e68f90a2672c6ca3980411702308c3208168a23753f4506c7c910aa31f2321cb1b11d2373c445887f29b61a7424383e70a8e1f1c408883b107a1e443c982ed0b6a007c3218129141a2164611951f24d642a689788488c8720446e08643208a2122800c391065936b6800888b18e236b477ec8572a3d36b66d6888b0bd63bf4a8f4dad9846222c01694db0d462b6c5c08c710e4e2c6c1cb806715364e1442a8c451b5a465c85984870a8e2e840628169008617cc0048a0f14de258c8545101818a38c2877c8590251439e4298f9095b731c408a888b10ae213c56d8f91163623a4638886f0cc6413642a81289f7f241c94192191f7d40068008b1b120e3f5467d8b81209a46ec54d504d98462c6c7db84870a4a3d74826800911023f32835c39714dd41364458547025218bc0b494db10fe3f32822c457203540064458d4b195d3f1e941940701c93efe941801f062220f27d8c5191f47146c084953101c93dd61cc92249e6f188478cc61d01fe4daa777c5190a364112734d283107d373e6e78c629c9f1f443e494e29c9721447c84e2daaee23646e7c7c918cd151e0868cae870719cc6e7412998921f24622410d8a8e0e0c086835f2002240c196903114b6240c1969235284a3f849588beb1c5a392c0948ddd1112114c89f4e4b97d60f0c4444e2da82a4e822a3c54717420e0c1af9001090e0df46799564984730dc3e48c329537308c3e48c1e8a8f0e0c086835f200231e45d38a9b178a4c341be956528e6240c0278c290a8e1ea461e912319de28dc6969031187a0d7c627862b0be217d405b848f0a12214443f8c9895370e0c086835f20022a6c6574dfd889e114400f4a9b92060cb46fe8c82870704341af900115362e9c609838306d20dd4ab2951f178a0cb48618c83009e37f44808eb3283537f674f941a953704341af900117422a6c604838306d20dd4ab2951f090e0cb48618c71009e37f474f8eee9bfb31c480089011d663bba54dcba1021a0d7c80087c9181a0e0c1b483752aca547c243832d2186013c54d453981ba19bc7f08539120245f254dc7c918fa40041c388e912023e4475991aa870f3a7cab7410d821a2e845c0838126e604345d08b81070e559480085d786be33ca243d4d5177504366fe951f06be40043e38ba7170e0dec1c08387178a304cab2832d120636cc7168453153611442238e4b021a395c0978ed30dc6121c2eb85fd0bfe3dd42cf410d845a479c67e810d0caa00b44444e4b92060cb4037840f062e3b4c725821d262e43dc2f5929a9c5b2e1c5d38381182640041c3956512060dec5e2835f1c5a103c78c4e2d9bfa547c5d38b87070e55941bd8bc51afe44fc80083811826240c6d9835f065a320c8f391ad0caa506a6fecdfd174e0dbc5c34dfd97420dbc5c0cb810f922df26fbc9072502129c25281e5062e01c26f9c70d119132be023956497f703ac9684bf78bb220ea5fac8110efa23c45f8c7932a6e3ec25f5c3fd05d60e2c2238a6f06aa2fac1eb82f303fe337c53e4beb97d606cc30d4beb816606cc00d4be991e637ca5f3c7410c0614ec8f14be58ca2146c30e4bc983be54825d6c7350e7216046fb4b8f8332) (ReplayFast.packedGroup 6 0x23740e7864d17b215845e6926b1c0115865ea80430c9615844ad8a25024603ac4278be310fe2f4c34e88550e72168c5e845619a5628c46aa876f112214c626090d889ef354452d44b3890e0d7c1418bcb02522db45728a99165a2f6c5eb810d04be0e9c5d584b31f562f52259c3f111ba073c36e8cc114ce29a45368a33135643cc521892b0ede48cc1058f87241a120c4d089a305b6265448984cb0966388cad242838506121e436887111d256da141cbcb17ae04a45b6810d06be0a0c1d38bab090e2f343ce8bd91f56420c5ea8bd311ba192c0e7869d1ea22a1c5338a6b0a62257451481230e7203ac3728ce70195121e0948bd7050649ac3358be310d604341d38bab17963344536892b11a214941f88b6d12022f547c3884f087210ec12f8ae5165a2f6c5eb885b17b21eb44238a3b17a6470c4a0856119b10a0e1d98b8d0f521e7c5e68bd90cd621ac465864c8253043408a8f6717ae04a4935947317c62f2c8ed83b107522e3457183f113863342094cf6717ae04540868bcd23b60ebc1d883a917962e3457187a9228a232c324410d9116340444580472aca13dc54d810d170251a458d410d89ee2a6c58d888b008e55940868b5f1f2249ac61186410c5e373c6a78128821b13dc54d8b1b1116011cab289db021a308c9358dac821b222c680811509ee2a6c58d888b008e55940869373055e1f1c474848711ba373c2f086711a9e211443982831add121e44580472aca0abc2f4802d29b61a8c0869373090e0314a1044879116011cab28b1b11d213dc54d84871b1234fc877951e92674f8c4994a93874a4b82446c707130d151e3858b6689ef222c0578cae89eb0e3c8af41eda3322252057c9db11163bf427a81290a4a0abc2a381ed015e40448908cb4815f04342a384f5025214940f689db055e2c6c4458b81015e373c48089b909ee22343848dac937301b42ef85990af1223693984b924ad02be2a38a93090e222c32194db021a4dcc46e869d039e192c0578f0d0a9e29ac51487390dd622322a3c88b0c86536c27a81290a4a04349b989db055e26e458d86270caa198c32d8c231702373c71788dd039e179c243839127e21ce49e886eb0dd23e44a538ba10a8e357c4408e1f154d07b627a81290a4a043458d8e2d299240441ce8101009e050c0a081b1031207b4480886e9c5b2a4c243888b0c86536c27a81290a4a04349b982af17023a141bb8c23018a1a8c3229003227a28242a78a6715aa2232549c88b0c86536c27a81290a4a04349b982af16360e446d98d1b119623a44808ba10a8e013c6af8f911b9e3acc375869d1702073c3258a929b5b213c7c84d9d8caa21c448e839d1d09190e445887f1a01038696094c901c113d642a89da821b276c44580472aca043427a8655209913d644580472aca2c6c48189db1a2a3bf21c3c65514c5043644580472aca043467a8b1a821b308c44580472aca0abc01694db0d4613d44ed8b1b090e2d7c7c886431b9e36b41c387c91702031444093cb10ae383ca8f89e30219190e44580472aca2d7c3218f909b2f36847ae43879116011cab28dad0f92308c157802d29b61a8c58d890328e60e1c54d4d019f222d7e42789da95b703440a04aa9920e0c64506c5e11089276e15791aa9183176c8994869873e0c642298dd317d237cc1aa81df256513d64458caf055e222c27a88690bd636b4a8f87c92ad121a627a82af163621a491a8655141921a66e784f51116233c7c8951f10d2121c981865521dd21a644588cf1f220abc057888125f513d646582af09ea2b6c3e48c7d10aa40c4094438798fa1e742699473075e517c027848f016e17dc5058ccb070e340227acb811116232c27a8dcf119e3e446a28643890e190c387c8810a9d13d658d84f519ea121a27ac2af1b5a1f2463e8c2311162c6c19088572a3e0e5c0338a9b1eba2a045d042af91160abca8f84f521cd1926337886a89eb2c6c44580472aca21fc47494db09ea373c4408009015e121caab88c117020d7c58d888b008e5594157951f015e121c67a935d26e513d658d888b008e5594474887f29b63eac7db8d4f1102308c243812900121a8c1f392a310da39e45c043378e1e4112157c88b055e04a4725833711161f1c58d89db08c2118c00f8caf11d241c4688433793b613d42928b1b0f8e0cdc55488e91a2220ec41e85c12a5654b44b390a8866f222c4ed8b1b119223a465742af93b613d458d888b22fa0cdc7c8887f2116536c6e7869d10d255947168649055e406c4408f1112ce299c5d085471b2e3b22157c345055e2d7a434c8e9068e232219bc88b235a04248cf8d9d22fa46b4084835d049e0d5c045851b13b613d42928b1b11162aa40bc9001072e0cdc5c0848726e6373c42480af039e192c434854f110e187ca6d86e523e946b68be8d9d16362b2c7d8835ca33f233c4668dcf066e55928becd9d1116146c8cf801f08b645f28cfc88b08b245f658d917d1b9e33e4657517d9636222c0239565200200240578486a2c70d4c3cc4fc78e0e1c2c00f4d9d8f22276e4458caf16364a0c4ed8129021205e48008b81090e0cdc6e780af0a9e116c1ab835d072e1e3c9b9862123fe195461149db911645f458d44f595522c6c27a88131536176428887c717ee458c80089db1206018c2438dcf26e62e0402591ff0aa619ac61144f59536)) (q (ReplayFast.packedGroup 6 0x192c00a8efd2002326460a935327122f1c0e78125253e3b2a6cecd9d070d3c6644280089dd721c404e8eea9e23027458b4efd8caa3b9251dc65524e618840dd8a3a870f324c32a83871a923bae77283b2870f005464c89c1070e4e243268b169d93177c7644e899f56324a4e0cc931f56324c67b865b08022ea47448c2b0cea2e24021865b18a2189c61f8c93002a32645b28ad1163a05745e3950f018a0dec4078eeb1c06283c50484c112c60d2453389c100c203cc5f1912f04aa3054a9f83f10ba60acc257820320ea1df435a87c711313bae6288bc7101e45542608e029d931b2c2bc4ebba8fe3262744c749132939fe09b8b169cf719dc67b94730cee3c7460a801500c64e2473d90fd178d39ee78e886b07e20d8463780151cf242646e182031e762c5c6df882b0ef939e673c8699217539e61f883611d75392e4828d729c5b17bca834e1f8bde3d2a704c8ed295a483a701c77f03f6402a700d1cd14124b52261c4c30b1137ae4658d451a6d375e21d81c304dd373e337954f01a204f20d4c0f1035135be3339194965f301434e8c1295432a841c88bc095ef036c3064643816e373a00cc88b0caa196c00c8b2e883f37f4930801e8033196c32a8e2f1106196c32a8e2f256200fc32f86631bd6221c2a793ad00321e4ca038dd71ade09546188b7b17362ee4a9f837b07ce3a3457b40198caa196c32f86630032375c32a865b1c5e190c958803f1bd6221c6b7912f286500666f58e2f256220547048dc7250600fc4438699111654fc670801903f6375ca46918f225e06d47c9841f25560654a784dd79116375c9574deb9c5e4ac444592af2a7a375e429938e9adf1ab432d86551c5e4ac4331953d1ade400461c4dcf87b227da6b7c6ad172a2dd444592af1c5e221c2a78bb31ade0dec279912f18022ccc4a389d10f8e26ac6d6d1250ef935be356888b0a12221c57b8c39225e3ff2569c0d301692b1606491b4954350ec2a78c0f09e604dc63491ff1872073c1f8832111162d64562811306be032462d91fd2662016434e92030736299c5358a6d0122383c2168ba3272a19544f68a291256080c10680b70182299486d860904ce09a461284c10c961c0c29a90df0b9e44da2f2c87f09e5133e440933087ef0cfc1148ad306790a6e37386f11d1103264458d61026e4782003c0c9000e0a6a0bbc6f70df62512022c321115e23d44298bcb2a7a2e44108817900964d4c5b88aed15422cd400a8c130bca232c4808c0716a6300432a88711a9e2ffc3d48043202a133c4ad898b144a08d413b912705b2303402286dd0d661ac47f240458c96370c1fb81c5008a1bcc0bb4d4f9a1a144c2a9835110621e5a2f2cd3f1aa217926a6d5291cf620fa697d00b0efe1dec0fd882b0f2534065578419155e08a468083409a5713943c04d01955e08a436b8ae70c021e0266cd0550cc23c62657cf0f1091308e59b93911a5e03425ecc11517430054a1d4b6798b64f94a1d4ae39db634cc98d4a8395063baa51dd181282213c430449dd826e40f24cac13709e523ae67b8112908f01c48a1875d0b26180a17ec2fd26091fee42b8bd28bcb53045ff458390b22e5a13dc1df003d04de6a68875026e09ec7db867111d6179443e88810cce189c43f8c390b0632422f2c13704f63edc43e8881108e19c4333865b11d621b443a83910746277492c8951090a17948f181af0ff64afa13dc137108e23ac13d846108c6007c410886d069a1e4a13dc65b0cea09ec3d6cb6d10b22dda13dca3b2aae0d7c00a827b1102153c33386710cea189c475887f0f5a2f3c5e68bab132a2a045eb47ad826e28ec00a865b14a221643d64a3b8cb642e213dc1371102211c32d86670ce219d4475887f10da21d45719259076609ec51d8a5684f720444e3879104f6478c3bf4ae388aa35cc57145e59bae179209bc65b14b6196c5b3867516ee199c616887f188219c460c88810a9e211c214862711d6114c43e8c031892362457c8aad16822ed406283db220a269c4d78d1d133a34b493683c90be617d4342868705260a5c09b4b81802a31fa5b3c84726c21184231801f11d6114c5b38e030bb6205c38c4b6793c6380a423c881108d2d7ea1f8b6b06de2eaa58dcb8b17322e540b48b6884a7203c571808f0116094caa095050972402a571cff9101d2a9e60d8bb1182e05a45b94a9b9cca37ca4eece711b8a390a423c65b0cce19c433a88eb10fe211c51d89dc8b07316c351888b184a321c1578c7509a637ac2f88d65141239c45338583113128ee61c886d06be4f9c6c490b8908f28ec55388eb0c4e196c3338675108e153c43f8c571536527c5de4a9b96fe30d400a8c8302d22a6c1bd8c0b1ae62e7a553c8eb102237cc46487470add2a6e6418c352b522dfa51dc855108d270e5bc80c5185d26565f08b6d17a62f3c5c681691ce22eaa423c65b0cce19d431388eb10fe31046168b77108e2654436835f1102153c0b4949f1769265632d8c4f002a312a423c65b1f861eb6440854f0cea196c5bb8667185a21fc620862711d621b41af8169176a3edc62545a38cb6443a2b0c8af09e512ce800839b049e39fa243d12f05072f5c5ed8283120635cc43689991a8a35445c6835f179a2eac5e887a9276a28e41a48adf0a9e220479c428397ae04a45b6810d17960a0c243835f09660ecc5c68fab17aa) (ReplayFast.packedGroup 6 0x3c4a939001192503c60018b1708020e4474b40a78b2a1532004d4731925000e0018bc7014e00249bc83a3065a324a004c9c128fe4e2464c8003178e14143268c9280072ea461581311712010c4e08c6f014e3144318837b000630fc0628009182a073c718831f10f24aba004ca531925000e5d4813117120dec61589c1014e31440798c93191a005464c800318f6361c0868211276a28e41a4832501e221642434003992600540988b89185627040538c510012000c3e387f702d603c40fad12f1e7503c664c8ba906f6010c637863116ca2b4458e8c152712073c1f88cc114ce29ac536895d145224ac7c986ef04de299407882db060a250449a8611201900260798c93002a32646468ba902622e241bd8c2b0086270463780a718a218c45b28ad1163a262c4c8898f1aaa369c51489d304ee44bc60a9389039e0fc46608f931eca1bbc1378a650f9e1f4407882db1285000e0798c93002a32646468ba902622e241bd83211856010c4e08c6f014e31445b28ad1163a000c53689f326ee321459b877b101e1df426084e5046a07ec1018b27045609b415582c726da3cac465890302223d9460a819719820c0c72940039926005464c8ba902622e2461589c118de029c6288b65163a258c1a4892b04ee44bc60a9389001210041bd81cf04de0fc453282db0642010c318877b03ea13041348b2719e2000a13bc0a71e7500264f583491926005464c8ba902622e241bd8321014e2704282877b101e1df427281fb0406297c1158cf1058e002479581111c86221c789845b1f72335c92440f381e63aea0fac80f0efa08d473340f383ea0c845d48c2b02622e2402189c118de029c628863104ee0c9c64980f30fb640dc85b8a5f098213b429a87a3190a202484f903284ef26bc64981f5175204c45c4837b206e080c6788f1883eb2ea40988b8906f630ac0218b6515a22c7463d8d87042251fc64c8c93070e28dc4c889af15de09dc1398325046a07d47c59127190907d616c87d30faa24e449e89a506120fc489881f512350e1e61580a718a22ea44e081311712361c64980f3008631bc31883270a6e17241c387c7014e314442c8be30a0a20248979033107e39946a68531863601bc84f4505814e10021c3cba91b0e029c63d8c9308022ea4108813117120dec6158043224e08d4139898b14623782079c4f90a0a40cc642400387e23e4c7c380f101e6000a098c0a71e7604c42e88c9282632704098816d8a624e22098cc151ece324c05389c1002a3264957840120022f1c1f8813114ce2252098cbc7014e30ac4e08a091b4a349c2608e03101d029e02789c1014e198c0b68c3f070e04c47f08179198a3ab48088aff21ba459a1c3c8cb070e40c4298c01525fd04c675d80a702da30fc0988b3f182904c658b804f014e05b461f954d178e2f8c5d48363138231bc1f885ad026231ec6c3821113ae14c49ec413188de3e5444586631a9221ac4c0890d28da18e4777872f0d323bec0988c228e5f0fc432191eb03d916b62378b1711162f8c02780a702da30fcaa68bc70cc62704435890d28da221c31c8cd701f63bbcaa88721016e06c409e416d814e27042f485ad01ce2c5ca3f85e90b5a30545d480a71382039c5f1836902da0e1c9578c9913021e246708973178d16b605390dd20610e1e4659031271105b65d48d8718f617a44e0947f255e31bc615863d014e198c027816d1e02324c5e38a631d662c5a0b6cba91b0e17a44e0947f255e50b463d8c6f185618f4053817919264794a628bc6814f51fc1c38c3f175230ac5c48043138231bc3258c99255e16b45f180a7064203149c9895302da153ca7383e7135e26ac6968a670bf2284444c416d993236a461f8b89018a2f8c1b792af18de2d9456883bf110e3184a0491591c62080c1068a05141e072c3979037133a258c346868b191a04840b6855d20dd254e1c380a7064227042d68be3272630fc5c480c517520dbc9578c9918de190c4438c61281245641018a0914ce54bc44846438c86153a053c0a72b6a2f1a49dd12f1925190e1f38e0e8b5b029c172c39719e613ca053c387187e27046378c2b1712192c3078ba916ca2b4458e8c151926005464c9389255e0b941a285ad18f6361ca1684ff014d16b64e08015255e2ea41c08c6f039e30fc61580430c9613fc4ad8f93024a03ac0628bc720020e446e290f685cb0e1c4e08c93002a32646378c3f28b603d60ae8b16814f0e040e780430c96256c4c589cf13d628942e98f93024a071429a90350e72029c07a85ad0b9e254c4ab8cc71276468c17283f289ff005464c8c3f1a3e35548ff8d7d178e00244438c6122d6190c8014387975230ac5c48043138231bc3258b6515a22c7432a83871b3a188493980eb02121b9475b8c15039e0e047c9895b12be25746d789ef144e324c00a8c99271204448068739190a1a64359904b1df6130405b84ff123a2f1c1f88331246641d275bc6551f8536761c38655175230ac5c48043138231bc32584f91b3a130475b8c851ee61e8c075853513e6258c7c98c151f8748d46494fb18e862f1a7c9c1cf0702048a75bc3870caa30ac5c489c118de192c28d8c93002a3b948008c1527122f1c7d881cf0c3e1b9464c8c6f090a0d7412b922319ae3ada6cecd9d1926195430480b720961a641c38ba918562e2402189c118de))) (q (q (ReplayFast.packedGroup 6 0x40cc621851320625702033c58b1b5e0f9c48289c31faa28b41af83ad072e33c41018a4500ce1dfc8dd8a4b99c20074a7a4a4587ce0cac678832115be40746544a2d920a21b2508c65b2b59019e619806718e9270e4828daf1faa0f9c4e189d39b720caa25ec88b0a1212f2247c3e71aaa45ac46586a313a6318c60480679aaa45ac4658daf1a3e0c842478bd7072e019c60f8f5d173a013c8678b7d0cea40c488a8c45016e18ac801448f9c2a2df41d7947328be013c5ce848f06c63d5a4e9cd5507ce22643e38daf1a3e1dec3be84c1040617c4194862706be21ca3ebc8af109e13cc58b912f1815162e09588af1aaa0f9c4278c3518ae302c8b588cf18ca10042d18b16897b520c3a1412b933e35544688cd108622b543e393b3052215843eb8769021a04ac25e858b25ed2706438860712e70d7c7ab458b9aaa2b5466887c7133e10c49d982910ac21f5c3b4810d097a11bc2c587691b5e0c841df884f2a89162e2b088d1077e431c2b08d5515aa33443e3899f08624ecc14887d70ed20434a2084bd91a211bc44583bf1012449c81987c5110612f484f85bb00de1f742c582ed10760c6c48092cb04fe14242e68a710a3904ae2378daf1aaa0f9c2f4812b220a45ac4418daf1aaa0f9c4458a4b18a6517c86b47d79aaa33444cf843111a20fa456a85870d9228f40b98daf12e6345c49e8a450fae1ebc086898f8f8e36b24b9c5611aaa33443e38ad508de0c841af837512e6263c5ca91db26a5263e6aa8ad519a21f1c2b0897306ee0d841af888b1382517c4c791db179d263e002844523b630cc284898f271527065b68b7524de2144840497386ee0d841af8d55111617a4095897313822db45bd890122392706a2f850918c64594016806319a6263e65889670ef612e47f7497386ea11bc190935325462e6a364cd55008e2d744b98b350d922d942d481371b7a2d22364c973166a1b2459e804716ba025c6d78d5507ce23446688ad50f8e1a644c78b25138202dc19588bb06ee2cb4590866f24dd270677d8916931f3eec1ba8dad169925ce3648b3d008e2d745ac8903225e255e6a88b2d10b22d024a9d0b3075a0c64337866b29e5250e5b281371691245e4288b4091d7080c3be46c98d921cbe0238b5c8d93355439787431a3e1b245a4928f11ba233c5908b3518e62d92364c07700ea01cc02a805100a604dc5b286c91137213c29446c99aaa1cbc09b8b6515aa2cd46d783e71faa2c8486786c88e5f36bc35686a316922d140238b5d0e5e0314590867511d51cbe1f3832b06be1cbc245c48b16411cbe2f4802d06f61b26a738b252a7a2cb2363c87f15f91b0614b82368c230c4448381e719d612ac02f826a866335ec8ea900482cb21fc0018165066217764419082866321fc58b887f00060e6c8e294b1005a1b047b39271171201341bf9571178d059634c887f0c22059443c85dd000644749378753192621fc4438bfd00064474465839b193244bc3648bc7066202443638a67040653248ed8a0920c6349a364c39b24551b1e5c4800306420dfc7ad416590fe2c5c43f86c7202e21fc00181652b32324a0b2c87f182a000c3648c9911362f1c1f886110d3231bc9c491c5122e250c61f8165280a516c6e186770e5e080c670882b0efe12e43c849438d821b14820491790fe226c00186c9193221ac8d3945b187e52e4360489b90fe000c364889b1ce20274486464f8c9e324a44dc87f25fa1afc114889a8d8f21fc8e290170c9f5374001461190fe18445e3864f06be1b1c0238c9719261fdc9ef886d29ba20ac60a896706c22f8a363c87f0c222f1c327835f0d321df411286c725fa1b0464c8e870e5f21fc61f877d04062f1c3bd888710da13042a788cb07ce0cc45338a091356349ca5794c91711193e0018ba906fa325a308c35f122e1cbc11486c70c22193c02f94628e5f1cbc1a149178322245c11480710b3a518a48bc35f0e5e0cea44dc77d0fee324a397c05f0ef9193e308840500be4a0490a877c8c230d7c19e45dd90fe3a1a053c65303a243543048aff00960214038850b014d16b64568f9f01be2b9a2cac6ed2851153666b889519310e1e080835d04ae0e1c00f4505a4c24d5c1ab43878cba151a198cfb117f90c96166818f00e10c263e9918527710c0e6fe8eec85b719c48ca42d9920a46ea13bcd89122e2472134ca0916cd03ce2b0800280133ae480c40039926000c00480f3178e09a433584eb14e228b482987f70aaa1e0c2ee8d0a84d32704001800901e62f1c67a816d182a027400a8c6f255e00b41348063072224745c48e970c4e073c7dc84ff1d0109a600480f31e222f1a079c00301e6305489792772a4d03ce00a8c990012000c29289c118de0fc407992af1e1a299c3278b891cf6523a079c015193231bc46e80f31cf22f8a079ca7109d6266433592751a8103c610883750f3500265d48c7b01e22f1c4e08c6f001230546498015193203cc95789d681e703c45e38009182a324c00a8c9907e227049c48ba906ea000c63d82110cd603cc7c8889b14ce28cc4d581318eea3aa419840f3992627040048015271232640788bc7175230541ba8c7b042222142a780911106335a004c00300122ea463d80f1178e084400189c118de2e241bd8c93002a010464c8b53187d03c600180f101e643f469f817b119600543268c9881e7) (ReplayFast.packedGroup 6 0x176c4a8898c92e71a64477887f10222064416870d0eba011c7938651252d13f6095887f0192347c27e8811102e2064386801f008e3c9c9cd945102122e1469a861f252e30ec3138e0491b3197470e44fd83ea04ac06484fd11b225cc8458f2692e704ac477887f0192267c68f842908a6118423188c72766007c14985a10bb625cc79394511be2189c32886592af6236c6138a4b122a30ea4dacb15159232ea4b9cc5d11b6301246cc4fd025623bc41d87931536176c77c48c18e12422c23ac46108c611d227ec4fd118204ac3848dbf133e422c2148a3d028e23bc43f80c91b5e0f9c4458321077e20ec41e8a15280e54b400f83370372327c69a861f065626d432e80b70ef64b8c05a958d14412306064939a8e9f23bc460870d26161d043a3874f0c0e25cc94948c191de232495d88c10bb60c5c24891430ec513f60648a2a83eb032443e81f4884b0cdc7df41f5808e3222095c0c92ac6032409588d9145a07d44e9835f1aaa0f9c064887f025613f434e889911b2222c98391bf11960c841df87cf0fa2298c8448ab9095612940c582cd08492ae61af832106320c5c5d2822b06c607ec1aa8bde94c7032443f812b09fa46fc46585a1102e292c21488c90e36170462687911d89292e0648ac9162a1b244cf93b3147a0a540a48ac283eb35541f380c910fe07d40954a2d90fa32221adc39508a6350c464881706b5274e064812b1b5e33c41018d5507ce21fc0fac4fd0d3a22643e381f511b217763be8c768ab70c641c9828e89fb317446c8c5283eb21fc06481f5090f011c62e41f58ed235541f381f50d3a28b20fac0c92ac504ae43f80c91aaa0f9c44a80471f69032609580c91aaa0f9c516812b026e17742ad80c90bba04ac09b8b03149613f46d789d3090e2394a6e8345097a33c456f81f50d3a2e624e9c3e71b5e263c4658a63016e274a531c3e71b5e13f4095898f11961a6455c8b2724d6182c531886d1a22478c2da808f0ad21c62531c88b025604dc2ee83e71b5e13f44c788cb0d322ae45318c8a964f222c09581370bba0f9c6d784fd131e232c34c8ab919162044531ca6313c6296a55cc6551df625cc4374a63819236bc190885526cd292e43e812a931f04ac0648d55131e3b7a095c4fd0bba019c6aa83e7111604acad88e890a9913f62ee80671aaa0f9c27e8a4b0006318461f916b1196047e08f8872949717740648d5507ce222c52544fd8bba03240338d551a3e0f9c44584fd149704dc2848a2d9132263e43e810c89fb189c6308c3f09fa1a8c637901f0be22e2433b942c8bbb0324033898f10fe1774001498f80ce21fc0b28daf07ce00b44e0812b80ce324c3378b890bd235ac52580028193019c064812b10fe000c4c7801918a228b4016866f1712294e6498a4b86fe51ba516c12b10fe019c064898f00323144a37887f2a7a000a4b8c4ed26d904ae06480671aaa0f9c0958971026e28b46298bd3149622643a18f0d0f8e232c6028d7318b62fd46924a4b945a04ac5e983e700ce03244b881371116142432a8859191512168b48484945b0f9c03380c912e204dc095888b131e142434e86552a95263e6aa874311960f9c44c87c71b5e21b41af8dac92e3355468f888b0006318427e854d0ccf36a4a6e938889fb199c32d8675187e1a8ca38412b8192019c6aa83e7111604ac0018c61223a232c2a6916b0cce30fa095d213026e03243648daf1aaa0f9c19083bf025623a44f1886d1f960d7c68b8cf1040640dc4c78b01180e530c6298b9b18ce2dec4cc86552466388c60e8c430efa1f1c44c86a720ee158c27e906312e1263e6d78cf1040635541f3888b12a62cbca97889892a736bc67882031aaa2374a978ede8257303c6348dbd18b503266d78d5510d621c4465835f131e3b7a033c067019233ec4a9812b181d254e0648fab00cd12f61908b5f171a0d945b441f5840608444a98b9a8193158409580c9180e240c03388af225e354479d40c99aaa233c76f87c7019223ac2b08d5507ce233c44a869900ce04ac6d78329065e02dc1af8d490642181c33781f526a63b54601953d270107d645781f485b330148978bd2819335541f388cf112a3b7c2c38f650ac204ac364899f021a1ebc0648c091572240c6ba83e9087a34245eb40c99aaa233c76f810d0f5e0f9c44a85871eca01642b0806702561b248a080c91562301449e891f1206266c4a782d9040608444a98b9885b317a44cf8daf07ce0ca4197800706ca0dec5e9911d173103266aa88cf1dbe220c08640679b5e35541f380c905b2019c4e184bd18d1270e35688cf0e8512f6481912f10da2f541d7951280cf0b640648067115e35541f3888b25ca12f43b494d0897b35541f38edf0f8e36bc619877d04060ca41af8f4085b30324033802d0642241425e89c318660b646b98d091a96094a4e1c4bd019236bc190876918723f546cb858b96ea29141bd8b94897b0324033802d1b5e28b41f3835f075a0ebc1cb8cf10656291410180c516fa1dfc16c8a4a819304ac4578d5511160c841df80c922a5123e338865b0cea2ffc60193ed16e103266008daf07ce303c480886d25460d7c6f68b7080cf04ac4578d5511160c841df80671d3a454c3a180c9025622bc67c88f480cf162c09588af1aaa347c1f3888b00ce142425e88990e86232c46792e51b52123c3b482af10a2)) (q (ReplayFast.packedGroup 6 0x21f45b2410f821e1ce208fc3a119d5015e03891431b35000e02b89b30006447402b81731956047c00141739d12015e02b8c9282cb1e24200405780ae000c1a580031bf2000c02b8d1b18de000c02b90b3182a2e240e7816d178e07d40b28607016e05cc78a41f580062e241bf8be3002a326402b90b3182a0fc41bb8c6f039e07d4646816d04be2b4458e8b6518c2335c16f82770a9a07b46e180c114d629b421984351256120c7148609060e413c26089a11346250466385cb0f9e25da0fac00300ae42cc0b68c15002a3264637888319ae0c7c5c481f5039e2f1c1bb837f07e207b44428f94863f37e400142df8006015c05b8d8b04ef005466b800300ae42cc0b68c1519322e240fa8bc706fe55445f141f58006015c960891d2a4d05ce001837f11762f8a02bc00300ae17a43378d6b171205cc5298bc682e7000c0b991d1192505ce02b85e92b6635aa02bc62718de000c61f80570cbe19dc5528b89255e193c60a816d289e2f1c0a8802d2a4e3ee413b8e9509fe28920a8c15d121a39c202bc0031a46015a07ac3ad12060c6416f8e71051e07ec7c2405780ae05b460a80f514ce51fc64c92af1d9503d661580031b4a054475d40579856189c02b8bc701ea324a02bcbc702da30fc63780032a7a3214016831f1926005402b83d90a9a299c5048f03219a500c63d405780062f1c1d38057295231ea0a8c1510c4e31bc4458c3f255e05cc5f1864f182a0fc4786836114ce370c50482031c4d05ce4458c3f18de0e6c0b980051276513a0b9c39b138a10020a8c15111964474655886a82a3222c333412b8fee1fac9a04007819204ac743804702a203246478d55025607d442f8edf0f8e001c80b8f35250613644b38ba482a3001c6aa80c9025607d442f8edf07ce22542c3899f182210c415c86c9004e28f40b9891f12d636bc0cb83e9170a0ddc898910502a230ec34188511f6a31343288547202d0fa60038d55019204ac0fa885f1dbe1f1c42984d917be2e948818f751e6907d60038203025603240238c8f0a86222c09580c907d23b1c0238c8f03ea001c101825f042231dc88190170202408432e839510ce064454f43e98192011c00382031aaa3b7c3e383e9000e032464782030256150a0fac12b09e6011c6aa80c9111607d47478edf000e1f1c101812b09b2150e5d284fda02e3cd41c9824f0939136610183e9842217720fac007040604ac0648daf07ce011c5c281f504220dec8678c77065630ec05b910322c209063be86cf0fed07d6064804703ea222c19083bf174a0fa4483839304810fa6064900e83eb011c2ed8907000e080c0648daf1aaa0f9c4458321077e2e140fa8c3b018a433ca73832b174a2f7c1af8319051e0a1c422804d049e1f1c4b9889906a64a5c548938a83eb03245c285db011a241c0038203025636bc1f48bdf06ca13640fa8c7715be2e9418c884325064e6a26cc70713c10fa610183e9174a084463b81f50e0e440a0fac5db120e07d47bd8783062e13b48a192d700e10fa618c8393051e0a1c026824f111a3c9a0fac7eb0fee450c96b4007825603240238c97000e403a0becc772b4252043ba4007819204ac1f38daf06520cbc05b8007008e222c763885f02fa2e941bd8b852042440a09dc13b027e19cc027417d825603241f38daf065207d4003888b1d8e217c465835f06420efc18c817d048202342ed884325063cd2120c3191bfa12ac4b981df1552007c026949082fb0324095800710be07d418c83e71b5e0ca44458ec711960d7c26c81e719d637f42ed8f7b10863df402f9172800f011c09580c9192e403c064812b1aaa0f9c76f8daf065e001c79a87850f8e07d4194835f02fa304427e8b85018a0dec61d8ba501263634120417d8256032464b8b150d9235541f388951dbe161c6d7832f004a001c3b4817d07d235d449a87c703ea0ca41af899f08620dd49d98a3d109e2e9414b80a91902024c489854319a612bc20644fd825603241f38daf03ea0ca41af8c1122063cd450a8dfd20090fa602383e889b30c6421ec90709b10fa66d783e7133e35541f4842906520d7c09580c9192e10f45ef84fd170a401488144fd83ea355476f80c90fa232244cf83e90256325c21e8bdf1b5e0f9c194837b174a4b2c79a426381ca02d2003cd551dbe04343d78daf07ce0cbc44a817d0b0e07d4012832902560324364899f1462011c88190171e6a31dc96591af22822e94613891f127a0dec3d4894f133633bc003412b825607d606489c88257011c6aa84fd1dbe1f1c13181f50f5e04341f388950d3204ac43f80c91b5e4a5c6d688ef06be1d3c5ef8365170a079c8838a21a5261c323a7c8ef08a60d545168daf1e4e1d3c32885472565098e6aa84fd1dbe1f1c09580c91442011c43e810d04c62ae41bb8a63170a20445254ab99aaa13f476f887d021a1f1c6d78dac94c743ac1bb8ba5170a259c525d4511e4d098e0648daf07ce2f7c4758262945b204454d4a21819255ea4e9c8ef13a619444168dfa92e712944bf957e89fb13f402380c9025635541f387c7113225cc34c88ef10fe317494b86a713a63c9c510808b1be6118c5154a2190fe032462e812b11de267c510808f0b4237cc43e842919124ecc1498a4a944304ac477801f0ade25443c888c90e8e2f9a4e9c8ef0e12422c3288d351e4a37ec30e86030372) (ReplayFast.packedGroup 6 0x390222ed44726d910ce2ed8f7d0eb90dfe2ed801e86071b2c47042f39a02182c2768ce306810b9e2f08f070e1a005c5548319102e007c0ef8bc900be1d8a138c227067509b612789c6847709ac00f423391e6114c67f8df2845f104c76741d387161d141ad870d03ce110a033c72f00ce13620d8c66f20263ab40d8954e812b025404b8b3d0d361904880406780ce2d620c1c0c50c8a35c204cc3f12871019e039807500a601dc028805500ce14a404c88571659026604c912f16690266039807500a601dc028805500ce14a412f8099012e11bc2a681d3165208bc1af838106d22c8459690c31672013c3d18539167a00b45a2818322d6299c53689ed125611fc21491d30465060e1b48b2d07022c841af806704be0f641f08e571662060c22e8b6510a22d0419881fb1af508be0e98b290a9a019c12f822f287212041ec83e108522cc40c18b2d086e10ca0c1ce5713ee44fc6bf81fb04b64c9c99782f307ae221c0c1801a845f074c2a6807300ea014c03b805100aa019c29489d113aa28a411d87a316721d241178f1d16ca01cc03a805300ee014402a8067113508be5a4888b012e026c313822f0cd61cfc43f850884cb0e4483e423b93da046c4ae8b2900e601d4029807700a2015403385290132025404b905104ea080c11a823b165a0e4467e833f01d602dc08e8b21218603746bd8b39167a08ce5a0862b279d074e2a6807300ea014c03b805100aa019c294825f06420dd41f8943913a2046c11994e30f3e074a119c23316aa0fc41ba854d287227444d58f4d206d08ce1f883750a9a50e44e78d5513a2046c445807300ea014c03b805100aa019c29485430f8e393c765823316721e8c475905084671a643a490bb005a14220fac4dd0c05019e39781f500a60154039807500ee014403394e30906080c5608095012e08cc13287a916b22ce43a4801516922d84727827112b60c0c4358d3f209226643138b4116422cf409282e7018a09b2181c01516c2232c481864d166a150c5944271802a2d8468f8d5504e2232c481864d11262cd41f88b2884e300545b08d3f209226645a08b21167a0b9c947826d89162ca2132c05300ee015403a805100e62b04828837f131508ce1af805300aa01cc03a807700a2019ca718483040607d4560886d10e2232c1368627169208cc4c58991146228a499a826523522d8443c88e3168a1bac5b2426586be097c3d48b5916720cb448190c326a508ce1af805300aa01cc03a807700a2019ca71827104ca2d64119832d165109c6241820301320254138823506be21c4313805300aa01cc03a807700a2019ca718483040607d4560825f012a026c3ca950309f2163429b8b3914e2430c590837b06de0e045948b2d06062cd22c6c9eb06ff28c48d484d880cf019c5ac426d86fe241459a4067808e2d7400a809d16c22ca42e5860d00ce16349518fab19f22cd45908b3d16820fc476089d12871019e0238b5d0c1a120c10185dd013a2ca400a8b610b96175c033826c8c1b0274594835f06ea21b44818b3484db177404e8b29002a2d842e58b3904be026404a809704da08d4407860d0c4e08bc32a8663144e2cf4590895d21f5183604e8b29002a2d847728b3507e249e4a1c406796922d9400a8b61131626446aa806714522cc411788871dca2d1459a869d15a9177604e8b29002a2d842e58099012a025c04d88af026e2044aab8f1d0b522d243c9835f0c4e1a7411a860d0e7d172e2e5854d1669175e2ee8b590bae1cba327d40f0455175e3c885d707da2d02306cea704d917765ac851316821434241825f008e2d7404e94ab0bae1e4c70181fb0ef22624aba822a8baf20444288b6489ff03ac05a44838e5e120c26cc4ff16c1120e0fa84831652014c03b805500ea01440398ac1012a025c26c8543166a172c2eb85dd169218345ac89032062354469f8b21167a128406286ad024a4a7c448460d96822ca40fa805300ee015403a805100e62b0426c8543166a2d64897885916591776029807700aa01d4028807303ea2b0426c85d70a862cd42c68b588baf150c59a85cb06be0d8c1bd8b2d164205e45a085d71faa2d222ebc2e723b62cf2173c6290d5a0b9c9e845cb96b2175c5ac88cb012a025c04d858d1692233c5b285a91022220434e921316622cb4435886d000e189c1d7895b144a1cdc59088590dca048c5a090451a862fea2c6c095012e3f543a48fab16422ce459e80c50c8a04944ad8d1f0d92400c59888871689150e1f883750a86153646e88d11285150e8c8943889b301dc03a807300aa01443e3877d1c9d120e0238b5d09b2120a27fc01516b113665ac848b802a3edc67a8b611692237459a4483808e2d745ac80150c9a2d8221ac4e70c1908be3138b4916ca4cd49e886f100322d020fac72f05be2d8411781f50c9a2d621bfc35f0702122a0facb6103ea2cd456288db11ba2d747db8b4883eb232c6a28b5d119a07d2117cb59045e0dfc81b8b4c886722045b2437f96520b7c5b09127046a08cc4c586c9110a2cc2119c21101320254136827106ea0df41bd87a9166a2d745909473167108be12f8a5f06fe08bc11981fb00de0b3c5ac8809213e1e5a1f4c7db069642da1bfc25f14be0dfc85b8b5886ff1de45ac834b9012220c3e2858d25a50c7e00a88e301e50b7e5ac80150e5d09de27c89e883eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2c043188073163a21fc474955715fa19241af809b15b2184c5098a1712c6048c0e78aed0746220457080c915d101ce01b885115f100fe01b8af9007e2c0409b8098807f2bd401f8b0509a600dc57c862b006a00e4588801516322cac502892900c3184c428809b00e500fe01f8ad905822bb41d78060858300fc56c803715f20b7c584846f0a4e2c44474809990a22c72039c6c7163900fe2928037022a013401f835f00e621c4436867b12022414576838106ee2b7471c8ae080e700fc1af8525022a013401b82df161201cc570837706f60d945768add15ca093c1604073807e0d7c16f8437161101866798b10807f00dc57c8af50c560b7c584803f160a16a40198035018a0484030895b098236bc3bf82031d2100fe08a803715f22bd431582df161200cc01a84d300c20314570803f15ba4744588403f95ea134c01b8af90c56149416f8b09006600e43d4853513d6347c9c3803f162100de01980350072136458280371a7e2bc404c8ad900e62bb42948add0f52163457a864509a614d44f989631f262c0467c8b108b1b00dc6a8452980e6026456c82df161200dc69f8af109b22c1401980351ce254f45708d511daa2bd432284d306c703140304073806e34fc04c804d09b20d8c738807316210d8e04c8ad905be2c2401b8d3f15e213645828add06c6196c32a8b0115ea1ccc57083a3086f0cb45884363806e34fc57884d9160a1ea404c8ad91b622b841bd90ff131628c41b18ae5072e35748e38af486c7136401b8d3f15e22c143d4809915b20dec87f898b04224b1480a8af481330b7c58480371a7e2bc426c8b0502f2198c74f8ae515c2461c56e809906c61ea487f821115da262c7ed8a3119de2bd204cc0371d3e2b8416f8b0902f22b941b08d3f15e213645828add0f5243fc108898b1b5e11c47dd8b1910f6153a01bc099086e2c0401b86550cc62b6458c8af511960b7c5848b111206193457691ff15c100de58c8b1111d22c7401b8add24de214c572403789b22c1416f8b09006e1ea41f68af0806f23a458e890315da232c26c8b0505be2c243268ae1006e2bf48a2888313b500de21b8b011196136458282df161200dc019869d0dd62b544298a6714d62b9408d8a2902f249bc56c804b15ba3e6c4ba85c90f523a645784421aa36108226cc52909b216e42c6839715da0e4457082df161205e456c857d15ba0fb45788033006a192c7c9895b1aaa2c4400a8b191e1a032434e854f110e2bf2294c5b90b1a0e5c576839115c20b7c584817915b221ac6a8865b15ea2c048ff85288b1b2b942e5858d0b720b7c5848b1111d220446a887228b97214c58e45b985be2c242d482df161235242dc8afd110e21fc58e88710cb62c040028ad915ea21b446580c510a62b942be8add10f20dec58c86ad0c8516e616f8b0910e2196c580800515b2352457a8627006600d42dc8a0f12c6163457080c502420d941bd8ae50afa2b722c6c2df0b1a2c222dcc2df161245642d4cae10b1b027458842df85be14dc436853705be215457c8d3f15e2215c572911d15ba213c58e81371602416c56c864b10fe2bf4019803507220e5c5708aed1f26256c68f91591aa22bd22bdce9f07223574371454d872a114c802454b8e364ea22a1c70704a114e61cf8271044e104454f42df85be14de0238b1485bf0b7c4278b1c8a53026458c44d9960210de4808b1085bf23a4588428187b209c20b8c023119e1a747a888950d161a3415d857b02e235d204dc6f90dce000c09b8b008133005458840978a2636fc2a585b90c7102565e084bd27cd01ee7e08bb880ef316c00a8c5c80eb51dc2da884280e73d7407a40678efe12e4670405590b22f4a029ce3300f5014635a8fc48047008c5a0807300ea014c03b805100aa025442a85288047011c5ae84d900ce2c940238b5d00460e9c59483b116420d7c16f8b35012e0fc404c89d1139e26ac6aa832b220a02dc59e8efb0d322252011c04716ba352404d8b4905be2cd404b8095008e2d740338b25167a00b45a2869b086e2ce431e802327a22d345138a25050228246aa8b61200645ac78680b707b217ec5944437808e3a5c5ae409b8136011c5ae890116b1026e023886d16b9008e269807300ea014c03b805100aa0254294879d012e019c04d869b0c7a008c78142df80ce2c94023843716b9025e0238b5d09b2011c5ae8067164a153459a83ad012e2d24467920f16c9025e0238b5d00ce14dc5924095808e2d740338b25012e025416f8b610a6f15347258b34812b025c04a88af00ce2c940238b5d169205b446783ad24162d82245ce5d144d025e04a8917012a011c5ae8067164a025c5a4865b24de214c596409780ce2c940238b5d012e2cd421bd4dd16b1025e04a82df16c2019c592804716ba025c245926f1a362cb4594843706c202641f889d103da26ac34c86ad13822cf2245c46f0e4e2d8404a88af008e2d740338b250cc619545908b3d02a247fc594409580ce2c940238b5d16ca16a409b8b4909162d8447191a71ce221b45908b2906be0e6c4ab8094891714dc59a8b650916011c5ae8137169216a434e85392aae2d6229cc04716ba019c592835f074e2ca404c918d1e1914de5b2804716ba019c9038b248917011c5ae81371692019c592848b240e2cd2245c04716ba237426c44838a263362240c7e7047e) (ReplayFast.packedGroup 6 0xb646928a2d143604dc6b9886d2426292c62d901b17ea2044688848d0fd23fa44214a4b9a8e21ac6b988c30f221e4c84684b91c0528f642d8076945b286c69f8c412426015250dca1b00050b6616c8c5a944301dc62f4a1b90a634245e948e7811e022c38f403991ce00e250cca190ef9285e699860a93ef08fc8c449f39b7e3b8468688132051120684e8e4080731f9c47e8b37047e120401c49eb8fda22b24f4c1cf07023e4c95e812493b70a54149874493a7204447481371a2239947f48718938323a46c4497392e631a24c3c71b130d26e604788172a311a560378694936b086497949b3871a4c8a4cdc0850c0d26466b08137239925d6047808b2a8123e66a88f531a9223e41d949739c22312a4b5c3b31a91255e14b80e8928b1b543f684e72775250e48c88ad155e0c5c54449418a323faa233d4d926da119c2f1491789da245a49ec3510169191e0358647058e2a7a49dc2271a360e9c65685ff067d0fde06e838f0cae0fda49ccd0b1da524d62308a4c926319448a7492980be182a493c0df2519248e50a92831cca007a2cfc4ed0b3d247e167801d0459246e27390d4922f1fa43c1491399122efc1b38bda91e7043444848db992a38f463b48cd820224c450d489b91e23b323e1d0e115950bd63e887cf0b190bce6358c4d193a1b9c43f8c5c85533ef45d2940d17bd04be28d8519025e021446d82210efd04be28d8519025e254475c92ea825f146c11092a105ea0d04179812f011606e40de846907a643b430f88cd0cae4bd430582a92336080412a83ba85534bd403582a90f86451c023889b1709236e04285ff05ea06e46da42f5803e020c17a8200919b01c4114834105a24eba44dc4ed0a36146408a806b01be181c30c889b04424a8496683bb069a080417a82a90f861df244dc0b502a625421f7c3ef2abd219e306858c8ff3309400a8c288f2f175c2c64023804626d23bcc0231ae905de0118fc8806700cc01181768e9f00cc0118bac8e8b008c019904e8997008c01984ca8b8f00cc01185c687bb008c1ee4021804600cc0104737804600cc83a47338066008c8ba400b8066002a032c0230066019203ec023006601f2074c033004603a2397c0330046470a391c03300463f4a017c033004600ba38bc033124d1b8e0118eb08d93008c85e46c7804600cc7f344c98066008c2644667804600cc7fd46298066246a306c033122517ee01980231971177601980231289175e01180331281172e011891e8b53008c49e405d804601722cbc0231271163e0118cc68b1b008c49a4239804608e2201c0330046378a1c1c7ff116d0a6e603829b18050bbe4959046843b00545ee41e9a35231e461e91230ee505f63e2858f213d041610e8221043200744658383020a100c2c68ea3236a21f40f48aa30b2e05f440894d90e121d442f0826b8a3e18720bec1fb0706100c082858d1d4646d410c821d119621f411081e91546165c2e5888122861a643848203211655ec13587510bc2187c72682ef008e32545fc956502fa0f8472d4597811e205c2ed937c83d3100c1c181050b1a3a8c38491b5119608740fd82210432080c0f494d90bbe176c03885cb0b2e1d840f1818b03124c3a2cbcea3110221fc3288597008e16a22e5c19b1f12007c2dcc8192115165e75189c7236909ae420826b063507a6082858d236a3a8c1c1840311021c24465821d03f6088410c89d30ffa45742ef90ed1bf61d8c32e81e927aa066c987458d820a16342cb8383043a2aac20188cb03f6086452387932a0654c448c882d0e1607643b1459790ea041479a4403820a440c2cb81fb138e100a2d4cc95252e304464a8bf907c22e9463b8c95191255946408e5b28a5165e08291b50b1b21d496c453786b22fb41aa4529a28642548a644d98a52180a201cf27020b0e0c09b80030806136429b8851020914de09b88cb0cb64da229ad14322c114a64dc84f089b304dc5a3840088070e0c09b88cb043a08847db89231ac221dc55584030cb621bc19988ad1e5e1fe42cb85788807312c6cf8fec870707ec8bf816d070610dc8e68403138e551a21bd17f10ea05b2201c16d239a271c6414383a2fe0e0c8bf88cb1b110e0e42b82df97aa2f2c46e82db97ba00545f042c197a62f5c5ea8b8d1bce2f320edcc0b18122e44a298c0c82a323c4949413f83b603fc09f40c98cc2187204dd3e30c3d02660de8e1c80e723cc0f38a21080501860f38382807f40ec3b24039a6da22b418b8aae806f3c5c01ad2830e2d00ce29b8035007200dc57c803312520b04580803f15ea18a4030403f85822c040198929006e2be401a803900e62c7443f8afd0136184c31a885915b23d9c5724033807e2bc401b8af9006600d44ac80c915da02646d082db0ce233ec7ea8add15c2443c57a8ad9287e03143178120813303245768a05007e2bc4580809910fe351c4768afd15c2266457a915915b20ebc7aa4099806e026457c40c9806e2be4064885915c9032601f8af1019210dc57a846f12b20b7c584803f15e200dc57c8033006a2c0431484d915c243f41c88ad91f262b74716815110f62d5a26cc43715ea256401f8af1006a37d40318ad8886f256401f8af1006e2be4019803524e23d9c56e8ad905822c0431a8f92858300fc57880c98e922c4201fc03f006e2be4019803500722c4400a8fab1632)) (q (ReplayFast.packedGroup 6 0x25542ee42478a2217642a9410380920e640818071101613740ea824701f22b6a0eac28b058e0a32081c4e70baa1552057c8110ade1c6203bc48700ab316c02a8b9902062edc0ea8c0506ea040c5db801518be01dc05788af00aa0b645cc41d582062edc02a8b9903aa2de41bd801518be02bc03b88af05b30b6462a887d1e263164259cadf1a0e4ed20eac0af22760b6462a9473183602bc4728c2f09a604dc00a850900aa2e640818bb7042201dc629935f188104c618287968207040c62b80af11d236243fd4103802a317c05781370262314a03bc0af026e314c02a8b9905b2315442d879f18b601dc62b8c5f02062edc098cd470c9a2374602410385b2015462d80af173231543d48c1b28d22de4aab835f24d604dc42d80770a1230bc6db8c52815f04c462980af03aa316a057c4ff0a9e04c4629800300aa2e6416c8c5510b6316c03b890118be040c2598c0528f61d241f08c1b0ce22edc108914506ea49ec3e380af060228b2259cc5b0262314c2598bb7232e1bbe7db840089671bbc6178c5b0262314c02a8b9905b231542598749135a306c66591c68ddf28f462d410398b628f4377885b00ee317c00188d1180a316c0988c531432196c88781028ddf216c03b8c5f00062344602813118a6465c3774a3d82623eac6294a2d924a397a50dc85300052496404883c89ff221427f8bb70ce304c46298003109e315c7db8c5a89ff28f416c94db18b2317c0988c53000601545cc8c5518b607549da8ccb14d213fc6688c0489ff0b6462a8a3d18be01545cc813118a6316c0ea93b514720d24259c05517320b6462a82111f5630bc7ea8b7906f63a420eac05517320b6462a87a90e92306a098c00300aa2e6416c8c550262153c0ea8bb70966213c4288c051fe2315c6208dab02f22de2098c1310967000c0718c2f18b63bf4377432d919e4f32098c00310b601dc62f88cf05b231540718c2f00aa2e6460281d5176e08441ba83f1110a3164a6d8e3d228a299c3d48a3313563bc409841d590b601dc62f8c5b0006233c3268e5e81c7000c0718ff08207240c02a82d91a7e40c408140e381c60e5c6798c5a81c71c9c2f48a19147a317ca5e8b790c82000c2848925176e0e4472f832d09e501a600189030ac1015642d807718b613fc62b81d500d2142409b8c5f05b2517c07180190ce2310402684b300a9038e0ea80690a1204dc07144ff83aa01a428484ad826e28820eac1d5095a310427f8c572a7a015227fce45095b195462d88e901c7000c9378ff080d301a461780e303ab44746a8936e81c7038c5db8069185e232c62d8015120623a44808c5f180a000c62983f115aa29ac5368a29125637e45bc81cf1f0e07541cd926f1a92189c7dc873881eb19548258aff0dbd038e0348c2f258239c462d88e923a21002034c0e300d239c45db406985b2315427f8b7901c63e3460d84d31436314c31e8a3d18be0ec41908a2d000601a46028c5b230e03d418c81390be212ac2568a09089a0f644bf8a6711321f1c9b64069947a317c50d8c5311ba28b400182d918aa13fc5bc80e31f1a306c269863d0be22824533806910fa536a516c4ff16f2038c8c386630ddd038e27f8b7918b623a45168c57149a306c33b848301c5293651e8c5f18b6240c60288e9000628b462b91d1176e2b545338a091436314c16c8f0318a928b662d88e91443213c0014a1b89fe2de4a2f8c5a94333104317c851000513fe27f8bb718b6529c8e88e5f000513fe27f86450c5e190460d8c4118a604dc001885317a628b47a74953818a4172492c0c5180a24945338ad5000604dc7868c5289ff216c51080c50be6283c504834914ce316ca6e8c0515aa0fc40018e1513c62f4a16cc2d909fe30144818c5a826b089c68d8e39009a04d455944ff85b213fc00188e918b506c6031866324de013c0d880e689ff13fc72f885317a605e437744ff85b228b427f47178b1e1c5a27fc95317322de41c08a3d18be22bc23782d918a624340e78a1b1cbe0274a558bb71a5e306c7f884e50086192c08887c70fb61fdc4158cd111121e4c533825512ba03540ac84ff02450446a55809d0efa297c1f488890222286412a946d12464e9c8c74111813a1df452f822b059a0b1c088845b2365044608889231e55286e5bc8c5308de0b6451e88af121a30bc62f91ff14c62eda4a9c8af08de254c50d8a4d176e294c0268e3914c7057472f4a53949a559c5db4a4d949a53243774a4d943630bc51e8c5f05b22de48ff8c53145b240462d4a1b9fe20e6c6a486ee92a73fc44a98bb7088a2de451e8c5f073649c4a448c2f23fe314a4a9c44516f228f462f88af05b2232c1d38d1b2a92522474b82710c4e314c2848fb907b21ac60e78eb485b31ac4001885310b628845e98c5b0d62000c7e58d8916f22edc16c8c5319f21bba16cc6b100060b6460291ff185e3544377c85118811ac616c8c05026e314c62d801518be21b446e835f14362de40e78a2d07c21ac46208d51185e14240f6842b17a647fc4e08bb68d630b646028c5b002a317c51683e1026e314c50d8b79039e21b41af88dd1e3a189c43e8c5910b62ac442c8bd3223a27045cc8bb723fe254c617895b139e28947788d7114ca410c79e86ef01820c142eb858d05ea1ac42e78a86945b22bc7894a1b85b2316c78e8fcb0cc6149c52d42d988de) (ReplayFast.packedGroup 6 0x86249801119324b7c6368c131922008406b815d178a30f439485092815124e0088c91012e32644818d3f00fd025e2a48097174e0044a9e9066812f025c010825f0022152464c807f20ce05e424994fa82c7220c0b14493a0023242010c0d71016124c025809718f22e9c01087a91852324433590e31332004464c8a711a9e01fa249d53d0a9100866488fab18da202c5c3809718f22b3412f804b0e562f84897900118264fec5e2932b261a1a1432a8d511a92353c614864b09262bbc3b984c109a2182457f80b71db634cc6b880a512b636bc010449390162e1c6488fab18da1cac5f086850caa352412f804b1aa2353c614864b0086400404b8c79225e304c51b8a391b4e068c32184dd01d608d430f848506b90eb61d684930a8922ce02e8a02904f17041ac81bd0105202e7b38548812f004464c807f002232646488097225e4c5204bcc9101ae02743fd8b87178a33e463680112712025c394865521c6477449147299826004464c87291879025e0088c9119f24e2460987fb170e035c04e8bc518da348404b8c3d0a12384a04bcc9101ae285404b80110caa438c31c89230a32042423481111e620d743fb80d50f851fee06b8011193205e498a457d82f226043318ee5142a02740278cf9104e18e4a988eef1b9e54fa06bc01120cd025e6488cf918da025c6148011299253745c38c132712192c06b85490736352461e802d0a12348474a8e13144e2f145048de481af00442be94a2812f324400886850cbe0fec6098d3f11963a5c67c8c6d0ff6018c1c88b87178a52ac61e80970982035c2848d21152d035e1f680d6812f0044342865f012e419a3fdc6850cbe438a395c0112b891ca644394370a9d1a166278011248d0fee77283fb01e51526a5180119c5600442a4813718da21fc4cc8d3f0a1230f4a598c4f0d0a2e1c42c8be11b122f148bd921318251a1682485488023232c3428ba71ce22f142a48999187a04dc636887f0a123e345c3901f141e258c32080c510da34fc88e835f075a0042342c8cb0a921a14641886b0cbe506a342c8cb0e522f846c4825f0a9204dc43f89991a7e14247ef93f31a3e2894909813710fe232c2a48d3f29662664a8e85090d0a31b2394c8cb0a9234fc528468593224feca4380ae8ce307ec12d45498ce215246278c910d0a48ec38cd21311d204dc4088d111cca212437bc517140d1a162a48a568ce315246278c9113c634c2321c0431f251526648854904fe320c4748c2910fe04dc6a8886b10da142461e86270cc62e1c9fd8643174e278c73e464386be010c71880c5178a0e4473e45d5a0b60e446bf8d5d214a4a6a13fc8e9026e2044aab8a150f263c3ca3b827f1091154e474881110d6232430a8d108a9332444748549190621ac50a8d1110224fdc30a88c88a9332448978e7c8a23443425344dd974e2f14986837b04e512ee25d877a890f1fa4a3143b180e24a040c8833c853701ec372829b1f7223b426e429b90fe01ec79d839719e625ca146c9970bf509be1f0870e826b089c09a407b80f63ee402a800111d2144462541359a3638e43bf8549026905d605f80c710cd01ee43f8f3b00f6220c2a9407b90fe10041378671053621fc00188870a9e10c4000888b121a121c800807b02ea263c1ba8f67139e21446218b4316ed09be137953d256109be000888b10fe24346fc9271009a21fc0018643073637644198966800300042a9887d1f721bc400085530baa21f414d8f3b10fa000c2188fb9090e362403d898f139e4474338837510a2100413791ed18860c0439489d7124a49fc58940018baa121c37283b10002032c1468fb91102119443686851192215c373864d0f260ecc17c904910911a16aac8fb8851b1754243887f00060a3403d864d0c87213c70c428d80020ec4190817510da19241d94001876219c43d785d5053636243218fe110d64d4c335807b000221fc0b993d3051a1a1428a908105e21f1c4a386f1910e153a342c87f248205ca146c487162604343d49144800336247dc88812676153c02a864310d6189c1d88fe126a60d1433885d50536216c243898f0002256c1468c430df61bdc37883291b86269c4d586850d52347453383cb1ca210b42eb82f48de321ac33586711f72080c1088fd7122e310c4e988550dcd0a3633586270a2a1bb437486f12102306421680430519190e6c483b1090e05d47dc80551c5e22049ac8a67141226ac7e594c30a2a3f04ad78c2c82eb19c414d848710fe221c001854f267610c44288fd1155a310c5da933313861bd4379898f06ea190c0f692e714ce273c1f98175017e1cac14a8297141213221d8d11d29c23ee4387911d0196015414d842b10da0d7c1d8954b0de314549018b768dcf319428a8c468ce32e6c28a8b968bab31a428a8c4a8aa7319c62485158de21b9c001887f00a913fe0218f3d051b0a344f444878dca121c27f829b11ba310c28a88552a8d14564459389158a232c408955711921e4c1a6885905bd13fe24384ff1166000a27fc48711961b9426ec4dd189612349098a5a891b123480d44dd89ba1b9427f901b090e21fc02a85118dce31a227fc48710fe0154373949889bb114c42c80ca891b115422b801f1a2249146799295091a3722243c04705e501d618c80750f210e9622b93e885b314547a240d980920e9406c8a92851b))) (q (q (ReplayFast.packedGroup 6 0x12d44f181050e361c7430b88c729d635fc0714105800a278c440854f0cbe189c102815d0c1e0d1443f8055096a04146a184610baa038a082c15d0cbe00144f18d5f10fa0434440854f0c4e0814307834510fe015425a86ad0bd2222c24585a1102e226c07183910af6080c3388cfd2536041447993f114ce29b4519895d1256076c3b8859516fa307c27f8b9c81c717a4445935301c5122e49a801f231e042412d8625003a147a177ce0119d10816002905b02e323a4089415d800a057489d81b082bb05c40ae80052426303a0b8c15d040a05c4a4a8b8307022e8a0b8c4b50bd208141af8e97299a23740ae800510fe05c402a420582ba12d417782050c8250ea177c4b502ba001443f80550bd20e442a88d8f227e153c214920317050a067868bc0840b12d446e815d000a21fc02a85e902e32f042f38b8282bb183c1a2800510fe015425a85e91116278c4748f1d138244bc69f886d20b6189c1af88810a9e038e97188dd0bd22c6c553888b25c64cec356935914ce29ac5368a0912ba28a449580e3150a17c448a85950dd2131427f8b6b012241a471f873681c71ab407190651d69038e35685e905ae0fc4709942714ce29846e18b6916e602fc504899d041a081448a85c70be1001625a86ad0bd2000c467815d0112213c897800501c600b4a208c0b18ae2ef43758e1303622dfa071c281000a12d4356800302ba022489788cf0bd2122c0bc935307da05c424c86e50dd6371c0718ce1110e080c2a79359267602441778a6c82e305742458179000a12d43568003011244bc46785e9299a1fec5338a090be627ec0b88e7717751fee9ac888511e512660ae848b02f202241408005096a1ab4001912f119e17a44918a1507da022c08494cd237a126426085f1140a28244ce8a6721f222549ac87c707b2221c22d877d00aa297c904868c893334bc80588491e621ffc4ef448b81120a0400284b50d5a000c0ae912f10a2233c2f4829b11ea2ed45cb8ad51c26275c5338b771f9a28240318fcb1a5e3fd470b4281800a12d4356800302ba022489788cf2a7a213c2f4802d2882302c62b8bbd29921bac24c4005896a1ab4001815d011244bc42788cf111617a48008391005a51046058c570dd6001468d8e972992189c5bf8e95039e0a049f84005896a000c42785e902ba0224800802d18ae1bac356912f181651041c888cf173e00140d88e9728ca53345bf8c2121ee3a540e78381008603ac2454005896a000c42785e902ba0224800802d18ae1bac356912f181651041c888cf111624740028e970c4e2dfc9f88e948e571ea477f426984d2299a2bec9f1116d05c65d880c516e505762798f3b0006214c2f484b502e2038c443854f005a1cac3fd86ad02ba2eac4e18a6714124ffca64857c82e305c453a8a09106e2c5a0b8c171162d23964818c2482e312d43958171106d053e054816f029d20de39584b500061fec35685e910a63cec5e6863d0be213045ee815d27fe53243318d2f10d505c600186eb0ed2233c2f486ad140a28244ce8a670d161a3487c8895028e1f1c1ec88531f322a643be8bdd02e205743d8880b268622dca6e854f0852297c1eb472b962e12d400188370ff61ab439588e514ce28244298bcd1e062f5a472c903119e43e447987c729ba2024893883b2a6e3a6c12c81ff0f8920de25a87fb00061ab498994d71e0628245338b17000617a4356885317ba057440547fb8ff62c5a405cbab1e1a2f2a29ec53d1c051fee1f68f3a8e573e3c0014281874e0a0475a4541805a027473a44b598d212d42f485410e560fb4016472b896a150432f8f1d111649dc395926f17363a5c1c88bb9073a333c5bd92752712301c43585e900aa38bc16b8a67141226ac2fb82b30982080c108855518c620dc3c1472b896a150432f8f1d2b76000a2a0cc43293212d4394924118de23a44358d110a8202bc716954a8e533b448978bd48d0b21fc3174527a482000a25acc690d0a310c31784b50a4e0ebcaab46858a4e12d463489032061149e63484b50a4e33d45dc45278a4e000c25a8c69225e56ea293c4b518d22dec06285e9094221fc02a9003141e44bc1a48bd529ce1c3a25ac5e91116301c25a8bb90d0a2dec2508ccf0e524e243958887298626bc0168d2d0a4e32f42fa472b8bd2509c02a472986ee0fc42f4887f1c5e4172342cc690bd21a14394872b0a4e4522395c4b5177231a434288e9180e0fc47e591a7254a2e6a394c8e904fe198c8c380e729d11a162f480032482198c4298bd524de039a293cc690d0a149c0019241036256ea293c8e904fe149a342c4b518d217a4250868504fe19ec78e468596f62ee460385e911164e2434288870bce0152342c88b27122ee46038b7b06ee333c2f4854f2986386c4d787c71a5a40bc3bd44b5896a1a1404e8c688d0b3194634854913824ada2a4ca2118c912d660385e90a9200b463280551c5e288460e8c63227231a43ce85e9197a2ad447494a717363a7c5bd84a12b82010c1c08de9141633243e987d513de017425a45498bd2152463488e92aae09fc43583a90cf515262f4815d18d115165e093fd12a51376008825390ea094a268c2530021124e55d8b9284a7005427940d7802a42e204bce4b19f6094a010c021002101fe09b8f3a804300544ca4011812e32443a48011193201fc01087fb170d) (ReplayFast.packedGroup 6 0x24040a1865b1b66018a0a1c005026e1bbc03f40fd83ba03f40a1415d803e176c383892e80ff02540028137000617a4445807f04d20b040ae8901223a058c02a86a305ae0acc60f8b7d270a2e7402180c506f644f4a52854f141e28244b18a6702422b54075906b18110ace16b816300aa1a8c0ae8269000a240488e82c100fe02542f4847514ce28244d58493042212f45b9914b056648842d1944c897b2a0473b80f11fc511d602a86a308ea23ca16bc16300aa1a8c0ae8269000a240488e82c100fe02543938a9517762ec45b58b8b09a61ea432280430be2282c50489ef14ce40d447991a122d616043ea85a513fe163c1f582d682c70574134800512024474160807f012a221c436854f05de0d7c441933b021a4f045338a331356058c5dd8b8b176212d626984998f521dba0b1c5e9148a51e20aec163058201fc04a815c82c70254160807f0bd2222c0b18055170630945e086a3018a19149e194a5021a282453384758e860b5e442854e858309a4a2e800484d3001409b8f3b000a196c67b810480ff001409b807f01c7196c134407f81c601fc00240e38582015400280e319f22f040028cf905de0254a1d80c5181e0b5c5338a09278a400a071c00505de517416080550d4611d488e890101c511d61608005026e000c9a98e7300aa1a8c00281370006214447a8b7707e2564a04bcd4b05de025a160c2c1000a04dc44584751e76352c67c81130766424a23ac005026e000c42882c10bd200b4443809528ba0bbc99d810519ee33e4313880f176a2ddc5cb8e03018a433c2608a7e85df241468442c18bd200b400282812a7a27740024281826e240467c958884d333dc2794095812a04164ca800481c7001409b800318962f040898b83181e452c6b68ad4812b1d2400240639cfe001603180952586001447481051a7e038a0b8c8dd1af90416071800510fa041400294a7012a018c43f8055096a05c408682c110ae31c45cf8de7184105c600288810a9e23a40828e9f294e0254031887f00aa12d467a8b0702e22dfc9b19203181505c60828cf5000a3c744748e9f1306220430794a705e21f1c42b8063160e153c002887f00aa12d4356888b05be2f2c5c68b6d179a44b452481cf24063ad45338a6d085e1ba44ae892b09fd041604a80631e12038c04a8005096a05c41348c0b23fe2dfc331810484d3038c04a8063000a21fc02a84b50bd223b489d92071a7e53345bf84bd04d105c60718063000a21fc02a84b50bd2215c0b888ed2276481c69f94cd097a2db4134c1690e1d05c603180e3000a12d45b18663026b3c745ee40e380c6296c04ac13501c617a404a8a7b00c6001443f80552172555c440835f0a9e1eb40b48500826b00146a3809500c612d409a864d11ba560c16f4135826a025414d8005096a1ab44458ac510fa09a209ac00510fa001409a8d471116027456280e30bd2025453d829b00c612d43568171098217c468f849882e3222c56285e914f61ab4a9c889114d628a4a7f92891d2a2ada09ac135012a018c00285e902e223b443594a1217220443c8853d0f2505c609a80e3012a018c00283b32ab904d607185e9012a29ec031800510fe015425a8171240e04d4a7f88dd0a02179c3d64135813a04d20b8c00510fa025414d84b50d5a222c0b891d11a8e2b14134c26911e505c6002887d01c617a404a8a7b0536018c25a86ad02e253fc46e8b5111e6299c5358a09135628a42f985f127fe3a545b5806508e105c69038004812b025425a8005033621f40b8810d10fe015444586ad240e09fc177419b9a7e197c289861d117e47620b8c3ed012a001490380e3009a09fc71c888100c63b54002887f25e10256002806301c6066c13788ed1102012c0b88d45012909be408855308ae11544638d1125ba042c968409580c6001443f80948337222c002806301c6012c0b8827f160e21fc26741719a7e197c28988e9127d038e002817101c600142f4811311d220442a991a71c1223248b488e7109105c633b81059e3a044a071c00502e2018c0029049234e044c44088110ba24964657406380c60e74137800480c7018c0028105068e066c071847511da2322071c5e9000a018c08281db2a7a183c1a2887f00aa12d40cd88810a9e36fca6680e283372084411801f247e066a0edd5791c6615641c8953d1afe44fc2a88ee6820b018c00284b50d5a17a4909810503b63394326888126b1076e9098a7b10fe222c46e89912002555c1af88810b7904162f4800500c6484c25a86ad1116299c504810511ba264491e9001175d04160029213096a1ab42f48a7b053629ac51487350b92018c002820511d2278c0574063800a076c313810510fe01542f482810cf6149409680632426270444089e31c424cac0b4854e85030e74137d5570225076e0ed828080c7018c42a94931841076e002939703b609bc6074499944a0812140c1db111600140829397158a0a6c43f8055096a1ab48b5826994d628a4102406396ee018c60c4205a8763a5460741db9e3a0012082c005020a3c740028105272e2474607800510fe12d4356826905010576a928bc0820b041400288ed11d2197c0ae887f00aa12d4356888b10fa04341774105800a484c0ae865f000a21f4086810510fe015425a86ad11160bba082c0051102153c32f8627040a183c1a2887f00aa)) (q (ReplayFast.packedGroup 6 0x3b5497781e1000a00420f0ca7b260e489c0238492834b13dc0f081a51b1a1f044b341e1a1d219ac15681e11102440a15fc58107ad07860d28d8d09d653bc16f922d0c660afc24f85b3090a43a433684eb034a32b46c694ef05be48b431990a3016e19ac3f282ad0f8e53c40f08697149e22242f785728b6706946c684eb29de0b7c9168633057e16cc24fc06d2936035443c81d7093d16ce874866d09d606946568d8d29de0b7c91686330cd60ab483d84cd145515ce04e929123e640944f042df9b1a06943fb90e90cd60afc1568b23048a0b7c28680d521c228aa16fc1a509d61dfc6c687910f2a20b47bb4245a506028a0ebc5bb0ae50696874866b055a28ac6c682450fee13ac16f81a503ae2044a72900b0f22344c00f80df0a1a43820d2cd8d048a1f6c3fb87e709d653bc16f81d72016037c0d2860b1112061c2c08407069a116c94187928b0354a415341d79b1a09143fb90e90cda19ac275877f044209546ea83bd0f26492c00f8dfd03ae20ac4178a8f125212a2122d0e90cda012c33584eb29de1dfc6c682450b021fc43f08ae7155e182c06f80d5064a062443a84f705be35e41de889d2a5a169622784a889ef0ab427b90e88b0343a4336804b048a19ac3f284eb29de1dfc6c685810442169443e87e30f82242406f860b00be06340c3833d016a1e4c1a88865250e12a41dd42458fca13ac6c68245093e16cca3345a589d61dfc11094ef1b1a48b4a4d860b29e2127c0424581a1d219b427594ef0efe36345f9900b0b0248b4a4d8a168b0336343e0879289ef19ac5154385a8ca02149df42df953a13aca77877f1b1a093c12a8bf321d219b402593bf01be0214426807085b70d4c6dd4283873e48aa10ec21b1cdd050e404883e826b06ec9ee40e1863212944d8912b035e4a0a04ec055008e2f7a02ac055013a3e5c5f1409d85b601545ee88e909ed01565ee80e10b02027402a821d002a2f84002864d12d62f3a070c5a5013a2f7400a8be11aa216f204ecbdd1e7600545f08005179e204404e887d0505032e772887d2b6d027600a8be1000a2f3c02a821d013a3baca5587910f26380c1c2908d002a2f840028bcf00aa0874775865517a202740658903091a3cea065c055043a0eccaab8f3880ab08745b6813502862f5416f80e101962f4431a8bdd002a4744a6e8be117562f2c1f881cf1d6a1a7402a887f1e71038616f813501c22f8c0cd920704fe2f7216fc143119635cc16f40e1915e050c5ea8135043a2db45ee801523a253745f08bab179600141f881cf179e19542e680e121d22f34443864b17a624dc96440e1802a2f840028bcf028604d407091af0505050e0108005179e3eac5ee413585b6296432a8135028516f60028bce8b4b240c5ee421d85b619bc10e88708b032f2c16f8021026e23445f142db979e001416d421d875e19bc43588cb043a2f842d2887f0ba224342de86990baa16045eb45d587522eac3378fad06be1fdc37888eb012117464808bdc8b4b16945ee45c7a53a181a2dec66f10d60ebc43f8fad0c0e180c10e8be1121a16f483987f709da45da2dec8830251169600a8be1000a2f3c6fc8b8d0cde2f4c4fc91db10d63c745e5835f0752232c4808be317562f5449b869d101629844ce879b0b4a08445eb45a5840600545f08bcb07e22a6481b8bdb0efa2a7c3e3816b1c1a02a6346868b0152158c2ae87368b0300545f08005179e19bc4fc8bcb23b60ea45d583f110d624045ea88cb06be37e45c682110b022f4c34e8dc28b0300545f08005179e1da444182828af715ec6408875149e45fc8448453142a28aa2bdd17f08a64e622acc7e7216a08a452345539e0a45fa2a8c77d10222fc229ec8931132217c43f9296899f498c94a801e813f027c1eb41278bb6177c4838cb7250226c40d781e50106049a256c659095912f61f488091a9912b62898e6b20ae0394310449397be2e145fc8c3b18ba46e45e1409588de025400a95471905074e43481d2891f2aa43f9867c88eb13ac33285e105de1554112804a85df19948a190788207040c994801e85af1574350868a85830eac7bf42b38716177c2ed8dfd1bed0a0688b8aaa84d30c649e341f183ce1b343348303082a49f43034163909e2e7a0a1d26f162d04160028c01020a19549c14105981e302c071cf1d144102562568137000621446238cf91329018e00192f7000b058c00281370006018c46880e3020a09a45d78c09028602545ff810d172212d451b8d2d091e33dc69b4163800a058c09b8f3b05de00120b1c005012a465c32d80e3026e000c03188cb0bd251f47ea910f03e1038e002813701c6001409b800300c6234447a8005026e000c03188d10fae02540028163012d050e00281370006018c46887d70bd202540a18883000a04dc001806311a2232c445886d10d60d7c313867502c6025c44285bc82c7018c002813700063edc6f54143800a04dc0b181431f6e13ca0a1c005028609a60028063026e000c4688d371f6e49a20b1c163020a018c4658095000a04dc00185e910e619d4508416382c60ebc0828095000a04dc00185e91a9656b20b1c105000a04dc001806311a202542f48d3717fe30245c88163073a53020b1d2a30765041600281370006018c4658d73050234da031c0630209050e09b9197080101fe00f87071be1018e03f80051f6e) (ReplayFast.packedGroup 6 0x168a1a5d0fd002200141028095004201ec2a78c2d18062ddc538899905220d7c1c8890d00aa21fc9ae8076840b0d2c1028011000a11f2102c2051196362416d42058c1e0d2c0108bd9002a0814283867b0aca0b6a102c60f069600845ec8a7b002a1a1403b80950a2a01ec61c90a70d36015410283911b3e289c50485f319d202dc5678e1f16ad141e4388e2509bb000c250c39101e90d2e342807710b6214442c87ad00aa01ecaa690010a9e025428a88750022264434e8c0f17060f842504291802a168c46e8010812b008463480210a0e00540088005186202542ce800326fe01ec2a78021180e141c00a8011000a30c404a859d000610c40b6854909ba2e6c1c081150b462ee41d9800714e60a4445b86e51b8e49cc7d18ce685230054008807b0a9e0f843ff9407052226ac7dd832b19e2318c05b82030f261e4454f82550f850a4603d854f08620054008800518620f844de8a670792334456a82910f661f1c34c8c670696412a2d1c0150c9a00422ced26b04fe038a04ac0210a9202541c8954a812b008400a8011000a30c4621862f24d6152428384dd022a301c1d9871901291526010859d000649040108c69002a15222cec0212aae31a2293c40d1bfe203a283c02119ba149c01085070a9300440028d491861149e010852719ba0042293c0210736141c03d8005186219542938f1d000605b42e645078042141c29389e32a95149e0108c688a0f008429344dd974200845bd8011000a30c426e8f6700a913760028c310cde50f204ac0212292000643f8077004201ec2a780010dce311c6108bbd16fe18c40e78c7f002a0254008869d21bd000642a8bb518322ddc32581cf189621fc010807b0a9e005447480111916000446e90de894318d435843f18caa3a147b980eb07e2038c010807b0a9e31a45d1943b184a2f040eb895b000e13721f8c0e3181d06c643a801081c701ec00a8011000a038c61a86551e3a000c9a48b17000a30d432a80212a8e01ec2a781b1123a2ef40e2cf29000e273a071c0150022039c32a80e281cf0014307802100f6153c6008c3112fa2e540168c171ec21e8c6be8a6714d629b44ae89ed145224ac42b805501ce2dd425083810086140c0e284fe879b052c1e640218a0e00840028c3919f2141c1f8429983fa337a146c28d053111a6a36846912a113cea008d5c8013035400441298caa04a430484f1097228ea249c20b0f3511f661c864d1f6e25f203dc07b00aa220450d44219a7e240c21043f1826e000c01080051f9d0b9642b805485b7216402a41638b3a287a094c65522f103d6429805480f7221c44084d105ca11f42d1807b01ea222c00181291ffe31a44868fe1110a100432a8162825303d42d1800300f601dc23e8345110a04a4200865526fe1bac0b1c003109e31c463e80770d3a222c937800325be3a0c5358a2902c6213c6058b7f039e1ce43258c2114e20e4495a8bbc81eb168c03d847d2956152400180770dd61a7423e8f671116168c96f807b01ea195448e884f0fae2dfc6108bbd07e2192c35841d78c96190a07ac40100f7168c4458077000611f407a81a51ece54f4442849325be13cc80081d700f6203c12a8e0309ca04443e387eb0fee03540ac9241127a02d434e887105b6189c15f83d9112e29ac51488512511075e23e8885166e075ca9e865b124625048c7811104aa1fac7ec8107057d13ce445890d1b123544a1a449388fa000c1cb8cf31a922af207ac2e5110a01dc00185a30926222c279953d01ea21446218c03188a2ed495a8b9681eb11f432a865b01ea4a0c409918f0f1e18e232dc47d1a92116c22c834d0cea004a07ad40708fa3d9ca9e804b0caa35446a48d4f12461e4c12a810701ea13c4037865a81eb11f482580f50d2a196e21382be8927168c445800308fa0e448008493121a357455e45a388fa141e7d5899488fb22043f2887b0022221c23e85a30ff6141c32d8cf70fc1141e0018011000a1424283884f186a0fb461c8005186211bc07384a116ea073c75a83f11766193497b47fb90f600440028c01072e3d022d1c003000a234497285a318011fc65108c7e8fcb21ec3f2447d8006214423e8c2c8fcb0e6c4e28011000a22045108c348fc700443f0c005187111f6002887b002110ee0e3843b08f91f062a78bf88f5b000c64b479b8ac61574433477f8b1e46923a6c255159e358c06747498ca6432a3a1d3e31a1d1c3e8e9893502021c6ca8546f18a1e007a377c0dd23bd19f68e793e28cef1d2c71946758a364302335c38b06a919160868e508c83178432c8df08c67042431240af8bc223bc05741f583ea266a2f3c83d0e9a20fa2eac3950a0917464838f6b13ed16f618c89208b67178441d4573920e15cc11f86d10bbe1fb43b1849b108115ce48382811d7e246441c8f588503241c14088ad25ae2462225c4490895115648385db0bbe007c9408d4308aa0c449a2456986320e7c25244f782b20afa251c7d30b1d127e73691631985124e4428bea88bf0e2c6fe84a3262e06b49d244579aee266a06cc66d01b24f6a081c66d0205111618c8cea85bf21fc03b41e190c23212050c48503c202840dc95950a2618920f0c7910a1a06940f08cad044e262483e9495117a15a44e441e19e46028c0d28dbf03c2111451541e190ea115c22f887f0852078409b8a2a83c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d4034cbc10966321a022c001008319541fd402d800200b44768068805b000401080190a4a35446848f3b1496123485c4021804200b461a8001187244bc172402d805a216c02287ad0082296a022d441005b000432a8045246a31fc0168a20808b015450d802d800223b46a84021800a004443a800509a1006600c8021182e00143fc4021804200b402a8041a4260002016c019004200044768d3f068a00b406b8010805b00147af4021803200b400083972416004400280211fa100b600c8f3b0043000c000802108423e62010c65f00020e5c96d91c90fc5006600c8021000201040444021800223b44cc40198032000460c8655004223b44354021800600044728019183219540008d1501e9006616d801900020e5c538401980020b6c1cb8cf31849004e00083971f5e33cc293893904ca4ebc12b84ed063a4efc2c8838506723fac28b845e8003000400c80132171006602280190026000443f88750226141a00cc001181e004c02a8857000231fc07180f30caa00b40098019004221aca3686390a32041403b809500223d4c47c89610b8e013c3008aaf0dae22a4ab58932812b01ec2a7801300aa0d84000809526ba50ea082c001004221fc43c890c81e7038c079802d00260154000809500f6153c089943b174604a40e78f53016e264445d40f3805a004c02a80010032025403d854f04be044ca1d83b30252073c6ae80b7119622ea016c0190026000401680f309e600b4009804510fe0004471811308f903ce01680450cbe004c000801901e60044471940110dd03ce00087e0805b0114457801300aa066c4c28011000a3dc404a807b00020114457898513220064008933b10fe01dc02c8a6d1256066c0098055004237e442b8afa8027004c0028011005a0004079402d805a05e400c953d26a6004c2f483ed012a53340028011000201ec2a7887900ee1a6c2a2943a802704140008c7f18720224016800100f621fc1a3927319ce21d428d81090022004c5509262820b04141cd802d0002352461c4105820a14943c2802d0032000408983f118710416000812d00023092073c0c507b64172071c00100322f02031c0e90d2500b6016804580020222016c875000221fc00c802128690006000802d11d2018c9358d51008a00b447480631aa2192400a80110032025403d854f00aa140442c800716ee550c6014063805a3c7443f80150022001403180550a0e2164a674063800200b4aab80150022025443f80770d3a0e7414d83ed04fd01164f18718805b00840b68003000200540088005003201ec2a7885300aa00b45d98c011fa2001c2188179139e42c2016c00310a601540168001002a004400c809500f6153c7b3935300c604140228baf16d610c490180e3128d011600c8001005a000c429805500f6153c04a801500223d9c03181050caa35440258d491a9e008400389cf282e039c0228c0881cf001c4e78b3301ce2da2082c6551aa2005403d8d2f124611a4272808b0212339c7989223001204443ef888881cf2df495a8ddf01c701dc44182ae80c7214447a8bb5172e2ddc00389cf16b500b6001800110a654f402a4001804200040b68003005a0054008801900f6153c4278b1726922ef47b381c4800300b400a801124d63c7432a866f003202540008104805b0054008800510b630d442787ad1e3a00540088005004200b4284885b186a213c3d680630536141c474865f223a038a031c0150022001478e86632671006600c80630752059400a90c30022039c0028c3510aa30b4a6480e281cf5534031c0e7074e076c6a4801900c61fc443a87e280c7076c0738019002a529c96080630021076e00c840101ce529c10240e78032039c0b280e314b605944e0801901ce0594071840082cb006463f81650022001461c82e5072221546a48c4a82cb006400a80f390ea1fc2073c01901ce03cc1c88d8914e200b418f84dc81cf039c00c83a72a9239c41388227005a22ac26e40f381ce0c8458380f3002a059400194ab0a82141a0b2c01510fe49ac1a540f382ca21d40794165960e008403d80f310fe4cc2073c0e70032025403d854f02ca302c5bf81db00aa0dac63f8015002204344a3935d03c1076e0b283910032076c008800514e230d20edc019170105960ed807702ca001400888751441076e00c802110fe4ac400184a114e1059634182e505220e4473184dc81cf00640ed816501ce00b47b6850780220d2c00294be81cf01ec2a7801903b600b403b8165012a008428394cd0a2a00540088509000a25f414d8c3518022dd407383e1039e529c75a86eb0005145600c887d0fe1141e1c8801903b600b40b2887709bb008400885091d2e0a6e010800512fa01ec2a78c011afa29ac514809516ea073c53d829b0e710a461c88a70840b006470341db90fa13746a4887d003210020b2c87d02ca0066129801882f71eec4ed87b88033081404a801918060a44625401982f600440028095004201ec2a7878903b600641d38e711a9224346008b75265a52fc43f920300ed076e3c4817b00420e446c48d4903b6243200cc78902f62c1c00c887f08fb2c1c010807b26610d2e0088005004201ec2a7932d25dd00660088005012a008403d854f000624344358d510032300452a8b7482f705ec008802104fe05b4326417ba1fa0d2c69f817b1196) (ReplayFast.packedGroup 6 0x1c8235cc6830dc11ac634186da8c371a0c30d401b8d06006a34bc6830db115d6341857482cf1a0c0b34077a64a01da0adc15b00ed15ae2b580768d2b1b1403b415782ae01da0b0c16100ed1a1636180768d031c5403b467f8e0a01da33dc70100ed19e637f80768cdf1afc03b46638d7a01da32fc6bb00ed196e35c80768cab1c4403b45678ace01da326c87900ed02a64438076804b0094054464991de368a25ec7db097903861cf80e08c8714643e1463f8f523c02265cd810995148650385208c6f023c787436b86d64d720d4c6fb035118d60368ec88c630ddc6eb400d8cae003207dc65701f50c3625c830c8c5f1f24a0f462d9c664b421a7c347069d015e33280568877235c21d4175804a05d2198c38f066117be0e98d02804f009c39b402980521cca064c71b019102862f780a08bab37f42ea435b91e20d6a173c8f105cd074e47781d28c030e2c9d245eb90262fda2f2c66d2a1117364098d128b8f1a6c78145ad895a3e922d1c6d51235167638588d88b23011c14d458ba7c205b22c1d30902c915ee25c89888acb06bc92f4561808e0b6a0eac0490ce603f40ea4555a506259a0eac24f009207522a9c69700ed07566ad81d529222b5a0eac24f1bb207548fc8f3e8a9f09447e3824b0a9d006699488ef00310de65e281e906f2304a2a7c10107320d6229ec83f10760c441024069a7c601a2000c0010a79152600085528a8b00042bd448f8002123a2a0c00122fd149e00089128a4b000465042a980020aa228ac0010f4d0bce00082f28a23000446d450f8002233227ec00109f914260008ef680470004011450780024b62280c00124a513ce00087a489bb000431b44d180024c8213ec00104f90b1600082c48943000431f448d800247ba23ec0012b4111a6000958488bf0004ab2442180024ef2200c00121110ed600083b487f700049cf43f18002234a1f6c0011f010ef6000900e8777000480b43b98002327a1dbc0011e690ece0009102875f000476343ad80024a2a1d4c00121410e9e000916c87470004316439d80024c021cdc001260d0e5e0008a2a8723000465140938002024a1c2c0011d450dce00090ea86c30004585434b80022baa19cc0011ab10c7e0008678863b00041dd42e580020ef216dc00117490abe0008c6a8537000456442918002304213fc001121d09c60008c8884df00041db426580020ee2129c00117bd0816000890a83d3000464a41e18002309a0edc0010cfd07160008c4c8363000464d419b80021a020c6c001187505e60008bc282e700045c2416d800232020b2c00118ed04b614483ab009904a6000887d18d630ec094812d0c7a309c8d78f34825b00040948c6b192a21f4237890b1d8e04b443e87ad0dd604de4418076825b000461d86ad10fa3cd440491af184e04b444a8a6714d628245148e770e6a31dc2e487db107504b61f088850f8104a60009310822702144cd8b6f0c11032628780c8822300045d28b85070204160008c6b192a2fe49018b84820700049cd40f59ca23d445f740f3808643c2071c00106e62f7cacf8c1081af00046268c271876396463b40cb800221fc03b82f3192a3ed434540958002025204bc0011e4d02560848f268113011c03dc001191d01a606680b480ab00049484045a116152c016c819003d008638483930632114c5f48d430a9609ea00cc049073221fc2f086730e1a03f43b2875d0aaa06342cc81030dc100560008ac917f232240a681490f35004e0e885990dde32942af8405242900160008c6b18222e145e18c9506ee480a001c0470f59000601680151896000443e862e800300642928003000a0084aa6804d005a0004009804500aa00b400a90a68027000c00280212a9a00b40008d6f0032149449d80131a8e3cea022cd9f008a0eb46b94045808a000c002807b00425534016801500020e8c6cf8253246e222404288ed0786114cabc9097035a0222022c0150bc9010687287c4805b0014001865500024c0c02040119a0216b2002c003000200b400287f5002100b661c8015800233d4001c0450006000400a8d1901e9005600a802d0fc501160d88015005a1f8200ac015004200b400c8525000233cc772912f075e19ec1378044802b008400c85250002025c01680150022001400080211faa2dd400c8069172a010c5d9837b00f6153c003898b0a4a30cc654858b0f5209cc4d682351996449c0f48c3680d3392c00040458002240c001886d00020e5c07a402d8002011404a802d10fe21e40b98011119e01a47d58728805b000404a88cb1ae601140168069002a3eac679912f00220d7c02a80cb10fa0434acb80551da201ec2a783e700aa01dc34e858315065212065c001225e015400a80111f5602540228003119e3b42034c001008a01a42f590b880d300b40008095119635cc00c85251aca01ec2a780cb28762f045d18c7506f601a476c8010819721dc43e8fdc812b01140108001012a481c9a34095808a0254000912f00aa565c04a8015002200b4000912f0196043402a8cf306be011403d854f1dbe299c4d58cf1290a08442c14095805a216c2b087ad10ea216c03d85610f5a04dc634887f00ee044c008869d2729022628884aa808b000432a804500224b6c02a88751435011601680190a4a000432a8ee500f6153c022887d240e3ba46b2835f1746)) (q (ReplayFast.packedGroup 6 0x1eb40cc83bf055e0a6c1d681730c9a1a6c74a8a25144611ec2be43d18d02195400f43c18d36264c74a43ad871e474c17c8d7b02023c7c3a640e191fa104c117944b0c9a038445681910d6201bc11691e71af64f520ccc42908623d2c8e98291071634f4773866a80530eec3d6802907820ecc3ff87cd0f960abc3e383ad03321ca447e869305b608441e88a2f204636fc0f043d19a3a0f244fa83d902e622b434c87008333201c40287ff0536269c4d78d1d14520f241e888b107b20f6c1f282910b1e23f434985fb115a0b6c0cc86990e761cac3bf43c187761eb43e383b3075a0f04326443f8ed217a40b984a1018a17d44fa846919660b6a1e0c2af05361a6c380817322b228145078a0913e20d2433388b70e5227d41ec88cb05b622b4659831908b90eb63e682af053610fc220864d0d361c040b983ad22b21d146f743ad8d361b1c50e90ae87130d7c1bd900502e500a63d6802908620a441e0842907760ecc27e9007055e05cc38a94ae80530a5c1dd87cd0f960abc3e383b300520f641ed829111fa13f445686990e0a1c040b989f51d220b6c1af8319151100a61d98345077e0a6c38c8147075a26f451989ab0e5211bc27e906d065252bc19785cb02e602fc4db905900520e240f087a90ee51c661d987190e5213f419494af065e0d7c0b980b702ea0404257835904aa02d2394c2af0a820a448628fbb0e4305cc7ba82da8e330abc38ac7050e231a6c3264705935e34b480f81730e033dd482c82db0e56078227ec203042213f416d46c7818e28244d585f70eda41b2349c8fd22551a1e1bd8172878b1abc78d43078ed201ec22f83070f8e09c433b86ff078a063447e88ad155e0c5c36a83b313e64db22d8c60507750f1643d87c10c9a0ce43d687cd0f960abc14d83d9114e104c0bc85b1100a1ecc34389bf12f20f12343c3cf0792052436343c58f62201c40287cd0f960f122d8c18d0f5a1f343e5829b07660eec4f9860503c20b6c3d482110e0a26f450e90af0d2629d42c7814b0e02199c1e488b70e621a1c14a82970bf6018c27d85b08e03052c21f87008d270f3c3da86928e0b28cc4d5877322320cba380c149078e172c3a2894f0f7e29044d58329065e0dec88446ff8cee0eda37bcdfd10c50c1e3b4845f060e1932377c84f02d91a3e42881c4860f1da422f818d060e073643d87c0838f07340e38796877305e41dc837308ff259c16d4307855e19dc3d686eb0a820a4413887cd0f960a6c218830714e622dc40288070f661ec437b83cd87920f441ee83cc860f19dc3d682af04e21f343e5829b060e11ee4dd86eb100a201c3d883c58d1e1a7c23f4307860e1da422f889f147e26ec4cf86770f5a0a4421883bf055e1bac2a082710f9a1f2c14d88b714ea29e449586ff0f7e1a2c14a869f0d2616a41e289a508f61bbc0f093db02e62d3c0e7838128391bfe3b4845f060e22844cf86770f5a0a44218827100f61ed437f868707a11bfe2a082af0f5a1bac1488431133e214c12988b714ee28a442883c9038a0edc1ed89f302f213d40b983611d250c1e2a0829104e219dc3d6876900f6117c3e687cb055e0a6c3e3887b067219343e08431060e22b434c8aaf0dfe267c4dd868f116e29e4495868b0f6a214c34690af04a6052c3a283c907b605e44d984f505b63cf40b9468f900a201c3d8868f029605243cb46ff8f5a0a443e084310a821f34157829b144a29cc42883bd116e07141db87ff100a201c3d889f30d16259c3a78a1d05b60d844d584f51f7605e2183c7ad052221ec3e084310c9a0ce42a087cd0f960abc14d83d9114e11ec671830714e622dc40288070f661ec41e486f7937e25e4857847f8d26163c1e6c14b0bf50c1e21887cd0f960a6c4cf86fb0b1a0f3418388b6879b1ecc1e6872e860f29e44958a750f9a0a6c3e584310df616a44d28a3f0dee07849ed894502e6155c5a781cf0f7e0e0423f8295060d1bee4dd90ae8def267c377c7cb0f9a163c1e483cb0f6a0a5414b814b01d217ec26384fb12dd11ee3d682910f8210c42a087cd0f960abc14d817910a20714373869f0b5216344d286ef1b5e267c7dd83c905b60a543d98307116e29e41db83bb125627141af847a8ddf1eb414887c10862150415789cf14e62ccc1de88b702e60edc809872f1d4a065c28d86ba8dcf10c43738a73116e1ecc3d883c929761a2a373c99f1376100c1e446df90a6094a33bc76910ea117a061c0c30efd17962a6889b071623c40e9867681a71b6c43e887501a61b841a788b90bca1b847a583470f8e36fc044908b138e170480d8257292e4024a8c45c1904217043c840d38db61b9c43e8875008e1f1c22f807b1022271c3c88e6504aa1deca4b84b90b82147400f949d00e2034c87045c18b8216d480d86de8dcf21d443e87c70db6114c49a8461117a2314231804708be01ec8a380a30dee1e42370c93510420d1c77146dfa28e525c4dc45e5821a015223ac42f02960f2a177c2ef0bca1fdc6c642ef88ea0bbc3f5907e84f70e4c18c8dd304f612aa36dc04702f11b6640b889a86db38cc084920486d30db4129836905b51b5e0808cb5104e4042362c255153919d6127867485f335ec17c91d28d873f1c12846498cb21922321c2550c85070ea2889308353070c0d4463191a218c235fc70717c91a0e34186de8d7b1a0c44446bb8d06) (ReplayFast.packedGroup 6 0x299c5358a6d14122574514892b0be21654260916f066205cc27f87030b4e3a5215cc2af05be063434d829104e20a6c7868a61012e267408188810f820ae416f869b0dca38cc346868b215e0b540a5874485730abc0c6829123fe05cc7868a671412059423d91830be10aae157863d052215041fd83731e1a41746e18a67018e02fc504909b004d07f60148165022a1eb43e382ab00f61df44e388110ef61e4415c85b503f90ae6323883f04f22fca155c02902ca04543d687c70642034c03d827fa28e1df44e388110ef6088443282590f221704a96883f03fb14ec8044115805205943e381fd02f20454110877c822b00a40fe81790f8e0594ace807b005209c408a818d05c207f40bc82ab0f821f1c0b283a704fe22bc15c832f0ef6285477986bd056a0aec17885130af6372c276868100ee154a178ce432a0a042430042bb942a1dec10294d905e215ec31c42b982ca1f1c3bd84c1057222bc157829b11160ce41978a150c9a17c45028a09133a42bc16b805d05760eec49181090c020a44218866685730abc356869b0c9a07a2155c115031a0abc15586ad0d250aae014816505c21f1c3bd84c1022a0e9c0c685f1140a00a40b281fd02f20b843e3807b0efa0884a4b877b115e0aac1df8115031a09c4157887b015207a437587d107120ae403843a7831a0abc250863d0362120c0f04389915e267434683b30776051c2c08a150842101a15cc69b09820a6c27184e9014a078431e85f1140a347c504899d144a3cb4371868d0e7225945c741fd80f61f1c0148165115e07f43e082ab064209fc16d82e1022a0634157832f142a0eec21083890efa21ec10181e9015214f435683fb1b850ad64c08dc70d02248a155c87b075d07f613f82db005205941708115031a22bc15583a7075e15040fe90b504060ecc15788af0a7a0eea155c27f005205941708115031a22bc157827105360ecc1dd82ab056a1ab42c3867c856b09fc08a849d00520b84138807b115e0ecc0b283bb05560b6c0c682af0536248c18381090d02371c30f86250a12198427c8f1703c20a441b9843107b6417406380bf056a01747868dc325d229ac01387b5098a25b215ac1650f8e15dc277877a85570c8415582b505721f4415d81e900f642d4491822b17e604243628f3104860d7c214927b0521127614d8271055e1bac24e8291115e09fc08a83bb07660b6c014816505c206343e3877d040614f63d09007071202040b9427f84fe01ea24ec3db0dcd09fe17088af09ee09fa096c319025a127227bc3b30776097612e824f124604246b3427f85c200a43e38115115e09fc0b2914702f206344578813077610e62a08291115e0abc21c87c1084238ec1d944398862431442881731eea071213fc967077507f632683ae822b22bc01481650f8e045413f807b03fa0edc3be88af087207ec1d983bb2a06090ca984439915e0ecc761877b0776248c21c86bd00ed10e649180e5011602d42ff86bd07a2187a0fec27f00f604540148165115e1f1c17081a5166e1df41ff8ec3065e28542259009087207f429e84f7124507f63be956b03fa54c4038815507ad14f672184ed09ef022c083829907ad13b6941853d25b910e6a5b8ca71e1613da197c8af07650b8645783b6851b0b84146431d90aa071213fc1150052059401c807a84370eec1d983951d4a404c0fc8260822b22bc1db811502e6086c0f4802902ca06943e3827f155e1b5403d90b5058e227c9b6427f915e19341de868f0cae434c7529013020241cc068851b1e62026435d4115843607a40148165115e1f1c08a843902f221ec680832f04fe213c0b681a5228e42d459b822119c61dec9d7923909ca455c0ed831d0012248a21cc4390f82086c349443984e2086c0f48291055e1504599843107b6273c4e6899f13e20f243d98339116d0cbe0088ce309da360c305421b8052059445782af04e20a6c3e3888b00f61f443e7820504361a64447869d0d66163419784390de605e221cc1150afa0a44157854106ee19dc05b860b09d6078421c88eb065110e60e789af1b5e28a44e78e550c623e1c21c85d68cef0a441bb82af065636bc4e78b4b0b2f02a43e0432f915e05941db81731b1a22bc4458205166e1df43bd936d09ca0b1c233807104f2036c869840c843709c43e787d100f61504148802902ca17a4157829b0f8e1abc0b9867702f20fec7868a6713561bd416d8b370efa329c3bd8203043605ac272832f014a25342cb46f586e623ac6e14677915e222c102867702da21540e283f70d63215c12946af915e222c10282710f9e1f4403d85410052059415787c70d5e1ac4379c677076d1b1e08a829101c60e0495482da8cef06948a386768d630a440e7829b02f20fec1bb8eb503da383c37a86f3087203043cb46af822a36341b046778efa2cdc33b469390f607a233ec6af00b9029e32984eb21aa45bc57f8d01014e01bc34146778452119a2e5d0110c3e46dc33e405d80ba1f622bec627094241e41b0447b8c4e40440d8445da0b20eea014c76908be00a40e644418e020eea0d5c8fd03550c1e2f482af094218f448881e080531da422f83390051066614b802280531f1c13887cb0f9a1da422f807b0cee0c1c1df85e90dfe0eec0148179076603840cc83e59e96364c127944502120bf4a98811701c9066614885e90a82))) (q (q (ReplayFast.packedGroup 6 0xeca170c00f0bb6241c3e382d5902620ea0c9c1930efa121ca2c4215818637f40aa83b32036025a0aac00f01861f1c0aa845f10ea08541d9429f9bfa12a210ac9071f8e113c18882151dba22b210ac875047e177c98c83b6835721d41d9415581861f1c0078907042a05540d5801f062220f440c83b6842b176c2e2883a835705b4385831c82ab241c7df848503be06ec69e8f311ad2193c3be4153920e054c2298dfd0bb64b5c0388a8d10260eda0a9c7c102a605542a981ab097615c20d5c9070bb616fc96b93a282ab241c45681e902aa007c2ed92d70eba24e4038862702f20c5c54684a510260d7c0b6816910aa063432881c482ab241c0ef84a9094e1d8c0df883502120d443c982e082a71f040aa8153003e059c2ed92d682a7241c45681e903be12a425387630ec20c5c1af838b0bc2189c038817902d206343288ec3038a49540a988551cd605b20aac90702aa077c0ab911082ab241c00f85db25ae01c471b8725062e2a34252881307262bca058c0b1015102ce48385bc81631f1c0d580c308be003c0598881120e02c430283191ba60852058c3ff0bbe06ac058817903d2241c0b982db06f6055414f82a71f8e1d8c3ae81c10c4e196432881e1031a010c062948a854f0c4417d8840853f0ffc2ef8447120e493c1ae849711c2185c3b1415587fe177c0e28155263207fe42a816c82ab0ffc2ef890702aa1d8c0ef849b054d05561ff8447120e248424a8a6f161e06ec7df40b3801e030c3e381ab08be02c40bc8447120e05cc0aa84a9094a07940ef835f07260b6c059861b07ae0a7c15081ff00e2010ca4e81e08167111c48384a903be0794153883d011e33b417b835d07ae006e00d80b2854f241c7bd801e82ab003c06187c70356117c0588319062e0a9c16a8311088e0cc400f815507ae0a643be43318bb64b5c9178fc705c30c740b642d5816205e40b9831905b60dec1888317088e241c03885df293a078402182a703fe0f5c30d81b7239507fe038949d02e60a640ff8abf0f020d740c6827d098203ac1b142a784561df2058c447120e0e2c1fe82eb14fa129c252833d045208840ef8311054e0f5c054801b01610aee2ed867b0ec50ae608381be855b06348c185f684f3189c70e827c82eb17dc25b817484b74a042ef892e847b055c2a9423786ca05ca061c07b0186003c3e381fd08be0eec4778103072e20444e38dc10f2220f403382790aa105c637e85d68187003c3e3823700f6030c3be8ec3292e08840428535072d030e13887c7001e094c11b823d00f605c40f48291018607840bc83fb077a1eb416f88810f8210ac12d88eb08e1096e3e087cf0fa20a6c3e389ad134e34741e583c9029605243da8297052a0bd407485d709f6460c25b41719c8221ec0b890f528ae42d211ec07b001e094c3e383bd0f5a109442b816c846f117c0fec875077505c6328814f90b2071208ac63519c5030e00787c70cca030c22f807b11f61b3472085e10c0e063ca7c80568187003c177807a801f003c03d40a78a1e404a04ac2af0522150474a40298d123e740a7400f822a1eb443a81150f5a030c05388f1005207f43e38171001e0c6489588451ef6206400f8097020638cc04a8d56801f05940f487c7001e025c2a68102801f0b6c0c68173094208dc0bc80970efa08840078102846f0b7c1bd816903e722043e04171822a1eb4061818d014e00a40fe81650f8e07a4478816d063a05c418c877b108a164c9b6417191021f0415781e10c7a0b7c478810308a6401c0eb81731c66230c3a585e506be05a40bc40c3814e00a40b281150f5a23c43e38171022a1eb40618545014e00a40b2887503fa1f1c08188811b1a025c478854b03ae38cc38e88c326160c442f285e300da25fc37b40c3822a1eb4053802902ca23c40fe87c701861b9417982ad02e2040c0ebcd430db2122a0b8cd8d063225c43bd400f8bca003c6ca40c3822a1eb416f82af014e00a40b2887503d21a740fe87c7012e22046c680c312f229ac0818895073a179488d838b1b2a0f6440c86710675030e05381150f5a22043e082df055e1a7413887d103fa05b4014816505361a2c3468403215e00540a581f30e8a0b5411e80c302f20e749748a6714c210a44a48103046e401c10182db009a156a061c16d0a72096c6ca86b0814f07f404b81150f5a00a4061887503d209c43e787d103fa1f1c05341118d1642fc39c406983a2139432b81d122b6166434192f5030e088403440a782060b7c157816510ea07a434e854105220a6c44087c102e2299c53589ab1452029c9548ec31e1605e4072885d1c66404c30f8173000a189c0e783771ec610b486f87170e7d029e15781e90d3a0a443e0817114ce25741f0854102da0b6c053817906e6370c101907f1a5607840888173000a0b9490d81d682233a949a89012814f0b6c15781e90d3a1f040b88a6d1256299c4f6895d068a183c1fb80a702e604441b081e1008610bc3d1850309fd030e08a87ad018621d40f440c383fa025c3e38029022a1eb40fe82710fa20ae40bc82710f9e1f4415781150f5a0b7c0c6869b0a820a440fe802902ca0a6c3e3810311021f040b88a6714d6282451482e105760cc40b984a1039e3a542f9873f0dd2030a198c38f28ca0cc2170c1792552059215dc18d0c7a0b6c30782df0d360d1444087c102e2) (ReplayFast.packedGroup 6 0x117c06180290042003c3e38134830b21443d641358ef604d450a892302121c2c2a3862505aa0c3209ac77b059a0b240468ef3026a137c27184b902a601c46588795102206145f984050d7a19fc2a94135859a1dec164808d05620b842f0949d064a01c40c590e1044239ac78586c5061a14fc172813502790b860468a3509de00f416ad0ed084e1084199835685934a0c4b387911cca028c8f1851713510ac61778b371d861df4166832500e214d451a840d12ea4384127831b003e4a0c2ed883e854f007c94190aa80bb003c02e818d018606ac0d7c6510a8e248a02ec0290f8e003c47d88ad07b2030c43a878500420d1402e82cd08320b2485a817902ca046416d8093141a0a1c1448399009904661b98e8d03c216b41d9405d8bd21f1c014800f11f6008445682a7018621d43d683d911160a440d785e10bbe0784038840b19c605ac0c2818b031e1f040bc84310562017416d83731d1a059485a877b17e6046202ec17900ba3cfc17e896680bb07842f4829b06be0172158c17910ea1eb414884310bbe01c40b585e103c217a4445829b05aa0b841ac835f05ea01761cc817304fa0314882905d134e26bc2c38d1d1a5a0f242fa82b109a6017217ac35f02f2078416d804f05ca04f432e8e8d101e0592170c1790f0a024c127834d17e604ec85a81731502059216ac35d06ae095c12782e5003e013c09e8747037d06be3e3800f11f621143e3800f11f600a415380c305aa0c3c00f81af037a06ec26641af8ec606b40d784cc85ab1f1c007802111f65362153c5db05a900a601080c3001e1f1c01485db054e0bdc47d86cd0cc62aac36886d305c2204c17a85eb108205940f0831505920b1c16d83b3031a023c7e38f690a3615d408b85430c4a05cc868835115020d0c0bc42f7801e00a42ed802101861f1c22f82e105eb023c4098967107e191c18d42e1854e0eda156c38f211d0a9e00780290bb61f1c4778183902e20ea059d3370ef900a6007802901661c243858215018502ce01480c3001e025c1d994e50e1900a6014800f03061eb406189350166204404b427980de01ac35c41838d1e00a60c180c3001e1f1c014845f10ea0edc135caab11f60594256847d04d6007c941830b107909ae08484ad03c2063434c82510a8e189413c81730ea213e42f88a0b13de064c16d83151089064e3d490ac830f146425f40298306030c00787c700522aac0c38193095a1deca5b8dc71b95064e00f8109155623ec43a88290b66064c42087510a8d064e16392990f01061e061887501160852014c0c3001e00a400f892303260eda0b8c751108100a600787c70186060c1358331021200a40b894630d7105c60ec8187037e118c1db4029818604240cb8183001e1f1c010826b066207a434c829104e20a6c153816b03b2061c17a81bf12ca10a421086e10f821eb41c283e11afa1cbc5338a6914c2282452189f11a3a0ab445b83cb005205c2153c26b0662121c35c426b80de01ac35c826b0212151c31287530ea2196417d8519108a372c163878284d70b7c10ac923076d060e061800f0f8e1b34367914308be0bbc0c190130ca249442a3892303ff147c4c68d2b0c1208a476d4193926a16e20c1c1c5076624d4059881103fd055649a80b282a71dec8f18790816723bc46440218186003c3e381550042063405986cd2286117c18b8153087a060c17b82ef0d9e1b2c49c86510c3e49442a3907b1f7e43220c1c00f00420634059914302aa241c3e385db05c22a340b685c324a20c720a9c0c308a60cea059c021031a0554007890701861f1c8838173016202cc0c1844f1bfa122424885db1c823ea422f85bf0b3e054a0c1c00f0166077c0f28907004206340aa8183082a15cc9418847032605b20c1c7c7001e02cc0ef8fbf02da00840c68155120e060c3ae81938ca20c720c1c7c7001e117c05981df1f7e241c010818d02aa3c942ed875b042a41cc13540b3804206340aa800f120e1d8c3b085db0ca20852010c155001e241c06187c70bd2064c01088ad03d202cc3b187610566177c2ed862702f237f425484a7062e0c441af839500e2007c0b980b10a021f04084816902ae06fa059c1930f8e003c4838021115a117c0aa80c303be079c05887c11f7e02cc22983b6816707942f48907016605e4159856912720a9ca4e83ec8167079c0b981e5120e22b40f485e9000e256c0c1875d0c4e02cc16d837b02d20bee16f83b6816702cc247418383ce05cc0f281c1120e17842ef81e100e2060c18b942305b500860c98155001e008443a836303be1d5c17d828086c7003c0108aab062e030c43a8193120e12a419dcdfd05c20eda14fc907108a3dec3ab829e8043064c2f48155001e241c06187c708be008417084251f7e37f40ef88d5094e0e2c1d981df120e12b40848dc71e62372c32787828043117c0aa800f01861f1c01080968663197c33780708327064c19840b384a20e4c55480b3009a3dbc0384193801e34e422f87c703250cc606182f70bd2055400789070f8e0cc419d84ad124611440ef81091c761d8c69e8f311b8e177c327912886771f1c00780c305ee0cc40aa8021876e241c22980451a8600843be8671231d0a9e483817907160acc31d866b054e19c2198c155001e1f1c22f88750ba2077c0f385650ae60bee94183b685ef055410a80c30db2)) (q (ReplayFast.packedGroup 6 0xce42188193016e00ec16d80430f5204944ad895f12b22574518899f1376252c4f889d1144e22dc79e857f1caa0f343b787b7052e131c031403b8f5a097c1c6803a83270d840f087ad02e6017446f860b06820b6c260820300861ea43bb8a2f146e28e44f88327034622dc0c9827304ee0eda10ac2370fce0934303821503b5093606f93ae842b21d43f3860b238213949d78009042908de129887510a61eb20b3c047052208dc0b3824d05b60e040b98f3301ba13d433682cd19c62abc21a424d86be08dc0b388750f5a0a14557824d01be01c42d1868e849b0cf430584e719c5059e43a8185038a193411b829102ce0374026887b04990a1620c89b2849b0a443d6823702ce03740b9838105b60d7c126803b80760a141358355288a0bf408b83b6849b0a4411b816701ba05cc1c082db0f5a0d7ca2b824d050b364c377424d85b61eb4084824d06aa09ae4278092849b0d4c97c846a82cf0d7c19f833d059a1024671841b155e434c303860b02e613841c082db136a45c4072921102ce02d211bc0e303ee157c1cb41f786d20dc414841b383ce19a4181418384aa14da0a0c6ed0bf504b6770884b10464762073c8af076e06343d7816500ba1e14256847d02820b6c0498f7502e6013413e85f11416332c3ba8203025a0a2c148835f071a039c0bc414188fa07840c687af02ca017412f84b5009e28dc69685f70be202dc313827d1d16040414881411bbe0e3c0bc40b38f5e02cc1de887b0f82213c0b686630d9a063455587ef0d3223ec02e829b03661d042f085db0306078423e82db04d60c540e2883d0df218ac3ff8723140a17c20d9c0b3077a213c0b68aab0fde1b3447d88451076204c197830b1f8e09aa0c1caab0fde1b3434c87410bc2176c0b1826b038902ce1de887b0f82198c3668aab0fde1a6447d829b216a52dc3bd820304520b1c16680b305b615ec0bc829f0e821d4430e829106e6071421883db0df20ca44d5866682d7150c210838682c701740f08165031a11f426a84b482730ff41eb861b015104d63518eaf294900ee92d8084805b0aa42928285063200ec11b83bb11e20e9401640f78cba027204dc65d1f8e060c04d408f81ee0234047409d9f8e50c201dc0470a4a0aa411b828503660d7c0b583190092160c3e381e103d2058c0fb82af02720eec16f803b031a04d47a8839714ce28cc126403b82d608dc14283bb10fa149c0fb82af0a4a0aa40d981e911e2058c1af83190092078404e81790b061f1c31e82c110ae15140b683970a9600ea126c76f0eea1e74101816d050e3cdc124824d0a324b74068813e82731494142813911e20eea09cc28f0a4a0aa411b828503660d7c0b5831905623614abf813900de475a158c16b0a4e189c0fb82af02c614941548237050a06cc0f481790b061f1c15882c1031a195c1cb42c18d5a47a45338a3314121dd419185f8856315141d741f78a4a0aa411b828506be05ac0fb865d072d07de18c8ceb00be241c0fb81e70366238414787fc82c70d7c154823702d60a1429283190092130423e8163120e079c675866903ee0c0c02f8af700e1058e0b5835f055208dc14285250632012423e84c103660eec43e915d072e195c0b182de83670c6448c88fd036504d618c88cb056204d41d742b1919621d42a2957f094a22044bf428f90fa0eea024c04923ae0b3c147416382c61a0c3014237813a409411b8178850b4d3403d416b808e0eec0b5823f8fce01ea0b5c52502d61004154835f00f60c643f488f12afd08964118f2283ef0c4c16893c682d705ac9a6816b00f506ce20b82c082d70274154852506321f9c3fb87e90fb605ac29383bb0b421f1c1af82df0db623c440b83672afe34ec421829b03d210a422681e10b92176c3e082af0a8a1a747a8897b03ee29a414b8293052a00540a6814b0bf6008c261858e805b23c418c912b1ef600b20c1c65d20ad023e18c808f0bb239a414241358fda246411f82c081870df42b0405d801e01ea014d26129a60d5a007c0c3001e1f1c014805d03660894158813511de0b2432c8183126a011408482f50c49060e47785db03050bd64c6877a859323bc2a38dfb008a176c49a42b18e120eda112c05d012d06d638380568367017422f815790ea0eda02bc8fb115a194426b8603031e054c4c680570bc253e20a9c4d7031e194447d862111ee045483d4135876e0176010805d08be0b240a98225058e01bc3e3800f01860b540458299026a00a40ab808d0ef60c3425c85470a3a178405781b5107d055e16487c7001e030c01082d501161e4440887ad02ae3f1c34741578f8e003c06180210052017422f82c905aa054ca4b82250f22204414881e9026a022c14c808d0ef63bcc3d682db02f20dcc10181b30f821af42188cf10aa6269c0a38d1d24d9041e03b81070d79054e3e3800f0186008402e845f05920b54046813501160a640a988110ef63bcc3d68029036a39ac0d986bd0cfe154c0ab8ac700ed06ce22d83d710a206dc0d98625038906d60468ef30f1e06d422d82b107ad06d635e867f0aa6055c71b81b506b90b8604681090e161894186876082a70b54045808d12ce0c6c41e883f0bc21d642a3815285ab4a0c4b38e65003e176ca9a883e85930174a97845e856306cc1ae413580ba117c3e381350ef9028e94187911cca028c889413580ba) (ReplayFast.packedGroup 6 0x241c18c839303c6155201cc3191bb5000e023807b000623f40fe8039082608bc1c580790fce08a44568487076101e600181fd00720e2c0ab8875076608dc228928304c2051c070403982ae21d41d9800303fa011c0598039043608c40c6816503fa00e402380b3055e05e443a83b30e221c0201cc047000605cc03c81650072011c0b980790c9a05940bc81ab05b60dec05982af031a020410190b480f3011c0e6804702f2000c43b805d03560b6c0f8818d10ea0ecc1318de114720d240d18a37064e28bc4ce8cd5076e27cc0f0860f0f0a1eb405983390c9a08441578271053611bc857820f00f220140bd41f1808e05e40d582db04220dec05982af01021932059c04702f2000c43b827103fa06ac16d8875076e0ecc3d681f1095a02cc0c6804f03c2105474581731502059485a892317e61e848c742618006104c11b82b3089e3f1c14041f180061b3447f865103e2246445281e51ba21d9c7e388390b4907c636680030ca2180c8b0841503e223fc45689f7082e168c181884715c6125c2b2870704c22632131c79f0f5205b44f981e0849b268c878423780060e2c117841311fa06ac33584a5062e479a0a3c003082623f47558faf12850386001838b045e06ac0a380e08463000c47e81ab124642d422881091e6208ac3278f1700d63e9c284420f86f6010c1f190f11342268c4f386c90b9e12c20ecc2af031a06c47f941ab83560224001831903fa21d41db8cb303b1078e0ef8451095507661c98f75009a37620c4c4e502b5061e6fe802882bf0be43388d7a828f1b149b841119222040a04ecb1f0ee1000e43a8877013a000c0238111074e0eda088c047013a000c32683f10522022408887ad031a0abc34d86eb04e20a6c3f3877b10f613043e085f1086228144f88d1d133a22dc16b8403100e20141e641198d5614ca088c09d0006011c15787ad031a044425081b10c7a07841de9059076d044604e8047055e000c0c6864d0d361eb4375816505220fc41dd86ef076604440bc8e13088205ca088c09d055e1eb437583f1000602540b98f7510f60eb204ac2af031a1a6c14881cf078202540af8111016e2894260847d0aae26ec0c385130d1a39ac0a3826281cf24447ba81e1014712d416d409d90ee0edc05180470f5a022413880b3000606341dd834511f621ec3e080e7095a09f41268f7502f20b6c08c81650fce1dec50a809c81cf189c0c688fb038a0e8c31581e10bc21d9c0ee81e32506246441d40a3876e011c43d87c10f5a022413880b3000606341dd88fb01ce0c8411b83b3031205943f390b50ef6028c45682cd05c2076420e4189895a078414883db068a046426982db1eea0622073c87b0c9a011c3e0827100ba000c0c687ad05220a6c1dd80890e4e05e41188165042a0b6c1d984ad075a039c0f0846902e61a9435087a9096a28dc51c832708e627fc2c783dd0526083c18282bc82330a441ed8118849b1974126426ba6521b0a126d1d3071e1b5a11fc6a528850276313827d1aa602742bd856e846f3c844f54231a04e15620e3c29106ee0dcc0b9854f05b502b607480ac836b144cab08fc7197d06260b980c506ee4542008c4590842207428d849f1f05003e33f801e800721d41db800307e2141c0fe81af0765000e43a8003001e06941db400f876e011c43d87c10f5a00440bc82910006003c1d9864d03120d7c016837519a60b6a0c4c2af0dd605e411f807b166e42d41018a150bc610c41ed832924f6269c18089f1070620fa0a9c14b28c105066ef81e0822b132c2fd400390ea000a02bc30f28ed00760e3873f0e7a1a7c2c781408007000c43d801d001e0044023829102f205943e082af08620ecc32686eb00ae29d453c89ab12563eec59982db02e607bc1dd4057916e0edc3ff8dbe803b000c43d83b30c9a011c0b281e10022003c15783bb0f8205e414883b7003a29d453c89ab12563eec5998720803b004400782910f820abc1dd83b70dd610c40bc88b70ffe21dc02e8ddf08fd003e43a81fd0d9a022447d83b309ae19442a3801d0312003c83087e7124606d43b0401d89ae1b342568115111a015c06d8918801f1b341d986510c0607f42a384d7011221ec47d88770022062426c9061009a011c00e84b91db61d9c14881e10f5a003c0bc81650f82054c0358ddf1c8208c416d826b10720a220c4c6510d9a180c65a8543097206bc28f411591f61b3433285e10af21d9c0c48606802321d40088507076600442a484371196194408a8480842b0e344e24167a74e3cc2031c6ed0dd213fa008c04710ee004201dc1850389004603d88750766059c11b805d00221a643668685155e1064680816509ea26cc16d82af052205cc0e788750f5a1bac0318173055e07841b080430f521ce45138a3312ba049405b8ebc802300ec782801100f5064e22b8070802300ec11b887511f61eb40088ce30c6a1944347401191f6390400887ef12321fb406f85290682237c48f403b8076037486981c510ea061201dc07b007621d41d9806393e60eda01dc27110ea1eb4157829102e6073c14d816703c20d8401d83d90812338c3e0857708622d3c4e789cd13aa267c4f88a291caa193437586fb116e0ea440383c90296175c149858c807721d41d9821502ca21d411b836103c209c43d682af052205cc0e7805d0536059c43d87c10c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0238165002e023c088826305b5044602382310b6205b2079c6050dbd023e13080470f5a0abc0bc816503d20a6c00b823102da023c02e82710dba04441dd84fd23521cb451c8ccb07f2068c534832d0b5226944f981e108de011c30291f705b603cc0b9411184c2011c0bc816503d21f041f38110811f22140238165046205b48d7826102f207a43e083e7011e044627e872c811f011c0f481790f82001c4c581e1002e0594118816d08de098415787d502220b6c108821b02e607f4047411186320442001c00309d909e60018278820f000c0834069800601a2143c0030d790a1600186968503000c1bc4129800604a2082c0030209032e00180ca800b000c002427780061442006c003001909ae001957e84d3000c22f405580060152130c003075d093e00190ec849b000c4bf424b80060e1211dc00322b90816001820483d3000c0f442378006108a118c84f0f5907f600181e902f21f041f3829b03fa08bc449848d0e5a299c05d82131466132a117c7d5094507f61f386b30182383a0f8c3d71146187a0eac6030c121a6405b8228838724d42ed81c2839b241c13481b307fd023e021824c80c3204419b831910862c8c1bf403f8cca1784030808f22860b4416588432506077c01f41c78e123b820dfc81111e244aa0b0c9cb12a1015e1278161250619d402b801e8303196c3af81810aa604dc2dd8ef30c0505860b081090d02116ca4681be836b04dc086417599b61dd43de880504160a32088c7c7021a050c40487dd1fd21e4203ec6650bc2447c3d5807d0369035e48381e7271a03da047c90700c21784842914280fb343475c928280e717846a640618cca018498e804b2506091c7a18311003d019603b81be8093084c87940178112000c00b804703d205940bc818d055e1ab4024802d00ca0e6c1488373011e0ddc76582db05be05cc5338a090b8e07840f7809710220ee2032c003009200b41a2804703d2063400b82af0d5a05e414d846f00ca22bc16f887d1102017413887c107ce22645338a61141234744ce928f02e6153417980cb08061c8c34685ab2766052c174807c80cb0edc024802d008e06340b2801700ca11f40394065809200b402381790c0a0b6c1bd817320b20eca024c003008e07a40c68017055e1ab40bc8165053601241cd829107f604a4765827114ce29a45048a4323fe05cc04782df0b8e031c7078dc303c202fc032820b042618bc2f8879b0362336c488878702d9023e00180470522005c15781e902f206341cd86ad1d96299c8ff8173146604a402e81650f5a023c0b6918b1f1621441dd81e105b607bc0e2408f8006011c1488017055e07a40bc818d07361ab47658a671412023c0f0847d0c7a17c2047c00305220abc0f4818d23fe05cc22e83b28093000c02381e9031a005c15786ad02f2059402481e10c7a023c0ea816d0c7e02ce00c82da811f0edc00b8047031a012423e8165077601ce00182af03c218f40f486ad02f200e416d82110f5234a2024c047031a005c02484a1036201cc2a6811080e7011c00b818d009212840d8845d076d01260bc804900e6040c00182df03d222043e0816900eb05cc2a6809680e70edc024c00303d20abc356817902ca01cc16f887d110201743e083e702d222640b98a67009226ac56f82da80e701cc0bc40498c0a012404740738776000c1d787ad03d20abc356816500e623cc5338a0913560ecc220843e80e746bc347403980720134127855508a211da00cc81111e201d200bc04702f206340e680d706be00b400b81e104fa18ac0e281c7120e079c22186c2802f000c06b802d008e05e400b829106e60ddc16d817304d600641d9401781ae0d7c02381790166005c16d837b076e01cc0b94017920e035c016835f039a189c0f88aa9002e0c641d181fd03c653dc167880d243a2a8c2198dfc81af000c0e680b3008e05b40c6817902ca07a40ba82df10fa1a8c02e822f05b608c413e80d728a2040a118c00302f221f402e81e9031a0b7c35182e707f608a4062809702e609ac081422f800621f402e81e914ba0f9c0f942298656083e6c8889883fb0c6400b89070726078c143824b19da3f1c81541f180922aa20eac00303d20b7c43e86a300ba37a20e6c003008e02cc0c6817903d205d416f887d00ba073401688810f820f9c73080c5035706ac0b941cd839a000c16f81e9227a07ca0e6c0c502e6040c0d5d451012d05d605983b680930c641d5804882af1ad418440c787f21adc0638e0e81e308ec02240b3800602cc023829b03d205940bc818d01e20b7c43e8881028e1a8c02e82710f82078423e83e71132299c5348a3314121dd43b785f70be2082c109852f0a5a031c05f879b0b1205d2078c047031a05e40b280b3076624441dd80030cba07a47ba810105b6013c09a8e8b0d460e140788290828f23bc408887d0ce617842b7884310761c341658aa30eb904d633c861e81c30e6430281d48167000c05982df0db621f444080e1008e07a40c6817300ba1f0435180c507ce46c444c40e18746464c13e40b38766011c0c681730f5a02cc36f91af03c205e40b292cb01c102ce023805d0776011c0b9818d02f20ecc256827d01660ddc1bd829100f20b6a059c003095a07840bc80c502ca02cc1c2807901c32a0416d40b3800607a409a80a90919020633c8cbe80f3) (ReplayFast.packedGroup 6 0x450c12081b9281d01960ef89070bc21c2c32c876480c306340f4817304fa05a2013c65d004d016e50a867900f2248c6fe82b503be04247988064804f354c77781348043002c130804707660eec1db81e902f21eb41578923011a016c34e86eb00420a441fd8ecb1c1e370c53080b704062674345868d0aae05bc013818d025210e4138802505b5009e1dd83b3076e248c084808d128240dc54f90e102ce0a1a010c047055e1eb402d86eb07760ecc1db8923032e05e40f4826108de13dc16d8021050a06340638307004e22148fb80b129da05ca013c1e90d3a05e414d87c1073a001c048816921be299c512820d02ee282408c402187660eec1db800b124604240468dfd1e62011c27b82db055e1eb402d86eb02f207a413081a5043600e4805817306c209c401084e51ea24ab488580a514ce28942ae8563048600a408389ab0a46009c666893c80b70eec1d983b70016248c084808d008e0abc3d6817903d2098434086250c3e144c31381e100ae0a4402d818d0d5a10e476582db14ce0aac504891480b707a48098173026e02a402e89470f81015e1dd83b70766248c08486810c4a144c30f84f71e2e066c49187a1056a04243408f310c3e402c03b85ff016900e61f48a5f206d007632b8aff2995002e00b800b008e05e40b2801d10fa220413487c1005600e414880b300562044ac6826d072e34d432886bf02c2422a01cc87d04e223bc0f4806100fd00ae477809702061944a288547008a114c230802a803b011c0b2817903d2002c00b83b307761eb41db86510d7e12b42a381e1003e095c00e829100ae1f040038431139e47b4180803905b6377c89382688073005c328854725061afc00f8257022e12b47ba8ed7009a0394144861f29ee179a00ec3bb00160edc1d984ad008e1eb40b28017120e00e402d801c81670b6c057814080ff0b6c02d84b280f723bc229827b102e08ca02dc90705b600fc3d481e080af194435f816b0a8e1084014801f16460b92024c8310ebd00ae1bf807e803b002c023817902ca07a400b86510d7e01243e0844b003a0b6c01f821103c200ac442805d04e24ed451c834906520f6406b817304ca010c2528301013900ae22585472506007c18890ab04ae0bfc28c83d50542039200ec0170d7e112c328860500fa073482b802b003a187c36586cf09e241ec304402b86323f1c0158d988093005c00586bf0ca2011c0bc816503d2012416d821115be26b466591a904e21b7c2a38dfd054e007c28c8acb06220d7440f80e48093011c079402b8bbe4f5a00ecd050ec21d740f281df0bbe007c1ff8071053a07c200ac3d721464582005c04702f205940f48017055e015c16f869d0016150443e805d002a007404b8397110218143e082db07ce083c56f401d90fa017415781e905be1a7403d888119961f0453483e71131005600b804702f2015c005887d00ba150415781e905be1a740b28015012e0e5c44086050f820b6c56f8d071bc1005643e827100ba0b7c0f4829b11021f041f38229113202dc5338a61146626ac02490f3133a1dbc10584c1248607540b986531ec602ec0f0879b1c92131c07486908017011c15781e900ae0b7c34e817902ca0a6c00b802b10fa017413888f314ce29a45308a6b14da28cc4d58a431a3a267449580b300f60a441fd92b51b86383c16d821304161dac065812d03c213cc408958d280e0294136825300160efc00e8563002a1ee417187bc803b0b7c060862900b615744b481a0802b28a42b1896d0f7216bc296852b12ee0072005c0a51356017415781e9053617a43e0842b1c6a069c1f78105002a002c3a184f912dd032e138805d05be07a40b6810310021e1c44080a70f76336c3e08173052a158c0a99233004502ce13882af03d20b7c34e829b05e6032c34688810f8233c40a4814d0426124a03dc16500f6023c28a812d09e501ee43e805d02ca05b40818f8b0f3a114c16d81e11ba64cfc329850b1f6500ae02382af03d2015c16f869d02f2059400b802b05220fec7868dc314c2084c105899d10fa01ec17980cb0d1a220400a407b83d20abc16f869d1e1a299c519805d0ede29b44958dc30416084c95a82db053602cc09681e11c92131c03d80c190225634a0380a50c1a26849bd858c816709c402e81e9055e0b7c34e8f0d14d2290c53389ab14664ad416d816d02062004053888102e604143e092331ec610b421781148057011c15781e900ae0b7c34e817902ca005c43e805d04e223cc36e8a6714c228cc4d5899d1bc21dc416d820b01660bcc04b839701961a340158014816705e443e805d03d209c436e81790ee2082c3b784c103d20a6c44087c1091a0f9c05b81d52486194c0b981e11ec602ec72484c710cd023e4f982630165015e023807b011e081402381e907f60a4413087ad055e05e40b2829b002e07f41dd83b3076e097c02e8271198238345338a6914da28cc4d58a4312562a2c194843b05b61dac109820b1eea05cc5a58f87226203043e081750f3627cc02b425f8f0a449c13180930dbd08c6442805c83fb0ecc047804703d20fec1488261055e05e40b283b703fa273c1dd823104be4b2c7ba805d04e205cc6608e0d0dba073c05d8a670182483451984cb134508c614882af02ca07a416d92b5036a45120fec1e91aaa001c13b87c1110a09c2047c3b3008e)) (q (ReplayFast.packedGroup 6 0x40cc2e680350a1a00f430040a5800a2854178409382921a941ef920080ff1a64479407b9b2a0f0c00280dd1bba48da03cc70f0009008647781c3004101d638488ef00be1922036d2a900090186002838f1049017e32086590a8d016e477870908ca1c24477887d05be17849db881b04f22a8c0ee80f080b3001402b866911de1c240e8861d08ca263202bc00501ba3ccc27a82cd254d014e00283a103ce054402d4049800a23c42298d9507861794084854b19d900fe1f58898807300b4002865b03ca104406f81950c1647040c4402d800a1fdc9d74027800a241c1c5806d03ca19bc6fb82bb1bf90096002866503e9008e00282230432450c0c9401d800a057c7994017864200160028088802b3d4444886a31861002e33c8250800b0014016800b002a005c023817905220ee41bb8811102a05cc36183b2802f00540058005005a01e42b0801727621a1c0bc4017800a00b4005801500f2241c1af80a503ce005c221803f0cd206cc027814501fa036c941801f00e2176c18b8a8d0ece017c6754015801600140168015008e0a441dc817906ea0ddc40882db02e63dd41d94015800a00b4005835f0c0a1584023817906f605cc00a845306b645a42824015808e0014005802d0c0a15840bc837b02e60d7c00a87c10baa4a1436288132a6603e200ac04702f2005400e805d04e21eb413082af053607a476f805714c21a74375899d08064ba445a8722803b002c002802d0c0a00e200ac047000a002c01686050ac205e41bd81730436005a005c005005a0edc36d800b002a011c14883770355005600583b70db60014016807b0092158406186868017001401683b710fa220436d82df0016011c140858b06e60a441fd854105360abc138805d0f820b6c1bb80590d3a05cc5338a6914c228245218d1d1002054c00a81e110aa071428780a708f606348348e61047e17c4191817b098a1e344018023052e252200ac1ef012d002e0058005005a0edc36d80150ac2030c1bd8074802b0014016835f11e2114c440831928d612ac126818b194d002e1db86db000a00b400b800b008e0dcc14882db06ee05cc05380968017001401683b710fa220436d82df06be23c4229804703d205b4157805d0f82059434e83e71132299c5198f8b05b60c64a3584ab049a062c135800b03d606b41ab400b863223c42a6835b074a16dc38f4005802a0b7c43e86db008e09c402e80050f0a20444e3879100160e5c440896701261f0400e88ef1536114c231834d015e133c290401d83d20f9c15782f30d3a22645338a6113562674194832b215e0092005c005002a204402382df1b82285400e8061008e00740b9800b000a00544088791138e21f402e81e90db60b7c15780070d3a0a441fd85411e1a38346e18a6d016e080c440892b153e1f0471a864304a50076002801510221e4477791f1000a002c00a88110f22011c6e081e90db60b7c157869d000e0fec2a08dc3040602ec0298066800f28546e088f100fd001602380150db60b7c00580970206220400e800511de1c24015802701610016023800b002a1b6c00e817303d221f408188810f82001c51289cf07ce025c02e829b05be0abc34e889914ce298450489ab133a407c194832b1ec6063405b874903c201341b080bf0522150400281cf0e0610b475a8e29016502fe101887d04e20b7c2ad82db03ae1b94012401d8206025ca2880470206025c2a6829103d221f444087c1000e273c1f3816d00ba09c414d82df0a820abc07a8e0d0d3a410c5338a6914c202dc6e18a091356290c400801d031a40fc05f817b0f16200c2fd80c105b607bc28781e108f617c448a84c50b1e082401140c18bba02fc3608b3b0c5213243a285ed096d00769219013003a3a9438d898c80c32204845806112a206e469a40bb868e404c03340b1812202c2059c5cf0e2d028640888ef015e1784050856f1be50246313827d0a8e1902029c01510221e4477794071b82195c029808b044a3754aa780d107690076275801c80cb1c246a1805b0c4e09f430e80650de101fe31b84011c66406a02dc59d02b901261ad839503ce0544386402791e2114c1a7807b0e12011403281d6804301143288546802b002c010804707660eec1db81e902f21eb4491810900b6092c14883fb004e00540c680490d46564c0b94027853607a43b480a9026a009c3e086270ca205cc0038431031a03144e780c71c36454402e858520721ebc3bc405b80420ecc1db800b0776248c38584ad008e13dc02d807f014a077c2288dc701220182058c1e90f8205e40b981690319029603c890703ce0e5422180a5011a1752052d283003e1e4c3c885db04aa145c41d80f90fee033409d409b88b62802030c17900c21f02024c70b0116244432e81dd01fe026c31182b700ce013c0fd813d0f26485c0c880490ec1005650a8b37034a194482b80a501161c2c2a380f70c3e013413781b9035a3ae410e803901620a6410f91430a6a01c4143818f002902c63be8241212102963289057142a4a0c00f89512a622c8c01c8287014a02c43fb87eb01aa14d2058d5292a5a2c8c3c995370efa20fc11582cd0eaa0052052ca15003e54b4941812b0bce03ea048c1091e620ae203fc907142a2cdc03f9283003e248c4a8879306222c8ca9b812b04ca09aa03fc651120e077c38587610c3e) (ReplayFast.packedGroup 6 0x5dc04180448027004c04b401d808e0bcc157817306963a4a009c103008e01541db887d00ba0b7c0b6827100a201242a0801514d2290c4008a6d125629ac5148a61133a34740c68013055e1a74148888100da01843e082db02e601d41f083811e7a29940e78595003a07b2028c04700aa0edc00982df055e1a740248541052221f402e806902e6014412981f300f30154a2493f480a3011c02a804905220abc0e7801303f20edc16f869d0a8205b443e827100ba220403687c105b64fd41f08a6914c229b45218d1d133a24ac4008b431e7a299423a801d860a1644023801d0ac61d140a4817f079e02e40cc401d8d220f1c3de40138206011c02a83b710fa01740b68165055e004c0c6918b03c222043e0801d00f2025a00ec04700aa16441db887d00ba05b40b282af00921504009818d23160b7c138869d112229a4521880114d628a45338a09052205cc03a81cf078a01442ca810f02f627f440185d68027040c04b804700aa012414883b710fa22043e083e1068a17a402e82df02da09c4157869d0a8222445348a43100229b44958a61133a3474533895d14660594307801305b600743cf945302e63bd41c081cf1e7a299426084750bba099c4aa89e513d2189c3258609033e02dc34880ab0239004e023805500920edc43e888100ba0b7c157869d0a8222445338a3302ca09c40b68013023204040f0804d0f3a46a4101817d0276063c0c982368203046432981008093025c1db8049020507461ec813c82b301541fa81588027004c0f7415f80aa4d947284159839207b200ec01d0205041e023818d03c209f46f4402d81be00b204dc0b100da248c256845b0212026c38581b306ba371c083893d02820afa097c13501622cdc03880df03ca057c06780a5130216040978159035503f60368809097a42dc2bd8790803719440df80fc800b04d40af814303aa111c537809b24520f5c002801a8047194482b81bf0226008c1248ed71baa085c1448fc7228620cc41a875c80ff0374869888500fd05860e983d302cd04e60e881dd02c23dd412a822c800b04e400241f98d8e00120fac3ad000907c6156800483df1c4c002406980d20012069c5e50009005e00b80d28227044c002401380260012093c127000907ae1598004825f04bc00241e9a26a00120f2d1c10009036606c800483bb0fdc00241db9b2a00120ebc52900090756767800483a713d40024085810a00120e8cf33000907362f780048387474c00241bfa73a00120d9cdc5000906b616280048357101c00241a1a53600120cdd42b0009065e9188004832b4c7c0024193aae200120c8d42f0009062e9ba800483134d3c0024181a46e00120bed33d000905e6946800482ef0b0c00241759da600120b7cd93000905ae940800482d3074400241679e9600120b0cd7b0009057e175800482b73ebc0024153959e00120a8c3c3000905364d8800482870e2c00240df81be001206ec0dd0009050619a8004827b0d04002413b867e001209ac3fd000904b620780048257089c002411f873e001208cc38d000904561c78004821b0e8400240738f8e01cc0864075894209f403a83a2820300144c38935243a382c1b6835681ff173449a850480f701ec002400d801a0012060c0c1000903f632892b8818b2b4c00240c1a00a0be4a228f1f014f04046b180c4807b0f940024031800a029c060808d08a218046fb803d09b6143401840bf901a1f7c420400f800a03ec013890706220c5c007833100e2140405f849b003e159c2a99455067903ee00282b3120e079c221800f0ec6197c1989281062e047a007c67b001d03e6002865d03ce1fcc22280f9037a11b494085df0c22238207cc00504b6111207bc6551e8d03d6408826d15361484231834d099d03ce00280cf01162fd46e282210fee1fa449340cd800a2044a038791228e089cac682250fee019c00492dc818f001406680b1166e01c406f86950c161394063825523823754932820081e3144c340863281c3005c00287c701a6451c13f88ef0aa100d60028dc50ef64aac05883310efa1dec16a867f006a154c03884e3020d036e10294c708cd035e1028466818f056c05a82d30aa645a481481bb2a81022e00280cf11e2271c059808a805300a406340d5800a0e2c068ca15030d033e141800481170964045863708aa15ba01cc005166e4a04058807101be47047fb80390d2a182c19e860709ca0e840ad81db016a285430c82f0819b02c415283e8819720444604053800a0cdc0e988110e12422c0298d430c5a007c085851b10ca1e6201fc6a9007d021e0028087037d031e002838b05660fb433f867b083d00a60028679120e0e2c159876303be4a0c06380291bee159c81640c783f247ea020c0051012194435f939d0a8e1f7c153851902260a8c0be8040818b00148e98d7b04aa020c06792ec8163525c00240738bc220240a1903300e654b42984035866219fc11e40258186199405880350096091c14386650bc2196c0c080250cfe54c2061c215000900d600285e10cca447c893803504aa009404290e122861f7ca158142816300140d280e1016103069418fbf1e8608ec188831700e2007c2cd9266817f241c0ef867f0a0102ee2a080f51ea2301a059c00510220e2c1e1889b24c606eca5a936a816303741c786c5159d029e002838b0d8a))) (q (q (ReplayFast.packedGroup 6 0x82006c0050162002400d83b28013015402380030522004c0028b37016201c401682af0a82002416f881101c2271c34e8791001a094c1cb8069110205cc03c87c0801b011c02a84f9055e1a740d2806d0c86013c0e282f307224ab45098a250c2600ac39c80eb022a4672004c3bb00aa011c3d680030a820abc1488005002602c459b81a500da035c3e387db00121a743758287255a07c45128173035a3a4a004c013000a069405480c68007011c0028b37016200b40b581e904a6000c00d814e8007011c0098005034a00b459b816b03ca022c3d6868f002600140d2802d166e05ac0f2808b03d200e406780b100e228544c080a52012002400187db025e0a1a002c047002600340b980051022008c1298033004a00bc42c81c51a6a422c0dc810a805f0154023829100820b7a012c0470046094c00980050066563401f8055008e008c002801311e200cc43e805d10220b7c00682af072e1a740128a671ea222642a283d9203638cc38e83111f42065401d86150c0d0096023805500260014019958d05b600340b9887d00460e5c6e081e100860d840b2808f055e094c1b7805d1466257401287710ede392405b84c70242049407681cb005d00ce023802304a600140098811001a00cc42c81c5038e194469a908b2826044a019c055008e008c00680330522094c00282df02e60106157836b03e500ce023802304a600140098087006600fe029814e8067011c02a800d02e6008c1298013000a021c16d836f11e221f402e881105be0594157869d072e370404781e1008600cc08b823510ca0964176901b0076009451c8ccb034629a413988990406074201dc0df1f4e12ac0a084a8806701540238005001a0b7c43e802300260e5c6e082af0d3a021c478805d010a044c0128ccb14d23d4444c854507b2406c09e8617045a503c7a480b4804b011c002887d0046004c1cb8165011e23c402e88110ee21dbc10184c102f20624586860a80470014009802304aa271a011c04700aa001416f8025038a21f444087c1001a008c14883e100ba09c40b98165002600cc2a0826d05b602bc1c081e109ba010c3d4803b095e010405b803f01de0114024889914ce28cc4ae8e49024a0724017404980aa1aa4353802e808b01541c091a9013a28dc23c8ea0808300ec002800d004600cc2a08013119609b440880412286066c0cb88410e82176c0aa403f80aa16443d48043070204844ad895f12b228c46aa894b0ee2392401f8207015a00ba020c1530c1612e43cc90ab069a37ca01dc005001a008c01985410026232c13680af1102204404281130076075c8a6819b032e05c201dc06f049e08b409e4033808e164402a800505be00940e2800d00460a4443e88810f820174138817302ca004c3228a6714d229845358a6d1466257408d89ed1486267451481a9005609b416d80af0702252c0f084dd00861ea472387710ede392410384c101d200ec0778629005e1aa40ac868d085a00ca01dc5910702048c09081c9016e05ec30582dd0d321d14348402b808e0154157869d003900960238055000a21f444087c1001a008c14883e1068a017416f81730026183c065826d13e60abc05d854105b607841b0869d039e299c5368eb512ba24ac0314023802620440e6889b01a605440ed81430376095484b8190800b0eec1d98013035e0012010c85904a500161dd83b3008e0154157800d02e600840028291039e09843d6801313e608c41b080a91ea21a743759086800b004c0068605026a050c2238a6f03aa02a49148005013d008602387ad077a0ecc023816500420b6c009802b004600940f087a904960a443e080410ca201740af84c10c060a1c32d4023877600ec010c04700560084129814f0026003403e804d004500ae02380550f821eb40068173055e00ac16d8045052210c41c08947020a06d2022c3bb005600ee1d980130286056c0c3808d1026146c73681811ef2021401d82870fbe0b642b684e10f8a48a40ba403b8caa03dc2b585fd0aa500ae02a8047055e1f043d6800d02e60444148802104a6038c1b58947026e09a2010c0c30025003601088810042004c006814700ae0e5c334870903de05a430e86cb1b99003602a8047004221f402e82df001a059400980bb14ce28cc01582db00760e5c488816903c2130424c403b81ba04543628152805700840068013102209b4ac680d9072e195ca0381128043011c3d6868f00aa011c015802105b600341258165002624440b4807f110a07842608a6700ba1ea4a80402b87760034010801303ea0eca010c013004205841dd4021801a011c3d6801310a2071401e83bc801b062c0868021001a0e5a010c0470026074c302812d00f604e401d4013812e011c02a83b7002623bc024829102da21f4138805d05be1c2444087c107c200ac010818d00021a8c5338a6914c229b4504895d0236290c4ce810300da514402f809105b605cc0f08e610be20e0402187a30126245405e84c5008a052c0ce868c808b1644400817b0472200c0988274804300ac1db801311de2204384804905de006c3288045004201ac3f5861d08ca07fa015c055008e01241db801311de1c240b6887d00ba0b7c0b2802b031a1a8c081945100be041a015c3b70056004a022c3b7002623bc3848651037e211c440804901ba167402c80c90b96) (ReplayFast.packedGroup 5 0xc0c680130c4e134400a8811110223bc0a381e10c560714384908b08ca02644a8401580160eea007c00b072e011c0028003001a0a44094805d02ca002c12988530f5a005c0f08dc100250036005839700aa011c0b2800f0006063400286a3002600548c9847d0be2282c665800d03c22824533889907b2006424c82da8033241c009811f063211140a6804d03be049c9418842802b0154023800d000a0594001818d00260abc00d81e10b8e282c5048ccb14ce005413080190145006e00580131b820eea007c04700aa00340058003031a001435180130c4e1344086800f120e464c03281e708fa006c05b85f71412299c44c83d919d6129c2228311009e4fe40ae401b83ce004c8c9810d028a04fc027815d0fe6112407c400f808e000c0c6830700250036023800b051e09a2005c055008e000c0c680050d460024148800b001e078423e800d038a18ac2f88a0914ce000444883e103e6092a006c055008e000c0b280050012002c00781e1002e063435180130196092c006889120be0b6a00bc04700aa06341578541002a35b42e3400f8016002400280130186003c00b824b015e150200bc055008e071400980c30522000c0c686a3112229ac5148011015e0612008c013003a0ecc08a80fe801f011c0048013018600140019059095a144c0b984d10a8239ac04a86e50a12371c072400b80aa011c00482910006004c1348017259604a416d807303c211f4007800b0765003e02380550b2205943d4800304d204a439387d3031a0014351801302e613441c080430be23324505822f13de2762005c047022a070c00880c08013011c009800b0286004c4578008801702cc3d6400981a20eca002c2df07660b7c1dd804700aa164400180090026020423e81e1001613440b9872705be001412582910f5a05940c6813700ba003416d838100861ea425a8157146e332c6d3832714d2174c239925d11650036023801302de059c01e81090cea1082005c2df0766011c00482df0f5a002c36f400980aa011c157800305be0014148824b0252063435688f3076600240b987ad14da24ac00682db16b6165a006c01301860eea004c055008e0014148800302520b7c125818d055e1ab44798a67146601740b2801301ce0eea002c2df0776011c001801302860014483802701a207ac07d81c50c0a060c00782db0096078c05f803102c61a64014400580aa011c001800508fa078416f8261055e05940c680130c0a0b6c3d4862f026e09c2002c2df0766050c00986c5006e000c12e818701e2492c32a81a1259d000e0238013000a069405880030012006c0e2800d1022271c477879101ea)) (q (ReplayFast.packedGroup 4 0x2c432908b072d002e0098009102200043c88007000a028447789c7019603d2004c3b30776000c0098001001206cc003800500da03f404d892302121c2c1438dc7006a01dc06287f68013001c8c98012800f015402380050522000c0c68013055e04a42a086ad00ba22445338a6b141224b4514800705be20443c884f90012071417981b1003a07643098739016e03ac1cb81c100220c7c0994009808e01542c88013000e000440887910006063416f89c7000a0a44094805d055e1ab42a0889114da24ac5308d1d14ce28241388dc103c2033431e891511020b6c2f890030f82130426280b707c21dec3fb864304a607dc21581a707e6255c1e44007808e001414880030252000400980b1040a0ecc50a8007036618dc2c0801f077601b400480db07a206f40db87f703560a1a004c013000600141d98a15040a001c31b801f0212029c284400780aa011c0098003000a0a44094805d031a0abc3568541112229ac51483b3142a1eb428995050776416407881730dd63a52002c0130002001c4838009000a03cc19b85e10ade0912003c047002600140598007072d00161d9801301aa0eea000c055008e000c0c680050d46002c0068291001e005c00a887d110201743e083e10002299c50485f1072e11a402d8648802f011c007800d0016) (ReplayFast.packedGroup 0 0x890026000c0008005000e002440889c701421e440d980670256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h56 h58 h59 h116 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3692,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1510,Z4091,Z1510,Z1510⟩,Z2161⟩,⟨⟨(R u71 Z302 71),(R u125 (R u121 Z3144 121) 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z3897,Z988,Z988⟩,⟨Z1612,Z4155,Z1612,Z1612⟩,Z2275⟩,⟨⟨Z510,Z3307,Z510,Z510⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,Z1751,Z2410⟩,⟨⟨(R u70 Z661 70),Z3498,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4027,Z1392,Z1392⟩,(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z35,Z2849,Z35,Z35⟩,⟨Z880,Z3756,Z880,Z880⟩,⟨Z1530,Z4107,Z1530,Z1530⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3188 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3913,Z1041,Z1041⟩,Z1633,Z2334⟩,⟨⟨Z551,Z3324,Z551,Z551⟩,⟨Z1269,Z3979,Z1269,Z1269⟩,Z1796,Z2432⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1413,Z4043,Z1413,Z1413⟩,Z1958,Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,Z3805,Z922,Z922⟩,⟨Z1550,Z4123,Z1550,Z1550⟩,Z2236⟩,⟨⟨Z433,Z3247,Z433,Z433⟩,⟨(R u70 Z1089 70),Z3929,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2360⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨(R (R Z1320 u89 89) u122 122),Z3995,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1830,Z2463⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,⟨Z1430,(R Z4059 u56 56),Z1430,Z1430⟩,(R u71 Z2002 71),(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u59 Z3059 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3873,Z952,Z952⟩,⟨Z1578,Z4139,Z1578,Z1578⟩,Z2258⟩,⟨⟨Z468,(R Z3288 u56 56),Z468,Z468⟩,⟨(R u7 Z1124 7),Z3947,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2380⟩,⟨⟨Z622,Z3437,Z622,Z622⟩,⟨Z1376,Z4011,Z1376,Z1376⟩,Z1866,Z2484⟩,⟨⟨Z777,Z3629,Z777,Z777⟩,⟨Z1485,Z4075,Z1485,Z1485⟩,Z2054,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3710,Z850,Z850⟩,⟨Z1514,Z4095,Z1514,Z1514⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u125 Z3155 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1000 u116 116),Z3901,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨Z1616,Z4159,Z1616,Z1616⟩,Z2291⟩,⟨⟨Z519,Z3311,Z519,Z519⟩,⟨(R Z1187 u56 56),Z3967,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1773,Z2414⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1400,Z4031,Z1400,Z1400⟩,Z1926,(R u59 Z2603 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3762,Z889,Z889⟩,⟨Z1534,Z4111,Z1534,Z1534⟩,Z2224⟩,⟨⟨(R u1 Z373 1),Z3198,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3917,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,Z2339⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨(R (R Z1291 u25 25) u58 58),Z3983,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1801,Z2439⟩,⟨⟨Z709,Z3564,Z709,Z709⟩,⟨Z1417,Z4047,Z1417,Z1417⟩,(R u7 Z1973 7),Z2663⟩⟩,⟨⟨⟨Z187,(R u59 (R u57 Z3001 57) 59),Z187,Z187⟩,⟨Z928,Z3823,Z928,Z928⟩,⟨Z1562,Z4127,Z1562,Z1562⟩,Z2240⟩,⟨⟨Z443,(R Z3262 u123 123),Z443,Z443⟩,⟨(R u70 Z1097 70),Z3933,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2365⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨(R u59 Z1342 59),Z3999,(R u59 Z1342 59),(R u59 Z1342 59)⟩,Z1840,Z2467⟩,⟨⟨Z751,Z3611,Z751,Z751⟩,⟨(R (R Z1450 u25 25) u61 61),Z4063,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2011,Z2758⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3097,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z3877,Z964,Z964⟩,⟨Z1583,(R Z4143 u56 56),Z1583,Z1583⟩,Z2262⟩,⟨⟨Z473,Z3295,Z473,Z473⟩,⟨(R u7 Z1130 7),Z3951,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2384⟩,⟨⟨(R Z631 u69 69),Z3445,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1380,Z4015,Z1380,Z1380⟩,Z1883,Z2541⟩,⟨⟨Z786,Z3647,Z786,Z786⟩,⟨Z1490,Z4079,Z1490,Z1490⟩,Z2117,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3716,Z860,Z860⟩,⟨Z1519,Z4099,Z1519,Z1519⟩,(R u59 Z2189 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3179 u58 58) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,⟨Z1621,(R Z4163 u56 56),Z1621,Z1621⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z525,Z3316,Z525,Z525⟩,⟨Z1198,(R Z3971 u56 56),Z1198,Z1198⟩,Z1778,Z2419⟩,⟨⟨(R u70 Z677 70),Z3514,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4035,Z1405,Z1405⟩,(R u70 Z1941 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2893,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3776,Z896,Z896⟩,⟨Z1538,Z4115,Z1538,Z1538⟩,Z2228⟩,⟨⟨(R u65 Z399 65),(R u59 Z3216 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3921,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z565,Z3352,Z565,Z565⟩,⟨(R Z1295 u58 58),Z3987,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1818,Z2449⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,Z4051,Z1421,Z1421⟩,Z1979,Z2703⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u59 (R u57 Z3011 57) 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3859,Z935,Z935⟩,⟨Z1566,Z4131,Z1566,Z1566⟩,Z2250⟩,⟨⟨Z451,Z3268,Z451,Z451⟩,⟨(R u70 Z1103 70),Z3937,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2369⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4003,Z1356,Z1356⟩,(R Z1849 u116 116),Z2472⟩,⟨⟨Z760,Z3616,Z760,Z760⟩,⟨(R (R Z1454 u25 25) u61 61),Z4067,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2034 u56 56),Z2762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3881,Z974,Z974⟩,⟨Z1589,Z4147,Z1589,Z1589⟩,Z2266⟩,⟨⟨Z481,Z3299,Z481,Z481⟩,⟨(R u71 Z1146 71),Z3955,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2388⟩,⟨⟨(R u6 Z641 6),Z3467,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,Z4019,Z1384,Z1384⟩,(R Z1901 u69 69),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z791,Z3658,Z791,Z791⟩,⟨Z1494,Z4083,Z1494,Z1494⟩,(R (R Z2138 u41 41) u58 58),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3733,Z873,Z873⟩,⟨Z1525,Z4103,Z1525,Z1525⟩,Z2205⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3909,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1626,Z4167,Z1626,Z1626⟩,Z2329⟩,⟨⟨Z534,Z3320,Z534,Z534⟩,⟨Z1207,Z3975,Z1207,Z1207⟩,Z1786,Z2424⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1409,Z4039,Z1409,Z1409⟩,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3783,Z905,Z905⟩,⟨Z1543,(R Z4119 u56 56),Z1543,Z1543⟩,Z2232⟩,⟨⟨Z422,(R u125 Z3239 125),Z422,Z422⟩,⟨(R u6 Z1076 6),Z3925,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨Z571,Z3375,Z571,Z571⟩,⟨Z1312,Z3991,Z1312,Z1312⟩,Z1825,Z2458⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1425,Z4055,Z1425,Z1425⟩,(R u71 Z1994 71),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u59 (R u57 Z3015 57) 59),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3863,Z945,Z945⟩,⟨Z1571,Z4135,Z1571,Z1571⟩,Z2254⟩,⟨⟨Z459,Z3276,Z459,Z459⟩,⟨(R u7 Z1116 7),Z3943,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,Z2376⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4007 u56 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1854,Z2478⟩,⟨⟨Z769,Z3620,Z769,Z769⟩,⟨Z1481,Z4071,Z1481,Z1481⟩,Z2043,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3137 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3886,Z978,Z978⟩,⟨Z1607,Z4151,Z1607,Z1607⟩,Z2270⟩,⟨⟨Z503,Z3303,Z503,Z503⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2394⟩,⟨⟨(R u6 Z648 6),Z3479,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4023,Z1388,Z1388⟩,(R u6 Z1912 6),Z2586⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3677,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1500,Z4087,Z1500,Z1500⟩,(R Z2143 u58 58),Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2819,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3696,Z845,Z845⟩,⟨Z1511,Z4092,Z1511,Z1511⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3898,Z994,Z994⟩,⟨Z1613,Z4156,Z1613,Z1613⟩,Z2276⟩,⟨⟨Z512,Z3308,Z512,Z512⟩,⟨Z1168,Z3964,Z1168,Z1168⟩,Z1752,Z2411⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,(R Z4028 u56 56),Z1393,Z1393⟩,(R u6 Z1923 6),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2850,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3758,Z882,Z882⟩,⟨Z1531,Z4108,Z1531,Z1531⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3192 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3914,Z1043,Z1043⟩,Z1634,Z2335⟩,⟨⟨Z552,Z3331,Z552,Z552⟩,⟨Z1283,Z3980,Z1283,Z1283⟩,Z1798,Z2433⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1414,(R Z4044 u56 56),Z1414,Z1414⟩,(R u7 Z1962 7),Z2657⟩⟩,⟨⟨⟨Z161,(R Z2910 u116 116),Z161,Z161⟩,⟨Z924,Z3806,Z924,Z924⟩,⟨Z1559,Z4124,Z1559,Z1559⟩,Z2237⟩,⟨⟨Z434,(R u125 Z3251 125),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3930,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1694,Z2361⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨(R Z1321 u122 122),Z3996,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1832,Z2464⟩,⟨⟨Z745,Z3602,Z745,Z745⟩,⟨Z1431,Z4060,Z1431,Z1431⟩,(R u71 Z2003 71),(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u59 Z3060 59),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3874,Z958,Z958⟩,⟨Z1579,Z4140,Z1579,Z1579⟩,Z2259⟩,⟨⟨Z469,Z3291,Z469,Z469⟩,⟨(R u7 Z1126 7),Z3948,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2381⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1377,Z4012,Z1377,Z1377⟩,Z1869,Z2485⟩,⟨⟨Z778,Z3633,Z778,Z778⟩,⟨Z1486,Z4076,Z1486,Z1486⟩,Z2059,Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2834,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3712,Z854,Z854⟩,⟨Z1516,Z4096,Z1516,Z1516⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1001 u116 116),Z3902,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨Z1617,Z4160,Z1617,Z1617⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z521,Z3313,Z521,Z521⟩,⟨Z1193,Z3968,Z1193,Z1193⟩,Z1774,Z2415⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1402,Z4032,Z1402,Z1402⟩,(R u70 Z1935 70),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2887,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3763,Z892,Z892⟩,⟨Z1535,Z4112,Z1535,Z1535⟩,Z2225⟩,⟨⟨(R u1 Z379 1),Z3199,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3918,Z1057,Z1057⟩,Z1638,Z2340⟩,⟨⟨Z559,Z3339,Z559,Z559⟩,⟨(R (R Z1292 u25 25) u58 58),Z3984,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1805,Z2442⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4048,Z1418,Z1418⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨Z188,(R u59 (R u57 Z3002 57) 59),Z188,Z188⟩,⟨Z929,Z3830,Z929,Z929⟩,⟨Z1563,(R Z4128 u56 56),Z1563,Z1563⟩,Z2241⟩,⟨⟨Z446,Z3264,Z446,Z446⟩,⟨(R u70 Z1099 70),Z3934,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2366⟩,⟨⟨Z596,Z3401,Z596,Z596⟩,⟨(R Z1343 u25 25),Z4000,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z1846 u116 116),Z2468⟩,⟨⟨Z752,Z3613,Z752,Z752⟩,⟨(R (R Z1451 u25 25) u61 61),Z4064,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2013,Z2759⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z970,Z3878,Z970,Z970⟩,⟨Z1584,Z4144,Z1584,Z1584⟩,Z2263⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨(R u71 Z1139 71),Z3952,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,Z2385⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨Z1381,Z4016,Z1381,Z1381⟩,Z1889,Z2557⟩,⟨⟨Z787,Z3653,Z787,Z787⟩,⟨Z1491,Z4080,Z1491,Z1491⟩,Z2128,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3718,Z863,Z863⟩,⟨Z1520,Z4100,Z1520,Z1520⟩,(R Z2192 u41 41)⟩,⟨⟨Z315,(R (R Z3180 u58 58) u61 61),Z315,Z315⟩,⟨Z1013,Z3906,Z1013,Z1013⟩,⟨Z1622,(R Z4164 u56 56),Z1622,Z1622⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,⟨Z1200,(R Z3972 u56 56),Z1200,Z1200⟩,Z1780,Z2420⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1406,Z4036,Z1406,Z1406⟩,(R u70 Z1944 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2894,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3778,Z897,Z897⟩,⟨Z1539,Z4116,Z1539,Z1539⟩,Z2229⟩,⟨⟨(R u65 Z405 65),(R u59 Z3217 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3922,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z567,Z3353,Z567,Z567⟩,⟨Z1306,Z3988,Z1306,Z1306⟩,Z1821,Z2450⟩,⟨⟨(R u71 Z723 71),Z3572,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1422,Z4052,Z1422,Z1422⟩,(R u71 Z1988 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u59 (R u57 Z3012 57) 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3860,Z937,Z937⟩,⟨Z1567,Z4132,Z1567,Z1567⟩,Z2251⟩,⟨⟨Z453,Z3270,Z453,Z453⟩,⟨Z1105,Z3938,Z1105,Z1105⟩,Z1707,Z2371⟩,⟨⟨Z607,Z3424,Z607,Z607⟩,⟨Z1365,Z4004,Z1365,Z1365⟩,(R Z1850 u116 116),Z2473⟩,⟨⟨Z763,Z3617,Z763,Z763⟩,⟨(R u125 Z1458 125),Z4068,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R Z2035 u56 56),Z2770⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3103 u116 116) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3882,Z975,Z975⟩,⟨Z1595,Z4148,Z1595,Z1595⟩,Z2267⟩,⟨⟨Z484,Z3300,Z484,Z484⟩,⟨(R u71 Z1148 71),Z3956,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,Z2390⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,Z4020,Z1385,Z1385⟩,(R Z1902 u69 69),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z792,Z3660,Z792,Z792⟩,⟨Z1496,Z4084,Z1496,Z1496⟩,(R (R Z2140 u41 41) u58 58),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3735,Z875,Z875⟩,⟨Z1526,Z4104,Z1526,Z1526⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3184 u58 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3910,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2330⟩,⟨⟨Z537,Z3321,Z537,Z537⟩,⟨Z1210,Z3976,Z1210,Z1210⟩,Z1789,Z2425⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,Z4040,Z1410,Z1410⟩,(R u70 Z1950 70),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2906 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3793,Z907,Z907⟩,⟨Z1544,Z4120,Z1544,Z1544⟩,Z2233⟩,⟨⟨Z424,(R u125 Z3240 125),Z424,Z424⟩,⟨(R u6 Z1077 6),Z3926,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨(R (R Z1317 u89 89) u122 122),Z3992,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1826,Z2459⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1426,Z4056,Z1426,Z1426⟩,(R u71 Z1997 71),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3864,Z947,Z947⟩,⟨Z1572,(R Z4136 u56 56),Z1572,Z1572⟩,Z2255⟩,⟨⟨Z460,Z3277,Z460,Z460⟩,⟨(R u7 Z1118 7),Z3944,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2377⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R Z1373 u123 123),(R Z4008 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1857,Z2479⟩,⟨⟨Z771,Z3623,Z771,Z771⟩,⟨Z1482,Z4072,Z1482,Z1482⟩,Z2045,Z2780⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3891,Z979,Z979⟩,⟨Z1609,Z4152,Z1609,Z1609⟩,Z2271⟩,⟨⟨Z504,Z3304,Z504,Z504⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1747,Z2395⟩,⟨⟨(R u6 Z650 6),Z3481,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4024,Z1389,Z1389⟩,(R u6 Z1915 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3683,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1502,Z4088,Z1502,Z1502⟩,Z2154,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3707,Z847,Z847⟩,⟨Z1512,Z4093,Z1512,Z1512⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3899,Z998,Z998⟩,⟨Z1614,Z4157,Z1614,Z1614⟩,Z2280⟩,⟨⟨Z513,Z3309,Z513,Z513⟩,⟨Z1174,Z3965,Z1174,Z1174⟩,Z1754,Z2412⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4029,Z1394,Z1394⟩,(R u6 Z1924 6),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2855,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3759,Z884,Z884⟩,⟨Z1532,(R Z4109 u56 56),Z1532,Z1532⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z368,(R u125 Z3193 125),Z368,Z368⟩,⟨(R Z1051 u69 69),Z3915,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2336⟩,⟨⟨Z553,Z3333,Z553,Z553⟩,⟨Z1286,Z3981,Z1286,Z1286⟩,Z1799,Z2434⟩,⟨⟨(R u7 Z704 7),Z3550,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,Z4045,Z1415,Z1415⟩,(R u7 Z1965 7),Z2661⟩⟩,⟨⟨⟨Z162,(R Z2911 u116 116),Z162,Z162⟩,⟨Z925,Z3816,Z925,Z925⟩,⟨Z1560,Z4125,Z1560,Z1560⟩,Z2238⟩,⟨⟨Z437,(R u125 Z3252 125),Z437,Z437⟩,⟨(R u70 Z1093 70),(R Z3931 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2362⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨Z1322,Z3997,Z1322,Z1322⟩,Z1834,Z2465⟩,⟨⟨Z746,Z3609,Z746,Z746⟩,⟨Z1436,Z4061,Z1436,Z1436⟩,(R u71 Z2004 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u59 Z3062 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z960,Z3875,Z960,Z960⟩,⟨Z1581,Z4141,Z1581,Z1581⟩,Z2260⟩,⟨⟨Z471,Z3292,Z471,Z471⟩,⟨(R u7 Z1127 7),Z3949,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2382⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1378,Z4013,Z1378,Z1378⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨Z781,Z3635,Z781,Z781⟩,⟨Z1487,Z4077,Z1487,Z1487⟩,Z2060,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3713,Z856,Z856⟩,⟨Z1517,Z4097,Z1517,Z1517⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3173,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1002 u116 116),Z3903,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨Z1618,Z4161,Z1618,Z1618⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z522,Z3314,Z522,Z522⟩,⟨Z1194,Z3969,Z1194,Z1194⟩,Z1775,Z2416⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1403,Z4033,Z1403,Z1403⟩,(R u70 Z1938 70),(R u59 Z2612 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2888,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3764,Z894,Z894⟩,⟨Z1536,Z4113,Z1536,Z1536⟩,Z2226⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3210 u122 122),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1060 6),Z3919,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2341⟩,⟨⟨Z561,Z3341,Z561,Z561⟩,⟨(R (R Z1293 u25 25) u58 58),Z3985,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1807,Z2443⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1419,Z4049,Z1419,Z1419⟩,(R u7 Z1976 7),(R Z2672 u56 56)⟩⟩,⟨⟨⟨Z189,(R u59 (R u57 Z3003 57) 59),Z189,Z189⟩,⟨Z931,Z3854,Z931,Z931⟩,⟨Z1564,Z4129,Z1564,Z1564⟩,Z2242⟩,⟨⟨Z448,Z3265,Z448,Z448⟩,⟨(R u70 Z1100 70),Z3935,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,Z2367⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨Z1353,Z4001,Z1353,Z1353⟩,Z1847,Z2469⟩,⟨⟨Z755,Z3614,Z755,Z755⟩,⟨(R Z1452 u61 61),Z4065,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2016,Z2760⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3879,Z972,Z972⟩,⟨Z1586,Z4145,Z1586,Z1586⟩,Z2264⟩,⟨⟨Z477,Z3297,Z477,Z477⟩,⟨(R u71 Z1142 71),Z3953,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2386⟩,⟨⟨(R u6 Z635 6),Z3458,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,Z4017,Z1382,Z1382⟩,Z1890,Z2560⟩,⟨⟨Z789,Z3654,Z789,Z789⟩,⟨Z1492,Z4081,Z1492,Z1492⟩,Z2132,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3719,Z868,Z868⟩,⟨Z1522,Z4101,Z1522,Z1522⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z3907,Z1019,Z1019⟩,⟨Z1624,Z4165,Z1624,Z1624⟩,(R u125 Z2305 125)⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨Z1202,Z3973,Z1202,Z1202⟩,Z1783,Z2421⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1407,Z4037,Z1407,Z1407⟩,(R u70 Z1946 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3780,Z898,Z898⟩,⟨Z1540,Z4117,Z1540,Z1540⟩,Z2230⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u59 Z3229 59),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z3923,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨Z568,Z3372,Z568,Z568⟩,⟨Z1307,Z3989,Z1307,Z1307⟩,Z1823,Z2456⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1423,Z4053,Z1423,Z1423⟩,(R u71 Z1991 71),Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3013 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3861,Z939,Z939⟩,⟨Z1569,Z4133,Z1569,Z1569⟩,Z2252⟩,⟨⟨Z454,Z3271,Z454,Z454⟩,⟨Z1110,Z3940,Z1110,Z1110⟩,Z1710,Z2372⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R (R Z1370 u89 89) u123 123),Z4005,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1851 u116 116),Z2475⟩,⟨⟨Z766,Z3618,Z766,Z766⟩,⟨(R u125 Z1470 125),Z4069,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2038,Z2771⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3132 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3883,Z976,Z976⟩,⟨Z1601,(R Z4149 u56 56),Z1601,Z1601⟩,Z2268⟩,⟨⟨Z500,Z3301,Z500,Z500⟩,⟨(R u71 Z1150 71),Z3957,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2392⟩,⟨⟨(R u6 Z644 6),Z3473,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4021,Z1386,Z1386⟩,(R Z1903 u69 69),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3661,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1497,Z4085,Z1497,Z1497⟩,(R (R Z2141 u41 41) u58 58),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3737,Z876,Z876⟩,⟨Z1528,Z4105,Z1528,Z1528⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3186 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3911,Z1032,Z1032⟩,Z1628,Z2332⟩,⟨⟨Z548,Z3322,Z548,Z548⟩,⟨Z1212,Z3977,Z1212,Z1212⟩,Z1794,Z2427⟩,⟨⟨(R u7 Z695 7),Z3531,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1411,Z4041,Z1411,Z1411⟩,(R u70 Z1951 70),Z2650⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2907 u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3801,Z911,Z911⟩,⟨Z1547,Z4121,Z1547,Z1547⟩,Z2234⟩,⟨⟨Z425,(R u125 Z3241 125),Z425,Z425⟩,⟨Z1079,Z3927,Z1079,Z1079⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨Z575,Z3378,Z575,Z575⟩,⟨(R (R Z1318 u89 89) u122 122),Z3993,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1827,Z2460⟩,⟨⟨(R u71 Z732 71),Z3593,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1427,Z4057,Z1427,Z1427⟩,(R u71 Z1999 71),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 Z3057 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3866,Z950,Z950⟩,⟨Z1573,Z4137,Z1573,Z1573⟩,Z2256⟩,⟨⟨Z463,Z3280,Z463,Z463⟩,⟨(R u7 Z1120 7),Z3945,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2378⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨(R (R Z1374 u89 89) u123 123),Z4009,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1860,Z2482⟩,⟨⟨Z772,Z3625,Z772,Z772⟩,⟨Z1483,(R Z4073 u56 56),Z1483,Z1483⟩,Z2049,Z2782⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 (R u121 Z3142 121) 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3895,Z980,Z980⟩,⟨Z1610,Z4153,Z1610,Z1610⟩,Z2273⟩,⟨⟨Z506,Z3305,Z506,Z506⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,Z2396⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4025,Z1390,Z1390⟩,(R u6 Z1918 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4089,Z1508,Z1508⟩,Z2156,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3708,Z849,Z849⟩,⟨Z1513,Z4094,Z1513,Z1513⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z999 u116 116),Z3900,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨Z1615,(R Z4158 u56 56),Z1615,Z1615⟩,Z2285⟩,⟨⟨Z516,Z3310,Z516,Z516⟩,⟨(R Z1186 u56 56),Z3966,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1772,Z2413⟩,⟨⟨(R u70 Z668 70),Z3503,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z4030,Z1395,Z1395⟩,(R u6 Z1925 6),(R u59 Z2599 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2856,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3760,Z886,Z886⟩,⟨Z1533,Z4110,Z1533,Z1533⟩,Z2223⟩,⟨⟨(R u1 Z370 1),(R u125 Z3194 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3916,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,Z2337⟩,⟨⟨Z554,Z3335,Z554,Z554⟩,⟨(R Z1290 u25 25),Z3982,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1800,Z2435⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1416,Z4046,Z1416,Z1416⟩,(R u7 Z1967 7),Z2662⟩⟩,⟨⟨⟨Z164,(R u59 (R u57 Z3000 57) 59),Z164,Z164⟩,⟨Z926,Z3817,Z926,Z926⟩,⟨Z1561,Z4126,Z1561,Z1561⟩,Z2239⟩,⟨⟨Z440,(R u125 Z3253 125),Z440,Z440⟩,⟨(R u70 Z1095 70),(R Z3932 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2363⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨(R u59 Z1332 59),Z3998,(R u59 Z1332 59),(R u59 Z1332 59)⟩,Z1836,Z2466⟩,⟨⟨Z749,Z3610,Z749,Z749⟩,⟨Z1442,Z4062,Z1442,Z1442⟩,Z2005,Z2753⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3078 u58 58),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3876,Z963,Z963⟩,⟨Z1582,Z4142,Z1582,Z1582⟩,Z2261⟩,⟨⟨Z472,Z3293,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3950,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2383⟩,⟨⟨(R Z630 u69 69),Z3443,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1379,Z4014,Z1379,Z1379⟩,Z1880,Z2487⟩,⟨⟨Z784,Z3642,Z784,Z784⟩,⟨Z1488,Z4078,Z1488,Z1488⟩,Z2061,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3715,Z858,Z858⟩,⟨Z1518,(R Z4098 u56 56),Z1518,Z1518⟩,Z2170⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1003 u116 116),Z3904,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨Z1619,(R Z4162 u56 56),Z1619,Z1619⟩,(R Z2300 u61 61)⟩,⟨⟨Z524,Z3315,Z524,Z524⟩,⟨Z1196,Z3970,Z1196,Z1196⟩,Z1777,Z2418⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,(R u70 Z1940 70),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2889,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3775,Z895,Z895⟩,⟨Z1537,Z4114,Z1537,Z1537⟩,Z2227⟩,⟨⟨(R u65 Z396 65),Z3211,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3920,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2342⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,⟨(R (R Z1294 u25 25) u58 58),Z3986,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1816,Z2445⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,Z4050,Z1420,Z1420⟩,(R u7 Z1977 7),Z2700⟩⟩,⟨⟨⟨Z190,(R u59 (R u57 Z3010 57) 59),Z190,Z190⟩,⟨Z933,Z3858,Z933,Z933⟩,⟨Z1565,Z4130,Z1565,Z1565⟩,Z2243⟩,⟨⟨Z450,Z3267,Z450,Z450⟩,⟨(R u70 Z1102 70),Z3936,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2368⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4002,Z1354,Z1354⟩,(R Z1848 u116 116),Z2470⟩,⟨⟨Z758,Z3615,Z758,Z758⟩,⟨(R (R Z1453 u25 25) u61 61),Z4066,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2022,Z2761⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3101 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3880,Z973,Z973⟩,⟨Z1587,Z4146,Z1587,Z1587⟩,Z2265⟩,⟨⟨Z478,Z3298,Z478,Z478⟩,⟨(R u71 Z1144 71),Z3954,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2387⟩,⟨⟨(R u6 Z638 6),Z3462,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,Z4018,Z1383,Z1383⟩,(R Z1900 u69 69),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z790,Z3656,Z790,Z790⟩,⟨Z1493,Z4082,Z1493,Z1493⟩,Z2135,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3724,Z872,Z872⟩,⟨Z1523,Z4102,Z1523,Z1523⟩,Z2203⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3182 u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z3908,Z1022,Z1022⟩,⟨Z1625,Z4166,Z1625,Z1625⟩,(R Z2324 u105 105)⟩,⟨⟨Z533,Z3319,Z533,Z533⟩,⟨Z1204,Z3974,Z1204,Z1204⟩,Z1784,Z2422⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨Z1408,Z4038,Z1408,Z1408⟩,(R u70 Z1947 70),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3782,Z902,Z902⟩,⟨Z1541,Z4118,Z1541,Z1541⟩,Z2231⟩,⟨⟨Z421,(R Z3235 u61 61),Z421,Z421⟩,⟨(R u6 Z1074 6),Z3924,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1661 u41 41) u49 49),Z2348⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨Z1309,Z3990,Z1309,Z1309⟩,Z1824,Z2457⟩,⟨⟨(R u71 Z727 71),Z3585,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1424,Z4054,Z1424,Z1424⟩,(R u71 Z1993 71),Z2716⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u59 (R u57 Z3014 57) 59),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z3862,Z942,Z942⟩,⟨Z1570,Z4134,Z1570,Z1570⟩,Z2253⟩,⟨⟨Z457,Z3274,Z457,Z457⟩,⟨(R u7 Z1113 7),Z3942,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2374⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨(R (R Z1371 u89 89) u123 123),Z4006,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1852,Z2476⟩,⟨⟨Z768,Z3619,Z768,Z768⟩,⟨(R Z1475 u89 89),Z4070,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2040,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3136 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3885,Z977,Z977⟩,⟨Z1603,Z4150,Z1603,Z1603⟩,Z2269⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3958,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,Z2393⟩,⟨⟨(R u6 Z647 6),Z3477,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4022,Z1387,Z1387⟩,Z1905,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3675,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,(R Z4086 u56 56),Z1499,Z1499⟩,(R (R Z2142 u41 41) u58 58),Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2845,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3739,Z878,Z878⟩,⟨Z1529,Z4106,Z1529,Z1529⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3187 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3912,Z1035,Z1035⟩,Z1629,Z2333⟩,⟨⟨Z550,Z3323,Z550,Z550⟩,⟨Z1213,Z3978,Z1213,Z1213⟩,Z1795,Z2430⟩,⟨⟨(R u7 Z697 7),Z3534,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4042,Z1412,Z1412⟩,Z1952,Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2908 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3803,Z919,Z919⟩,⟨Z1549,Z4122,Z1549,Z1549⟩,Z2235⟩,⟨⟨Z431,Z3245,Z431,Z431⟩,⟨(R u70 Z1086 70),Z3928,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2359⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨(R (R Z1319 u89 89) u122 122),Z3994,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1829,Z2461⟩,⟨⟨Z735,Z3595,Z735,Z735⟩,⟨Z1428,Z4058,Z1428,Z1428⟩,(R u71 Z2000 71),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 Z3058 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3868,Z951,Z951⟩,⟨Z1576,Z4138,Z1576,Z1576⟩,Z2257⟩,⟨⟨Z466,Z3283,Z466,Z466⟩,⟨(R u7 Z1122 7),Z3946,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,Z2379⟩,⟨⟨Z619,Z3436,Z619,Z619⟩,⟨Z1375,Z4010,Z1375,Z1375⟩,Z1863,Z2483⟩,⟨⟨Z775,Z3627,Z775,Z775⟩,⟨Z1484,Z4074,Z1484,Z1484⟩,Z2051,Z2783⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 (R u121 Z3143 121) 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3896,Z982,Z982⟩,⟨Z1611,(R Z4154 u56 56),Z1611,Z1611⟩,Z2274⟩,⟨⟨Z507,Z3306,Z507,Z507⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,Z1749,Z2409⟩,⟨⟨Z656,Z3495,Z656,Z656⟩,⟨Z1391,Z4026,Z1391,Z1391⟩,(R u6 Z1920 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4090,Z1509,Z1509⟩,Z2158,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
