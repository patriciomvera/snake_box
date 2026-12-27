import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1872515 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478765) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 3440955) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 109963645616186) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781)) (node (node (lf 1695879) (lf 132507192107217) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (node (lf 7084410014100092207262) (lf 128657893703776) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122610379350171)) (node (node (lf 6715326495144419672198) (lf 141304358756543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 16643981317) (lf 132503030849709) (lf 132503030849709)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 14832607389) (lf 3514795) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 17046839422) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 1908841))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3424585) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 123158187999296) (lf 139101174472891) (lf 139101174472891)) (lf 118761685827734)) (node (node (lf 1812111379) (lf 8892402629997261095088) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 3416479) (lf 3288703013) (lf 3288703013)) (node (lf 106115691421881) (lf 131957099724906) (lf 106115691421881) (lf 106115691421881)) (lf 12839366271999003951132)) (node (node (lf 101715631349911) (lf 70927023743041) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170899) (lf 12886007872) (lf 12148170899) (lf 12148170899)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 14966579355) (lf 3326223) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 62129856929895) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 3490133) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401632412) (lf 136352864600136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332377)) (node (node (lf 83418980732527781374738436) (lf 2039929) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 1089553) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 141304358969585) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973740181) (lf 16643981319) (lf 101716973740181) (lf 101716973740181)) (lf 110514274869385) (lf 15772459235)) (node (node (lf 123705863954585) (lf 3195163) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184537) (lf 138549740404776) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 1117024664621449384))) (node (node (node (lf 1417349) (lf 140203773485231) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 3506533) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691405495) (lf 14362132566) (lf 106115691405495) (lf 106115691405495)) (lf 119311441666201)) (node (node (lf 1237015) (lf 1711438235534327868) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 14227767301) (lf 12819226791) (lf 12819226791)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 2214830107) (lf 9482770506747171700928) (lf 2214830107) (lf 2214830107)) (node (lf 101717107957927) (lf 14362001425) (lf 101717107957927) (lf 101717107957927)) (lf 1663051) (lf 128108474425541)) (node (node (lf 11476983971) (lf 3195179) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 139650057355316) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353741) (lf 131407411962027)))) (node (node (node (node (lf 1204357) (lf 68727060930605) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3309885) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977645) (lf 123157785346106) (lf 35738221977645) (lf 35738221977645)) (lf 120960776315028)) (node (node (lf 927837191354318982) (lf 141303419363537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 3539313) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588483047582) (lf 139653010145376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 999920078253801626)) (node (node (lf 1253401) (lf 140754602934462) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 17046683653) (lf 106114751766697) (lf 106114751766697)) (lf 8412634141899923931268) (lf 70925010313297)) (node (node (lf 4228128799) (lf 3211529) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 102264782405656) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 57731273498665))) (node (node (node (lf 1220741) (lf 132507057823917) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 3162443) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100906021037) (lf 131954281152576) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821)) (node (node (lf 10403111059) (lf 1859763) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 3539325) (lf 7315234853) (lf 7315234853)) (node (lf 106115691389089) (lf 136355548954736) (lf 106115691389089) (lf 106115691389089)) (lf 139103322218715)) (node (node (lf 119309428007063) (lf 70926889590849) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 14362001415) (lf 12550824099) (lf 12550824099)) (lf 963883583311200390) (lf 123709890961617)) (node (node (lf 8191210140627843104918) (lf 3162391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184567) (lf 102265856147496) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 6198790635083801870468) (lf 69826572574823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 3342687) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356244535) (lf 14631469140) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417)) (node (node (lf 99516339626131) (lf 141303956054201) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 11274616837) (lf 4228259887) (lf 4228259887)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 120407194837147) (lf 141304358904001) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 17046757502) (lf 103916265447589) (lf 103916265447589)) (lf 128107132035269) (lf 15772442787)) (node (node (lf 7084274890716363292816) (lf 3359011) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433495704) (lf 105565196386356) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 53331750412361) (lf 9150666052578913616040))) (node (node (node (lf 1679533) (lf 1144046262788145326) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691372719) (lf 138552827412566) (lf 106115691372719) (lf 106115691372719)) (lf 123709622493337)) (node (node (lf 47832447000599) (lf 141304224653501) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 1785861) (lf 1450033) (lf 1450033)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 4093878293) (lf 9482761497348356702400) (lf 4093878293) (lf 4093878293)) (node (lf 100617327796375) (lf 15033573472) (lf 100617327796375) (lf 100617327796375)) (lf 129206375243971) (lf 125909316706469)) (node (node (lf 15235113123) (lf 3457325) (lf 15235113123) (lf 15235113123)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (lf 8855446076609906966672) (lf 1071986469458690218)))) (node (node (node (node (lf 1335431) (lf 110016824868412175078228012) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 3473729) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311901) (lf 131953878499386) (lf 68723839311901) (lf 68723839311901)) (lf 1761367)) (node (node (lf 401425) (lf 132507057856721) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 3449251) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738356228129) (lf 136354743648356) (lf 35738356228129) (lf 35738356228129)) (lf 122060489179290)) (node (node (lf 48930482233353) (lf 70927023841401) (lf 48930482233353) (lf 48930482233353)) (node (lf 7084346957107568115856) (lf 10201653272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1630279) (lf 106389051217826615441096736)) (node (node (lf 6375596055) (lf 3244301) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 117657945423896) (lf 66524279119913) (lf 66524279119913)) (lf 14027432133) (lf 66527500755017))) (node (node (node (lf 188423) (lf 139104127590573) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 3178833) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139101174472885) (lf 116561655005256) (lf 139101174472885) (lf 139101174472885)) (lf 53332287348809)) (node (node (lf 1220629) (lf 991319) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 3441023) (lf 11611234469) (lf 11611234469)) (node (lf 141300197744801) (lf 139654620758136) (lf 141300197744801) (lf 141300197744801)) (lf 121510733455517)) (node (node (lf 119307280490633) (lf 70926621089889) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 15033491552) (lf 33538661720085) (lf 33538661720085)) (lf 57729796874249) (lf 141302345474209)) (node (node (lf 53328528793625) (lf 3326231) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703145) (lf 117659019165736) (lf 106115288703145) (lf 106115288703145)) (lf 14027448519) (lf 136904835899593))) (node (node (node (lf 368657) (lf 69826438324327) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 3473761) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356211759) (lf 128657088397396) (lf 35738356211759) (lf 35738356211759)) (lf 123709622509781)) (node (node (lf 117108525703317) (lf 140754200232120) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 12214255621) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 1826911)) (node (node (lf 102815008776339) (lf 141304224751809) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 12080783412) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595131529) (lf 57731139018789)) (node (node (lf 1335331) (lf 3326245) (lf 1335331) (lf 1335331)) (node (lf 1414164371881812010) (lf 14631206964) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192781) (lf 1630362445917274154))) (node (node (node (lf 647185) (lf 111225898279995991999184976) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 3441003) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117023) (lf 1785958) (lf 140200686117023) (lf 140200686117023)) (lf 136904298930377)) (node (node (lf 118207768879251) (lf 140754468831420) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 15301640197) (lf 35737416605737) (lf 35737416605737)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (node (lf 828762948696850582) (lf 15704342545) (lf 828762948696850582) (lf 828762948696850582)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 55528088969251) (lf 3391797) (lf 55528088969251) (lf 55528088969251)) (node (lf 846779546229620890) (lf 125356540198966) (lf 846779546229620890) (lf 846779546229620890)) (lf 51133264076869) (lf 1941613)))) (node (node (node (node (lf 1597603) (lf 132507057873069) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3178821) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714816837451367415836) (lf 109964048269376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441649815)) (node (node (lf 1450129) (lf 141303419314353) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 96718788228421268288241696) (lf 16107044966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 53332555767837)) (node (node (lf 84628054252200188107194376) (lf 70927023808625) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827363070096) (lf 12080701492) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 56630687899719) (lf 106390194929469984315408416)) (node (node (lf 12819112095) (lf 3162383) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 10201382936) (lf 66524816023577) (lf 66524816023577)) (lf 15906480325) (lf 62129454227529))) (node (node (node (lf 1237127) (lf 9298240007368015970476) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 3375445) (lf 1384489) (lf 1384489)) (node (lf 139100905971869) (lf 125357748158536) (lf 139100905971869) (lf 139100905971869)) (lf 48934106505241)) (node (node (lf 29139004497941) (lf 1040439) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 1105925) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 139103322218709)) (node (node (lf 7969714099905612644488) (lf 141304359002361) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674136010772) (lf 15704342535) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135754527527676485877768) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 3473689) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 11275124776) (lf 136901614280873) (lf 136901614280873)) (lf 14966972619) (lf 136905372803241))) (node (node (node (lf 1286289) (lf 132507192090799) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 3375461) (lf 128105521160359) (lf 128105521160359)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (lf 123709622509769)) (node (node (lf 7822122132367603810436) (lf 2072701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 12885426181) (lf 16040468655) (lf 16040468655)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 837756402579759250) (lf 141303956250849) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 12886089792) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560226109437932765320) (lf 1603338648727093284)) (node (node (lf 11208532131) (lf 3457321) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559987) (lf 128654940913716) (lf 105016045559987) (lf 105016045559987)) (lf 123709085573321) (lf 130307900334283))) (node (node (node (lf 1433745) (lf 111225898279995991730552880) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3342701) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866543) (lf 16913219708) (lf 140200551866543) (lf 140200551866543)) (lf 8265118743802991411352)) (node (node (lf 100615985488019) (lf 2089087) (lf 100615985488019) (lf 100615985488019)) (node (lf 91880723694654925561987088) (lf 15704342533) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 16643981329) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 55528894308389) (lf 3522869) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026797) (lf 136351656640566) (lf 35738222026797) (lf 35738222026797)) (lf 1531274456747122708) (lf 68726792478821))))) (node (node (node (node (node (lf 286739) (lf 68727060930661) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3473723) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 116560715481146) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701)) (node (node (lf 1433759) (lf 132507192107185) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 3457393) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751548590) (lf 131956428636256) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 140203773386943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 16644087928) (lf 106114751783081) (lf 106114751783081)) (lf 125908377215173) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 92369177608216) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 62129454243941))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3457353) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 125357211287616) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846)) (node (node (lf 10134659219) (lf 9445818464107209818288) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 3441021) (lf 4094042157) (lf 4094042157)) (node (lf 106115691421873) (lf 136355146301546) (lf 106115691421873) (lf 106115691421873)) (lf 12839492372788570325020)) (node (node (lf 119307817394327) (lf 70927023611969) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550856883) (lf 13422878792) (lf 12550856883) (lf 12550856883)) (lf 927851487757353094) (lf 141302345490649)) (node (node (lf 12819095703) (lf 3178773) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 139648178307096) (lf 136901614297269) (lf 136901614297269)) (lf 6376005711) (lf 66528037642313))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574827) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 3539285) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298010295745849426076) (lf 138551887888456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426865737)) (node (node (lf 83418980840616371454885892) (lf 13872528070709319761976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 1187973) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 1269787) (lf 141304358969569) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 16644104312) (lf 103915996995749) (lf 103915996995749)) (lf 128107668906183) (lf 15369789635)) (node (node (lf 123705863938201) (lf 3244315) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614182553) (lf 139649252048936) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 1080992018976014504))) (node (node (node (lf 1679493) (lf 1144046262788374734) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 3539301) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691405487) (lf 128657222615126) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 1711436585126035516) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 14228168788) (lf 16040452263) (lf 16040452263)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 1946378261) (lf 9482770506747171569856) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957911) (lf 14362484822) (lf 101717107957911) (lf 101717107957911)) (lf 1486230763086635074) (lf 128108474425509)) (node (node (lf 12013854883) (lf 3244331) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (lf 132506252353737) (lf 131407411765419)))) (node (node (node (node (lf 1335429) (lf 68726792429645) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3350935) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221977629) (lf 125356808634426) (lf 35738221977629) (lf 35738221977629)) (lf 118761551593620)) (node (node (lf 1187857) (lf 141303419363505) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 3252619) (lf 102816082649251) (lf 102816082649251)) (node (lf 9371806279240076607646) (lf 15301656676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122060556427418)) (node (node (lf 31338296188951) (lf 1153061708313116862) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 17046741118) (lf 132503030833321) (lf 132503030833321)) (lf 8412670170696942895236) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3227913) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 105563317338136) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 66528037642343))) (node (node (node (lf 1351813) (lf 139104396091597) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 3195211) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021021) (lf 136352327729216) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593)) (node (node (lf 12013723795) (lf 1851570) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 3359103) (lf 7315365933) (lf 7315365933)) (node (lf 141300197744825) (lf 138554572243056) (lf 141300197744825) (lf 141300197744825)) (lf 123709890977949)) (node (node (lf 88520954912905) (lf 70926889525345) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824083) (lf 14362402902) (lf 12550824083) (lf 12550824083)) (lf 1646665) (lf 141302345474265)) (node (node (lf 1318945) (lf 3211543) (lf 1318945) (lf 1318945)) (node (lf 101717107875993) (lf 105564391079976) (lf 101717107875993) (lf 101717107875993)) (lf 6375989319) (lf 136905372803301))) (node (node (node (lf 7379382255801213173892) (lf 62129856897103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 3375457) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356244527) (lf 123159530176596) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073)) (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 11275378728) (lf 4228243499) (lf 4228243499)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 102814874558611) (lf 141304358772929) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 10201735192) (lf 103916265447573) (lf 103916265447573)) (lf 114912455598217) (lf 1053967672365564066)) (node (node (lf 8264866511433774596240) (lf 3195173) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405299277976) (lf 109963242962996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 1144045712696787118) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691372703) (lf 139652339056726) (lf 106115691372703) (lf 106115691372703)) (lf 136903762026697)) (node (node (lf 84023517546408279781031942) (lf 141304224522429) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416622121) (lf 1785989) (lf 35737416622121) (lf 35737416622121)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 6241361941) (lf 3162371) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 15302008932) (lf 105015642742935) (lf 105015642742935)) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 8338730055520019054755) (lf 3211569) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295844221098) (lf 117659958689846) (lf 855787295844221098) (lf 855787295844221098)) (lf 8855446076609906933904) (lf 1071986469458493610)))) (node (node (node (node (lf 1597575) (lf 132507057873125) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 3506497) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 136351925076026) (lf 68723570810925) (lf 68723570810925)) (lf 5973401623)) (node (node (lf 663569) (lf 132507057856689) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 3473785) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 70922862567457) (lf 138553766936676) (lf 70922862567457) (lf 70922862567457)) (lf 1810525)) (node (node (lf 84628054252200188107210772) (lf 70927023841393) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 11274616839) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56629748359235) (lf 106390194929471084095537184)) (node (node (lf 6375858207) (lf 3260685) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 14630977560) (lf 66524279119897) (lf 66524279119897)) (lf 14832771277) (lf 66527500754985))) (node (node (node (lf 319495) (lf 9298240007368016167116) (lf 319495) (lf 319495)) (node (lf 819747502366670982) (lf 3211601) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 139101174472877) (lf 117661166649416) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769431)) (node (node (lf 29138736029715) (lf 991287) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 3473791) (lf 12684992683) (lf 12684992683)) (node (lf 106115557171377) (lf 139654889193596) (lf 106115557171377) (lf 106115557171377)) (lf 139103053766861)) (node (node (lf 119307817394313) (lf 70926621089857) (lf 119307817394313) (lf 119307817394313)) (node (lf 1387141674337476644) (lf 15301927012) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 99135754527527676485877828) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 3375385) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703129) (lf 14631108648) (lf 106115288703129) (lf 106115288703129)) (lf 14966989007) (lf 136904835899561))) (node (node (node (lf 630801) (lf 61030076833839) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 3490145) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356211743) (lf 131955623329876) (lf 35738356211743) (lf 35738356211743)) (lf 119311441764553)) (node (node (lf 117110136316053) (lf 136904768684216) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 12214902838) (lf 11879702699) (lf 11879702699)) (lf 15235326147) (lf 53332690001999)) (node (node (lf 120407194820755) (lf 141304224686305) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 12215001142) (lf 846777897163571348) (lf 846777897163571348)) (lf 128107668971721) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3211559) (lf 2617548835) (lf 2617548835)) (node (lf 1414164371881811994) (lf 123157382692916) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192777) (lf 131407546245347))) (node (node (node (lf 385055) (lf 111225898279995991999184944) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3457387) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 105015911309487) (lf 15705260138) (lf 105015911309487) (lf 105015911309487)) (lf 123709622395033)) (node (node (lf 100615985504407) (lf 140754468700348) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 15301910628) (lf 62125695672361) (lf 62125695672361)) (lf 97926681115943859833552900) (lf 122610245099679)) (node (node (lf 12684861595) (lf 3227907) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 15704662122) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 55528894275619) (lf 3424565) (lf 55528894275619) (lf 55528894275619)) (node (lf 855786745484361882) (lf 12214648886) (lf 855786745484361882) (lf 855786745484361882)) (lf 51133264076821) (lf 62129722712165)))) (node (node (node (node (lf 873787397950718084) (lf 139104127639781) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3342661) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 116561118134336) (lf 106115557187765) (lf 106115557187765)) (lf 122609976533143)) (node (node (lf 1712273) (lf 132506789224625) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 3219847) (lf 3288703019) (lf 3288703019)) (node (lf 96718788228421268288176160) (lf 16643981414) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 68725987057741)) (node (node (lf 84122774184073) (lf 70927023808609) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282405043) (lf 12214919222) (lf 12282405043) (lf 12282405043)) (lf 113812943986883) (lf 123710025212121)) (node (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 128653061865496) (lf 66524279021593) (lf 66524279021593)) (lf 15906611405) (lf 62129454227497))) (node (node (node (lf 1368199) (lf 9298226494919463764140) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 3391829) (lf 26940786663461) (lf 26940786663461)) (node (lf 7084401006900703232156) (lf 13422608456) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882073)) (node (node (lf 46731190542357) (lf 843863) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 1089543) (lf 15906250925) (lf 15906250925)) (lf 141300197695649) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 141304359002353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608667668) (lf 15704580202) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527527676485861384) (lf 9445746397716005126304)) (node (node (lf 53330676293657) (lf 3490073) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 128654135607336) (lf 136901614280857) (lf 136901614280857)) (lf 16040714443) (lf 132506789159081))) (node (node (node (lf 1417361) (lf 140203907735759) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 3391845) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705591) (lf 14631485526) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930391)) (node (node (lf 7822230218758660702340) (lf 68726792364093) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 12885991488) (lf 11745452199) (lf 11745452199)) (lf 1017924579749298371) (lf 12913288357382309134366)) (node (node (lf 981871590655615122) (lf 141303956250817) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 13422960712) (lf 1499191) (lf 1499191)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 11476967587) (lf 3506473) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 131953475846196) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529) (lf 130307900334251))) (node (node (node (lf 1695889) (lf 111225898279994892218925104) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3285391) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200551866527) (lf 17047437438) (lf 140200551866527) (lf 140200551866527)) (lf 9150593986187843141784)) (node (node (lf 118208171532435) (lf 14093889002892771967038) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 15704563818) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 16644186232) (lf 31339772813353) (lf 31339772813353)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 55528894341157) (lf 3424567) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (lf 1531272257522401300) (lf 59930565189709))))) (node (node (node (node (node (lf 548899) (lf 62129722662989) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3522875) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 117660227125306) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253)) (node (node (lf 1695903) (lf 141303419363561) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (node (lf 9371810785588751548574) (lf 136354475212896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122610245001371)) (node (node (lf 7896026205551489900678) (lf 140754603065566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849705) (lf 16912449541) (lf 132503030849705) (lf 132503030849705)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 98966247473176) (lf 66524816023607) (lf 66524816023607)) (lf 6241755205) (lf 66527500755045))) (node (node (node (lf 565253) (lf 139104396091621) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3490121) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665309) (lf 12885737536) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062)) (node (node (lf 10403094675) (lf 9445818464106941382832) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 3473789) (lf 7315267629) (lf 7315267629)) (node (lf 141300197744829) (lf 138554169589866) (lf 141300197744829) (lf 141300197744829)) (lf 123709890978005)) (node (node (lf 101715094462601) (lf 70926889590897) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282388643) (lf 14227767303) (lf 12282388643) (lf 12282388643)) (lf 963880284776317062) (lf 141302345490641)) (node (node (lf 14966579351) (lf 3227925) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719529) (lf 98967321215016) (lf 106115288719529) (lf 106115288719529)) (lf 7449747535) (lf 66528037642281))) (node (node (node (lf 79791760605864921497911300) (lf 62129856929871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 3277149) (lf 57727112224777) (lf 57727112224777)) (node (lf 9298023808193998979228) (lf 139651399532616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48933972287513)) (node (node (lf 99516071190675) (lf 141303956185305) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 10200743941) (lf 1433647) (lf 1433647)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 32437673631771) (lf 141304358969537) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996995733) (lf 16912539772) (lf 103915996995733) (lf 103915996995733)) (lf 128106595147913) (lf 15369789603)) (node (node (lf 123708011454621) (lf 3277083) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084382990303170461848) (lf 100067638165556) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1712209) (lf 1117020815994978472))) (node (node (node (lf 1417373) (lf 1144046262788374702) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 3359079) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691405471) (lf 131955757547606) (lf 106115691405471) (lf 106115691405471)) (lf 123709622493385)) (node (node (lf 47830433718291) (lf 14020102025498287898684) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 14362001413) (lf 16040583343) (lf 16040583343)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 6241361947) (lf 9482770506746634698944) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 1785873) (lf 105015777091735) (lf 105015777091735)) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 15235080355) (lf 3260715) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (lf 8265082710607389065360) (lf 129207851638955)))) (node (node (node (node (lf 1597573) (lf 68726792429613) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3408193) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 12483084346) (lf 68723839311925) (lf 68723839311925)) (lf 120960574849172)) (node (node (lf 139273) (lf 132507191877809) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 3408249) (lf 129204361715875) (lf 129204361715875)) (node (lf 1581121) (lf 128658162139236) (lf 1581121) (lf 1581121)) (lf 999920078253801626)) (node (node (lf 48932092846103) (lf 140203706269886) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607917) (lf 1187847) (lf 132504104607917) (lf 132504104607917)) (lf 8412670172895966150788) (lf 70925010313249)) (node (node (lf 2080595991) (lf 3178765) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 109961363914776) (lf 66524816023605) (lf 66524816023605)) (lf 14832738507) (lf 62129454243913))) (node (node (node (lf 1613957) (lf 139104396091565) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 3293515) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557138605) (lf 138551351017536) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882133)) (node (node (lf 12013756563) (lf 1040505) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 3383707) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 106115691323553) (lf 139654083887216) (lf 106115691323553) (lf 106115691323553)) (lf 121510733455565)) (node (node (lf 101715631349909) (lf 70926889525313) (lf 101715631349909) (lf 101715631349909)) (node (lf 6863008549520194945170) (lf 1785863) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120437257) (lf 123709890961569)) (node (node (lf 35736342749213) (lf 3227927) (lf 35736342749213) (lf 35736342749213)) (node (lf 136901614297257) (lf 109962437656616) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 132506789388489))) (node (node (node (lf 7379454313395251101828) (lf 62129856897071) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 3408225) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356244511) (lf 125358553464916) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369)) (node (node (lf 117110136283283) (lf 140754200363224) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 12080021509) (lf 7449468971) (lf 7449468971)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 120407060603027) (lf 141304224751857) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 11275477032) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906181) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3227941) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1531963) (lf 116560312827956) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 1630363545496281162))) (node (node (node (lf 253969) (lf 1974385) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 3359083) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200686117047) (lf 15034171488) (lf 140200686117047) (lf 140200686117047)) (lf 119311307448473)) (node (node (lf 87421443301523) (lf 139104127525053) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 15033171973) (lf 62125695688745) (lf 62125695688745)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530086) (lf 835601) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 1351717) (lf 3309873) (lf 1351717) (lf 1351717)) (node (lf 855787295844221082) (lf 14631223350) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855446076609772716176) (lf 1062978719843958954)))) (node (node (node (node (lf 1335443) (lf 139104396091627) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3522881) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 138550948364346) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881991)) (node (node (lf 1187977) (lf 141303419347153) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 3506553) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35737953509409) (lf 139653278580836) (lf 35737953509409) (lf 35737953509409)) (lf 53332555767885)) (node (node (lf 84628054252196339615170568) (lf 70927023841377) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497320592) (lf 11275395112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 47834058006599) (lf 106390194929471084095471648)) (node (node (lf 10805829787) (lf 3293453) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 123155503644696) (lf 35737953443865) (lf 35737953443865)) (lf 15906513101) (lf 57731273269289))) (node (node (node (lf 581639) (lf 9298240007368016167084) (lf 581639) (lf 581639)) (node (lf 819750800968704134) (lf 3244369) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 139101174472861) (lf 14631370824) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348761)) (node (node (lf 46730922074131) (lf 1040487) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 3539327) (lf 15906218155) (lf 15906218155)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 119309428072601) (lf 70926620958785) (lf 119309428072601) (lf 119309428072601)) (node (lf 1387141674337476628) (lf 835591) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 99135164195684672269221896) (lf 9445746397716005191888)) (node (node (lf 35736342732825) (lf 3408153) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 123156577386536) (lf 136902151184565) (lf 136902151184565)) (lf 16040730831) (lf 128108474212521))) (node (node (node (lf 237573) (lf 140203907735787) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 3514795) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956087) (lf 136353669906516) (lf 69823350956087) (lf 69823350956087)) (lf 136903762043093)) (node (node (lf 117110136348821) (lf 1153058409375531192) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 12482723845) (lf 11879702695) (lf 11879702695)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 120409073901723) (lf 141304224686273) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 12483436602) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262142083443769540) (lf 1603340847951945796)) (node (node (lf 2885984291) (lf 3408169) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455803985946) (lf 125356405981236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553310987325458780586000) (lf 131407546245323))) (node (node (node (lf 9961593105864873607174) (lf 111225344864161882050265136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 3539307) (lf 1400875) (lf 1400875)) (node (lf 105015911309471) (lf 16107913328) (lf 105015911309471) (lf 105015911309471)) (lf 136904298930329)) (node (node (lf 118208171548823) (lf 139104060407996) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 835589) (lf 62126769446957) (lf 62126769446957)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (node (lf 855784546461073558) (lf 16107044881) (lf 855784546461073558) (lf 855784546461073558)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 29140078370853) (lf 3473717) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 128655075131446) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 68727060930667)))) (node (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3375433) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 117660629778496) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959238)) (node (node (lf 1204243) (lf 9445818464107210014928) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 3375485) (lf 3020251173) (lf 3020251173)) (node (lf 96718788228421268019740704) (lf 16912449638) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68725987057693)) (node (node (lf 101715094462613) (lf 70927023808577) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 12483354682) (lf 12550840499) (lf 12550840499)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 10671579287) (lf 3244303) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719541) (lf 131951596797976) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 66527500738633))) (node (node (node (lf 1630343) (lf 9298240007367613317292) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 3424597) (lf 57727112241161) (lf 57727112241161)) (node (lf 9298023808194401697964) (lf 128656283091016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287332425)) (node (node (lf 46732801155093) (lf 843831) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 1106053) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 141304359002337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447603) (lf 16107044871) (lf 103916265447603) (lf 103916265447603)) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 87046200935750735069642768) (lf 3522841) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288604825) (lf 131952670539816) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 136904835670185))) (node (node (node (lf 1679505) (lf 140203907735727) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 3424613) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823216705583) (lf 123159664394326) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509721)) (node (node (lf 7822230220957683957892) (lf 1711438235534458972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 13422362629) (lf 12819226795) (lf 12819226795)) (lf 1613893) (lf 123710025195735)) (node (node (lf 981886983952621714) (lf 141303956119745) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 14227767313) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443769480) (lf 13134568226422339960868)) (node (node (lf 12013838499) (lf 3522857) (lf 12013838499) (lf 12013838499)) (node (lf 103916399648939) (lf 136351522422836) (lf 103916399648939) (lf 103916399648939)) (lf 132506252353743) (lf 130307900137643))) (node (node (node (lf 1302663) (lf 132507192107241) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3375473) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200551833775) (lf 125359358771296) (lf 140200551833775) (lf 140200551833775)) (lf 9150593986187708924056)) (node (node (lf 118209782145171) (lf 141304358887647) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524526761) (lf 16107044869) (lf 97318524526761) (lf 97318524526761)) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 16912621692) (lf 31339772813337) (lf 31339772813337)) (lf 6241755211) (lf 61029808136231)) (node (node (lf 88253503491431971867082756) (lf 3359035) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 139650191573046) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 59930565189677))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129722662957) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3277117) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860061) (lf 14631256122) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076)) (node (node (lf 1695919) (lf 132507192074449) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 3506545) (lf 129204227498147) (lf 129204227498147)) (node (lf 9371810785588751483038) (lf 138553498501216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 122060556427466)) (node (node (lf 7896026205551422750854) (lf 140754603065534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 16912523388) (lf 132504104607919) (lf 132504104607919)) (lf 7822338331541218279556) (lf 53332555800609)) (node (node (lf 2214846491) (lf 3178761) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 100065759117336) (lf 31339772715033) (lf 31339772715033)) (lf 7315628109) (lf 57731273498697))) (node (node (node (lf 1122437) (lf 132507057823949) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 3539273) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021045) (lf 128655746220096) (lf 139100906021045) (lf 139100906021045)) (lf 1777753)) (node (node (lf 12013707411) (lf 9445818463007429755056) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 3506557) (lf 4094009381) (lf 4094009381)) (node (lf 106115691389105) (lf 139653681234026) (lf 106115691389105) (lf 106115691389105)) (lf 123709890977997)) (node (node (lf 119307280507017) (lf 70926889590881) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282388627) (lf 14228185172) (lf 12282388627) (lf 12282388627)) (lf 963883583378350214) (lf 141302345490593)) (node (node (lf 14966841503) (lf 3277077) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719513) (lf 100066832859176) (lf 106115288719513) (lf 106115288719513)) (lf 6375989323) (lf 62129453998121))) (node (node (node (lf 110512261243017) (lf 62129856929839) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 3318163) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (lf 66526426865689)) (node (node (lf 117108257235091) (lf 141303956185273) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 10201636888) (lf 3288719403) (lf 3288719403)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 1270031589472165906) (lf 141304358904033) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 99517816152213) (lf 17046683655) (lf 99517816152213) (lf 99517816152213)) (lf 119311039013061) (lf 15772442819)) (node (node (lf 123708011454617) (lf 3211553) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405433594024) (lf 102266661453876) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750412365) (lf 1117024664621220008))) (node (node (node (lf 1679517) (lf 1080995317913600174) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 3408231) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200686117051) (lf 136353804124246) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930389)) (node (node (lf 47830836387863) (lf 141304224653533) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 14362386518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 6241394717) (lf 9482770504547611443392) (lf 6241394717) (lf 6241394717)) (node (lf 105015642841239) (lf 1786001) (lf 105015642841239) (lf 105015642841239)) (lf 120410282221763) (lf 130307497681061)) (node (node (lf 12013887651) (lf 3309867) (lf 12013887651) (lf 12013887651)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 8855378520966094717072) (lf 1071986469458690250)))) (node (node (node (node (lf 1204359) (lf 110016382146554406048989228) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3440961) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311917) (lf 128655343566906) (lf 68723839311917) (lf 68723839311917)) (lf 990910679573102740)) (node (node (lf 270353) (lf 141303419347177) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 3424633) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356228145) (lf 131956697071716) (lf 35738356228145) (lf 35738356228145)) (lf 120960977551514)) (node (node (lf 31338296188937) (lf 2105473) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607913) (lf 1187975) (lf 132504104607913) (lf 132504104607913)) (lf 8412670172896167501956) (lf 106390194929471084095537232)) (node (node (lf 4228112407) (lf 3195149) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 116558433779736) (lf 31339638497305) (lf 31339638497305)) (lf 15906480331) (lf 62129454243881))) (node (node (node (lf 73735) (lf 139104127590605) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 3342667) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138589) (lf 139650862661696) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545)) (node (node (lf 801725406134829203) (lf 991335) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 3408255) (lf 11879686315) (lf 11879686315)) (node (lf 141300197744817) (lf 138555109113976) (lf 141300197744817) (lf 141300197744817)) (lf 139103053766869)) (node (node (lf 101715094446217) (lf 70926889394241) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 1785991) (lf 1482805) (lf 1482805)) (lf 57729259970569) (lf 141302345474257)) (node (node (lf 35736342749209) (lf 3277079) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 116559507521576) (lf 136901614297241) (lf 136901614297241)) (lf 14027448523) (lf 132506789388457))) (node (node (node (lf 237585) (lf 69826572574799) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 3440993) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956091) (lf 14227914836) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385)) (node (node (lf 99516339658901) (lf 140754200363192) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 12080685108) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 120409073885339) (lf 141304224751841) (lf 120409073885339) (lf 120409073885339)) (node (lf 6936804533563976614036) (lf 12080021521) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119310502109321) (lf 59930430971973)) (node (node (lf 8265006124671624741008) (lf 3309861) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11584834534455803985946) (lf 117659824472116) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62127843418185) (lf 1630363545496281130))) (node (node (node (lf 385041) (lf 62129856946257) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 3391851) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200686117039) (lf 15302606948) (lf 140200686117039) (lf 140200686117039)) (lf 136903762026649)) (node (node (lf 100615582834835) (lf 140754468831452) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 15033475168) (lf 62126769446959) (lf 62126769446959)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 10805813403) (lf 3195139) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530070) (lf 1187942) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 29139809902627) (lf 3375413) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 123157516910646) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 1071985919098699946)))) (node (node (node (node (lf 1597587) (lf 132507057873101) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3547567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95509714830349899919622172) (lf 139650460008506) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122610110881943)) (node (node (lf 1319057) (lf 141303419314385) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 3539321) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 96718788228421268288241712) (lf 15704342630) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68725987057749)) (node (node (lf 84628054252200188107210760) (lf 70927023841345) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497287824) (lf 12080021511) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 56630151028807) (lf 106390194929471083827036192)) (node (node (lf 10805829783) (lf 3326221) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 125354526933016) (lf 66524816023593) (lf 66524816023593)) (lf 14832738501) (lf 66528037642341))) (node (node (node (lf 1122439) (lf 8855504637150434525356) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 3342673) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 139100905971885) (lf 123158724870216) (lf 139100905971885) (lf 139100905971885)) (lf 66526426882121)) (node (node (lf 46732801122323) (lf 1040471) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 57349) (lf 11879686309) (lf 11879686309)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 70926084087873) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387139475112755220) (lf 1106022) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135754527523827993837576) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 3424537) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973658265) (lf 125355600674856) (lf 101716973658265) (lf 101716973658265)) (lf 13893198023) (lf 136905372803273))) (node (node (node (lf 9887797121271134814212) (lf 132507192090831) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 3539297) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148527) (lf 138552693194836) (lf 34638576148527) (lf 34638576148527)) (lf 119311441764505)) (node (node (lf 6641530511650192507012) (lf 1153058409375531192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 12483338298) (lf 12819243183) (lf 12819243183)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 120409073868947) (lf 141304224555201) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 12885426193) (lf 846776247694688404) (lf 846776247694688404)) (lf 7969930299079227113608) (lf 1603340847951945764)) (node (node (lf 1306066984232058915) (lf 3424553) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414163272302936090) (lf 12080431156) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553901283135817486237712) (lf 131407546245291))) (node (node (node (lf 1302673) (lf 111225898279995991998988336) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 3309933) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200551866551) (lf 16644784248) (lf 140200551866551) (lf 140200551866551)) (lf 136903761928345)) (node (node (lf 118209782161559) (lf 1153060608667254972) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 1089638) (lf 62126769446953) (lf 62126769446953)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 16107315312) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 55528357437477) (lf 3506485) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 131953610063926) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122756) (lf 62129722712141)))) (node (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3408201) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187741) (lf 14631305280) (lf 106115557187741) (lf 106115557187741)) (lf 122060287959190)) (node (node (lf 1543675923) (lf 9445818464107210014896) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 3391869) (lf 7315234859) (lf 7315234859)) (node (lf 96718788228420168508112928) (lf 17046683750) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 70927023743073) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 12885426183) (lf 12148170915) (lf 12148170915)) (lf 118211393167559) (lf 123710025212065)) (node (node (lf 12819095707) (lf 3260687) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974313) (lf 136349643374616) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 66527500738601))) (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3473749) (lf 31339370061861) (lf 31339370061861)) (node (lf 9298023808194401697948) (lf 131954818023496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769429)) (node (node (lf 46732801187861) (lf 712759) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 1187845) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 141304359002305) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973740197) (lf 16107233392) (lf 101716973740197) (lf 101716973740197)) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 106113677910169) (lf 3162395) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184553) (lf 136350717116456) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 1117024664621449416))) (node (node (node (lf 1286277) (lf 140203773485263) (lf 1286277) (lf 1286277)) (node (lf 101716168319113) (lf 3457381) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216705567) (lf 125358687682646) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043081)) (node (node (lf 7822230220957885309060) (lf 1711438235534458940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 13422862408) (lf 16040452267) (lf 16040452267)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 1286173) (lf 9482770506747171700960) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 14228267092) (lf 105015777091763) (lf 105015777091763)) (lf 8560262142083443753096) (lf 130307766132963)) (node (node (lf 15235063971) (lf 3162411) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648923) (lf 138550545711156) (lf 103916399648923) (lf 103916399648923)) (lf 132505178579145) (lf 131407411962059))) (node (node (node (lf 1433735) (lf 141303419363565) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3408241) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200551833759) (lf 15033221216) (lf 140200551833759) (lf 140200551833759)) (lf 122610379350219)) (node (node (lf 118209782210711) (lf 141304358887615) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 16107217008) (lf 106114751783085) (lf 106114751783085)) (lf 117111747322053) (lf 9371954918371161129118)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 17046683665) (lf 66524279136309) (lf 66524279136309)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 88255274378863047984037892) (lf 3391803) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 105565599039546) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p1872515 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2457485350de2385a4eccd9315ca04340708da115b227644bf89f51a9936866c98ae5021a03846d084471bea37066e18b089b43368457080250042007c6fa8b091b062bb40dd8db7023224dc4da89b915fa25ec4bf8a3b144623342fe87810f6e1c2429d8adc9b6f0094010801f037604644da89b712f625f451d8a0f0bfa1264349869707ea23cc5824da18042007c4ec897f137204640dd8aed1b0a38424ecc8cd0f0218842888025003e2764511853715ba37ec6db8dd315a1364e6c98ae5021a03840128021003e37d4584894312722bb458281bb023226d44bd8a3b1b8234b46d08ae09b27364c56c4e178a22189270ac6d10e2d384e1d188d28c27133c291410d8c260432707c15707e5209e413806a9bb310c44794dcb9bb22a5a086c10d160203845728dcb115a2c226ecc24913bb260c4ee4d93928a3842086cae5021a03846c98ad11bb2383a708cdf51611275e54889d69c1f383c57686271bda042455c801d1bf62b743228ae11a5a18843728523002e133c30586070d76035a707c6270c9637ec56e4dd995ca03846fa8dd91611383670188e09c1735c469b4e09804a008c3ac4e078a061dca702c82b1bc1361e2368d869c0733144f94e0186460fb26ffccc5147936e62308db89bfb0c8c23b83ec9bf337e45664dfb804a008c00f88d1119a0eb41d487810f6e1ec45648ad915fa2bc417b824d0eb22aae6f189d494972aac5254df98046008400f8119067637de4f889b49aff241c6bf89089beb22d457a4df385c202226f8ca3d0e3237be4be8a4e9bdb0e8c4684deb93e228326dbc023003e1e043de8db69bd30ed44684d4d804600846a649f1954227c26a9c0230042354a6e8c025003e1e046e8853b0ba62bf26f3c6dd0c3d35366a688d09ba7197c6e988cc9bcb287c6f1caa114b53786416806a9bbf2a546eeca551375376e3db88cc9bb3250c576864115c237046964dd792fa2a3a4dfca99137d37565478a91141d37463dc8dd115e9374e57a87bd1ba308945644dcf8da2187a6e6c7bd1ac1372e323864d15c236145764dc98de21a2a6e3c31d07d93716373890893832a6c4e04dc3921237063788ae89b7f200c3c187569b7b1ee457e4dbb884e0fb26dcc32306dd00066d980009b6f09245644db5804a00842fd4db391762bd26d8c50500d536be18d83a306dd36b61fe88e09b5725fc4ec4da98dde369e2b886909b4b20c40354da3877e233a6d0c6970bf9367e1d283729b3b1b044774ab7951a25c65508a9e831b196c02ac95d119900060c6805500022adc6c989709b2f19544694d959b2a365a6cdc3a91572007418d8d3f1b0e0b84118801503b20d441aa842f094a03646ccc65511a1365e0d58ab91b062bb40dd8ad907522514236836f06e6131419282d5046136561d681ab1b062bb40dd8ad9128a11b41b984c504ae233a6c9c8bd15e9364632a88cc9b1f0ed44674d8d8caa18826c5c65f119936262338cd29b07196c6c14d8786360e741b74d858ca2360e373861e9b031a9434549f9930627e26bfc6fb10ba02226bec43300d535ee5508d7993e20cda6bbc31b073e0dc26bac981148135ce4a888d09ae317ec6b7ca5f1adb2a1451f4d6b866e35a65208d6794aa27da6b2ca1f1ac72a8451d4d618772234a6afc7591abb33e44fa4aab955a2aaa6adc8a906a1356637886249aaf0c9c192801a9aab0ea44674d539a9a233a4fecd53159926164c289fc9aa7008c01083369aa30ea44684d4f8a06157a6a6c3b5066e2b32512c9811449352e40d88f09a9319ac466497181d626ac4b889c1028d351e1da8d4592b6233a6a1c6530c41340e68189f09a8310c42634d3f86360e8c1b84d3d92b223324f2c9c514f6279269dc403066529964f78aad14c934e62cb806a9a6f13ac3ac4d3583021b2c2c6859b0fd934ce4a1867511a134c606686089a5f10b40354d138b1a344a696c6550c3d34ae163827c89e313342bd856309e228665148a99143134a63bb87750b32141a68fc5bf1a3d349e14887ee9a4b1fcc3e74d238ff21f32690ca9d14db2ab45364d1f85ca022268ec9411209346e206891711bd34662c782b500d5345e4208c7e9a2b163c3474d138b1e23ba688c3df0d15343e14083ee9a1b11ec23c80889a171d144554d0990b6341e49d89049a0b296c681caa1151934065ca80bd17a529ae5428a6a9997332c0034cff83da1de267ec47b0df6243267dc1570d1533e64bf8a5e99ef1bdc37a808899eb1de43b987b3042d337e00381fb19bd33ce359806a99e310ac66c4cef86520cac00d4ced8fd21fbc160858f00d533ae49c89089337266c674c057131f25c44c74ce792d6001a672c7470ae61fb2671c7470e92006a670c00719bf015c4b58a991319336e66d899899bb24e44834cdb953228c266cc823104201aa66bc57119ab1bd43434cd3863a106c1f64cd19006333e20688de999b13ac61b451b8a3615b426d4ccb80ea25bc54d899a9993266c03a4cc7828602c40574cc592fa2a8a661c4d309a21f9a660c0f70c4132fe069860a997b0e345f246378c6e31743248c328c6f18cc31b8c36870b0dfc1c28bc899771e2c6488c9b0f0632a23c5ccbb19161e2c6474cbb8f0a1e5c64c4cb9997232ec6238633189532ee31f862d18b932e662a8c670c52321265bc159001201aa65ac029014a05c40ac807700d5) (ReplayFast.packedGroup 6 0x3abc7508e5916d22ddc32c8e789d5f2c3c56180b11d5a0d542648eab863e0c8400d47fb8ff613b43aa4e598f3e189c04d80971d422da44a9865916b613ac2fe86931cb21cea750c39b037624d44618a8f152a25f44c08a0f1376127c12081189d370164561835106b20c8406c4e8f8ea22d340fc8b5114b628ec0f68b730c4e3aac74d8e8f16c6197c32a8b5b16be1e843aa87f10ff21fcc5be8b771d461a4c2fb4e8f8c4e3a845af866b16b61e845b987550fe21fe43f98b7d16ee3a3c7514ea19d4217ec05883549d372dcc46488cb07462d4c72987550f422d6c32f8e9a9ca7026c04c87f10fe6394a750c31b1d413ab65868abf011602d405d8ce09d573a64754cea516c53a9e0f282309d4b22ec5b74e558132025c34e88dd11c6243c4978e549d4725344774ea1917e2d4a74fc3f506a13a7649c88ee8ea31d445b74e9b917e2d8a74cc65f0caa2d6c2758b5e9d2f22e45c04e93836a02e4089496f953625ba4cdc99b00e939f615382a1093d1d465b9875116ee1fcc3c18a5b03da1d5474484dd1cfa2d6c2758e8316bd39f604d8099012a01ec03c8b0f0cbe1ef413682730ab20eb473e475183da1d4474988c91d113a560d9845309393a4e04c809504e623147444e7f877209ca3a8ca3b013602643a88e7f0fe2229c748c7b91d113a3e3578b669d1b02e419a475183da189c04c80950f021e143c3875104e62dec5ad83b90cd619dc5a88b5f16963a2e05e85fa9cff296c0f6875509ba39fc5ad84eb16be3a0c744c8af16f53a1e48d8b809d0b0fdc24c4e838caa3a0645d8b629cff026c04c809500f601e458787bb04da156413988af16f60eb432f8e7d846e00642944e7b871a0fdc1994e7996b61fcc7324e778de22d9a73ac98d00ad39ce0fc8d369ce32384737caa312fa39b64f983349cd7119c2614e6991662d4a733c0bd0bf139963ce8e6389d61d52730c40d0669397e4588b7a9cbb02f472dcd710ea9339e4b68ce69cb31b745b34e5791622d8a72ac3f5098e2d62729c8a716ed39464568b809c9f22bc5b74e4d817a0cd2725c4eb1c931d546b785f69c8f07e47208e459aba1d5a721c921089e23ea720c0bd03f20e3c19b4a29953228a221fc4d10b16143221ec43f00ca10f26cec9551c7e35f44158d9c9c7f23cc47886c31c0938f605581009afb10d46be4e3b8b2a16443b94e39874a0db271ace351c6f1af441788ee9c6b369447788f10d7e35f2719cd130ae938c6482890908e2347a717c59b00d61afc41d4e2d8b2e141a715cc7d0cb6317a714ce29186e196c6194e298cbe19c462e4e278b2e1432712c09701362d8c5b4865b0e79388e62f878318c138867108bbd175a1e345dc4e219c421e9c3ca8c989c4330fc3c78c3a9c3f387c42d8089162a2cac59b865f0f2a2c8a70fcb4d16c6197c5ad879516dd387601c803d0c4a2caa70dc05b00ba026c41d88a69c1337e441788311c1138665bb891f1701385e56f879515ed38466fc882d10563826679806b1bf710d44794df991de23c42198cf29beb0e3c02081189be331ac32a8c589bc3374c61d87a11771374e3c387891759374634886870c4a02a435a815899e71ad46794dcf88de21744854dc390b6176c4524dc188da24226dec43106a536de32b86209b67112424c4da182f6166c6f04d6d84560dc2511ca231ada17ea6cdca85144536563f887728e4f1c9c09f4d93857a01aa6bcc3bb119d354e42a8d1c9a9b297c4bf89f5066d2c166ae833a95fb0eec4684aed85ee093256ec7410fd12b563a088aa8003000456a8b0095b325ec51d85fa95ab22bc57a4ad1860612f255cc31d08360d424d0c3b1061e12f24bcc07512f22682000cdb3000127f620183d28a6b174c38b410d91521fa2085c1570d210006572810d01c20004085853513fa197c56e865b15da0ddc012801f119e1e045688acd071e2ae45644ad186ee233c3c08ad515b227f432f8add0caa2b8432d8aed02120094010801f160a17f451d897b143e14ec2e98afd0f722b246cd838715a12c1634986971bb22c1256ac9fd0cbe2b7432d8aed06ee009400f83951592233c3c08ab98f721ecc57e8af10ba638246f2853a93fb0ddc46845358a6a196c576865515c2197c56e8e11121e0094010893912822c1457e86970ba627666f885fc8e1328ec5508a4c8a6b243c01280210a6a2b644ae895112b62bb45828afd0e122b8434b85fd147625ec5268dcf0e251c2629a8ad906ee009400f8d2d0c421b4446985110f021c2456e85d30a6e1c5c6f78a208e1304243de8ac9070e0e3c5688d9b159914d655f8ab907060e2c1ca8ad1159a2b246d78d3f045a188430f85bd034e0222000cae5021a00040708d9313b2196c32a865f15da2b8456e8535088e27f456c87091b8127f66da8a3b148225ec4c089f71a9a2b446d789fc8e13111c0118021003e06ec22a811915a226d46d7897b1af22b3229ac65f15ba1954570865b15da37d4584853515b20094010870915aa17f451d8a4112f626044fb8d4d1b2a2b426a6cd53143e27540128023003e1e046e882490a762b242e98dbc95ab008c01086930d2e2c1447983f5086210845668ad5067627cc1e9897d14011c260128021003e04644da897b147617f43498697160a23cc1fa84311bf114d60128021003e06ec6db8119124626d44dc8b0912f625fc51d8a230bfa)) (q (ReplayFast.packedGroup 6 0x1fcc4bf8b769cbf0bdc4394e5792562372729c6e10e75382e27585f69a0b077c4554a15875a0dc24bfc7f91ca625345be4673816a2dcc31380b1142a2d2c3398b7d1a0a2d7c705867716b613ac2fd8a3f12fe297c3ad8d370fe61e045bb894d1ca5382e5bd80b5142a2d2c6828b5f0162189c72f8b630cc22d6c3ce84eb1c1519ce3fc867316be341633786571cae2dea339c6271a0a2dec74d8b690ce63abc5ad4e9b8c4e249c34b88dd154639e64be8a3d0bf134163138e790cee2da45ad869709d63b0250ac0b11d7228545be8e4f1a0a2dea728c3b9119d341605a8ea91cf22da431386551d322d7c3ad86971d7d292e32a8ea8942b3ae474d8109016a1d343138a4b1ca22dec50a890f127e24ec5ac8b7707321e5c4618d050ead28563a681091d3601645618a149ca301645618939142b23cc30080df01b2005400b83211429292e5b380b502123a6c75c8a4b1d7a02c4313807b00ee017402c8ac311e61a4c3008b5f01b2005c05285770d221c047288b7b1d323b063ad8ebf9ade17f275ecb671c871aa44794a4b96ce3a6c3a6805d00b6292c3548953106e23d2525c90f16e62e0474d81090e9a189c03d807900ba016c02c8ac316d239445bd894d12a22ddc41b8b59108623d40dd86930c02037c06c8015002e0c8405282950aee0fc43488b550da21c4c5258e429d733a6c5b987f10ff21fcc5be8b771d6e2e0475c894d115a2dea75dc5770d213ae674d87f116e61fe44788b7c9d6f24ec4784eb5927623ba74dce9b1d67393c5bd4eaf9cca13ac6b84e9b821201645618ea516c6195406f80d9068a005400b874d142b1d2c455498393062852747c86b11493a1e45b8b809cab1a5c72a85f89cf3189c338866716b62d7c2758d710eb539566ff88e28f3f174c495887a816b393c5bd81ed16e6026404b80950f3e02d45ac8e5516a207e45a683bf04e623142628b6f116a22f45c0846d16a539561da897716c6196c33186551d322da474d8b5f07ea10c45be87f90d2e1d544718cc5998a29724bbc099012e22fc45b8b53170211b44a284c4816b1e7c7278b7b016a25ec53f8b7312ee39545bb4e5987460c6c1a84e558fe626ec5ad8b6f117621045b1865b16d224dc51dc5d310e126ee32f8ea8931b24dc2e9887a92ef1e7c7278b7b016a25ec50f89b503da189c7528b630cb6197c33186551d322da45ad8b4b16be06ec4c687b911962d340fc81f703e201041ca8b510a7625dc08c498d9c9e2dec7528b630cc62d2c32d8b69037619545af865f16b63a643cf80b512f6287c4da81ed0c4e25ac5a9896d169a07e40fb81f100820e545a8853b02320e8c4bbc5cd1d5d25b604c8095075a09ca4b5c8bd16dd1e7e7278b7b1d4a2d8c32f875196b61e1c5b746a3970208ee45c8b52836f243c48240b59d1e2dec45880b481c708ec24b40c380ae264c4bb8a450d4502d63a88b4d1d1e2dec0fc8b5116c6038c05a83a11cd102d65b180e31d1e2dec3a88b4d03f22a7c52d81ed16e6030c5af80b516fa1fe47328b5b0cb22da434b892711b902d60f68a5b0ea22d340fc81f703e23a3c5b180e301862d7c5a58b7b0f3e2d4451d8b730c4e01ec02e8059158602d41a580d9002e02740528577036e2da432c8b5b1cca13ac3f887f30bee2ddc349895311ed06de3fd8b0d157e022c72a8a8f12fa293c4dd84e5000e25ac4b6898d00ae1a640db8b670d221b443788e870e2526ee3aa85f713031fc434988f4816b296c7478751169a07b40fc8b6301c6030c5af8981016a2da24c0cb7b16e61d3432c8b5b1cca1fcc5bb89530f8a394a05acb7314b63a3c5bd8751169a1e7c0f681f903ee2d8c07180c316be1fec5a5837716a21d343138b0d157e022c72a8a8f152a25f44c08a0f1376396475983f5086239e42138b59079202d405d8b55037624d41ad80570932127c4c6844d048225b408b89a901d53ace02e805b06ae0c6c47988f50792255441b4e598c4e1d445a681f916a23a3c5bd879f01c639540f68e5881872d2c5b18b4d16f61e7c5a886270bde194c3288b5b16d239545478a9512fa26045078a4f1376030c7344eb18d26268e26e860c92eb1fe446f40c380820ddc5a88b0d157e022c1ad839d06362d640dd89350232045c058809f06ae0fd424c849f031e0bac07589a9135a25b44ba89a3133a030c03a816b0b921c6272ac377118624d44598e549cb31a4c5a5837716f62a3c4be8a0f149e3a841ab83f50862109c4758b5916aa06ec49a84990e26111c22786d112122e0272acb59073a2d4a071c751169a3a3c5bd879f03f22d440f881f7153e296c0f68b730c4e2c3455f808b1cb22df43fc875509ba3ac45a5839b1d66194c3288b5b16d2010427484e1124e395446188dd11be015c54a869307ea26344c0860d06a225b44dd80b1063625ac08a8b5301c6001a759ceb116be3a6c73283f516b6238c32c869716d13ac6330865716b639945af4e599d1e2dec51d86271cb22d2c330865716b62d7c2758eb1016217ea758c097012a04dc07b8e689cb31d445a68e8f16f61e7c0fc8b5114b628ec0f6862716e60e6c72c865116d23ac41fa8431084e39e45ac8b55016206ec49a835511860c6c5478b5312fa112450784989d630d44750c31b1cd139e61fa84311d422d6272cc1090f3e07e45a881f103ee07b43138b5f1d360fd42188b590ff6) (ReplayFast.packedGroup 6 0x3afc3ac4ce396c63be47278b7b16ce1b343128cef0cbe2d6c3318b4b0c4e38943578b5f00ee01645618b0f00f6017434988a916de338c79b8f15020203643a184d916d63c3c6e84ce39df22d8c366862516de2b0c5878ce301fa3d5e45e8b529e2b18945b788a90cbe2d6c3318b4b0c4e2d7c03b805915862c3c03d805d1e6e15dc08080d91ba23d7c5b58f0f9d321e1c05a875914be2a1451f85fd017a2d441d1842706a51b365b18e4f16f633bc32f8b0f00f61b3426b85228d9b2d9c77c88ab1eae2d4c78786911eb60f943668e969e1f2d8c7278b7b19de197c587807b09aa148a677ce4f16f638945b38b631df201e403b8ac3161e01ec02e861f0c3a3b7c49c8909120a234478a836509023c3c45583e51ede33ba787c0791c4a393c5bd8edf12722d9c5b18ef91212187c468836500ee017403d8b0f120a3c54240861d119a22a426b85230f6e3c3c43387df0d2126de54889b69eaf3d5c6ab8f6f89aa1a4278ac365078212840808e3d11e23cdc3e988aa9c4b2d8c7278b7b16ce3be403b8b0f00f601745be8f6f0c3e3c544878e25125624544978b7717022d644828f0711a221541e08f3702013dbe7278b7b16c6016402e86550cb61b3a7b6c48112193dae4a288d09e2b3c547854f6792b637a27b1c7e50d213c565b18e4f16f62d9c77c86931e2a1c0c352865b1c4a2d7c30f861d1dea257407e8ec916962d645be8ac3161e3d8c5a883a306360d5446988ab19c6135c3b18f6583be1d2a7b1c40d017a0e2c7378f349e2b2df45b18e4f16f63be402c8ac300ba1a4c36786551a5a187477a80fd1ec62d647b38b811e2a035c30584cf1ebe142429f8f6511a53c565b38b631df2393c5bd861d00ee01645618b0f00f601746f6831b1e2a22ac0ac8ce309ae3aea7b4c7ab11a53d9e5be88f90caa3bd45ac805915862c3c03d8f6511a2234c4b287b70a46184c26b860b1ea6035a7b2cb6f00b22b0c587807b07460eb45a880d7169a3cd43058aa309ba184c5488d4f14ba2dac761c7891d853d8e7838ede9ec32a8c510ca9114413d7e5618b0f0036355c6854f37802e02a475d47918f0a1e445b58b5b0ca63cda7aec7e507e51b3677c86cd12113d6e03b80591eb302b40ac4d5795862c3c6ab4f5780ee0164191832702b13d5631280fd06460c946e8857300353d4e18d88aa9ea3200c7314f4f864a22aa7a6c4eb0bf93aae5618b0f1d5622aa7a5c09b012a2c3c03d855d0abe13d42944f498a46005c00c84d71e8f0cb44554f45884e12027a1cf2f14213b3e3188ece956f193c55b88c29e83089402082489e6f1e043c88f369e7f12941a84f3d888e0db279dc64f11853ce645888b716f6250c5c04d4f8f62353a79bcd4f16b53cd620688e09c03111c22a844f1c013cce1b388aa9a9f026c04a8d4e9e6321e4797ca8515053cb64a7873c9e5718c428c8f298ba614ca793c07900f61d044334f25864222aa791c825013602644a68f218f56229a78fca411acf359c19a4d418132025c1da8d40933b267403a4f1d9196131278dc077161e0d9c71e4a8f837624d43898a8f1185295649f8dc094a729545294f198fea237278ac6cd08ee3c2e4b58b5292fb005c0ab8eba8faf155c5ad46cd9df201ec03c805d00b21b347858939128225144a1890d16b21b2c367886716fa3be43498b0f00ba016c56187d707d622a41918cef063a2d4c7808b5106f21fc441e840d09fa243c4728aa312fa27cc19a8333016207b430588c50eed1f5e5878ac30fc21f5c4558f0119dd3c2e3668ef916f63c2c78a8f1790aa243278acf151cd20faa736c97d016239b278ac07900b60a540f48f1383ce22aa788c7f30ead3c3669087ce9e171b3477c807900ee016c02c890d1e1a0fac1f68f0f02b6005478588aa9e1f055c78888aa9e1b2dec734c3231cd13c062b98ce507d21a42366c05b00b223ac3668323063a2d4c22289451e1d1b364758ef900f6017402d80590d9a11144a4894b1e2a1b2a366c8eb1e1a251c77c807b00ba01644868f011e261b32786c8eb1df201ec02e80590d963c344a08f15921a3c4e4558f11002e055c34883f30fc615da788c07b00f22c3c5618ce310cd3c367868b531e1f22cc5bd4f0d9df224344558eb300f601e45878ac3128236bc43387e119c602a41f94f0b8fc20a52784c097012a0eec3378efa9e0b0ed47824f07928a026404b846d07521312782c099012e12f448084c6953f100c470497b92f62a7c46e4f0396e621544514ef99df23aa2780c6a516cd3bfe03b8b0f023a028c0804efd90d21f9a77dc0d302813be673b8ede9def25c45264ef5812e025407b8ef3875e04fa778c9310ba619243874ee981623ba2777c44710e620fc4834eed819a0d5a775c0f71b6d3ba626e860a9dcf3b144554ee583f21d5a771c66316953b863318afc9c032d547008b529dbf2e0476ec8b516dd3b6e3f887549db3197c4694ed78c823b560dd87129da702f419b4ed18c7a3b3e2e9870e93f72a444fd4a69952229a2766c1f90666357469b4ecb81ee0e9c09f4ec980b22b0c07b80fd01b13b1e02d8ac303ba085a762c015002e1d2a6f7c09b012a01ec587805d158614a42868558951f37bc5474ec383f21d62760c7810f562dbc5bb82251d7b0bdc1254eb987760502757c8d1094201e403b84271bda120274dc09b0132215440a88a292ff))) (q (q (ReplayFast.packedGroup 6 0x1ee46c188ef0d2631c45d98f8b1be637947ce4df3917a2f9a6f2c4eb008217dc6b285369b931fc4412887d119e0ee46c18de11766379445e8c4f187637245cc4de597d22f9c5c38dc989d601043aa8d8d9bca14da6c1cbf1117a322a520ca5f14b6250430886f1121224146a98e1d10ba02240cf81a30d161a4431286b31b05128e52f89411102296c308832f09461bc448489051c3a343442e808908fe068c7a444a3865e25044408a411b1a00440098abd16661eac41288cf119a23bc75b86550cb6060471684a308521b1c70f8593042e09744534d8d94be296c4a08d7f1482297c4a0888114b634342518eb7104a31ba67bc03b1be5290652f89411102296c5208655119a3e8c7d687810f720fd42108d671b1a3e6a520ca5f1282220452d8a410fe23adc67b84a29483297c4a08a5b148233de67b8d6790ba11e44834cf7965e3e6a520c94111023eb42518cf70c4e198c47987b90d26233c1bb83bf1481297e37c8d089483312452f8c3509d61e1c2fb8c0d1732309452080bd07ee359a52fca5f09d630d252fc75514be2a1451f85fd017a2e4a67bc9411102128c75b88250fe2296c6f08cf71f5e24246848f871bc211c423f8dc899ef217467b89069f5f1bec37c8f869f5b250444084a31d6e20943f88a5b119a1e043dc887d120a241c37886f90df63e1c67bc46f08fa372467b4fa39c7e374e014802d0c1537267d18c0707ee307a67bcc0b18460fdc7d648818cbe376a251c4a310ba216c42a8a5b1282184467b88810de21acc4848e1d0112067c0d186910c4a360e26a8576910333dc47681811102250452d84a310b621741fa8dc900d2018415e84331b06004c59b8dd316661eac70f88cd0bfe38b26e9cdd31b19360e04486fb1212068c6c18d2d0d8d363601c803d164236345914dc999ee060444084a310ba216c1978a5b0876372437d8f87965e022270fc7ab0ef537264a08a5b10b621741fa861112122954250847111a2233c0448e1f0caa1eac5918b1b162a2c9c599837b1d9933de4a08a5b09463ad41608825105621f446686631b9233da753c47f1211372637889090d16067c0b98cb69103250452d84a310b60cbc3dc88cf119a0efc1e1865f0cb6220475382c111da209421d81731b9233de46088d91f0e31bc67b8c709d4f23bc4538181057210ea440c8811d4d128e1fa8a5b1282241448386e70df21bec2518faf119e233431386550cc6197c7d883ad09020b5c7d9c89f114a20ac2f24fb186ee0cbc1e2847d01122c845918b31162a2c9c5888041037602f408c8df706693ebe4a08a5b120e241437c86fb09461b9c37883f50f021eac3db87b91d5e3ebc23e8089007200f45908b231666363658a83891d9a36345934faf87ea120416b88a30fe23eb66378fa397663e9c1c4837b17c93d0632a86089d5f2244753c5e50b2623ba251c46f086610d42518089157a381403588ef0b26228a52dc9410c22016402d809901361b347918e9b1d6a23cc5b587f107ea3e8c52d8905120e22943c087b9169a3a9c5a8843b1e0e3e9c1bd8b529d4f184436688f300f201dc5878d411d5e1204465861706360dc475388aa94b71fc44a0887d16de233c46683770cc6197c74c80b516962d6c3c3875b14b6297c5508a8513aa27d41998b5107720e8c5a68f4116a53e8e4a086110d9a23cc1fa8eb50fe23c8c5b58e9b0842109c5ac8b511f4621f446788cd06ee19543318e99016a2d7c5a5875b017a3eae53189f906693e8e7918b6b013602644a08907114a11dc3c087b916a62d341bc8fa69f3702246868f9a9f3f11fc7cdc6fb121133de49d8eb510fa233c1bb87f107ea33dc3c384eb1d9a1d5452f8a8513ea0cd405e8b83075a3e2e45e8b8699ef3ad442e8adf164638140b98cf718693e1e7c3885d10b63e6c7cf8eb510fa3e347d188cd0caa318442d885d1f0e3e6c7c58f9f1d6a3e347d1887d119a19543358c33119e0ddc3f883f50f0e3e9c5d883ad1f5322f45f54fa783f23e4c7724fa39686319c04486091f4618327d2cb4301113e8e03e86530df6184c4848fa1834618927cfc85d10b6311c5938c4f01121bec484847f1f3b22f45f44f499e9218927cdc85d1f362c9c5718eb51c0a05cc6248cf799ee1a2a7cdc85510b63e5c75a8f8d105618340168f911c0a3e660b9868e9f2f22ec6384aab955609224ccca9913313e560fc87551f2735741994f9189a215da7c7cc770cd630d27c6c02902fa38127c5cf871922322c6268eb510fa233432a8f899176317a7c3c93b128232ba7c2c029005a18327c1c90d120a119c4b44d6f8bee35bc3ac4f8188ee0dd27bfc78309d614cc6b285f69efb24e44824f7b8f6e3d2a7bcc7f911b93dde17b887a9eeb2d647838b808faf026c04a85110a321f5a7b9c7830ea93dc676388aa94bb2a4426e8a5d0ea93dbe75286cc9a9f19ac6a74f5f900613ac7aac8dd1e3737fc2fb4a3d952228f278ac87112f725ec53f4ebf9ade1d52712c323115533be495879911ba33143ab4ce395222972366cb6f16ce38943578b5f16c6393c5bd8cef0cc62d2c67188ab161e3be4366862500ee38f418d8b51017a2b0c7aa86931e2a2dac05a8ebe9e2b2c3c56180771df22d9c5b18e251c9e2dec67188ab0d9a189467786631c7a3d5478d807900f63c8c433890d1e1f22d45c04ebf8cbe2d6c3138e990f0e) (ReplayFast.packedGroup 6 0x2a1657d8a8494f72b7c53d4a47959e291a516cac7145928ae57b8a2a942f2bcc50b4a0b9596282a502cad7140927fe57589fe81132b0c04449e9958627a201bc027006d02360158fe2809b0b4c77a404b804e0132024c02700910116013804a805f02340174043811a0112017c02f00850116017804481132af4044401380260222008c0110111003e007808880372cfc00d4b159656006a588cb2700352c3e590801a955b2c6c00d4aa1968a006a54dcb3100352a665a1801a95172d2400d4a859676006a53dcb230035291e58c801a945b2c4400d4a2b966e006a50bcb330035282e58a801a940b2c7400d49ff965e006a4f4cb0f003501fe03f801a80fb01f400d403d807a006a01dc03b003500de01b801a8103020400d40398072006a02bca0b00ad274650589d09363282c4d849e1948e28b203aca7b00e925ce53d8972800f2a2c00349cd951627324d6ca8b1359269654589a493172a2c4c549df953628aa4e5ca9b13c1272654d89ca937b2a644ef49a9953226a24cfcaa113fd075e55681d6932f285c5024993942e26f2156ca8513d20ab20ebc9c903ad01d64cf807480af265c02b49919322015a4b9c99300ad001e4b980069a4f1d246934ecd8f423b32677c80319dd392e3c38e4a9d830e047604da1812e3682773c0ad1dcd38c63c68f509c2300f4718495592aa38426f2c92b1bc93fde3a08ff69ef719ac7bd4e9387163a4a70dc0991c353f9e1e18fe69b770c746dd4dcf8f123b9217dc9491b9d0be604882fa837b023c0de40c180420302113c09105f10806011820083fb008c0fe41ff804607fa075c03101d500ce019822689e3009427844ef804a13ba2eac0930ba9010e00f8042808b007c02250158f623b627f1c2b11fc53fa64a88fe895730ed455c4ef5813240526a0c9511a813a6e3318ef48c2700f43094e3d92763a6a716c02d1c59389e0168e269a5700e471e45eb813617aa294c03d0a51149601e85248a4f00f42934523807a148a285c02d0a15013601b804c8bdb026c2f645e5813617922f4c09b0bd1179e04d85e681af00a406b40db8052036a06cc02901b1037601480dc86270264189431181320c4218bc099062d0c6604c83188393025c0e441cf812e073a024c0370091012e01b804a85370a6c69541cb812e072a68fc03d1a3d040601c8100820700e408141058072041211ac03b0469041e01c81068a0f00b428340df8052037a18ac0990629087e015821e839b025c0e64233807608ca11bc03b046d08c601d82308a1b00b42864509805a1422287c02d0a1d0876015821c843300ac10c421b8056086a10bc02b042d3f2604b8fc89fcb00a47f24f918b163e4221fc02d087d406e3d988d2a033196c4685017840a083c14a5015855e0c52809c1bb07161262808c1810d9e403e0348444a01b15c43434fd78ae21fb2279c4f308c22fa42338fd6a017071c39f50098ae21f9a803c5c10b662292802c89f0b6a229a801c5710b8529ce5428a72a003196430e4fff808e05027fec3bf1f891f763ee868e95230ccc4f9ca9113e529be5508a6e9ff705bc2604ff991722fa27fbc81d0fce162c3b94ff583420fb26d0c8f11b4223ca7eac817103201aa7dbc28907d526664cc8074906b0ad414a44f39f6e2fa441a8fd4899714e429d84cb09e5105634e841511c1265602b8a4713293fce3fa88de906b3edc5f48835117e311a7f8c2e904e52a0e38b8a83150a294241acfb717d23f5c7f888349f673ecc4384ff19f6e2fa44a28fd692df25bc0034fef8d261a1a4c7c2f900ae263c4f5410d821a0faa7f6c28f07d53fae05883349fd310844784fe78f7a19dc46a4fe5814a05c406e4fe383b608727f0c047026d3f7e0f181e107d53f7645487410e8a0a541f54fdb85620faa7ecc83f12193f5e45c8c589fab22cc62a4cdb8f7a197c46a45d78bae336c03a4fd385220faa7e8c51d0c413f3e3fa8c509f9b147430e4835906a24227e5c6f112193f260ca816f03953f1e0aa81a89f8b1ecc4674fb9916a313a7dbcb2716be0e946dc832306da313c7db8c55045a3ee47de4fc39176311a7e0c95d1f7f1ef446a4fb9928a3ee27dec8b518b13eee290861c9f73241c48485c1034a02227dbc8af189d3ed64398fb391be3ec64b88a7e9f5f0fcc1f5817319d920d63788c48904f20a44134833906601a441a4fad8f36397a7d1cfa3117222fc6354fa397d622dc5fe4f9d916222cc5f54f9b993e22dc6304f8b80ce019441b4f498d5e23cc7a2c68b0d0e0b040b98d1300d512160d181a71a59120e242808309053ade08a811303762ed40208c369d5f1b0c360806a84c31af435f806a84bf098412f855e896f12dc252836c9c93019c034843a9c3b069c2434df3928223326f2c5d310821e343fa88709b9318a42fb4d8386aa0d440be80d89aff303c1fe8c269a5334a452fc02d0eed29064978f3486872904597834294b710c47a244a38f7239421a1ca5f14b625046bf8a4118e2250452d888114be128c520834310ba0b5c23e89050dce3ecc6c18eaf11461fc43c088bd178a2b4c5f38bef1c0a10e44798e3f0d262fa4275863d1c91360e3d58c6e8687296c52f8343011134367ce8c4e8687250437d8905034634b423f8a5b14be343452088811e92187c31286270cc61444309852309ae22ac6e48eb706860cf470f88cf0f02)) (q (ReplayFast.packedGroup 6 0x113c8b151658b1217928b1c3fd22c306ec24c515f96a2003c0098011148d457634b8c48a2b7010408b4a458f121d62350c6a112e629128acc0111415455e4fa8d9b0a6545560088a98a2a72a9c5298712a1ab1a6c86a4db78cae36da8a8ccc511bd453e3d58d54a29b172438b4db781ee0dbc6db8373064a0c9c30384cf0075452e0588f40803f19543378b908003008400f80010229452607b813ca28f140c30351458666432c8a1c1ef19c1450627e8606a27f198c86c513d816e17e2271c99909c63322877c6af11de23cc8778f44a27702ec08c51398d260fd4479513791e623c44188cf2a26b144429944e39cea138c4b749df8ac6277c66446958d2a4382899c9f71bba35d44fa8d9b017a190402084eb1c1637d4385853aa26313743bb512f8e821dd2896cdfb19b237e2895c3f7220944a633b9112a24f30bc2248bfca24b3c7c2fc51238cc642b2890c325064e2a2a88fc4eb0bf544760a1868a89c7138c2fb511b89ba1de288ccb5316963a6c5b151178c5217e288ac4eb0eb927960a389e504fd443e47888ef221e10cc34989f719e635d4004800b001a2b9c56983a911a2189c331865f158e29ec05e8f4ca2271ec446651118cc62b1a6fdc6b51bf5443e47888ef07ea10cc7b7833519e6443605e910b95ce2b1c876c3c121d9442632f855ea20f21cc43882ed2119441605e9013220737ac19a51018e920a1c3f450ff87ee06cc24c50fd880243ee05f8334a1f3004c007803aa1ef1d0440f8778a1eb010429d50f383f21d72877c4351afa344c2cc868f21de18327a2c8f31e8a23ba7ccccd911e13d2635788f311de0b047c28f491f32206c417806b02e605f4347860d21e316e47c84f998d5e23cc47782c11f0a3d247cc817d00d6344c34790ef814a41927ccc2c10d5e3e14304860d0cd61664284806b09a23e62876c66311a11a5634c869519d143ae6b485fca1d313ac873ca3d0bed35ae05e8d6b21c143963d08d36a1c7174c325870ea1c3190473350df96da2cd44cd50dd83f2378c4f887591dd20cda86dc65721b303dc30f50d787ee0cd286ac5cd0e1d434e1218496a1a31ddc3b982bf042d38ee71d85e4a19f0bdc24b50cd81ee0dba865c3ff219307d41994033849a092c0e98032a18f0bdc5954e33903638cc75788eea16b43142e990b517ed431660c83a917cd430e65085d3187938ce418874111e20af415987790fd21fb427e85bb1c6543063d590b70ba6326285fc7090bed42f60c086c6a17742ec625862b186d42ee314863118612ad64c18ab4a1730bdc1c48496a16f1ec461d48d78782235a85ac3a9185142ce27e84da88bb117c22e899a855b07dc1fc82f104ee0ab2858c7810ead42be33790ad875e2342855c66f21553e1e85286c30d8233646be88f096cf2d9c7c350ab87822342854cc59116e311a3fecc95116e317a156c7fd0559429e1d788cea14b23bc479843519b1428e19282309383270466450a1a1420e5c1c68ba4a1432eac1c88bc8a13f0fdc5a4509d98f631b436a8c5aa1370a0c3f550998c16133c31050978df21bec00950958b6616f42ae5093a0f6135c310509188920ff424b508f97561e6c6144faf85223eba846c5d10b96266a845cc6318ca318442087cea1132a644598aaca10f03542178352a10b0e6c020824ca107066c0e550819faa1f9a83fc0870b7241f63f78b2f052541ee01e80390c4141e65ce8b991bca2e3283bc1a5020941d60dd8714a0e716f42945071810a16f40808620a0df22e4836c8b517e541ae227845b17c9418e8319069994e1fe464a506790821f32832c1a102b1418e3aa8c94a0c301ec03b87008ce719cc5b5505f8ff21d5282ec755142d40ee81d8ca10ff2323a52fc02b14bd40de00687411dea40da82dcc9f20b322f45fe50578b821bfc82ac08310d1414e2e0886920a3020c380504f805600a41aa504d8e92412e18f88aaa093020403e8700a08f1d1c4555045834a040a324d045208e19243278b94a08f30dc3268b8ca08b32145cf864b1881408e27f85568c6718cc8115043834a041a68bcd171901410618f88ab03be0d4281fc35306b20c7c10c404b812a012a81ed03d174e0e0c5c1503d872a0e045c3503b8fea200c646503982b21a3a81bc74109fa15cc30687e7165e1a3c40e8cb4a06b200c637503397e23d445e246338c66317431d8b94a06300640f385750fdd40ae8158c06a05f182c0bf86069deb3be43568ef4a05b03f41b7502b91be100c5e846338c6619345c85029953618cc587502789a213e47f14ea3802a0c847515025953e23744018bd4a04732146338635173d408620188031ea2407e70188dea03b0cb401c803b06e5406603381589fc71f9c597883c964f076c5934db386ee0eec1d18b9d17ee06ec6d94fa7970a0ebc5e24f5183f234ea77ac67f0d622cbc0354ea3819a39561aa8353057a086271ac5730ad619fc668c5090c0d2d261c48b4583f20cca5a1c4490702125a59fcbe7064a0c9c53d4b3b8e8213f459bc57309b52cce3358b318f62234a597c7e7056a1fba595c1bb072a127a593c2b1042d2c8e0fb875696431e247d34b1d8c52395258dc9571c692c664a19018962b24b46684b119ede3a8a00dcaff00352c3e5738b14960f2b8c5884abd95b62c3a556cad315592a865838aa095372bbc54d4a9996062a62545cb0b1515) (ReplayFast.packedGroup 6 0x233c313865f0cc6196c4878adf145a2bbc275837d071602f434b8aad157a17f4191895b147a2b5c00d8aa320491c964548a5f15e64a149358ae3005a009c006800b00122d1432f855f119a234c5158725017a2b1c1d79279917a2b4a392c90f250a49ac571800d0016002493c8a0b03f20cdc45e89f3155a2a8c191836315ae187c54f8725255149e6487928524d62b8c006800b00120f0c1df83ad15b6103419a89f3154649e4349869713fe2bbc36e868b244e379a5a2c8a914be2bcc942926b15c62b7c2758b4513ea27dc67c8d7525464a9456592a711a6189c32d85fd25531a5c57752a7a50a49ac571800d001600241e183ad145a19142fe86930d2e27fc57786dd0d16196c913861ea54b22a452f8af3250a49ac5718e1795be13ac0fc8e170eb14a8e56f88a914be2bcc942926b15c600340058009017a2b1c33188d307820f0c56d8a0b081a3b325a2c8a914be2bcc942926b15c600340058009254602f4563866311a60f041e18adb141610345a252a39152297c579928524d62b8c2758027001a002c004802b066a0cdc20681f9157a2b2c0c683bf04e62bbc174830f0d2e18f400d85fd10061e6451f8f2f0f3d4a8639d88c50e6d4a7e3d5927d15e52d0e17b8b42a53b2c2c94dc8b514554a669398ae6a52f13ac72d529583f21e6c17b9237141e125a949c33d00c2017c19183a908754a4635489fea51f050409e819703994666016802700c6156c8cc855ea51b06ec733928b8e121c4a944c8bd14553bde20687191dee2392943c467128a2422942d28115cd4a0e401801aa5030034005800924e549fe3de88d2a4f722a4016802b0eee49ec3d58afea4fb003400580090f721edc5058ecd15bd49ee454802d001a002c0318009005646dc3bb87b10fe21e043d98adf0f3e0bdc5055279801a002c0048dad140a0c7479a8a46a4ef1fc4401877915e549d60e6819524ce1a2a939c8bb145549c62dc868ea4df067c240526d801600242188421065949ae32a8dd294af295c24c52698a461892933c19b0399499649b8ecea4c719443045261903e2074035525f877649760698352a4b71edc2af5259886e10e40354d3991e223bc21b84391a71364e47888ef0eea06046c95257885210ac757806b0b3223ba92acf490d5e23cc477842908561664035524b857a492a929c14f0d1d494631780bd1e3e17ea927c4cf0a5149368fc8c7aa49705cc22252498c5e399a923c3ed05660fca922cdc707e20b7441a524384261dd2920c2f70f4a21e291fc1f9246d48f63cd88430eaa48ee7d692399bc629fa51bc411036a127a2c0c8df11ba10442078581146d48de6718756a40747e435291730d1638d434744b58d7223bc47982c1240601ac2ca87350e7e12d491ac19b0391480e0bc817d240548ce23b83ea89df15ec277523196d200440078a9a99bf07cc66f522f88fe040a916c413101a237a912c3a306d900d601a8ce9244948ae4a290eca453252c6e25227833a0402912c5ab0327064c66440b381660cd2548c40d07162a42911c95b229d36c6304860b030236c2697d0871a5d4886023855aa0fb22a483e521f8022004c01c41c7838e050290ec6210b7a184a90dc5bf0c2548663338d50a42f3574522521591221cfa909c30d0985484605180d6a41f0c34451495392a623ca906c1d5053a09fa905c95d215548264ae8d50a40f2a7c902c997155139361c58e4ca407253c35c860f0e7e1ce42d98591119a15242f352019bd646ca8ffcf410c161adc8fec53f23f7133c28451f98d4a18228fac79b23e92bae3548aeaa3ef1afc47951f583f23c428f9c6712225098685286bf04c10246049809110f147c604b809b0d9a1cea6d2c82f1b4947ae3a0881b005600b43bc4ef99df247aa8f7c029005a2b8c35c860ea3db1ae43044ecb838e1974765443394fe21c2130d0a51f3210cc13051eb812e026c39e4a378baa015c51b50f389da201487951e98fe61d528f3c3f7219d479684f8c6ea3c719943529146a3c30e548b351df8d3a101c4705175864a45d28cdc5d30c96438c86a87170d3a466a8eec40523b7202446f51d989ba37228ebcef711b947561ca81bb0939474e33090d8a3a313448e7c58b0a1147368b9860ca2c3113c8b051cb9dee1c628e4d153153d471e33591aea38b14642994a579306295a8e1c44b13354706387818b0e3146fe0a18690a23707b488d51bd8ca6181a8ddc6af0c1146e633b8b30a36f1dd43bc87b10a0d46d67018a9ea3670e3c72651b197ee2e7489f8c64a2df0e241bd916ea35f140c30551ad85e6202443951ab8f02234a8d4ca9f1dee1c3a8d3c093211946961c5912aa34703e41b74ef381ee198c77951a1864e0c9455e519f91ce1a1a865c38f0802432c674519d889e42e61fb90b8a33706c44cd51998b6217a28cbd0650d1d46561fa8334a32719ac8a351919e8245cc345517ba2f61a1a8c7c8130ee546363bc918b964e1fb28c4c3271155461e22787f787ee404a2e7c5cf0fee21c28c2c32523071d24455518181ae182a8bfc0410a6d45f68b9868ea2f7068434751798e2e16043895177a1b22e628bac22f06d945ce0b880a501ad45c64cf8a0ca2df2f945c590db18393a3640d88f488031004746516d84ea1fa28b5c6270c7e32e486c8b9e853f101446f829f07a114562e485150a7145a64068b22a2cf)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc13982d506290076004800b001a1c94550928524d62b8c454801d14be23344678af30c4e197c331865b06ee2b7c5168aef09d602f48868e1715960efc1d68adb15a606ec087879915fe0d0c5858455124644141fa88f30d2617f44ec8a430a62264c08c410fa50a0074466865b15de0034004800b0cc628b4467926b15c622a452f8af30c4e197c1bb80bd0e4a2a8456f84eb221a385c56583bf15b606ec19783ad065a2b4c249801b0ba624dc08789d9107e1a4c47983f507b2441448384551615124e00e88cf250a49ac57188a914be2bcc46686270cbe0ddc00680090016198c51680bd0e4a2a8456f84eb221a385c56583ad15a60efc56d865b15de0d0c5858455124644141fa88f10fe24172087c5d3126e276434988ef11e61fc41fa8871066a27e4544401d8012002c006928524d62b8c4bd8adf1456043c45e801d155a19148918ac6821f00340058009250a28ac9358ae3017a2b1c33190ad24f10076006800b001200749428a2b0e4a2a849358ae3065e018402f810f117a2ab4191843b11e61a4c2fc410f801a002c004810f15e61ecc50587ab0036007456d82f7250a18443888a2b0e4a2a84454802b00c649ac8db881b15f621043f8897b15be1e0451f8a431e5e264c4fc8875131a21cc19a85c515de2484249865b161637d446886e7158e187c0908f2c803b4a14308800d001600240878af30f66282c38887ab003628ac3928aa1115200ac031926b236e206c57d88410fe225ec56f878115c62b0455d801d221602f432280411446139c93c83231aa22b5c32d8aef0ba61c345a28a39147e290c5368d9b132627e43e785391bea432c13c851703623322386c5d30d2623cc1fa833513ea27dc7978ddd10e21c346fa4b458c8a399a511c00d00160024515927912f62b7c942926b15c618448858645017a00340058009021e2bcc3d98a0b0f56006c3c08d510cb62bbc2e98a2321e91c46006800b00120e241c7910b1579043e4bd8adf0f020024005800d0e4a2a84942926b15c618442758b45221602f4322911106ee0df41c788d1155a2b2c32d87b915de006c087869311de1fc472d410f8ba619142fe8a3f1ac6366c526853b021e1c64388891f0da22954585511192f62b7c942926b15c618445a2910b0c8a02f427587810012002c006872515422b0c02f8063221a34dc0fc8acb077e234432d87550fe223bc47886c724da0d6c8874ec3801a002c00487b914563b0c5054b45a50a0024005800d0e4a2a8456d9111168a2bfc1a1929ca2234a141bb838b222223425a2c97b15be4a149358ae309d61e04004800b001a1c945508b451cf228b405e8645221a1d543f888ef11e21a4c1fa8f1f0bf944365308a631aea27e419a91390bf939e63318e73878623425a2cadb12f62b7c942926b15c61e04004800b001a1c945508a0b03f20bdc7398a631bc627e453f833307ea23cc47887f1131a4a44577497b8f020024005800d0e4a2a84942865f0f621ef43db88d115e6282c515801b06ee07e44bd8a631b9e1fc447883f525260ccc569926d13ea089456d8dab05ee091a4bdc377250a49ac571861113ba27e419b80bd158e442c1d78adb15a60bdc3aec225048d1c96942926b15c61844006800b00121c943c08b450eba29ec3d887bd0f6e2bcc5058a2b003607e445a88030eae2c2c5908a63081a27e455e8337128a44323aece79168a1c94942926b15c6017c0148027001a002c004897b15e61d7448788c724fa2bbc34b863d254602f45638141027a06ac0cb81cd12b6006c40185d32396237293ec94324f72c2c838c8b515ed1d76942926b15c625ec57984eb1cf22d1439287810c220034005800911a241c42068abd22160efc05e864514164a8c0fc88db1a9a1d72838d28524d62b8c4bd8af3168a1c9493e800d0016002400d928524d62b8c4bd8af309d614ac3928a2b0f8638c41e18a61145a35d405e92a692f714ac73c87250f024a1493588a9001a002c0318009005646dc3d987ab0fe228ac505801b12f62bbc95588d120e22b6c496927aa0e34a140068d5121da41c430f861d255b34ac0428522a0e3003400490710dd2148c6958620a4f70034005800914160cbc5618adb081a0bdc93d8b0b1b8a1b9c1af861f0c3a24141e280f51a3d4aae487895d12862b6c585840d05ee49ee4248fb492f7003400580090e4a1eac00d8a2b115200ac031928524d646dc3f887811256174c4bd927b10e24aac55e8849128a2c2a4bdc00d0016002439287ab003624ac942926b15c61a5c454802b00c646dc3f8897a9cf32d143928781250a49ac571800d00160024313865f118a198c32d8adf145a2bbc05e869725462bcc3d58a2b0036174c9558e7915014aae49588a9001a00ac031928524d646dc3f8800b001249ec4388abd107e212458589052553241c37d86f908de0222951c00d0016002427585fd147e290c67c89f9066e07e456587b9003638c45154b45a50a4a8c32f8b4515bd4a8e1bb9285001a002c00488d125462b1c9528ad306f22af4915929ca54b00a40139148a5470034005800907162af44a2929c968b0ddc392928524d62b8c006800b00122314331865b145a2bbc1be838f0d2e2ab456583231f8a1ee456b8af3003628ac201892b1c6233144704725a50a49ac571832f11520034005800914be2bcc392837711a6) (ReplayFast.packedGroup 6 0x219a575c65b26052b06006800b001200b400d870d150a243c00e8aa1260a24b4489892b0f662af45858aef07523544699846d0cb60db41b782310106040a016c70d150a243c016800d0016002401592231c3e1eac56d8825119e2a841d6892f122e2bbc58592f908fa11fc5698ac0950b00b4015911116062a145758aff104a387a575c00d0012002c8888b0314562a148f58afb005a00ac436884115d61dec3f892c3119e254456d810f229e282a961c02b005a2bac3bd87f1150a47ac57d800d0012002c8888b031456210438683ad0752282c56d914f8f1e0bdc8a7887295d744445818a8523d62bec0068009001628ac420870d0f021ecc3d88a0b15be2bac1d488c715b60bdc8a7887310f21fc42e992c315dd46664c18a4295d7002c8888b0315d61ecc75b87b115be00340048a0b0f022a148f58afb14562104386801d06e2068c8cc8aef0ba64c244a88adb05ee453c43c53098012068c8cc88412612234431393110cc64c0a988caef0ba6068c070800d001600245058a470e1a28b4081838f008249ac57180bd022a26e4797887905ee2af42369306a333253c468865b0cea040a8a7c00b001200348888b032612291c1c48aeb088e28ac3868a891306479c5028477260d3ade170823095d7453c56d886d150a47ac57d911116061c34016800d001600240158a2b10822bac3bd87f11d6e46641d6810ea3330034004800b14564c441184eb790da002c004800d2612291c386801d06da0dd41bb83af075a03845168a0b05ee1e3c4398a81136e4c4c4668dd3129e2b8c57791990c8202f475b5313801a002c00486272626010453d86710cd62bbc57181bb017a044a989c115022e02f40dd92b315dd2bae54291eb15f60034004800b145621048a78adb22222c0c9848a470e1a00743c087b30f62282c56f82f707124c4c118836d06ea232c1d788c7145a010457580ff26052bae0068009001628b4070805f020607249358ae30c8a02f408a89b91e5e21e42e28aeaa6272b6c0058009001a4c24523838905ee2b7c3c0884110da1c3400e805f00c6021c04185e726220db41ba88cb075e231c0708a2d02060724020926b15c6191405e811513723cbc43c8aeb8ba62bbc575873ea6230b8c98888b5120e2c2a988c939260f22d4585530391762b9a97fcdf51bba276a8a7ca850e1a4444581801d00be002c00483a912a20db41b78fc511a208c404182d5098a048c081865b03952a1693d870d22222c0c0308a8515fe25048a787ab119e0eb497c847d08fe0c440448a23200e3472542ca85088e4bfa542c00d0012002c8888b0310da4c1451587812606282c5508a852612291c386801d005a00ac98387790e822bec420930b157a0ea4987c94506da241c986c2e304614c2e17b840d1f694c26386801d005200ac1d18354a60f4c1400e875f11554c16030802d00c600ac3bd87770e8220e2981c70d075a3f143d99301928a043a97fc009001600345508a8510da4444581870d003a018402f8029005611b423b8adb08822b5c1ab8a47199e2aa44c190b915960eb43d9810ea5fb0bdc24b88df25f725c450652f98e1a007400589071212288c42e81a525ef08c41ba5029929240a297ac3f506654b0e57588eea05311b4483463b8c4e0034005800915ce40a431d92c3158d4bce4018e64950b003400580091509472e2138356950b1fd440191cb150a1d045794ad38dd62b4a978c00d00160024323862d158e2c3c97092ef8dce2b02976c2f725d7174c43c50c988124322974c47907d54b9e20483330542125a95fd2bf15414b964978697153d4b8e42a896893f70a3c1f9435d926e24d457f83431605038e1bc8aa3155227cc4fd89830666038c1ae52e18cba00a401381c101ea04e296fca0d12e23cd296ec2db0fd14b6e1728488a5b30a3c23c83f2a28707d48a150fb881643ea742c37908923a1272dc02d004e1eec72d52d78da2241296ac197020d4b4e20680bd0d2e1904892514d8da6453278fc0bd0c5e3c7c73352d191a223343d983c4a59f003400580091e9a29ec9668aff25831edc96052cd925a200c4724f4d8c8a3d32249c0bd09254b2e33888cca57319d495c52c992b61edc46a50e583f24392963ce6f11bd28e63dc8a38a58b0b6c14a44138826476a961c3bd038d4b0601680270bc619642af52bf93fe00b401492bd8d5e183295dc7190232174c0214a0792e6281a8f7c009001a002c583866923dd4ae61e081c6a56f003400580090cb619d43388ae7145a2b7c95ac4eb24a14ace006800b00122c1c33391ee838f00a401381c68b5316a4958c4cd0ac54aa649f92a8895312a439c52af878234ca955c6f70d0d4a9e00e8029005610c41ab52a38cae0402949c2d9062543fe22690fea52324f448252798cc2187a93bc6e1121149b6116846906e5472e016802b24ed44e614787e8803b00340058009003a44ce54c9111915e2bda886c009001600344ff50cb915e28aa82ec3d908753cb64568b0a9473009c0158a389cb7178c2af4e17834e06841f74b458dd63422569c6ed01112b065118904957722c45734a5fa54a2c3a51cc30f04e5288e42e885b011125ee32d872592ba37a2388ca251425007600e8acf06361c3656988bd15ed14c607a81cc803b0024005800d0e4a2a8400e89392539124e0fc9133066d043e03080270056)) (q (ReplayFast.packedGroup 6 0x2a8c88692cf1542253c440801b05ee0934088849ea21b0034005800907ea1034550894f11e14396015800d001600246bdccb7160d35c68da8d3a996f189c6e9402b80562bda58cc2f71f5a3ddc59585a50ba92b5e49d89069587067408147978f2e230a1a7c4eb1ae243920fbc40903f60cea015c00d00160024386834f00560eb4838402b80564c0a044c2f103ee091a031c7890a3213ac8bf40618bc6496a015c02b260d017e0168af303f235ea015d10d00561c340168af3001a002c0048a0b0f12443c56d8b19003a018423b86f122222424486883f14464c8400d837501ee28b40318aef1586017c1fa923305be022497c829495872c640168af3001a002c0048a0f1422375c79788c31f5a2c0c40189391541018e006800b0012250c838402ba21a1c34006800b0012282c1a7802b159e0e8c838405f801a002c0048a0b03762cac24c82f7088e2bfc8888a23121900ae8878adb15ae00ac386802d15e61e241a78b191586018402f800d0016018c004909f13ee27c46ba8a8d11862c0c1d7926b145a2b8c05e8ecd14f6197c45a85f916161a4c378868b0c3e067465b402b87ee00ac56745138082144a015c01d005200ac1fa8356a5330fdc59051118e1a0074005808301fe4bda887c00d001600241a7870d075241c64578a9895a703fc1ba434f95a60034005800920e22c2c1a7913300161c3400e846d261d3e161718906869f2b4c8388b0b069e444458187bd2602368a55dd2990461257e386801d08da29544af81a506dd257e386801d08da295449f836d120e0b8c98e434f801a002c004910f15322aec56f895f15c62c649918781001a002c004910f1532230c5468ad30e1a3e149528f2d001a00240058a2d0e1a007402f846d06de0db407f92bf15de072c1a78aa1127e241c262825726410d3e4b88d63005a2bcc00e8029001a002c004802b0d2e4c4c7a6834f017a291a95fc70d257311b49144f8592be00340058009221e2a64569870d003a3e141b780f70cfa22b49148b0aa5330b8c96e4f85801a002c0048a9926222b4a4afcb1926461e04006800b0012443c54c88c3151a25c4569870d25ea4c246e98651001a002400592990e1a007402f836f01fe185c0e592b9257e23644af83f511c21a4c7c2495f898212f444c895ea57300b495c5299a5321c3297ac00d001600248879328a57324244a487bea21f4c8c56f8ad3163200340058009256e413c9968b06a09f2bbc0168af300160024006904f148e1e04275910f141607e495c8a6114c635d44fc85f70d261a5c550895125ea23ca95cc02d21ca2bca887c02d15e613ac2f78aef00160024006904f148e1c341ad8ac300be018c51c8a2b00364c642e992b91c621d5455087f111de1a4c363910f0a323dfa95cc02d15e613ac0058009001a413c5238a611aea28942998519161e4a747458a2ca56f00b4579800b001200348278a4715be1c3495c895d145a486457184eb017a35c400680090016413c523870d12ba4864571802d15e613ac3c08ec3003628ac718875515421fc446888f107ea4ada991d11116062b4c006800b001228ac98c88cea53f413c56752998cae4a92942c44712192b06560870ca4f706ec08945138a2614da569c00d00160024575800d001600249428aef15a62a844a788d10cb64a62569cb1915b64c9c571928515de49ec0058009001a413c523840d005a2bcc4a18ad315ae4adc46a929f0036408458a8acb1546338c5158e3126452b4e386801d08ee241c1b6890905c62b4a942d32f158e4a74942532fa0e22c2c381800b001200348278a470e1a4c9c5718adb16320074084932f06de4b4c55089392662234448486170cf14cc6468865f208a2422997c70d088e11dc8d28ad6a64f4c9c996d26b25094cae333894311a14ca655d8a98a64f0034004800b22654c9649d8908a633251498353158cde374a94ed3150e192c66006800b00122c6494e53158cc64a9258cc00b001200341bb91111606413c5238b1915b60e241c58acb158e28ac98c9314a6471ef453d53198e1a017c014802708fe4c8c1b58137263204f2991c061004e00ac134826f0f724b0a98ac70d003a0dbc07b930296330ddc8888b030e1a0074236836f163203dc9424b198e1a0ddc00e846d06da0dbc4a2800b001200348278a4700be28b41c78acb262a095c262819702062c640e5532180164c3298fc945119d4c762e08088a6371a5c2fb53198cea073298bc951119d4c560068009001628ac98a9302a603250498053158e1a0ddc00e836f00160024006904f148e03dc516838b157a25146d1504f803a413a989c3f50d2e2382988c70d261311b479653058d0e17043f352f990be1bd448652c385ae0c528f5c90d110a242257dc0f70cba379a016c00d001600240168aeba1962a62560c47d08fe0222542c90f0e1a0074006800b001224cc48c8931157a2c2c5778a5508da2b4c37686e7120e0b8c1b68375074e040a016ca85121e1c34006800b001228ac016801b158247ac57d83af07522b6c49b892115de2c2c575800d0012002c515914f0dce4c0a8a7c70d00be3df448482e510ce11fc2da81c90e792bee006800b001200b400d8a2b158247ac542890f11a22bec56d893715d62bba57dc00d0016002400d8a2b0e1a243c00e8aeb15de247c5858a5508da241c1b682e30b82) (ReplayFast.packedGroup 6 0x30ba407c05714f2203a886d2710d151c2631480bf221a1c242fc510f96960044009800f145944360dc86990e25442e0be80d6a1f322ec5e750ef90822f62872cc65180a317460e89372171432e484904506e9429645f907aa1272f5c840c8bd178941ee45e8c60a09315347164cb58f662dbc3dc88cb118a3dbc04c809700f201dc02d805900f6017441e883711e632d43ea904916b23c1c21084c5046e240c00a81590d1a2d9a65acf6f118a1ee402d805d0f6620dc41e88f304aa232c03c8907196a41ec11b81e3230541ee02d805908da11dc21d4cb580f201dc02d807b00ba109c52d831b06aa32d445587d920e31a3c5b350498fa641245a888bd209f3d4c5a95049891a016c02c832f087622f47128b52a03b026404a826d119609a27eac3f511e934e617a899a8013002469c4fc1801249527d7c00924ad34be0048d2e9f33002492c4f878012487a6d2c0091b493d1600492609e5b00247cc4ef580123e1a6c9c0091b2536c60048db0896b002425a4ecb80123d12761c009226d36de0048db69d5f00248964df9801237e272dc00921f1394e00490ee9c7f00248524e33801238ca717c0091f5d01fe004807e9c1300248244e05801242026e9c0091de901f6004807c8073002401c4da180124072040c009010100ee004803a9b3b002483d403d801200f26c1c009212535f60048da09af7002475748278012209a68cc0091fa933d60048d8299e7002471f4cf1801238ba676c0091c09337e0048d9c99b300247044b1b80122c6a65bc0091af925560048954964700246794b0b80123462581c00919e901ae004806a95ff00246764af7801233624c4c00919e11a5605e81bb03ee046434a898900852bce3788b6695df2d9c04d80971ca52b9e0c0817507dd2b8e2cc850895bf432c54c8a2315b749cc5874acf8b1e15da565c66d01ad2b1e26e8754958319b409c4a238012288a542c58b0ae928e615c83149447195483d49ff82e605624afc2970585246e40187568e1b0ac4149463b886205ec479462d82ee130a2f8c17b03950d760ba815a8327168c0c9410f821e2baa130c8491455043e00489e919b210e4411810f127209821a7c35306ae0ee410c426191e633cc4ff41c7917e2c3a087c009151600e401d8d3f11722ab2015c009005503a649e88ee80bf1034472402d89da139466f40298eae2c8c014402b92ae0982014c1f119c1009e2368d9e803b03a4089400d8f6e4b2a004d2810011002e05e834e801300ac487870d001a002c0048b0f004e2bbc0148aff005a2a84493892f122a2c0c55e8b0b075211b400e8a23120d00b6004800d00162c3c0138aef005600b456d892306ba2c2a016c009001a002c587802915fe009c577802b0e1a00b454c891b1616295437d8a23255100b60058009001a4a9c5238b0f00522bfc013810f0056243c386926b07522b8c4408d55221628e456f904f071e282a014c02715de1c34015800d00160024498892b126e247c5818aa1157a2c2c1d4895e804f002c004800d0e1a00ac4878027003600a4581865b2246354402f8ada805300ac006800b001224945428aa0804f1c34006800b001200a455e802715960e9451c9132803b1c3400e846b01fe0dba013c00d0012002c11c802715323cb4005800d001200a455e802b121e1c34373846d2222288c4854027801a002400580270e1a00a455e8ecb145a043c015890f0cb64b041d4897b11aa291c1c792b680531c34015890f005a2bcc006800b001200a45508929160649ac32d92c115c637b456f8a47081a071c505833787123b320e3c02b121e1c341d681118f722352014c70d0056243c0168af3001a002c0048029145a0444585891d1606196c96092b31bda2b7c46888cd148e13ac1bb83ad017a3b0c50581f91a990446015890f1b8a2d1456040298e1a00ac4878029004e0034005800901ee1974970813d075e2a6448e92ef1615043e015890f0e1a003400580090c4e043c56381111532071c58792a5074e2b6c4948933126a24745508aff15de2c2c97891ee838f0034005800902222a643168d7a8223043c56386270056243c856870c821f189c015890f0e1a00340058009021232dc571862f0c8a191c3208b0f14f62c0c57792c100be354455e405f801a002c004801b0056243c246892d12422a8458586e71b8a3df48a7885f158100ae386800d00160024015862700be2b3c08783a307422a6451686471ba62c1a087d29f00bf00ac313800d0016002402f83770be22c0c31d8ac7262a2b8c19b811114f62bbc0e38adb07122b2c72d87bd021d18ee31d8ae70be22c0c386800d001600241c5862f0c6a2af45838aef14bf257490c463b8be22c0c1bb8627001a002c004926b253a2b8c516833702220e3c1c58a7b15de2b2c7e08abc8be30ddc313870d0052009c006800b00120e341c88393157a2b2c56391490c75017e57b800d0016002483890e50056189c386800d001600240888aef00be2b2c1d68a2b066e29ec72d87bd021e4c6446a41118e1a003400580090c8218a45638b0f075e4a7202fc02b0c4e017c08843378c4e1c34006800b001219143158a5f158d044693e88d080bf00b457981f921ca00ac386800d001600241d783a9145a2b6c322862f017a29ec5878a2b00be1e244ea8a0d1a9a373c52287f10be20cdc4fb89f31aea))) (q (q (ReplayFast.packedGroup 6 0x1f4c3a68a351c022d7c2758a611aea189c7454e018cd64a543064a3594c235d43e98b6f1d0601641978a3516b602c4313911f16bd28d633b866b01bd1f4e7b78a3516be181c2698e9f16d638045bb8609016213743e9807900ee01ec5b787831ef61d244f480c7019a2d2c8af8f0f128a24e45ac8b7d0716200c2068fab0ea93dee74f8b6b1c022ddc5b7878300ba3dbc51a8b5f0c0e134c28484dd0fa635045b987f3108222d45c0894512722d645be905f19f2378c5528a7f162a3eb45a88dcd16993a7e7b78a3516be181c269860900f201dc03d805d0e821d142bb89e9014a41c2700cf6f146a2d7c30387d30136026403c807b128238045b587410ec21d9492d4e0180ba3dbc51a8b5f0c0e134c3a685090f6e234c1bb87d312b22da44a08b81129a2df44ad86090136026403c805b00f63dec74f8e0113d21d2441d925b90d62282700cb7d16b2350403c807700b6016403d80a5018e03345a5915f088a06ec2068ccf1c023dd697d84989d3f026c04c807700f61fc43fc88a116e61f7c3a489e9014a028c3478a698dfe187a51ac7d30136025403d805d0bde29a45b5932d146a2ddc4a6894112b2496c5be8b8116d22d6c34b863d16de22ec7258b630ff22dcc3a4874713d2148c31080fd047528d65348b6b0fa64ca451a8b5b14ce2dba58cc6971e31299e99087991a823c0c77c8b7d109224e45c04a35a65201742f78a69265a2dac3e98d411152026c04a805b0a56157c2ab8781118e1ef428884d7169a2dbc76e8b81128a24e44a18b5916fa2da434b932f141a299c53f8f751eee21042e88b730e9227a410c8a3519f22a94472805f1d3d28d604e8b4d16d635044548b0d01162afc3ab87551b9e07c42728b51000e00a472a8a350822031458c8b4aa65f35044548de312e21d5c6e788e503da3a7a996c4d30a1949c63cc9270a65329a45b587d310064c4c5be53278f1a28ea991c68716cd29a65b787d314d22ddc4a08f0e94d32dbc3e98a6926432da44a18f0ea5ef055c3474a698e822dcc9908b7d0fea1f4c97b88d316de21043a28d410136026404a80790d2e47c478c8b5b15462a942af855d14d23cbc3b485111eea2d341d6823704d93dd66a0878f0efe21cc11288b505ee3dd45a953218fa64c4e9808b6ea5ef2dbc97b8b7d260324e478752f78f662d343d88b5b0ec6231c3c08b6f0e822dcc4208d4111521fd48f88b6912ba2d6417b930b24e63a7e74f8b50a3e3379434b8a7f12e23c6277cc5d309d621c491c87548fa73b7c77c8b69119a3dbc02e87d316ee1eac3db8b6f16d62d6c94a860716be47c45be83431d0147c670c8f038d2e18f47254e19813602643f887f91e05296e67c8aa511b91f4e77c8b69119a3dbc6a0886d0fa62df452d8f270e821ec43b08b6f120a2dcc5ad86070da237945af8a870d2e294c7684a5b91a2386452d8b509c332dac70c87d316fa3be45b488d106ee23343c08f6f00ba47c45a683bf07861ef45ac8b4b25a62d7c303929589a614228f8c8031a8240840fc8b550eae33e45528e6b199e2d62735c099012e39aa70cc7d311a2016c02c8b6f14b64c1c2224a5b96de0e8c7ab47d390da23444668f6f00f201dc02d805d11e623bc3af88370fa6241c70c83a314b538667b788f311a223bc02d886d00ba23343af88370fa6241c2508b59088e2dac3f883f51df22da41bb8d4100f201dc03d915f252a2d341e187bd16964c4488293129a83243c9808b7d1c9e2dec7b788f311de4bdc40a87d316ee35044688ef916d2386449b890709422d626a0d2f70e822dac487930116fa393c5bd8f6f11de20545bb8b6f0fa61d243f888f307ea026404a807900ee016c03d9321120e47c45b4893716b2350478384a122be08745a9823704d22d3498cc37b16414bde487930116fa393c5bd8f6f11de016c02e92f7106e1d7c5b788cd26324c8670c8b69263b196c7405319a5ee2ddc02d805d121e4c045be8e4f16f63dbc477883716de1d7c4678f2711e6241c2508b59126e2da48f8c8bb23e14bde9808b7d1c9e2dec97b931597020d0c754531189a62b8a97bc90f26022df47278b7b11f23c8c5b58f6f11de1fc4479809b013201e403d8b6f10d622943dc8b4d26224bda989c60716bd4c461fa890f00f201dc03d931116d2248c5ac8d4121da457c5a5838f16414c4632d8ef8a61f3dbc577530196de4c0474451f196c61b9c8f85301a6022e04487807900ee01ec7b7930916b224bc5778b68a6132dbc983cf071ead4c0e262846708854c064878911122a2dec5b48ef90cb64bde45b8b62a5eb103496352f1828204fc0518106a5df034c30452e18aba493c2af4e458f4207e4722909ea5bb1ee4967c3ad119d4b06213831d07d54afe3f987cca39f330c8e752b7916a305a959c3711d6e0dba954c2910fd94a7e1aa835102fa4a7a953c31d06a21096211842500d54a9618f874506aa0d443ba877702fa166494fc2c100d54a76194832b15594a0623c8861121949f61dc83bb009149ce4968fb4a4e31fcc731526b8e8a1de2930c6f302a61a2a92cc6550c0d495e2cd818100d5495618e925ca43f23cc477842b19d9486657b843911e547be6718758a36b178c3328734a29f1bec8a4c471121144de5a98011001e004c55651338e861d14556512d834a0402888c6a524c5247653c8c2d123a32ca53cc9111252) (ReplayFast.packedGroup 6 0x2e043a68f6f1c7a24ec47787f10f222d6c339c7870eaa137433947919dba2e0449d8f6f11de1fc471e8b6f0f2202d43358b7b0f0a1d5a3c8ce1b1dba2e0449d8f6f11de1fc45b7809b012a37cc2af8f4b16f613743c887549c371d347b78edd170238f49aa893b11de1fc404d809500f61e043ab8755016a37be26e8def0aad28d648d8b77146a2dbc7448edd262928d65af891b16ee3b745c08b7d1d66250470c8cd10f021edc51a875499a33b745c0874d0136026445288551c35246e3e98b6f0f0640745be880312361d54668886d26be25a47408f6f09ba2dbc3e98b6900c6026c04a8e9924b22d7c7818b5b0aae157c28e87bd169a07e47558b50a6bf33445b78edd170225147444cd196de33447444e6b9cd62d52668cb6f203a2df440187830eaa246c0f6810900f201dc03d8f6f26ba457c6e78b4d19a24d849af88d099c31f4c5b48b0d01162afc1c5840d01661054670501d96de1e0c76e8b811ede393c5bd893911de4d743f88b6f02123b745c0807900ee01ec8af8dcf0eae1d545a681ed196a4d84668c74d0132025402c805d04da40743de8b5b09d62d7c3048cd101ad4d865b78259119a4d7e74c8e80996b026404a88cf11a232d4134535d96de3d5c0318f52a6af00549ab504f80c64d745ac838b0706413c5a8535d80f201dc03d8f0708622d4c1be915ea6b724fc6ec5359900623729abc1d919e94d5627a86738c0e19cc306535389d64d4634b8750a69f01e403b807b06360c8c8af909f16a938e62368e38a69b0fd41a947978c9a24c43cb534b83ba08729a4cde30ea935361bd8d4ca68f42ac6f480d699a3005c6685345802e035a9a1cd5121da04029a0c38f22311d4e34b88dc85571e84020839503760bdc2e98717149e29444eb8a211e5e093487a875313190a9615282ab093d160e2c385830e314cfe74d87d316d2248c03c807700b201ec191832706362d548af80d7089e46947a08b5ea67b0e2c969533b8636489299cc7f912ea1d5c1fa81ed06a14cde0ec8218a66b0fa4455533389aa148a998c81511dd4cbe11b8268a65302c419a80d316a14c8e18e88aaa04f13f4813532190d21fa298ec01502b11a7e34f84e70bed4c3e04b809500b2050409f80a301b94c061d788d29a730bbc69c50a390120bd44394f3986de428c1b947d380f201dc03d8f390fa64c3c5c047d3916e1f4a92dcd3f09113ce679c87d2a2b71e9c576c041072a2bb23e9c09b012e01e403b807b16c61b347278b7b0cb61f4a6cac4dd1b293d6e031868b11560c747ad511f815a3d6c19489e8a0c30ff446f4fab881e125a7bdc5730d0d3bbe77784969eab0bdc24f433d867a22aa793c38f24a13c4603c807700f62d9a3e9c7d30e6d3b8e24a898c9d3f0d540518cf49d1f06c43894e8389ae148a70ac4d70a5138061ba825906dd37be8de85289a83111c8094b1182ae0fc252dc7f90ead28d62758b5a80c7018c759497f91520e941b747d38dba2d9a3a8c80314b61d52031cd410136025403d8f6f0fa6189c0318b6b0e821d0c5b9897f16b6464c32f86710f622d7c2948b690ab213743b2875116ee28d48308e9d16fa2bbe34b89ba946b018c5b587410e8601ec7b7805d0aee01e403b932293771fd47aa497f80ba01ec0318b6b0e821d0c2bb8f6f00f201dc4bf86d1264525fe76e8b8112fe2ddc4dd8b690ba6018c5b58b6f0e822dcc420878d1e4e1f4c3138f6f1a8228d45be893911de241c47987f10ebe21c44678a870942294c5ac88bb0e2e2d8c0dd8ee2946b174c3138de5150e294c45d870f16c61a5c32a8b5e93772dbc98e87d292ff018c5b587411ede026c04c807900ee01ec3d5897f16d225644528aef10d525fe0318b6b0e821eac3a887f11e462df43a1807b0a56148c3e986271a823a945b186550cc62d7c5a5869711ba2a8c55389b714a63b745c089412612233c5ac837703764b4c3898b510da2128c3128b4d01c2456a3a8c09b013201e403d88a1114e250443540638fa62dbc74189bb16ee1d343e9809b012a01745af932d00c62d6c32f87b71469018e5b789bb16ee1f4c0318b731d4a2d8c32d8b690ea22c445be87f91e051d465b789bb16ee1d3402d805d10760d0c787406393762ddc4bf87b9169a1f4c46284eb16de1d44313809b013237bc45187f1102a1d545be8a611e0628945b4865b0cea2d8c0318b4a92ff2dbc7408b6f13762ddc3e9809b0132196c5b4897f1bde22843f888151e062df26f7cb6f13762ddc42a8f0e92ff1f4c32d8b6916de26ec5bb809b013201e403d8b7312fe3c0c5be894d06863a3a3a8c7d31bde19ac3a84def8f021d343e9809b012a01749968b6f0f0e2d6c32f8a3494cf232413849bb93761e0c5b74a359bde135c2ac49bb9d522dbc3e9865f16b6196c5b485d30caa2d7c3318b4b13762d443138f6f1a8238045308a53146a299c7818ef916fa20fc4248dd917022d6448281bb1c2928d67b787f1100628d2700c7d30caa2d7c32f8b5b1d323dbc3aa8e310fe228d65be930111dd26ee3a687d31ede026404a805b065e26ec51a87491d522dbc10e865f0caa3a645ad8b5f0eaa1d6471887f103f22df45a688ef119223141394a3596e602d478849bb8fa628d44dd8b5a946b01747b787d30e9a28d47008b5f14c2289431384eb1d3e2d2c331867516c62da42e985330a322dba74fc05d1ede)) (q (ReplayFast.packedGroup 6 0x1a7c8a2838916b139ae01a8b5f0fa62da434b8059016a2dac04c8097012a01e403b807b0f661f5c8af80dd1cfe2d641df8ffd04e609c448781ed11ba2a8c4f98e81169639dc7354e81817a3b4c19c837d08062d4c1918b549cff01ec03c80770fae457c05a8b6b0f6600d45af87d316d224bc2068ccf154627cc73f837707864b4c5a54e7f8132025c04a827304e207b419c8333017a0de45a58b531cef0da409b4e6b80b21f5c06e8097012a01dc1e18cb5a61e32d409b40359c9e2dec7b78b6f006a3d0474040359c9e2dec01a8e6b0fae018c02c891b01ad39ae05a8b6b1c7b1ecc35147d7816a2dac3d98099012a1f5a525c3b706a9246e05388aa8faf084c73f47938806237a351c66f05db0f0c4694035969a00d45b780b516d61e4c3ca8b7b1a9e2d6a01aceb3149602d45b58b4d006a2dbc1768f6916ed0bb63e98b69016a2dac6a78b5b12362d2c32580411ede174c11d8a2121ea14e426e87d724b22d8a11dc7d316d2174c4958a4f15023ddc3cf887116b20bb4179883f0fa62da44958b0d01162afc424884b1702466c4a292d6806b2d3448d8b4b016a2dac6a78b5b06ee08ec3d58b7716de00d45ac83a91ead00d63e98b690ba624ac325804101162afc01a423b86ee1f4c5b480b516d6353c5ad8b4d12362d2c325804101162afc11d8b771256174c3518b59006b06ec17b8f7715022a1c54489d71442294c4c1824b049a43d429c87190e2e127c24e8a37059e0a9c2c280348d471a8c4a288cc8d470ea4351423b816a2dac04d809900f201ec6f9823b16b2256c45388a5102621aa11dcb811c7a2d441d1823a9c7b2d2c3e98b6903760ddc05a8b6b1a9e2d6c3258b4d00823dbc68d8aa3136e046470dc0b10c11246e7b780b516d601e403b807b1e1219bc8af891b16ee1eac6f98b8111ae2d6468d840d07122a8c4f993290c11235e4ad88d6923701ec03c80771e12457c05a8b6b1a9e2d6c3e98b690ba6246c5ac8edf1c332514855491b8fa62da44958f7714fe25c466740b5816a0d1e03188aa85f319dc3e140b59d663dbc76e8b811236386c1a280b50fe223d45be880305f225045bb40b59c32246c18f8e1b068e38f45a6831d16aa2d4c76e8b811d6602d45a58e6b15fa243c49c8941128a2df45bb8b5907fa418497d8b429cd7246c18f8e191c360d1c71e8b4d016202d45a58eb31e122d7c313867716b61e8494b4e1b816a2d2c759891b07760c8470c8097012a01dc09b8141196b198c083491b9c322d4c76e8b811d663dbc05a8b4b0e9a01e403b805b00f6457c48d893911de23cc3f883f51c362d6485583c116be4c3c46786770f022d6c2758e6b169a4d2c65a4e6b86f63e5270dc91b1d663dbc76e8b81127223cc1fa88ef0fe201ec03c807722be38645a9874d00b60164246837908760ca410e8e3d169a2c845b7491b9d663b745c08b7d123625044a28b7716b2200c70d491b96fa3acc05a8b4b1dba2e0417c8e1b16b20f0448d4e1b80f601e403b915f1c322d4c3a687d316d2016c1bc892f081a386c5aa8329043a38f45a681f9203e0cca71eceb3016a2d2c04c809500f20f0c9974e1b881a1f4c5b4892f1c322d4c1bc8eb3016a2d2c04c809500f2418455189f3213e0ccc5a681ed078609a40f182369c333acc7b780b516963b745c0874d0fa62da404c809500f201dc02d805900f63c1c1d7831b06460c941938b5922be2d5421d821d1c320da41348b4d269e27cc5518e1b215e23cc5af92e516f9386e7598edd170224e44a08b7d162a2dda70cceb3016a2d2c04b809500b204fc09b866f01b937be0ed8218940f109c47a4419940e1062670c66d0c1133464f8833293d7103491f8aa311bd246e04c809700b6016498184c68f2308ac1b642c98fe239920fdc453093102d605a8edd17021f4c5b48b6f05922df44578b7b125e4c1c5ac40b583f60b245be82f916de22bc5bd8edd170201e403b807b016a0fd45b3879122be10342018e6b16b11e4603188ab1ede28d47ad8f0516b102d60fd82c916fa0be48a880b485f33b745c088031c322dda164d35d03f63b745c08b6f016a22bc5bd8a631ede23bc479904f07ea27e403c807700f6457c19981f9169a07ec5b78edd170207b465a83ad1ead07ee5b78edd170207ec49c8e8883f702d467c8aa516de3b745c0807900ee01ec5be88af16f625044a28b7716b2200c0fd8b1522bd07ee4a28b5900c628d445540b596de3b745c0891b16ee1e4405a8e1b16fa3b745c08e192162334205ac79112362ddc5b78edd170201e403b807b016a2d644a48cd126ba457c0fc8e91169902d676e8b8112362ddc3c88b7d016a1f4c5b4892f03760424031808b00f201dc55f807b05f222ac51a915f03f207ec0f9838b081a3c446f786930d361a7467489eb0592283c50689f312e23384264911f0d1639dc7544def881a1f4c5b4892f10aa017c5538aa914a6260c24c8447121a241c36886f1128218cc3894a358fa62da449781bb063a0c6c5aa8b5307fa0e0c2248f7511bd0be65b7891b16ee3b745c0879116fa386c70c42c98932127c16482f88ce7119c48340b5816a3dbc3c88b7d16e61fe451a891b16ee1d3404d809500f619cc5ad93551c7a33443c08def0ea938f648d8b7716de3b745c08e1b92823a22339c79116fa2dcc3fc874d146a19cc5b74791946a246c5bb8b6f1dba) (ReplayFast.packedGroup 6 0x35d47278b7b12ee2d2c3208e8a81173c2c05a8b6b00b22d6c03181ed0eee140c5af8775012e2dcc1118b7709ba1fc4759807b00f201dc9ae915f069243ec3e98b69126e07b4586808b157e25dc4b68b4b169a19040dd80bd21920bdc56c89b5141a29fc089811923aa063c12291071eee211c84640359e1600d43f8863f16be1f5c5a58eb312ef01645ad80b516d625ae1d791b88faf0d2403d807900ee4d748af87d3267a2da21a4ce4f16f62d641a483a91e151b3621088f286932d647278b7b016a2dac02c834916b518fe02c8b5b016a2dac0318e06869340544bb8b62867b1a5c6e440e386360d4c1b683f5088e125a04dc015041a33d204cc379066501667278b7b00b2088c04c89411702018c7b7809b16b222dc45c8b6316a6446402ed33f1155016602c8ede80b70ca4455405980b2038c295806300f201dc02d807b00ba0d245b98f6f067a141c00c84d111561fb414983e920e10cf605a8b6b01c613f402c8e4f16f60cf45be8b7706922dcc5b7878d00f614ac30987d316d2174c04d8b5909ba018c03c807711563aac6ab915f16a6103431f86cd16c618c48e246cd80c622ac6ab8f6f00f6017432a8f410c4218740538eff0de227a446888fd206118fe04d8b5906f202d45b58f6f00c6287c51389f113ba0ccc19a81ed01621dd430487b30cde2d345a580411d810d265bb805906922df4759833d9ede3a7202cceb3012e016c02e883926263dbc02d805d012e20e405a8b6b01c61dac46788f301c601ec04b8f910136018c03c807700b6016419e843b11560f7c83843498fea00d204dcb6f06923c3a04cc0b516d6026c04c8f2086934c2475940e396de3a2403180b516d6038c3b9822300b6017404b88390eee3a94366807900f62dbc433863f1e1e018c49c88f3119e0d247b8463f8d9a02d45b5806300b601643eb8f0f127222ac4798ffd20ba241a26fc6630776234a1bfc041072a0932071c0e31d51025e05a8b6b0fe2206c04b4347864611dc1b640e381c62ddc05a8b6b0f563aca179c31b01ee0e841b84249802a035a111c0b516d61fc4412809681c718443668781016a2dac7278b7b0f6649645b78b5f0446283c540824912d618445a6807b00f201dc8af80e30fa62da431e85d316a6446431f8041137236ac6cd853906fe24dc17b88790efa092a124c6110d9a49645b78b4d016a2dac3e98b6900f222f45a9824906360e8c74d8b55041a08c4959836d1d92111c1a983f5068e2d6449b90ce8447393c5bd80b516d62dbc3d98223117a09265b78b4d0c222d4c88c839506fd088e3c08e4f16f602d45b587b30c221b3492c8b511442275c4db87d316d22d7c31e8b6f169a174c4b58b5322320c6c1d18e9b008243d427384df16aa07b4106824d04924acc179822301c23ab408a4b55863633d474f801525652d464db8b5f16de184445e863f969a01ec03c807722be1f4c5b4863d16a6446405e8df503760dfe5ac83479e0e3c3a071c37b2681025e5be8035806a0d1a04ac69f09be451201ac0e316f62d5403d807900ee038c5bd8ea122be2d445a5803516be1f4c5b4863f124e1a5c46c80b516d6018c02d8059079a100c3c98443154628f44f98dd7012a0ccc46181ed0f0244c42fb409580f601e403b915f0132025c04a805906ee0dfc1c68b5316b20c9c25e80dd06ce04da5a8ccb51d422d4265ac03516be1f4c5b48927072602f411d8b559cd22d5211dc403258d038e01a8b5f0fa62da434b807900ee01ec0718015002e029c19580ab06420c9c5aa915f16a6100c4718aa313e608ec5a5896f817a0df419a423b816a2dac0318097012a016c09b81390786232c33b82171a51038e01a8b5f0fa62da434b80b516d639ac5a680e3063a0c6c5aa8b53047623745528aa715523cbc529898312de1e043d587b116ee2d6c5b78a351da2174c5ac86d110e220fc4248b81128a24124b7c7d316d200d45af869701c60c745aa823b11ba2aa44c1831b16a639ac5a6896f16ee28d45ac83b5119e251474b4a3587fa2d0a4b7c31b1a8e2d6451a8b4b1af20eec46989410cc63e8a11dc0b516d61f4c5b4890f125624bc5bb8b590f56363a071ce6b169a1f4c5b4803516be1a5c05a8b6b00c601e403b807b22be3b1c0718b4b0c8202f44b7823b0eee13748758e6b169a038c5a5803516be01ec03c807722be46cc2018b5506463c2a11dc0b516d61e043d587b116ee2d6c11d8b6e92df1f4c5b48697147a4382071c07b00f201dc8af803516be1f4c5b4869711b225bc5ac85c7154628f44f980e292df016406e8099012e025402d83c1026e32d41b38323088612f22e3c92f00bd038e01a805901ba39ac763807b00f201dc8af8b4d16be1f4c5b4869700ba236436780b516d6018c04b80951cee2d4c1bd8cb507822d64497840d00be432487d8333066a07bc05b80e30272198c4658b6323b21dda071caa714a62d4c05a8b6b0fa62da4586809b012a022c03b8abf01c204a408380e308a2114c2248b55065227a4264896f19ce332473a85c71cfe1c3c31e8b5b09ee14742ab4e7f80f201dc03d86d10c3a2d9c26a8686996b016406e8097012a01dc65a4e77821201ec03c807722be1f4c5b4869711b202d45b58b0d0132025c04a808b00b6016455f835b1aae0ebc1919119099204dc8dc8b55088618a42fc836716b6100c89e80bf097a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e01a929ea54f00d4953521f806a487a952c035254900ae01a802a801300d40044fc1806a3f027d7c0351f5d34be01a8d2e9f3300d47cc4f87806a3e1a6d2c0351b493d1601a8f449e5b00d47964ef5806a3bd26c9c0351b2536c601a8db0896b00d425a4ecb806a3b2a761c0351d853d2601a8f489d5f00d47574df9806a37e2729c0351ca538fe01a8e3e9c6700d47194e2f806a38ba008c0350021003e01a800e802700d40095097806a425a6bdc0351af5209e01a88269a3300d468c4f8d806a3e32679c03519e533c601a8cf099db00d46764cdf806a337a66cc03519b12c6e01a8b1a9c2300d47084cb7806a32da4aac03512a92c8e01a8b22961700d45854049806a0122022c0350089347e01a8d1e80d700d40354aff806a2bfa57bc03515ed262601a898886bb0fc41f5819f06b91e163c28754859b0bbc1668876a6df00d435886ad00d54db632b860aa6d7034c9b4c17b0c114d9e4c8814513394d960b9815aa6c70eac8665361871602ca9afc9471b894d763a1874515314d5601a8f9911e24d4e15f8356a2ab00d400991549f4b00d437a86f71f494d3e3fc8e4aa697241c7278374a68300d410992430eee166494f50778c3641da99fc2f70496275c5078a34a65f1ce439e85930bcd4ca64ac8880884b00d42125315857a4c4e0c08440a6230b0415f8358a61f4bec830530b8d2e3de28a9c1b30dae454a984c03515ee1fa2983c61d0c4a19840804753922a1d4a8acc03500264562981c6270cb2197461d8b990f460e6446152d7842633d2969c7f51e323ec443852a98b764a663488d590d0e4a5e0ba8f6ea51b4a34492892719054a36642892b195149ee4928929185149b630f92418146040291ec47907d60b7c4864ff5834e3fd2555caab148948ce28b85c90a71489e01a86b70d7601aa90cc6ad0d1d47b649b8bfea3cf1fb43f382df0525478601a8011001e004c50251d98fce47643f54e05806a215470287eb120e47663a4919b85ba0a4a8c3c0350d661ad47cc8f2ca2df00d490c88eea2d705fc1a95169923a32ba8a3c0350a06451c3b98777205e166c15f806a82230efc4ad8110a2cf16dc26a8574a2c700d42b5806b0d560524345516181fa0dd27b7c19d1edd45460bb81c8a29b069c8a2c19f0d1544c60a783f0a23f147c30e511988fe11f48af50f390b62412877c1a3015d43ae6ff88dc84cb00d41328048a1bf18ac7af50c98bce1cd285fcf2f10e542ce8428be0a16342fc76850a38cbe0912846c8b517c1277e32d861c8ff724ac34b8f79154a29cc6928d231e5e2a8c67187f90ea21fec438887309ca172c16389dea10b22d45eb427d9cea26f413e507f87520db2838c62b1c9541762c68576a09f303481ac8bd17c540ce60581f9175140c68198ba6a05b0de41c48ba6a04f068c240501f8d221a1c0ba8158a03b01943674f959822200c6054f71817a08ea7b7c0a902b139ae01a89091cd624127adcbc9178a2e145e38f57870611245af4f4ba06a31d2791c79909d618f47944f218f0e1e0c61f4f1197b62f345eb8e3117953c3e01a800f1f0d3c2e6278cb597ae32d463f4f0997b643bc5eb4f078f121e0c5de4f05a2ba31b277fcaa3144214ca77cc28b07d53b7e76e86910d0e05d42c986ce9dbb16bc2c485e89d9310fc348868702ea165c3674ec781ea187a760c64125193ace116836c9d5b02f41c5927a9d5705f42224ea9875a0fcc0f082309d4b427c6f591e69d4311f474c4e9d8df23a6e42f89049d3321844834e9785ca219a748c0350022004c0078aa09d13156c2ae85910a193a1e6468e81925647c273fc7f10fce40ea73bc2d704e139ae0d18d1e9cd307b46df4e5b98be30746328bb1081a200c72bc3891641393e17180589aaf03fc30f4d4fa67a2e4202cc03500b1351e8ae8e5699ef1bc46384cb597324cf46124b7b92562dea249c38f09252dce3f98b7296df17bc5b74a8f8c9a2a3a432c3272059218e01a817100d51b26431808710c91b1636280670d912e063cc8ef896fb200c9394b7b8f324d4a249c7a109252dde496930a805b008c0164b73924248f25b7c64122d52dae49191e096d3248c8b04b63925e459a5afc92f22c52d6e269902696b322a48184b5395ea437a547c399151d28d64968a3496a324b48514b4d87124a625a5c63122992c361c490c895b31e6c8794ac39266490255fc38f22dd27a649191868a2b18c428a49778b8241fa4b6c7a921091f5e3c491688327024c0c947d3922e3cd23b2c74925511c361d2926c89df19448f644cd899a13ba31fc32324650d263a190b2848b16dc99942238eca4c4205ac1db0e19022e054922680f7156c2d8855e80f300d4008800f002628aa03bc0350022003c0098abc80c702a4561405d806a33da02cc0111cb500d605a8b6b00b22d6c01a87b11d6500d61a4807b00f201dc9ae915f1e1600d41c6838b16f625dc5a540359e160d240318e4f16f63dbc4bb8b4b006a2e04045805d16c5022e74380359c9e2dec01a8b7d12721f4c5b48349016a2dac01a8b7d1c9e2dec7918b77126e01ec03c807726ba457c02c8b5b1a9e2d7c7858977169602f47b7808b119e23cc1d683f5169a0cec0c7c2f7012f27c40c7408b83da025c045418f941a2caa04bc07b00f201dc9ae915f016a2dac02c8b5b00c61ddc2818b5f1e1613743e98b6913ee) (ReplayFast.packedGroup 6 0x30344e98397173200cc63f864d166a2bd49e480fd01c2230424681bb1bbe113422591db193231c43788fcb121220fc4b4911d0f2e283c5278a81093e0fd41fc83fb234e1c644c088768f2f22bc0708397173200cc63f864d037644745388c9913a62db459a93c901fa0c6c19788c105ee0bd45dc839f27ae0db47c3822b0b3e1be40e980391992243464b89c9107e22ac3a18c8b19761e5c3f98d25151a09ec6f181fd0ead447664c831b1bae4474461839f0f4a2ee28edc8af23b5010e4cc89870085377e45789d3006631fc1cb8b99279203f46ef8f0f27ae2ee43998c9923b7038c7ddcfcb18e1377e4e988af006631fc1cb8b99279203f4070831b0df23eec64c873317720e7c6ef47338c9a1e9439993909bbf32640dd864d223a283c24c939107ea2ee41a98351042602c464581131bbe1e5a88ecc99136e375c08988c301621e2c3d2835504262ee27ddc0e31219274e457803318fe0e5c5cc93c901fa038418d844708ee11f4236836506d630347c38c250df20e6449a89d31a1232741fe8b5f141a31c44b8899f1b5a0f4c732c6932239274e63f8c25126a06ec1cc864d1932274c1a983510162044c4db8ddd141e2a549c888c31772084c3c54dcb8b764a6463849d3993230941cc83f51472126450789b71bae045c461803f0f021e941388bb880674f2407e86e70066251c48280e390ba216c7c34033872e22bc5cc93c901fa038418d88c1193200cc31386590ca230ec62787a301c64e8464e892513a62ee43e3839b279a3cec0588a8d1bc625c46e581ed1cca4bcc6454e6586ae0fd47f988df192e1fc48974dcb8f460e6c79d8a931b56010418d8dcb049a088417b836d073a30924e9c8af19324f241cb80fd0066189c32c865101c64e8464e8925189e30ec373831b073e4f5c1b68f87045600e467a821319163d7c3498c710beb15b434340e3808a30ec64c8b9901c20c6c460844708fa11b41b2836b184a038c5dc820125ae1efa071c9330f460e6479d8a9713062a4c6d5804105ee4f341268497016207b41fa835880674f2401980e30dce447a071c8af19324f24373831b1e1e11f49d093d7193a2ee449287a50bea309417b890d107e218464b87f501c63ec4439496d9e1e11f4727890c8beb0c6c1ce894b06da393c48540e391be41841fa923d181900ce4578c99072e2e649e480e1118230ec022864f0f4600cc64587bf01c63c3c23e93a127ae32745dc892510060e6c9e68f3b01622a346f189711cca237462786930c11038e4578c990dce03f418d85f501c62ee41cf836d04563eec01c45f5810e22bc64c846d06ca0dac10080e317710806138826f056e0c52019c397008a22bc61d8c9927921b9c07e831b0066021c0718bb9073e084c1a8861d0a420204115836d04d211b451c40e38f460e5c4578b990c9e03841cd820108da0d941b58c2505ee24cc9e68f3b01622a5c4c180e2840301041cd87a30c9e1b9c45793a1193a24949e68f3b01622a345498a9512e2366c6ee81170356074c64b8f190d26498c39b8c4f0b8a17d487a41d390be2432019c74d115e326461d87a3072e2e6432793c90dce038418d832f11663c3c162847d2742327449293d717720e6c02093cd1e7602c45468a93152a25c46d58ddd022e06ac997894b184a0bdc4b6824b006607b40e989d306ae27241fa91db04014f5e18d839f1d654f469e8817f244e03629e8d3d101b24f5603585050c0d4f46033817727a14f4e220806702f206049e8c5e70e6d4f3e06c806504314f361cd80411186377c08a53cb93262aa26e5c39b0082372c46153c9915e22c463053c7841a0d529e2c96912094f0610a929f0ef1375684b86248e6737544614397915e22c463093c307420c6c866847f08fa01e437c90db189e11b461280f705e61ccc9e090d90c4a189c330865d0a42091461d8c7f007624d411581d91772012c1cb87a911862a346b193c50162033c2fc81590d261a2463853c586b204dc0bc81cc8e674f0c1d0831b115e22c400a80ef018a361c1b8836f08fe017463092b30df202bc31285bf0e66094c1aa4733827a04dc0b781cd0e6624129e1c8af115a327a9e0c8af115a22c464f83a1063611dc8668c60a77f11dc48651638dc6458a9dec1e303ba09b29ddc321063e2a2a9dcc59b12a24ee426184bf02f60f0403582b507de0fac7e4819506561aa40ad53b98b360aec035817515ce0fb416983290626205414a53b7877e12fc260830902f601aa9dac3a71b714ece6b3890710b63c3a9d8c8ed06a6033c67653af810e0214035815b0ae24eb418b883305854eb644c888f058510be217842d00d54eae7a0925902fa16640354d798d161a1c0a7856b00d50be66bc82f915f94ea624b8deb06654e9e4ad8880a74b0ebc1d68048a747195430e4fb788523eda9d0c93d1b894e7e3de866b273b0eb4469539b915e22cc5f952358e7e48d439a53998cd61edc6f9539787ea0fdc6fe8c0ca72b23c447786c11f314e4649b9390a727254477a539185ee47529c7c20506a14e3647988ef271720ac7cc53898092155a9c3c28d00214e1637e890ca7070fc40cf815aa703107c20e806aa6ff23d49bec42b26f710a4035537991e623bc2158da4a6ef25d43fc8f0ca6eb11841b65373850a0faa794c4eb1e514dc61f3919aa4af031c6704035806a495a93ec03524f9)) (q (ReplayFast.packedGroup 6 0x3dc5cc80bd0c8e03fc07093c314aa30943218c0d07ee0cd44fb8d751bba17e475681130d2631fc0d593a1252224f423e873b0b6a3c3a321c8af2786295461280bd0c8e22c4630832308ee4e849928c7f07323ab44da8ddd1ac627c454a90e10bf60cd476988c30d2613741fa81ed0f021e2c91e863f0ef63a34455825983d220d2013c8b1115e31849e189871876190c0138017064e4474452852304b21be42df8c9d120a4efc52a8d09121e30344868c251932111c1fb87a311862a344f8899f123922964cd86fb15a5096645793c3116231844c38c3b0c86009c12c8c7f0d2e249c19380170bde2304291859f0df216fc30f93bf0cfa30349b18403153e111c2368aa3153a2aa46128a3d13e626144c1869f21fa4b9c1e890ff092e0b1c5a94259802e1b9c4cd861f0a4609142df8c710d0e1cac4824027915e261c61d8643116231842f793c31182009c23f86fb114a28ac312851109ae0914267861f23b6274c1b7936304a20e9412c8b990cfa309405e93a1193a24a420692c7066a1fc44f8877b151a322c3ce88c293a722c44578c6127861bec23f8643064624344848c0d107e243c4e98c7f255632749928a55193230943d185d307ee230c5468a9313e23cbc6cd833310e23ca40f687f10ef2322a955c643115e1a5c6b88a9f03da2a8c51e8dd70bee230c27587810eee322a8edc6fb0c3e1894122847f0bde0dcc1d589090cfa274e39592ab18e12296192822b151d009e45789871876190c4588c612786274c37391db14560c94115802706ea309423b847d181a00444528624a577081c64551db916222bc63093c30dce44ec30f847d0e1a19749d08c251732327405e892926be243464c88611fde325a4e9c8b1115e31842f793c3118231fc4e98a2b227611f41168373075619f467b861ea277004c2908dd493a70c94115802706ea0dc4612844708ee0eac49a8c0d135346945cc4987916222bc63093c3217e261c515832504562a3c1ba847d0022147c4e94987916222bc63093c3223a44ec37d861f0cb231fc23f88b1115e31849e186fb030a0c9c04e823911664d8c4328b99074a191c612893503764cf464e93251932261c349926118e1261e05e90e11486358c4c98a4d02264aec07589a9130d44ee007851f15a54476193847d045a458285fc8b1115e31849e1851d13a53fbe3fa92f49b9711fc07c8374998f02f49634ad393361be40074a8f88fe2b4a4a9c40d0931247619a8cc707a51f266e58fee8e4313740f687768593081c69442ad924a32b20b5c2d7114500ce45788ad0066327a061cc2f0c4e2f0c64a87810da22dfc5848ba3118231143e48041123a3cec5468a93152a2a5c6f182ad1bba294c4c182c9191219f40dd8b5f151e17bc08c917902d6030a164c6510e461c8462c82c911452476617890f123a24d4644871b11de4e2c4a94fef834e17041728f87801e004c5454ddfa4761d5a6e5c5c1034e0b9400841b5836a44ea4cdc0fd0c491cce235805d06360e742348f0f06e10e664878908806700cc041847f27920c6c07f837506de0e7c11881e51ea50e5e2b991e6835f11fc4864033915e22c40198c6082d30ff45468a9712e2267c4c18dad20c20a7c1e884970932059c2c382c7035e266a019c73302d211f423b80331b0e0e5c1cc4cd387fa1fd4579c2f724e50e666c288af173230946068079189e0e6432388a513a7356463848a5888e347c2d885b7115e1b9c9488c9d1252187c37388af07fa274c5068a8d092e230c98182e90f0232644a388a493a70ff44b8899f1b5a0f4c3498c7102861a22399c16908fa11dc22380331b0e0e5c45788b1173231846128c7f181a01e41cc89350df21ccc64e8b5f141a31c44b88d591b5a16dc7f747338df2361c6128c7f126a2e641cc81bb0c9a0c6c4608d0919321ccc5dc839f1aee08ac312851f0a4230ec51587a31186187c54b867d130603349a684989303004c0078011161d1e5e37c8af2883324d403b43f99262006a0b4c0331b0e0e5c45788b102d20fe46308c2527420fee4948c9c82d30c6c019836f073e0ddc1ba8d87072e05a445788b1173231846128bb90dce36149d08c4f193a191c9af890d193220fc72787a505ee074c4618c9715261fd485f4169915e22c40b482a599ee31820b4c31b00660dbc1cf837706ea361c1cb88af11822e646128c7f02d20a921cdc09f01d50a96484890d12d2216c72741698c9a06ec5dc8b3515ea4c944868c99107e0b8c39987a505ee08c446181e115262a5c9608f2f130630344398ac3093e113422582a507f6469a019c397065e22bc46080e1279203f45cc8af516da00cc63f864d13a60fe41cd83cd0f2e30941cc81bb13020e7c5dc8cf712124efc41f80e3193225a43d282f711b2230c88e8a95141e293c5408ddd093e21cc08981690b060a9420c498181fa0c6c1b689810df21bc478782db07e64d9431f498186360db448493bf01c6393c171896903a64b04213835103b6405c118479781fa0c6c1ce8cd308360db47e483eb1fbe12f416d82af00723e1c14a909703a50fe663f8927126a3274612839d0f2d0e6e45789d3072e2e649e480fd06360fe41bb839b06da2ee49eb8f870df226024e4c94901c6242a1fcc8af13a60fe4612839d06360db49e48cf71303243472785bf1b951e5e218935b127e17c426043f9915e) (ReplayFast.packedGroup 6 0x2cd457a8c9d14aa309419882c508fa4c944868c99107e1e9417b88c3151a2a4c54b89f11e5e260c5868ac3234e1c14205849e866322bc15293c3193a29546128399116231840df803317ae009c5dc839106c232643d288c3152e260c198890d277e111c85c8c0c86630e444578c990f4a230c54689f1161a2a5c4c18a931b563cbc6b182f716da2cd457a88b118c220fc56188730ba21c142e9849f093a30ec20591a7132a0b3c53b824703f20cc440885f90f96313c1c688668733249c49a8c9d14aa30921b0d3251a1211fc03c41bf8c4e19348bb416981ee0e9c1b940b390ba2b5a013d3c3115e22c46308cf7016622c44578027189e318401993c321b605a40df8c3b0ca60e3430e861f01fe03f403c896d14560c94455890d1116077c16c85410a7e09b20dfc0b3116222bc630852b037e021407f9268837f22c44578c61004e313c86d852b008a05a405993c3118206fc2918079133608b451583251c720d8499288ab1a1624340ef87bf05b209b21b0c8af116231840138c4f133605a49e188c10f1506fe0b48033115e2f5c4588c61004e313c86d8b99072602cc9e181d3192e06fc6c28651274203f430e8c9d145616fc192822b1f96242c9df8e3902ba243c4a38c25272e32647f987a3156d06fe0b493c3073222bc63f93c302d2074c64b808700662f5c4588c61004e313c86d8b99072602cc0df8c0d06464efc41f85bf10b62b4c64c8a2b0f46174c79d8a931e5e342c43887f3191506fe45793c302d2074c64b803317ae22c46308027189e436c5cc8393037e32643d18f3b151a25c41b08c2514aa3274200c4031fe50d861c987a31e762a344f88401152e260c5498f2f115e074c64b859f037639ec3fb90ff1cfa112c4868b53107e173a0dfc8af1162318442d8fba82d300cc4578bd7116231840138c4f21b62e641c982392786111c23b847d08da11fc6068079184a0fdc1c68c3b0c9e05a43288c7f126a06ec3fb8a0f141a284c4f98dd712e2267c52983330802230c1e881d506c105a645788b118c2009c62790db17324f0c23f847d00f20e3461d864f008a167c2368c2508ee3034223803317ae0e4c0598b6d166a2bd411c861d0c3e347c07080fd06ca0dac51581d1099231fc0df8c9d125205a446187810f3a4aec13744c98c9e0fdc1c9893503761fdc5078a0d142626dc4f98dd712e2267c5298e930666230c1e88361853a0d821c6c653223d0d8649a88af16da2bd43d1879d193207fc68489cf193a26542c18cce816722bc0138c4f116231840198bd727860d84059844708ee11f42368c0d212e375461283f721b618741b2836b071a2e6431386510ca631fc02289350fee283c4f98dd70666230c0f6878104dd02ce9e188b1115e31840138c4f0c8e02cc61283a525721d3c64e893f14aa132437d9097086a0c0c48ec1cb09891d3e45793c31162318467b874e906b0114134474f915e4f0c4588c610e9e00cc5eb8027189e02cc61288350c8e2e641c98361002e1894486861d01fe038c3298c9918761e8c79d8a8d12e2237c7f98803192e31c459d8c8a906b4ae41d2864700320fd42648c9d0806303419183470c7e36e41f6822d01fe3f2484b8013097a243442f83090529132695c893f14aa23cc26086fb0be102ce01988af17ae4f0c4588c61004e313c3238b9907260d845b68af5106a4e8463f864d126a06ec1528625121a187499280e1107e194c64c8c3b0f46174c79d8a8d15262a544f88f2f1bba294c43c88711d261c6417a87f10b061a4c73a88f507ea02ca152d3c3115e22c415240b3872613244578b3515ea0cd405983330162339c30681f309fa322a41ac48d115e4f0c4588c61004e313c1b08017118233dc3c5c625121a242430e80ff0ca2038c4b4474f921e249c6e28c7e86c322bc9e188b118c2148430a84d706c222aa30ac47d08fe004a1b0c8af064630344588c610a3a30ec2678521002e009c627803317ae4f0c3238b990726222c30c8615121a242448783610c1a02c48b980d702ee06a403c870d10ba309464c83f70f460cd46818f3a86c3005c267864711161854484890d17ae2e641c9851d008a0c8c6068c3b0d260d8441a8c7f0f161d3c64c488b8c1640bc06b48358ca21aec8c0478b921e2214445893b0f1609b21b0c64717320e4c1918c0d06d208b41b08d85212e31fc4868909121e1d3c64c8885111624ec139878b993a07b46b8474f921e193c1c987a30ba63cec5468a9512e2294c54f8719193a06ec49f8c248c8f03dc86d83ab212e14be116837284a71c8c38e8606837f1bac9484027806622bc5eb802707260e341bb85ef278600cc45788b118c230945cc846d01ee4ed4432936306e61c344bf83251b424ae485f913b1baa133c84b8c7f187606fc7088a550352252464e8fe519322dec09b8c8b04a6096c3bb4027a78622bc4588c61004e038407b80ff01fa2e6467b8643193a14bc63f933d184a11b41d289c90f163262297c8af278622c4630802701ee2e6432380e119ee190c64e80bd01fa4ae46128929081a0cd496389f713e21fc46ba8ddd151a17e42fd811511861a4c26e874f18e21e042978c8b0d0e30ec3bd8659040e187426a80388f17249405e8647115e1a5c2fc8d6b1486358c51e81ed13262a34551811511863c6401f8781192e243413781d31c9d190e45788b118c2))) (q (q (ReplayFast.packedGroup 6 0x1cd439b84b112c1259e88683e707b60edc34280190aca14240a7806b0ae223d43c087c11586080c16182e906122a5a1dbc3b7221a0f6c47a814f07ce1d943df84ff00d61e043e0820305860ba41338309254e2a5a1dbcab700321374286843f0a16019c0348551076d230e99e8b96876f1d94343868f0dde1b7c1ed83b711ee259c2308ad6876f3cec3e083290f02341471c8d0319720ca404383b711863f960f288aa918740ec4618fa295271a5c63e48c388c20c5413483770756230c64888b118bd230e3aa8cf9152632d44618fd5916a32c21dbc01506a20d5c1db80d89f7732b47c3c8b718c93cee65988ad195d38e662c88ad18a92ade1948d0b0dea38e455b84670652005488683e707b6053c34388ab0aca16ec0ef9295120a1ef49d74f29925a24ac6104ef19de23ca45c7863518953ca6314862f17293bc662e8c470c822e42749d3911306298a73ecc5d188e31945778c629cf742945f588bb17e538e671c856526fd38e634683db11e92ade6ea8ab69baf2f9c5fb8bf517e637945f74dd58e8a016a55bcab707b6443255bcab70dea1a1c2dd89049a074a346558caf1262321a67bc027195d2c6e66788dd18362b7634b8c2095af009c569cbf9117e319a561c2051d92443427f83e7029e4a9c035826705852ade37a87810d0e119c4b486f50652021400c85650ae216bc21f8509221a19948fc83e711561cdc8a8886301a6077c16182e9152f009c5ee8c9b194632446548caf185610344208b7c92c3159419480150d160f9c1ed814f11ea25843d887bd1156077c9d74a958a8e16442834a8d804e455253cc59b0fcd29de212913093a7068c0ce83f293930b8424449c78d623d024d9c06700d2110a22cc1412036012a22bc45708b233224c3c21307620d624bfc95723ee2c6a492c6210c3e16f474141b183621c4c0c8811690231ba437287a980223e1a3d2c437105a23c23d1c31d23951e768868f910d1d1e2e0138cb08e9f1abc76188ef103636940b9817d0e1744343478f910c191c16451889d05a60abc3d783108c9f29e46158917196119362cb842e8c8f22ac18f83210079190e2e992d28be722a41aa458394da26ca264c0fb0c490fee7978d9b10e2365429943cb81a64db2013c02727350e9e21f855887231bec1c8439981e202ba1c8c6f900b10cc64a38904854b11fc376890c84871fd45bb41bda3ea1fcc91d416783420c8c1f98ff505660a52019c03b06e9009e9e188af054a0cc464e8027121e24a46e08c24804f22bc0b38c990662327412182a51162318401393c3006623040de935f121a242463f885d10b6252434b8079189e03fc86d83cb1e7106f615282430d2622bc9e188b118c20cc464e8167193231c4345814300662f5c0de8c970732236c343802717720e44223847708fa11b423f8c0d184a01e41e985b71402267c30e89f31bae2834313833321a6230a1ccc6870d1615840a18399121a242441f89490f9a30945398aa5199d0e662238477181a0d862018793037f48141e941bd8d262154486847d08fe01e466b8c7082cf22bc1988c9d04861a4c152803317ae009c5dc8391116231849e187a5124a0d840b38c25257231fc0df88c318e22a343438fcb12e229bc2b0883f037a0fd420188db181a1f3431f87e3192d06f62dd8ff3192e1f7c2b9886100f249844558189864a01f20b3c8af278600cc5eb802717720e441988c9d124a0d844368243054a2db457a88b118c22304246840d05ee0e645078aa3092e127c7f98ccf082606240b38c970b0e074c674890d1212271c430896900f21c0c07f81bd1e7204241e54399806622bc5eb8331193a1034492802717721e941218693054a0e444588c6113e6375c19a88c3016217cc0df8c4f24c631fa1b0c44708ee11f4236847f181a309403c8403217240845068c8b12e2267c7f98ccf07a2325c3f8827510be2b72198c243054a00cc4578bd7004e2ee41c888b118c24f0c52a8c2506c232643d289330662111c23b8c0d07ee42e450789f31bae0cd446180b10be606fc62784ef18fd0cc645782a527862954612802717720d8464c82f712661e94121869300662f5c1c888b118c24e844868c7f107e06fc4618a93152e3cbc4c18ac310e61c2c3f88fd5093d090e15293c3115e090c64e833119320d86992847d06c10cc61fd88af054a4f0c1218c9d14aa30941d38c7f073222c463081bf00662f5c0138bb907221e9417b88c3152a2a5c52989831656125c24f8b990312436419886611de230ea1fdc8af054a4f0c1218c9d14aa30944588c6118e200cc5eb802717720e441fa939707ee303419193bf247a055403c85bf0b76189434386430d5e313a121c8af27860a941d38c7f073222c463081bf18e200cc5eb802717720e441218c2508da37044a48c990f4a230c5468971153e238478c8c0d07ea325c19183ed247a074c0aa8078848722bc9e182a5074e31fc1cc88b118c206fc0198bd7004e2ee41c8840d1e6a2a8c55489f31bae260c19988c30f52090c61d8b2b23a62e621d3d3c3115e31c4152803317ae009c5dc83911162318457d92b9173230941d383fb193a103479a8aa313e60cd48d980b12222313a1fdd3a10d524a448a6847d0d0e16ec03c43a787f64e8452a847d184a0d844998c98866322bc9e182a5073222c463081bf00662f5c0138bb90722) (ReplayFast.packedGroup 6 0x3172a1dc74b1c494a6e94d8a8aa8731ea400788ad22a950de0078a8ca86b10fc9f0891108ee335489b8f0f1ab2502e45f8980997b4fec80c4385870a2fe41bc8c2a870b0e1465e52618dba3e8a80cd40b203136f618d8dbca03310fc9f09435286e498480c5437887e1a3aa1ac43f19aa50ce34790198026003c80c850ca863325462c8c45196632b45bd8c88a85f31fca0dc8bb18b9502e21f868f2816020c77389ff11e950660b98f6ea81710fc3478687283250bca05941a855b0ab4658891319514f6605293d8a83710fc3478687285e020ca0d854d12223f549f4940f090550be23e93e6a85b32ac6168937190d5066041941b05ae0b94a0c88a312021edc7ea542ba8521b7484b8fbb1226447aa14ce39196632ac48f8c86a3d3324c65291e91955509e81d88dea81f020c043940f0c421c02a12c083010e503c30b8700a84733148305421916a313c5dc8c8b18762f5c63f84931731507e64a8c59188a32cc64f90691e063222a0ed0631965506e285850f002e4062a0cc5490b22143a9fec06700d21102488c53f099e142a1dbc911076e45349fe5405996632ac4908c2ca7c7308c2068bd4a7bf32545f08bfd1786327c617906906f610345904ab7918e4102488c3b7156e453400882d705ba0b9402e84470f0250143a2876f0fd207ac9ef8f91063e0c943ce868727c6050c0b9816f11ea24443d587b30cde231446586550cce131c84b94151e524fc2a0bc8bb18d1505684993f1282622f49c5cbe517c62fd45d383fd2715504e606936322e227f29f8cbf7117e3192488c05d00220b743a293f0855b2444156541185ee308aa07c46906ca2594468540da7de502e23493eca7bf00549ef879ca813199c38053f3a0764fcc64954078f16009c45c8bf8a80b50143a493f4a80b020c55b8019002a1e740ac93d92807019c9ffd3cd0a112ade1db8019156e4ffc3a2876f2802500c0088155034e1a347c8856b0522141c3f487ad10d1500e19482e1051607aaa00c47908f600429ffcab7076e10fc34381a727fb00449fdc47927f311cc9f653f7922632e29f9cca50fe632aa9f2d1f7116a2ee45b9cc99192e2dcc6124ab78032005455b87610a1a10fc03391970d0d2ade1db93e50a7e153455b876f0f624fcc7c893f50022069c9fa80110346188c9af53f585ca0b743f453f38d0e069c008805d05ba4fc60f5832527da1bc456b4ab78032143421f93e100ce2ada9f7cbc31966325464f8c17194e30bc65682f710820ff45be53eda0de416a9f5c8b917e54fa636e9130a7cf1bc473d53e58032141c033858b27c72adc9f0c1a7033e1a3255bc01520711a2623f847d00210ede1db8689156e15340428015221a4f7e9ec8608a7bb0c9496980d5041201aa9ecc17102b12ade1db8ab727ba4f6231bc6371882319c3188c84a7bb0214043848b27b71d147a74fd5804e3f5464d53d9810a0edc00c80150a12019c0ac910c956f1a241db8085002a1bd4343910d0aca16dc2dd815902e22adc9e6c54d0c112ade00c85090e8a182455b93cd118a24129e6c8ab064a2b5a9e4ccaf116231a29e2c8bb18cd4f0e60288bb18194ed687c8bd6956f35644558657064a34aa344c019156e1d143b786890aca16dc2dc91b70a0e15349d7c61d26bd4e6e5dc8c0d184a42e45eb538f99362efc6158ca3195e4e2e17b88410fea3ed29b2c13d027e05dc06e536398fe30346128bd70fee2e629afc027269b4aac6335303982230a45ed8c83234a2e7297ac8bd19394bce6298bdb1d162e7296bc46d27891a261db8cd522761a22969c42f073a0d42344c0852262006400a868902b2019c28392bb8a9a4ae629f861ca557009c45d8c9a956f0edc0428019002a143421f806702b24a3455b4a9395263132946c6f50d192ade89d868c876f0ca468583b700322adc3db85090b163354930d13b0d0d47de45a8c8aa2d31d6482f8bd903f22eea682ce5d18d52ade55b8d050dde12b21d9c3b324b92ade55b8d050d0e159400c8509071a12b2327c64f22d1341600c86f519aa15942db85090a9a187423b8ad6956f0edc00c8ab70f6e1eac2854ab79baa10fc34389618dde1bd4256ce5d0f150ede1948d0b06520edc4b0910d07b623d40a783e7156e005426e8d050dde16e436f876523ee15342a887bd09fe1824256806aa3ef1e048e5d1cb212d476e1dc938ea3973eec72e91caa3a70ee41a851cb991231146538c9f20c648e46f24d0586520edc4b0910d07b6053c1f38019002a1a1c2b285b70a1201ac9d1854d0aa21ef430484ad9a0a12b28c0cc9d22ef22f45fd44ad810e02141618317094e12b42308ab925e2035a4b0cdd512c144ee37791319cba447e54b8c6aa1a7319485fc8bb1931425e63488bb1939410e83c8b9a9e77326428c8c3e952f22ec64f4235846a07aa4b0c3b7156e006426e87810a1a10fc28580670b2215342a8853f152e258272ec8b51f352a5e36f86ef0eca0ca434783db1a0a0ca400a88f51e7603647788357152e2f7c6558ca51926315c5d087f31cb92a5e54b8e399c7232b448a8c829c73244c71c4f3b810e021479d848920862ae41e080dd02793cee2308965215938e64958c88997332b448b8c28876f37541db4ac3996622d464e4a979cfa22ec7cd4967916a32624b0c7650d92170a1dbcab7003244341db85650d0a16bc284854d12ce)) (q (ReplayFast.packedGroup 6 0x1704009850b01022a349ffc7b710d1473e3f583e70d1d45161728cc300fd22b68e7914509fa0edc8a680c30ec24fd44568977001e4ffc65e8a8aa7ff45148a680c3239e1d849fa83b709fa22b44bb800f0de24f32456d3f50d161a1c80681590ae201948cd87e927fe2a2c4568a9928671eac43453ffa01a00e401e86870ae235649e6d48d161d451606191cf0ec24fd41db9145034e25dc00993cd0f62069ca1b51458186473c3b093f5076e3dec9e687b1228a2bac806d00d001d4f36a25948b0a0d473ea4883b7018650cc8a6949327fe005c007910d0b824f649e691cea7ff52441db80c328664534a4b94990a9a13d4a2e808127fe2a2aa4cd1d10d1e05640338065252a479aa4bd491076e030c8a68cd70026003c787803d1ab252564c0948d917601e28e7d1cf291a1422a49c6870d1647449ec93cca9230edc061943305ca193c66191cf00fe153429f86090146350c898948f88fa39eaa19c43f27c2193ca19868712ee1704996948d80d24762a19c43f2865522e03491e68c9f0b9484d91d88187030c32787610f3a52261f288aaa90f38949f65485a26e520e45e8078a9031184a03540399f6500aa3fc00f0b724bdaa3ecf410caa028c3105449a74644c2200cc13194632bc654840117b93bb61908eec9a5f0c6c1ce8d2f06a132e661e8bbb192e318ca248b9a8c9f32e432793eca8f7238434b8c511fe6314aa3cd429194e32cc62c8c45195a327c8f88c88a8ef2fdc45e8c98a8eb189430e8663011551ce60b8cb317c251ac3c9546598aa328ca398caea8af0d649ec868e92334adc606464f8c9e32e4a3280c3076e246489884690dde514e3d48cbd916a01e248cc76119790ab61568cb3195e246465544a9895612a2a25c58b09a2141aa1fc61f28ae1872a07cf6f0d19500e3918686a7ef500c65187f5195132e632780c3076e11bc2368761197141ee83d8bea9973519465e8ac58dea512a327d46501861d84a1f8483090e021c7c8864f11ea1a3c0b9918902b1258e1e98c128c9f5194a1f8487076e120c06187610c9e13f48c4807e8c9f2b14a32943f090e021c7c880c309ba193c3d587b10c26258c8984aef99724fdc4968c2e92c70b8424184470dba2594a12940f224634fc313868f02862bba327d43f095a50fc56283b728ca121c16b82e5010e120c06186dd286a258c45194530c9e33daa29c54d0a7e13dca2986208c9f1b74327802718aa328ca39cc41190a326c8f88ca8a89314648bf4ac5a8ca50fca248486800300045625471981e1fd4608546b994e1fd4656543fa8ca030c3b083b7088e50fc27e879d02864f6465e89010dea1b843a788ab015a056403f8abd154200dc01c8a05153605bc24083fd125e3d4c1af83d3223204dc4cf910f141a404aa1fc0c30ede1d84223943f12021bd437086f111de3e44a3587ab0f6222ac34780ad0286419403391b70c2a425ca378a03278551be623946d9176313a501cf29140630646138c25185247c46104a0387fa0f4c5018f2f214a375aa35d43f28d31bc49af5465810a3e449f0546387ee0f4aa2dc13906ca0502a09cbdb17ae2f2c5e98bd923e22f32577d42915862bbc45a941317ad2bbe62c8ca719122bbc656544f916a3092a26c087090150fe0618761076e32f6455868b0d0e02b439140c3876e4534061879d02ae1c8c3438cbd08c611842338fa30dde1ea4930c8b9226d32f665e80c3076e1e740ab87230d0e0f948a69261289a1224a1f807ea89b1a1c23c8cd528971bc4a059136a4c311cc23b92610dbe1b74a1cc7a927ff22dc4c05261a4c222ac2698a231c11498625686ef15191c8e7c884d10101030e65e914d088e498447a879d11de0fd40a193d902e612948dd81591ede15344628017015a474428486871c92240439184870906021c17282e105ae1c0432b8d7706e20ddc0618027182630ac6428b9f07a645c45b440c3982e329c0618cb0a4c332f48a683b727fe513ca2d943909165124930914d2872122c0438701289a501ca1cd14d08d25194a258a5f0dbe50e2a25d465229a13743c09463289615348e5546786360d52a25d14d289540ce8198bc6a8c711a4a31945ca8b31944a2c546588d2453489894590a9a19543df5461a8ca1a32a2dd3ff229a5184a2d848b24c25122a32d3d90c115186a2793ff229a516c245808705ca0b5ca1a88a312b6501aa2dd44f27fe32f48a683b708d2516ca30913128c711a43778655286d5186a2e9130a8bf256c6a8545d8dde004c0078d9ca8b73f543db91d10d0d516630f861d1e1e515e07e94558a4200f2a27d3ff197a45341db848709065124a2794550dba12b4333944ba8961822a2ac08712ca1c04a2a87bf0f8619541d688d0a8ab14fc27a8d4328a703f403f544f997a45349ff848728920b5c172808727d2513aa28c6dd0959513ea1a87011146258ca26cf4128974f643ce5449810e511e7c88686a88b02a40815403804e304c1b08bdca7ff32f43ce819f27b24ffc37a890312021b843789435288a004c007940302b1511626e878105ae11bc451903ba12e40ec794cf29185224bc641503ba88240eca21cc1d11763092a20cf89191540ee81d875519f22a9483093c2a86b15242c885e4a7ff32f43ce819f27b21a1c2c584d127fd40666ce8e08997b32f480c83b7286a4fb4191943b287f134c455543d8c7a) (ReplayFast.packedGroup 6 0x44c40d386ef1156148c31083671a56120c1e090ed096211624afcfd50943030ca61936f0bfe181435881050a061a945b981a70ede1d8437889010dea4d7c3d988d10096527423784a1094e00444af549d91560d7c0d39267293a1202a38d49f28e22372a61cb73018604143b787610b2e46dca06d4691fa9122e241848b19b232dc25782dd0585501618f83211b392dce061940d16e52bbe5779404a97b44fc89854ad9f723162a4fca9f275f2f6c78c8bd8a28b0d5c1a883a101b13bfe0bf818106ad2dce08280c30b2e1a4ca5e86a50a0617fc3578b73275e530c77f949f0a46451277fc5030ede1374a5691310c3a436428894291586532c77f88b5216e2e643258c7e9dff1e04a6588b51932325c85b8c7f21823bfc78c54cb982e329c64f8be1188a322465694c7153d52b669794aca93f0214a4f54c9873e519aa61d4070bfe1d842568f330c3d2dce06194bd0bfe1ac408285030ec250cc5b994c30c3a39eaa63cfb11bc9261e2178986a98b0b9448253af818604143b094bd286617fc35885030f56530c9d74b7388fa2dcaa61c24511563d6434854bd820a1dbc3b080c31c5a412429f94bca5a70c6c96954c183d601faa5fc31b06ad52f62cb91b7275d52ee49f8cd8a96332146548937185552be6298c4b126e306aa55c3fd18555236a46927ba4f632a44968c2aa91b30b465789331955350e1d0946696e75234a4b88aa820b030c5b98105034e19fc3278d431986528e2e080129a872dcc06181050cfe193c0d394ab26de3f5c6a1859709ba1e0428494af22621abc35281a70d261bd4a5154af8f6e4d7aa55c5971c4e4cb400c8977002504166a18105226152a68c294a89faf0a1c00887491fad52a60d1819f00fa0c9c057410581862dcc9fd94a909ea4dbc35786050d4a15242a8854d1a86165c8fe869309ba1e04a55810508e211bca58885f0022528e748800f2462528c50b4105a6de1abc35294af15ae1ef408282e511fe120481388d10332067c09c83c50d2241343ef8f2500f904169b786af0d621a9434984472202241448788c7020a068c0cf807d015e3a8c45487e904ea4604849904f080652e654f920507a104160e6848102824fd4327807f020a22a434180aea96f413403e54b388060ff45e454af8d261e0423f847d2962217c3448e91001e3ca4a5754b1a00644044828e91001e243ca57c01b0ea2285aa54c43f2952389aa55cb731a86215468e935ea143428481e8c2aa84b302c6d68c22a7f7165ca554d4396e6030c2cb91fd27f6069c33f86ef0c9e004c787850d1a8614229fdc0c30b2e47f49fd854d0c394fee2cb850f0bfe18725b9d3fb226252c4a5781a701864fec5b986af0bfe1a942cb91fd0dde188478794b3284a4fb2a5ac42f06a552cea5786ef034e030c2cb91fd16e617fca5886211e1e0b94352943527f64dbc3db94a5252a22ac1b38482a9634fec7ea416b85ca05aaa57d3fb01862dcc2ff859723fa4512a56c48312ca37b2a55d1d10a1252a600b948aa94f529c64389231859529e48b8915184152964ad920ea93f021c24554999ede1a429fdc0c316e61abc2ff86a50b2e1a4c26e878127f6069c48089030dea50d4a4c949f0026003c74880112462142450b87b72947006c4958750a93f234416b847d08de228ca4f8017003213d426988ab065a52861dc87c2a93f13743c085090f7a46049f98f2911ba1f245518a0d19c61d546058bf11846323c51a8bb6a93b22aca4e8f250156526aa4ec07f020e0c7ca4dc139078952663789499004e3e92a4cc47d15ad4fee06193fb281b005c268948aa7f72dcca1980c326de1abc2ff86050d621a942cb85090aa214fc30e940d291a4ebc3db87bd2932251448285bb27f5526624081cd062e516ca4b88ab0e963b140f281e903be040c1618d3f0879525e192832701011f269f987c8a9233b14a45548da8663e44007948b876e1a42a19c085033e3e44348540d81862dcc358808701063e449fdc6911dce056289dcc91195e1d446544b738186165c21f89111c4e4cb428780170a9a0edc5b986a90d22069c456913b239e1c040438487091625446a851cf8c4222ac1b38d2b09062544876513b915a3f5265ecf991e8d2dce06185970a1e389c21f84dd197a473c0d38b732276004a5b9c7811faa1edc3de940d27da22d42348bb916e6322a8e7c0c30b2e10fc4888e270a1e153465e91458c3a44c265ec017076e1a44456c6f10dea185473d47c99bc625c446e91e8876f05d40cf815881870edc06188ad0f921d849fa8cbd09fa45349fd91cf28fe0204a1b87ab10d245129fdd1cf12061fa41f188aaa39f1a2c1f28ad4997b1f2465e91cf0f623f528e7d3fb034e22b406187c90ec24fd465e944b239e1704a199436a7f732f406187c90ec21dbc7bd86870ad646dc7ea4cbd8f921d8445680c3197a240c8a2c7e907c62b5265ec8ad08ee030c1db8f7b19f600e401e8d591cf52b1621283568f932b148a2914d115a522c9fd947f01860edc3e4854d09ea32f4a468b0e997b51fc6ce47c9a29a47448e785c1197a1f22562d14d115a522c9fd847715894fee9fd88aca91722b406183b71ef633ec3438039007a47442a68623161e522ca46c8b71515522e1db80c3115a33ec7bd803d0072153431193e188ee39ea8a2c8ad01860edc21f93e125ee1a1c8a291cf1206)))) (q (q (q (ReplayFast.packedGroup 6 0x367c196555fa8d22422aaed55b10aa030c7e5935eaab72144061955b0f393fee0b98ffaaab71d84455952f015a1bc456b832515d547165f391c517e5249e4938e90aaa355449af462d82fa18b2aaccc9b117a2fe2aabcc5d0d2e311aaaacf912a4e1bd448555539eb222aaaa8c6f10d0e4aeca25554f985211245fb5547aa8e2fa2aa6c86712195046a088bb6aa971d24aa4c0a30071551e2248c1aaa8b1b84a2855438d2e31faaa0c7e705be1fb2a9fc7eb010e0a4aa9ec86121351e160078784aa2b546c03f47859d2201e40088a170036200c3c243bd958204f41de81cca0ab1a1c2b8860929264154a8a553b98222a7c5ed553990c20a0c3f4553782a601f20c4c327031154d64018792aa671d54a98ccc50f2554be48695270d0d54b61078350aa571b7430e5529860612faa85d1fd1d25528ea51879d2a161822a93c5bb1f2154961598356aa47528c3ce86090dee4f62a90cbff08aa2f8aa8fc40307ad547631080a31b39546e3a493870fd154663a482870fd9544e0a481532a2601aaa8bc6872a161a3aa8ac68b2926218c0529513a20201f2a88d3d906ad543e45b8c62aa1b0dbc1b68039045e3c3aa85c1a127b154263e2839f299209541b9485190a23f52a83c6ef0de618844328f0f22ea367296ac1411d464b5409e541d992a329c659941d198a3de2a82c54d0a921cd2a81c8b917f51d6660590330eb154063468737032a5182a7fcc0b089e308aa7ed1d10a12165c34354fb982a113c61654f98d5e389aa7bc307114553be0078158a9531a9471354a38d0e524c7adc0851f212146428854d0a7e3a4ea6c935e90a34744284859728d21a1a250d42511c23de46bf43db9eb62f4a1ecc3d91092210c64b43d999322144650410b9da23062082c6d10d21030e08280c3294650cc26984d12912521a061c4a1020a030c2cb94f107b6042c3b0876f0f6646dc9b783d92951042e1ed80c30b2e1284a78810509ba1e048fe850d0a121a9435886050d5e4dbc2a885490f7a0a2474994a90e92042c33f9448a7ff11d4239945282171fac17293ff0b82042c0404e93888e11e4233847b200607347eb800f24623c3c748807722b2006c50b8ac110061d54749910e87b7030c2cb84a129e204141ed87610ede1ecc8db936f07b2521a7b2d3a329de18821ecc47908ce0c5c1ec88aa87b7030c2cb84a129e24124082869309ba1e048fe850d0a121a94357936f0f7a4fcc7b2847708ce0f6c8c085611e522374a71caa3154a338c5398755191a323c8338c8a9ecb4fb423994e322610f6e23c8467062e0f6ca748f65115553a618e94e887b70f64455874b050a500416186f507b61a42a78c7ab0f6e1422250c4a1020a528ca1984d309a25224a789406a9eb0b7416b82c2a9e3134c7125489a9e25222a79c69102ea1b3aa51c4d309a21fb49fa8cc307ce1a440d394a2a9e311e437a8012a913522434854e785121fb2a40c7af0f761422250c4a1020a5204a7354ef8dde3c3aa76c4892867069ca1954e78186165c08284a12092501c19194e729d71d8445554e788e647f4a7384aca9d30ca410d54e7a9c612240d181a70c45538e23a861d0dde5386008945c8943030c25086af0d4a4124082847708ce11eca7094e30f5e25a456b94e58de2536468f8904925324a46438caf126a30b2a71c10508ee030c82484a108f653843b0850300961a9423386b1039a18142cb876f158a0f1c0a08ad70de222ac695861ea9c3030c08290490b2e47f423b94d915ad400e37a885f200524a64948c2b125e3212494c92712523082a6cc6f10c392b1618e8ac4894312847ea54a9a7ea0a243f487ed0ae221a2a4fc1a31e1d2dce5fa87f517ed1286061810509164f821f1c84116ed0f661f183d90585122e37884a0820b030c2cb81050ec21dbc24593f516e65364a4f91b70c0a4dbc9f693f5295222ac7eb94dfa2420c9c5118e5ca9b300644568977034e004aa6bc67f0fce170443450498bfe4122a4fcb731fa9429601b826896e7122c082876127ea1dbc06185970d26535c5b988ad293e1eac3d987b1236e012c35286b10c0a17fc357936f11565364a6e90a508e23f5ca6150a5888e1204813843d062e0664161813904ea4b444879093214a52e48c050a5a14a2f8aa5cd4b32971537695c848129b725146f454d9888e11fc2368f53292e0c9419391a123c23a44a598f29148e006c50590b925f62382a6bc67f12061f9aa6acc13153e2f72a69c35106b20c8406c54c3865a3d646d3800ea93f2dcc9af52b991564134190807c96e7122c082876127ea030c45588ad094217fc9b7861f034602ac7eb8038915b005c2b9948a894338b482492b8891704143b787610186165c5b984a1099e13dc27e88ad293e122c89851cf92a23362245c7ab0032005c0d386d10d261bbc36e88ab0026530c59191cf0916198c7a9846929965346a6894d31906248461054d3923e248c61454d1991232b449b8c2ea99f2f0c5f091b31745532ea6688b5189e2e6463f94cb17ad53366448c5917c230bc7608ba2a9871ecc02587ab0d2651e4367942902fe05ec0c094c3065a2b0c45a8ef308d2504c6278b9918fe532e7608c24a9873d4c1ac83b50905527e4568fd4a93b1aac03548ad894222b45b9495f986631746318c6123e23192250cb73018604143b094c30a0618142ff84a112be) (ReplayFast.packedGroup 6 0x4dbc3f19533181640cc6048c0d18223e545e38bff1b7e33142e35533887a50b4acb8aa319c627ccad49533191e2ef4614909f17b556a66458bb9184a427c5eb55338f0256a4a9993f322d232345db8c2307c62f52a99d53d2a320c5c118821b058654cc8d08327142e282c84f8a46aa6722ac1b687e1118e241a3f1c67f0fc6243410d95270fbe07744554b058f7a1534ad89049130e1374a5186090162545ca998c0b175240cc6068c11178e2ffc6df840d07122c12a99d42d2a6632646458bb9184a56b45eb5533aa66323c5de8c2917b6485e0fc9217213d54cea1687812b72424cacc88032a6557166628754ab7356e40538325142e36845058a472b870ddc81055b991561f7c3a489072a92231c95955b18f6e53c44a091eb23a2019c90c89070dee1bd442e94eea09341248e885090f86019c2cb93fd077249dca8b8352a09314fc2a694d90f7a412430291571cf556a63a89599917a2fc28abc31b0746519c872c8ab03be3952824c5490a7e1534a51860920064134066954900fe01f45158daf117a44da082c48b1366030c3b0876f0a0a22ac082894521ca41248ab538ba7e224ac63f892b283541264a29049119656e493b8ffb0d1d455e4a280c312121bc46a88e7aa1cb37a41da842f0c060d62082c48b13661d8445587b10f661eac3b780c3130e1e04ad4843d22ae1a4c82486b126de56543f193c3020a56648c04105ab2a434cad89595285a04148498a9f1552260c87295c3273543969c5832d015a1a4437b86f5001e54e4872538baa3243969c595c1117e43945d8410586b60c941938189167e291c5878f590ba618c408291a88fc719fc486952710c21f8ca0ac3170585455e24589b30ec21eac3d988ab0186261ca1695a90f6213743c09157118a19bc32a88cb2b72242448392770d1e45ec37a8143029a51147278da106e6079c9f887ed212e5054ae0d3c32b82570e612844917e557069c584492b7b22ec60e5157ab2a1824058915718022ea460a8c09181a30445e38c0517fe14642e98631081a56f28abc0a722ae2a841929180a2af455c86955bf917631928abd4b3014e02c4a169157177230945158bd707120c9419a8bf313e228345a155b9918a232c48489072aaa1bdc37a88612b06003c008832ca2af52cc05895b12b7e424c7d49157175a2eac28c85d30c6240b4adc5157a2ae30645f285190ba618c41bd95b8a2af22f41c48be7066a14642e9863122ad56fe05380b106b646841928b3f1416291c58785190ba618c4adec3892b73455c19a55b198fe56841928327153556a67a98f25063e2ab69448aac9367030c245898709ba1e04aa88e270a1a142c21f891100ce01a42a687b70f7a5364ad489451bd2242448389b30dee4a4c25f84c30782072aad4c9872b6256a4ad7d5af181640cc6048c031ade3012ad7d42d2b5e313462b875118a556bead7942d2b72324c5e08c6917be56ee0fc8d6eab73565c5518a3d1b92317cadbc75118c956bea1695af190535be3148d6eab63261cabc95a92b62313462b8c4f18a656d65d78c1b179a56ce4018b4cab6350b4acf95af0d2e357e6498bc1185a2f7c0fc8d5f213d56be6438c7d176a2f4c61095ad87124082ad4d3fd00ce49dc03488ab2a2e0d5c0ef834ea3d34fcca1695432b3e56a434b8bc1185a32948f482f71082378cad5ca7f10e556a66438c7d176a308468b83fd05ee2df2aa8c48b0ec21dbc3d891b71c5a512c0339277115550f685d8c01182a30246068c0318225544602542d9e5250b285dd0bb186650f462355a7ab4622ecad2d543189d568eaab8c68ab4322f45f7559f99561a5c6415543aa863272acec35706a20eec06c52778d1e45ec7ac4987928649da245c48b1fa9214647094b3182e2f1c3e98bfe8917261c82488510186122c281959bab2a4d7aaccc325064e2a82acbc8e1296630245e38a4117fd5656a6c8fcb0b7e148aaafd4b32abe2f1aac9cd7f212d122e245935eab230c7c1908a989aff238446e8d7f0fea30446d68c28ab1f1b74343558da24222aaac5c31b219a2d52ac4c36d023a0dd2ac3cc01089e3062334c66925dd56166528c8126363142ac1c0591e1e0dcaac0c5bd0a4555fe3fa8872aafb1b7495d538fa71e32a2abdc0a9007152ae5128a86a71f4e3c60994ab195d449e8938c16aaf330546048697180555de606844f184955d60d2819d0d191c1638287e8a60b15c4982557385fe0b0a9c3d3872981367e01c803b1b3d55c618d839f06a1558e0b98f58a9831fa472794c110d1261e4c38fd4aaa7306c616931b184155367278372930f21443b080c3130e23d475a95632a9a55b40b99552aadf22ec602556d8d161a3c37a8f90aac751a466b898711ea1a2c0b98f6f2ac64aec9af4a1d917e3182457c8af18fd0f3e1e78985143955ae5c78baf218e306a745cc4b17a63a2c5ca5569984a3d545dc42cb87ae0f4c165827eaacf2ec46328f55183955960a4806aaaa3174c28c931b1aca14ca4c3c9870dee1a2c428819d010a554428195638a4635649af554d8dee444604180852a99261eaa889870dc21a2c9ec911126bd5586007814d2a7201aaaafc40d17fd55768aa88b3226d261eaae95512ab6214428185050ec2030c455955f12d251a44c351c597ce2fbc5f585d32389261e66b868b121a4f640568e4f10c21f1c0088f0f130e)) (q (ReplayFast.packedGroup 6 0xaf49788d5f12194bc62c594f10ae24a6c3a49386a4eb030c245932124ea0434abe83dd8186122c99094810186122c99085b91eba0f744555275821a3c5c24587ab0f6e474434783e10fd62154a60410d9e2e122c11480c31fa653dc47a955b19f61a2c6bc8a47007201fc03e8037010200f4550814f05120fac08683230c4a21a44c3928712122a6c55e9275118a231c97880d7145a1824acfd33d160d556e061848b1fa6556cabec6f125022b6aaadc0c309163f4c3429480a66b4cd43f646858d0a0fb4195929aa9ef030c2458fd31e2e53044a08855120d530678b87ab09161edc8e89481a5ee4a6a156c2ad0dc2340a990c7650d0a0c127aec8a90d0a3d727e9c3291fa50f7619583dd00fe4c8278bd40d1e2d0c161948304a5031bdc195815725b251fa78bd4f70916030c67d86870d1635e42c5857105123c5ca40957d0512055467d8d11057a4a04a60874925354a060aa928115193c5eaad94f701861f0478b8fd4aab7122ca7b8d79051233ec061955b2afb0fac1948aeaaab753dc2458d1115a9542664a8ca72b9232caa7ccc9d22d2322aa7bd55b1fa952a642e894929ed3f6e6518caf2b923242786c6870d16162c0a7806a9d7f0cac4554e93927244c26b2cc991226327a65cd0bb19723594ac24e7d8fea3c347f94b0584aa0b9a4d9ce7d18d12586acf8c52922310347f946699942309c7aa8bba860b0a441f942298916030c18e89110452165c302936f084a3f6c56242299222122c18e82292afa0c142a686030caa232c8e8835511564bdc8bd81df00fe02049e643059222182406692ef091608a4abe831d01860c148e8850929fa486433486ef0a4653e404586208cd308a424589112afa030c304830529fa47448988609019a0c74aca86f529f239ea182c0d52afa0c7427f842500d60fac455828505121d2a114c48b122208a42a68603060a4744a7e92f70cd20c743e28961040a2baa4b0c7c5149619ec3788fd48cd32444114854d0916180c18291d125ee030c334865121ca542456b43058ede14145624229922218240668aeb0916244406192ef0c120354066957d060a162c34384ff008a1f148bd89b312c208a2182c31d060926ce18e957d0f7e13fc182caeb084a4dcc0354229863a0814008828b04520c141f5834b04d1244624580c31222165c7138e2d084a371c0ab8b049223122c18e89110a9a53ac28549118916030c4d992f7140e13743c095b90a1a142c48880671d261edc3de94a92b9a4a6ca6c8ebeab9b1d94ae683f50836573e9f9942d2b561d5467c8de3154a29fca138bc1193a32ac6528c2d10823eb2ae6c31d07d6076cace55cb8d2e3142ad5d42d27e6322c6498c8f176e308c6468a9310820bdc3e495aa9d7f2c1c50b801b15422a6c58788030c523afc98d4e939d263f52ae4d05f198a25d2749d5b912223a4aae1c1550dc61a32adcc48b2afb0c74a755575a12e39f445d89bb9932313c64b95431375541e45d8b0ea9f336bc1d195752a1952a64c3958f226151ae653946b10820bdc7da484390862fda82ac7e72a8221a2582c76f063a14042128ac507d6371c0a78863228a0a1455649b3863a162c21f84250ede0fac6e38ac502ae218c14482850e45122e061848b020a518458294f911de23d446288c7129a253c4a889b31c9247f428685092376528c3de951702fa41542dc806b27da541c8298701220206240d292b29367122c582946129f223bc46288f51f32162c4d99517237526ce582946129f2122c47a84391f32162c21b88ef118e0414061850b0f7a4fb493b89b2a1cb55d40814b05891655f4a308105018652a43db94f123a2019c2cb90e529be2c12a3ecd5127d92c163049131160a1bbc291862128fa035cac5c0f727d941460439050a1cb1edc8e894f100ce165c93b87b92b16256c1da88d10c0643941aa558b8b2e01a403391d127fa562c30188cb207d562e93b925f0c1203348988b050de61bbc291862102020e8ca8354a9a952122cabe9461020a562c8e8850900ce01a42cb95b10caa1a1c347917b20a6419438080152a7e3b9aad8d5170c11562e082848b0186153429f958b22624fb495d83a92a0d562e24587bd0a9a0414a54942928c22594ac595b9158622d44688c0d1932322c5dc95c317ad562e08294a909161534ac55551a3a2545aa54c48b2afa199ca3094a9020a56c48e885090b22554489855c7aa924acaadccc95182e32cc64f8cad2b672f0c5f095b3185d56c6245957d0cce14fc082952b226155f6a308105091613743c0850b0f6e55f4a149351158622d464c8c8b189e550c3a8557da8c2142c082957d22614d46a148c95196632b462c935119114cde1da831b1367489499b89b2ab5b2fdc5d390b917c9562e4b28ded27d9554636e9500aa67545c3ce8f91010a4f62a6fc6552261518624581050ec255449f688ab064a537aa07c5e7010a16cca304efdaa824c1477e4b05a81e187a4d9d58b22611f8e1d193ec820b041424589391e9223bc47885971c4e2c8c15e8761236d0416061848b13660414582854d0a7e1f8ca6c90499ed60ea473d4d5f8fbe22aa582d1d10a1253f4033859724321bdc37a951720ca53bc3048ee710c2231448347e3820a030c24589b32b62412426e87810f7a1f8c6af8c148fc7122c3de80c313660414ad89049087a261c26e8b050d26) (ReplayFast.packedGroup 6 0x29344688f6b2b2623f45518aa505ce338c53982750eaa422c61c8c7d1d9e323a75cd2470646280c19588a929ce3ae427a8aac9d7313743c0850900260a041f78e0987ea4fcc84b94412b8a239256dc10d26de030c34094eb09fa122c501832b15b537e64a88df890a3130c46384bc883b043434080c309fa4dbc2458a03248e0cac70442ff85fe3544261823305660b9a1eed40d021a1a0433f85970d26030c26e87810f561edc3dc94f123fa4a54287804b002e00642ff86b10c0a4dbc35786a520f244c43798f65213222acaa083dd083a455c7b3810124ce3ae220ec32d158650741b188d112b6214455188b519c653e21eece2505020c74a74918107de10749ef83f523ee2384ae483dd15462eec0fc91eea0f32504a0148afa96222bc49a8931926230a241ac2db1069343e2148d0ea0cb4d7ca6c8fd4959348fc5514a0386520a141f9410d821a005c26884d31592280c343503ba57644c27fdd51117bd32e633792ee959323d4347917b11560f7c4ff4a03a32e043426884d3043e4a0400c8017018613743c094c12396261cab686f70de2545c83289ff00ca05bc5018ac909ea1ef410c8b131cf652fc9f995ab0eaa298c4fc95af2af247a4ad48baf179a2d3460d4b13928a130c9498906959355b483280670de2261c26e87810a1e548c46288cb1ff640ea501c6f50dee004c162956d002e41940b7815f00ce050c4c384d12a2e1bc4269801909ba1dbc27b84fd0f6653ac84b8a031ea64cdc7948781287a42ec84b87b32826100c65c83af08b22314483883f1d162a8c5528a9d147a3cbc4c295852aa627f4a8f844d04ee434c3fa887116ee2b2458991a717693a2ea3d93e9190132e685d9097287a504c2018cb927d22a8c5528aa9147a3cbc4c18e8b2aa64bccab5933d20f14fa66bf8ff312c14cde4a283a91ff5280e3c0832d28ae3ca4a3793c314065704aa751cba982465c08684d109a6087c94084cf0032005c06184dd0f0256e4043808323964fa4a1487012b9a53dc2a687bd0c424d449c393ed01ee57446f6896506360ea499b806501b23952ae8cac3116a30342018bd6a9ef143c03392770f8653dc9f655cd89ba13dca515457876a10bca2b54a3a8f250a456188b5216e31fc627863d1375472e268801709fa13d4a5191caab97234473983ad0201528e27e8667294556e689895898dde1bcc009557d8de655ce32a8f64a39713743c0868f2a2e41944e391caaab71b7c3718012aa1331f44958c8ea9830434a6086f12a1154466218c571782324c64384931741542626995059c4a39eaa7bc3ad1d65538e1f5832327d9530608684d3290d529e5f7869717d150aeae58c80a8134fcc5588aaf19c625c43aa8c93191e32345ea891118454e2e1f582d3097d4dce7128fa2883b4e0420e806aa32f0434268937325021edc3d580172716143c0339196a717030c086928127161954462913128071bd437b890710ba004a9c5d281021a1344269821f26e61eaca514ffb9ff641929bdd4a7196632244978c2ea6e7043426884d3250238948bd93ed0dea5204009534787be53a416153218c5a4d1a982c62b0c5e2e32940c10d09a25034343504993fe5442805c42911e93c5e47a84f926f520d616a82c28b6710941f5441d850255ca1eecbd517be57245ec42358b661704451422991722fd210fd17b260a5504009410d8186122c78b810d121e23bc10f8cfb0d0e3c342c594f1121250a4114950528063e448e88329050a021c3b794088453122c2c594f101862bbc94d841d1fa5087e2458f17021a243c477822901860f7487892f70d1e45ec0a7821f130e1bd437889071c9e2b6c194801129d60a2ca4083eb285a22ac0ef82350a9a35449c591808d0b2fbc45e8c7e846b20d4285421f821a243c477942b09163c5c114810d121e23bc1ee90f125ee1a14194868f029e45ec06187ab0f6e1ee4a78850b00d2164410f904907d611149b980870b821b7c11a88a303ca12cc1b6900aa0930a2c0f480111c4a1b7c805d18120b6245477cc8b518fd1a165508a8b122a4fa454d43dd8186122c990810d121e3c5c1ee89872502241c54d8aa110aa24ac00d43dd8186122c990810d1e2e08a477c83dd0d0a4bdc5508a8b1226006a77cc90f0f561edca7891d10a16164497b8aa11516245c48a8abd1536199c8059202821b3c5c2458229018613743c0810d1df20fd48248cfb0d0e1a2ca018f0d1a2215842c58f9107c210a415e94f1010e5024a7e843f27e615343de8609046a442c0f295892302538ca1354098ec21ecc11a50499df2043478b848b018643c497b868f07be41244778939118a231c4a788ab203207941b693eca5e347dc64a504989163be408690f10d1e0f7c0a7917b25ee3c5c11480c325e2502437a86f1002253ac45581df03ca5204a60850d0a1601a42a690490889530641a854d0c12442cac48e7a906b14243e18069088a386418183bf106952064a08d66a813122c77c810d21e21a3c1ef83f509ba1e04a759387aa122b0c45a8c972b92322a11ace2504694dce4ad90ab01ae18247a09408a5e343c497b93870de22b6a77cc10d0916030c77c94031e1a0ca49b94ef9a1e24bdc8bd92f10dea1bc456d83291df200429c3d0f129014bc6878948106520fac93ac1e91155043678b848b0186043493a8cfb0d0e1a2c6bc8d1102aa))) (q (q (ReplayFast.packedGroup 6 0x40ec0c090998b1a1b3a28dc51b0101154e39d85530e7141e60079154a0d70c8c94e506590b244e27f6d3f51fd940ee353949ca03b189407a867c9ecb09143124eb980263c3c9344d7f8ae2215c3f34ceb8d4a181a33dc6070c1a034c33d4cbd863a00540ab8cfb019a1534356821515892c864cd886a9627491c9b74ae78ada020256dc56d0025280e034901c90d70f74312454d8d221634212850f9b8e0fc416e829489171a440ab8285050200f4290810487bb1d0c3a28038846b0ed472a410d946a3d0c7bb41058026055434840c3846a030c245810519d621aa082c10507ba04342cb850f0a9a47f4832448b820a0f7411a80c3091621ac4c38ec890d708d4082810d0b2e0f7481d850e891704141ee810d0b2e47f411a80c31d92122c7ea46df985610345ee43dd846a030c36f886b19d6043443583dd28c208d426786b509a21a447b78625226121ae36f83dd28c213440828235021a165c061886b130e53ca41ac835046121ae0868597046a04141ee946109a2133c36f913113be53ca428cf9922891f2683591268eb3484c03546df87ba518426784d1046a3f5494c935e87bb041411a810d0b2e030c1ee86df0f62261c484944b127253ca36fc7611c4a1436013955889174d7c1f4cdc50e5653621eec761290d041611a810d0b2e1a4c06184dd0f021ac4302936f0d5e0f74286890923d6243448788c7128a122c8fe93a307d2041400b84d10d22050c0ac80850106219c672827505660ac41ac90970eb21b7c45d95b68dbf32646128bd7181a103436f92cc8eb32f5460594250dbf4814a8f43e987ba08d40868597091647f49d1850d018624244a288c723d61a949b786050d6217fc36f855109ea1ef43ac815702aa07340a0944507d20dbc73d43e9a9d20ca41ef83e900fe50523acca03248e1c7e191832b25124a7236fd2952a09122e28680c307ba04342ff87b109fa53acaca848b064639ea2d9c20f06a914361ee8235021a165c286876109fa521c245450da3fa512220ecac5063a0ac42d943dd9faa04342ff85972a163f5408685ff0186140c27e959a85ff00f401c8622846b0bfc378810d0b2e503411a841d07ba243c3408693018613743c082ff130e1bd437b89070eb24cb4287850d0a9a1ef400b801900261b7c4308b231bf2002447888d11a1e52bc1fa8cbd06ee0ebc590871f1d7224dc5c5925117911d6617f80c3021a0f74a0689870b2e08d420e87b30dbe37e4869942f126e510a38fcc5d17a649445ca471b990224dc61346df8d9e50b4032817b03022c4a17fc10d0b2e503411a841d07ba030c36f871b265a143c28687bd05fd1c6ea0683dd021a165c11a841d0dbe030c3b0876f0f660bfc8db46dfa85237e4a6842ff8032243c33f86a90e361aac36f871f2ab62bbc03590550d920bfa20ec7ab0f6e143a11ac3dd121e503408685970bfe181435786a5046a1bc4379937b285253c400b9343213108d608686a50d5e4dbc35885ff281a0f7448786810b2e030c11a88d1083a50b456d8e19077e420c3e184f5091641e49c082af09851076a0194f0846b043435286af26de0f74487940d0cfe165c061937b28521074828830d0f6e4a5411a94350e0252940cd886b098614fe15987ec87bb503408686810cfe1b442cb8693018613743c083dd0eb21b7437886ef0de61f246bf854d0aa214fc3d887bd0c424cb42868f0f20aa005c00c885115ce1ad46fc88ab24ce3d9418d93ec9ecb0cb477993e529992b9e367935100ca05fc0c0938727da57441d1903e90a321446878b2290a31a4c3c086cf02f606045738f6505a621426bfc7c90eb21bbc37886dd281a0f74086867f0da2165c34984dd0a1e1d843d990550096528c35a8df924ce4fb47a98ef329951f263ac86f10dba043434080c30bfe4dbc3e484f50916491c501832b20311f2608686af26de1ac42ff940d0eb21bcc37886dd07ba19fc2cb80c309ba1f248fe8509252a55f431080172a8235fa845cbbd1956323c6088bdb173a07e41c78d70a0f34e041f74d7f8f021f0c17e95cb118e25949c383f5097a562c84147c9821a4dbc377940d0d02030ca7584fd0c26122cabe8a03065601fa3acc3dd281a043436885970d26030c26e87812262261c3e48b230d5e37e449c800911e2241c1fa8429056620fc0828ce5002e00642698cbd1afe143c2a687bd11a242b41bb8ef10eb22c866318c6518be2ec46308bcf0fe62c823acceb91e6217dc51f8a4319f227e43ac88bb2b513cc65d78c51189a306c0de8bcc9d732ef46298c8f190656ec5ed4d7f8f6242ec3c087b31aea42fc45d90b718fe42c46274d7598ca311c62e8c331762307476885d305ee3cc452847c9a2621bdc37a80c3281a261c1ee810d0d0219fc2cb869309ba1e043e486cf00ca05fc0bd81811d724cb4287850d0f7a004c58995412b564fcc3aa8a6119f235d45528f652b5e40fc6bf83bb18ae3bc42fb4f65ab564fcc3aa8cf9154a0fb418e83232b9e46049d7840d1ef2309a75cc10d0b2e030ca069131130e1f2437b86f507ba19fc26e87610ede1ec48db90bb00265504aba4e0998be22fc5f847c987ba44c456d810d26de18142ff940d0dee1bd406189870d0219fc2cb869309ba1e0475c8105002e006426984f5002622ac3e1953d05fa1f241dc820f1c120d623e4d3f30da20cb43e483ad045a) (ReplayFast.packedGroup 6 0x2d045808781071a436c3e28c41173e08e433d8ca31fb625d42748aa3153a2aa467189851306296c1e983d10fee0a7413c827b26ce07f233dc6f121b62e7c23f847d20f2223c0618447110a225c6428c2b18264e1c33d85711b524dbc50687eb27b20ac43fb94c917b958a62b891d914061a1a9b3c9cd26cd45b61fe8971133e41841e887f122d9585e23e9078a70f087ca7b868b2a2622669ec860c8cf7223c0618855182632bc61583fd12e227c44cf8dad0d26087c9c396170dee24047d295af153219ec5df909f29622f7233dc897111e030ca7b87bb0cf610f444c56178d16050cb0b8962a70f1bc47e5868b088e4e1ab11c3232c45589e6238c5d261631a2b11c47727664d2aa4fc0110026285a2d4c47723d50a9e378949f2c4500967bc905f12ea1fe452d80250b0a0fd40b682a707d639d413a8a290f9e16a43e84b138d022c4a2a6ca030a9950aea158ca4a93f582c2a1929323d62174a4f4eb5a9de004c75d487d920a21f475a562595b615dab11c6f12c164a4c8f5885d2c363ae2b10c6e11b8a582cb0d94e52526217432c8eb8ac3f11f4483561d88fe3a42b0dc6f10346067cb0a8690aaf31284abc8a9328561fe48308c1b26163082b0cc1bb0039585e22391eaac2b150c7b241c58dc21aac0e2873aa75b11e4717807e960b52cc46f489980fe226403580cb0c19226644c93ad05062c129d6c2832759584eb0886f50bc9381603380691c09584642a8904843f1d1c2b9821eac1f34ec1ed4f6382ae3d8c588519780ca465ab06c341208d582e37889049c0b3814035560988e21bdc485560798d2568c60e8dad1809581607880389c0b15ac7025603984236b4604537192024dc4348560181a233828e0c84d10de4704664402d816e00b2a8bc6af11e623bc2138f990b32163c4f6d5170c19278695889e113d957fe9b08699005957f66b190e0abf72bdc35a898911e557e63ab802d0ea957d630495f50c0d57de8b98608abeb45cc3ce55f38d16150c05489feabe30a2458855ef9646239c18484beabdb055c04055eb8cda181aaf4c2bd057209a2af3c823009a0bf498487ed2bcb16ec43455d1876210c43598b23041e0c24ae892d306a20c7c11b82e105b612fc47382c28fbb053c3ee8a76a9a70ec421886af16461ad410794d2abc715942b38528abc317a42ab42f38636436417990cd0dde1bcc02e5187a30e45baaefcb2f22a90e660ab832b073156ee988936e90a75764069944510a64dba326d5bb26dd0ece33083cb076613d4a0243b38796576432683b2abbb21943c8929aabb705dc0bc83529f9b3f34a025165914645943f555d78dde1bccaeb55d98cda4bba429d311018509f6429827c850b0a1410493aca1331a440bf9098abaf56bc3d48a8b051e2c42aeac32907e155d6448957519d94cc616e83ec9f1b0a041f5470b8d5e33cc99888ef19da3e340b9870aa8c329b4a3055d3802648c2ae8c3b1041e09a2ae7cec51d7d5736591867f0d0210a414494e711520fc2ae5c3f728c6126c0dc8146ab8f050ca31408f8126023c38c4791864a1e42ae0c6a50ca2181aa82c32308c24e04a8255b9845a016222ed5b908b90e66063839890171a6c40588dcab77108c107831d06a156e6406840511bd56de0408576ab5f1d246bf95af00210e5e00c8747072d56be42c951aab57302454f8bd2ab37080c14382c2ab27281454f8a46ab171d1c2b98b2eab0b30346d68c24aafb30046d68c18aaeb05e439d50ef960e1a5c54d50b1865642c4877800e94ef0c7453b806aaab7055c19590b11b520fccaa9c6f3051e003a717c749065238baaa7c7651fa615ac9c0553d865642c28aad36f1af1205e3a3857322a900be017824c8b3b205c2b585df09fe1ab42ce5159801e4562a91cf9911e911768ef845caa0b0fb41f5814f2a09044e0708112aa230e7418d851f0a3a1ccc432950c966f1d1c59b550b8b0e1d52a82c28900d553e65918d78a9ef15ac2ce4fab85e23eaa675c66519d53b6e3c084dd1db6030a6f7c2b11bdd53ce0dc8718a673378c4b89338a9e30654a75c16f039153a6306866d22e546d635291b4a99b07e452d513994de25c47bc91391a45532e07e851d0079530603493c0a97f2bec5da54b1819a1832a57d4af042a2c8c74654af857a206c3a0820d1f3215ac8f346498c9218daa52cc3b193228ec63f54a3994232048618870a93b22e45fb54618ac21f32a2bc7410ae647a47bd94498d2205d47a24af387fa2bcaa22c66d197d50f60778038a86b0c6c3bc83550e861d14ae3529f8eda207494f541d819e0d622a1c6250a86187a67fc9f112e21e4c69d87f119fd1926313861d21b2187c12286490d0e1a443558f6ea82b4d0c9b791cca81b3c94515519781aa465a0c5c1910315500e20183d08317062c08b53e986363d4c3a187450ec6571c2f953e58ed6030a532ca6506694e1e0a18962a6a329bc3e65343a6de1a2a99bc47b151b11e40078a8ca53b4a74a3491eaa5e7053c2224a8d88f211ec5464ae795ce335294ec4770a194a4e37a90f2a50310a4591521388ea11cc008520586520fcc173815500212c461958b10a3df281c10a8b22a3d315cc26d87e70b7e41528e5c2e310d1465e9b7860c8a9b0c740ab854d19f5455628e84daa28b1a2c343814f0ace01aa89cc6930ac21a1a858c15719f6491c1f6869126de)) (q (ReplayFast.packedGroup 6 0x3cfe45489051e7e24322cfc59f223b3d4c286459f89ba1f043df8fd50e921d1c482896926be2a647ea859f13ca4474286566d995e324464d80291952200c34988dd1546338c6df8a9d130a13743df8fd517ba07ccb378ceb18aa13949af859f2cc241e4162966d1faa3f2c2a188ab06ce1432b38c2ef109a2df2b37c0291faa4b5c286566d8f962d0458087490e8e243454c8447013a500c00389e3241959ae59188e7042a1de2af9cc0d1822303c420966aa9eb1a1c34595f3260e0c6ca7a566b98222ea472f8bfeacd311249cd56158f6a3f5434382450d165854a6c8f6f0cfa04a4093817304d21db447a56338b7615daa7ac8f51b4a1db40b88356a89b32040dd8b9a852f084ca64426780321d0c7a342579faa52ec7e5966104ae1a2c34393d92c2a099c7b780a90f5a022c033817307ba4c1c2bb88f51156091400c876d29b20cb4094835884af3f54b308fcb29761acc35a82570f8e150c7b7869104ce1eb433042679f96598c07e836715b6342c01c4257920a23ac47386b316463f2ca5d93e50f6a08443bc944d29ea22a43a2963316420a5ca1f826704ae18641b856678d5e225a4f0d2910d5224f434385bb1d2e2422113c5a104f227841135665a5521982983c5431ede02a403393070a3a15dab28cc6110823192b0ccc0917fe2f8c60296191711513659189051f96598447396509e6f1a2c2a196611ede57cc7c588f48f5b0214a2646618a861eb43308f370201598e23e890cacc3586c7e5565f810a005c2b681590d215976746868b2cb70af40b9806a8aa71aa42a9929110be2184b10868d0faa03a2a74d4e90c0d596695c87df2a3127962a19659058f03ec7874187892e1264163818713c9596640b80390a8552662888b369c0322a43ef94991c01595e5f78be9178a43845c35655927e2412a85c5852a15594e8c3964f121a335c23e847f00ba3c3c6bb5651a9ea1202b27cb2311d6083cab8564d98520fdc5ed564b8d5e1a2c36d8f7b0d0e05242b58af72a2559269fe8576ac8f21043fa8b7717fd39964b8899f28e239944fe56458b7e16ec26d8080ac8702140418866ac8316ec74b563f92963702b1ec94b229158de7a287d50d5658daa8cc6912a3254dab1dc72b1bcd402642f9008ac7340ec8b18686ac6f0524346563594de25c4a159470a55316fc954542b8d262584ad2942b0d0e1fd4a5a563181523cdc348858d0d154a8e7ea93e5112e1ab49b786b10f6a24244b496312c6622ac7ac8691048a15dcb0a94d9002e4a8ab19c7431d0615dc94c5631a1b60e9402281cb2bd212f2b17cf7b2893280ca24562d8e82205c2a188ab1e1e067407d80390d2207743ea8778ac57512440f90f72c3b0ac46725405902e194c2a188ab0c1640bca028f0f01ea02ac06b501da03a3ae450186870d160674b0a501d9faa3ae4b0d94490a464074aca54498ae63deca248396ac27564c9b793430c1a1a1c2b58862ab27084487b556190824f940148fd50f0224147e58969095e1294b0d889908de1ac49b78211052e1fc43af8871115629fc7ac8a6f0d2252d62b09066a953147ca6c549391521d8c1a85359aa36558403f53198022003c87795929e271d040438571165e1fbc78982928c933f2c324961b08de150c75c4b2f8ae22cba96bd2d712190a5e87b8779052e0b0a973d28312114a7648482e52c394a0e172961b0a86347c9548f0e85672bfc1598440a1f7478403b8a7920c1400646e88e11f2a200c1fe8c289d771a2c0ce854294f3003c0089283142d29261d894b49363326464595a526b1223e2b58a788f5f1ab435886530f5b150ca6c8f6f0a3a3aea36dd493112d1926237961b1e1d167e28f900089db166c34340299faa4a747ea94691faa13b47ea829d004e3f5428686db004e00a44478d7f1946167c04386491faa25246158caf182631544a38c850f5a310431e87af177e2de45a08b0123d6111c4d88bdd26324d7a4d8c6971b5a2aa44c18a9d130a2a8c4f98a3d280644f41c490fb21fe4b9c13c827b09c519267ea8649127724ec3854649804e3f54324850d0db71b6c8f5847f20f11b6e23e91ea8c933f549498fd510b6167c0438085004e32bc01493e50f5a1ebc5df894712924d7c6158c851826310447c86111f96111c44c84810d260d6c32490db173e06ec1ca8b5f0082283c50989b714a6046408b87130362027c36d80eb13622922907c47b2a7a01f2702c829104e053c9a14d7f8e8235fa382c74110aa204c70296130fd2546c382920f29520a4ab14c68b0e7658860ca816f29dd577e0b98440a70f16343485367a2be100c8f053199faa586c2408eb91ea64fa43a283a10cfa50fa44cc68b0c1a067c9ec489791321a2a14bc745052d1f163a093f50b531fa405a877880533f54a3480291faa16a428640259bc625c453780248cf715c4aef428588460a12014cfd5005213b649d829c87a324ecb0840299faa00a44a4829d854e4d7a0b1c403263100a67ea8029128e58849af4029804e304c6578c2b07fa324464d8b7916822c047ea8781190a4d7c28686f1054e47ac4478885088e11fc23e9079053a3154b14869716de328cabc8fdb0ff24d3c5518a9d09ca13b46208ce3147a26143dd85f907a62efc050816300510a760138fd50a1a4d7c37891eb08fe11f483c859f088e0a9c6428c13195e30ac1fe8c9116f2) (q (ReplayFast.packedGroup 6 0x6bc3d589d119b1380689f8b5499b3154c3db8b7d916a507a53ac8b5192927460d785530f6e24d24cbc017020124d689889338cb6379c498c61d0f8f091432447bf8c2244c23ddc6a70aca1a1a2a9c1af1282241442e9293054e242473d829d88fe5252113c8bb130106be7ea81af121e0a7411383d107f21aa42a987bf103623ba1fcc3d107f232a46428937185659542cf885f1e7d0fe61e88933126259542cf886110be11c4008800f00260fe454d429d835e243c7ea82270f760a744f087c70f81223e3578eca8f7706bc4878fd5111e1eec3da935e926724cc49a8c82926324c4610488f844e06bc4878fd5053a27843df87c799b222ba3dac905111e2422150c82f0d6623ba14ec1af121e0a747ea4227804e089a12bd6432c11089e0d7890f1faa0a7465781af1faa49ec681963f0a1906be7ea8029004e06bc1138ca919364f94651825705421ed4620935f0f8e570464285d32ac2590c95488671d2e393c16c92a28f8f32a46518caf0fea326c42094650f8e24146e2888fa5523a5a3e3cc13129630ac8308aa514e61f342b08661ab1e1924b1d42a18052009c65482271946095c65787f5035e326c7ea87c705424d7c95485432c624d74324856120ce29cc552911d0801192634392970d210a860138029044e095c7ea8781271e4d7c7e5846d0a19095e11381af27ca00a47ea89e10542095cb21966726be4aa44338e971c9e0b7c16c89092c2a2c8c47588e704220b0a150c027035e3f54a5d8c2b0052089c4f08c8527ca326c6098ca90f8e2efc12b96432cce31549af92e72552150cb18935d05422f74b3594f485430bdc1fb88bd17f203dc5cf92011655095e01481af044e095c9af4227835e4f940138c9b1faa1d04113881b20121de4a5782a1164e22f467287e917f2218483c818911550a863a0881b0ef2564c1038b2323ce15acb2e4227835e00a47ea82a1044e1f1c9af886110be4f94b164227844e3f5401382a110be218483c8471035e4d7c7ea93e52c261ed4914901c854306bc1138fd526be3c4c3244227835e4f940138fd5044e217c430907905423dec345868702a605242b58a9900d6082c87b42a19faa009c113885f10c241e49af802700523f54b0d890912d21cac6f380ff2ab1089e0138c2b195e06bc3a08c1300523f541138f7b19ae1a2c34382a5028615ac5fc81bf0fe24a42113c1af004e00a49af87411faa2414b3089692076207c597953920f106be0138c9b00523f543c087c1054206bc11382a11faa2954286459f927e24220d7c027005206bc7ea885f10c241e43df935f0a86123e07f850c8543009c7ea80290b3e1e046548c130f8208e4615888f13c232146488ca30fe606bcb21883f19361efc5a08b010cc21a2c34386db02864f642b085bb18aa419c4338a7114ea29bc1628ce313e6265c53f875710e621c40f682a1091e2f74a64930726bd123ea31844d091e43f48d346618052167c3c080271952304c3e082391856223c59186610f02009c0148ca918261f0411c8c2b0b3e223c35a86b31faa27840d796430f7e2f744e8966526bd27463c0802919521f0411c888f0d5e31543498c850f7e2dbc9af854301c203dc5cf95fd136a3ab22cfc59f004e06bc7ea886110be41e401487bf13a2461c8268a7d1646239cb2c80c3102e4d7a53ecf7b2a6e1a2a4e8c027185606bc7ea886110be41e42cf8bdd26be06bc01487bf004e304c7ea92831d76150c07a93a10d5e03fc5cf8c8518aa2fe422491a48b3f009c0d78fd510c2217c83c8c2b192200a43df87c1182632a4657880320c22a8c286847f121225a47ea886110be41e423f8c9119c63b6cb1c80651c0222ac9af8817031106be01380290f823f543c0859f035e595464d8227995e12346488ca919461fcc4208c13047244e453f887305d2089c349868b0d0e15846918a7114e6338c5528dbf08023fcc0f683b107ea0d649ec8471032a12f2113cca91946210464887f310e621c4657913b1e3215fc5518aa519c629cc6df90671a4a0a8411349798bf200b605f802c835f3f54014802718261e0465487c10472167c615888f0f7e06bc79b935e8cc310dc10795710a1907f651789d103f906be0138fd50f0200a46548c130f8208e42cf8c2b111e1efc35986b512f206bc9af96610cc125e60138781005232a460987c10472167c615888f0d6a324465187f319361efc7ea965f12f24d7c7e585431e661eb24bccb2310823b143a58905121a0edc0f481df11ce23ac34882c30ac20ba4833887314da29f2447cc9119461fcc64d884116f22d045808caf20c20ff45be8aa3154a3f6c73e967105ea338c7978a7304f636fc43890670afe16849588a2f13a2015c4bc81fd089a05141b0459f9faa167cb2a80271faa3f8466b888ea523544c9ac9078911f14340d7c1af111d3f862cf8b231046009c7ea8fe1165e54e483c81af0a193f862cf8b231046440435a80271faa592c62a80290f7e1f043a3890d1532111c2868c2b252232146099653035e598c5ee9079039a46942b88b9f0d220eac07793d91fc13cfe237847120f1167e01380291faa167c66b82a50a1906fe1fe9061089206fa152d2d7054a223eb0b890c8b3f009c6488029195232bc4018c130f82326c7ea87810d26237489d8aa319c636fc0f6966d0b3e0ec479f888f1fc610bc2b9959106a1) (ReplayFast.packedGroup 6 0x2adc3de85530f02465c2d9943500fa2a84040807f003600ec53d8a9b006e225c53c892b0ba61a4c9b78f15041e57a441f952d06b22434454860129b912f60d783b90f7a154c25e94c1a3a253f4061868709f220f43029310897b06bc3de87c70772465ca1a84bd0b6752c419080cd0b664dbaa1acb372cbe149a697c7631a5e2adc73d5225921224143d68e96a1cb00f404095e09a5f1d8c9f64cd987b2210465343458aa61f0c1a280c309fe13d441e82c1057e3bb425ed04d25350d162a981af0f8619aca22860b019a181c9b793d1209a4a6c3a39047115a15cc8f48341068a1a4415d88d11f9212f44b24763846a06bc1d1831b1a5e4f943d991970ebe53049b7806b24b252c430388c50cde1d8c2208351041a4acc01c856721c91d8e18d83a329824dbc303866f296249648cb806b0ec608343bc858f19b11d8e18d83a325665704081475f8ec61d7ca1a4d2f863606bc1d182350aa634bc55b88ab2c2a20cc76280c3232e585c3a581e503be34fc912946708fe034c0815617863622acb2f84d90c2a19246d7549192122414b209490ac2b0c6c82689d1208e1ef4a7e929f118a182c0669549007634fa94fc909120a3a8442f949e9a5f0c6c1d1929f1066030c9e88d2f0cd64e7ca2286070c1637b475186ad12ca4f7495995c1020654449d155c18636020c2358231244934be94f883301864f4469787c2a7a31a9433386069a5f44c432a92591bda1ab49b78965041e34ba94fc31b074641344e890470f7a53f494d94b1019a4dbc1079466846b4f440d782350f62154cae0929f1cf6584e0d78931118a1ed294fd5c1035e08d43d8929f126639ea94fc2350e8257049e881af0f624a7c498962f1156198c32392b91a56356294fd5c11cf51f160d78905118e1d040d787b127ca24144868f13118a1f14293929f166e0c8418f807f29b957060d782350f664f4e1d193e89a2f50b4adf8d171176318a68bc8410fea345c6008bad15e6306268bc7f51f8647c468b8c08a7a34fb40d791312b8208d43d987b10aa60e8c18d913f1c02026c10a92b301fa543489f831b074625ec32d943f27a64f441a9560981364acaae0c2352b2748049f654578e8224c4a2b92b91156198c3238d2b0c49564618f809aa4031d047a94235a4022adc11a8ac29c030e8c7004235a4022adc11a8a74956f06bc2a98ab70f7a55e649888c512121ed4482961b1d3a0b9475c4ab7835e154c3e1865f0a8618747e686490a3e147473588ab128a231c9f787492c922ada9f7d5491ca908d69008553035e4adc11a87bd27de54344bd8aef2506558645a8cacaa1b22d4a3c53ef846a480424193ec93cb13ac6224483835e41343de831b11561d1c94d899b01fa09142918d3f0d22021412a93d9299108d690093ed0aa608cc0d787c30cbe18742a18781116a03fca8893ee84671f0c0d7865f0c3a147428f8fcd0a864aec4e8904d115619244f282332a921f7c3f2823509060b9c18c9389856e0ae41ab5201a402154ca868833018644c4396c1af130e250c48296431d2e347c3dd85b50b764e241dc88d129221eb421781c500d61a1c184872d098d524618d88ab29221a1a9c4c7c305f219c49c45537916a4fbaa86d201035e44c44c38943120a218442f949f1cf553d64969060a93f11fc7278f0f1a7d4a0e40188b518b231149418c2ea84715ac3538686a7432ebc5798c1aa71f19c43925201a82e55bc9008553035e4e3c3de93a12a1230e46478c4d191a47c463e53a1835e4e3c3de855325454e3e7c48553035e44c490093f30f024c2ca1695791546338c3ab81ed1cf644ee1d1831b28ce0d4405883f5271e4e8468b913b1762318c60e965115e5345e5da8c211a2e2bca9d0cc51175e306c4208af2a71f31946298b1d19054c2e75d8e7aa403154c0d792010f7a4c1e9518f88a5ab003ca4f52a391764a5e6328c5d1866311c948c8031e054a0ea118e30a4f737fc6e4522990be4782900ce7b13a206ba89dc6970c5240045518ce3147a36fc6ad85f89d7725146e04d5b83da02c4a334553835e1edc2a98d531d7644ec0d787ab0aa6354c64f87b90f6e356c89889331262198ca104d5b835e1edc2a98d53126a356a79bc5f71bfe56126adc553035e1ee43d587b724023cdc6ad5201835e354c898513b8aa606bc6a987b71d7606bc2a98d530f6e24d40d787ab0aa6354c45a8c950f6e311462c84eb1966305c3dc8bc30f02322434b913b17c2100c0fc84931d9a35bc5d1837b18d644fc5fe513b835e154c6a988b518b232cc64486970f56305c3db8c45227630bc900937b154636b2900cc5919121a5c31e90e9192944ee0d785531aa61edc3d587b91e6e44c26adc9311196356a88ec0d3077619bc96a50fd9762307419b8bcea03b19d48564fe183b200ea799c8b717611cce18d87332a19356e82689d11e660914348868702ea280c68c84410432356c8f349319262187a4e8c3a313a13cde1da904d13a23ccc12286910d0e05d45018d1904320e5c8f3803d014a17ca799d04d1d921894a3a8b370c921a2caa4856b14061b3c0c0903e93a3413418d915711564acc3a395488aa727442a981af0f6e3aee89887c79a5a1f1c9d14cd9a15e34bc356868d21ca05640cf8dae93a327442a981af0f561edc3c08cd9191631fc64f8c97189e30ec64e89150ff213acae2930a99b3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x322c4018233035e30343c087c31772120c4a18671120a37a441f8af31849120e1138c4f04662adc6308c9d0aa632646458803035e1e0463f95a5125618a446e8aa319c628f42fc80b10906325c52d81ed1cf60e8c6a18b548907274473d4233844e313c1198bd70906154c1138c9d1aca06bc4bd8c8b0f6224cc7cd497b844e32746068553193206bc3c088030f262a8c67187af0f7a398c61d47af9932200c3c98aa30db7338c36d4483844e303464e823317ae100c2a98d65189e32640d795a5153e2a8c6718a3d13e6120c64587b3177244c48d98753a7da44fc5cc448398fe1e04401848317ae1b6e7728bb88467154c1138c9d1aca327c6068c99035e1e041198c9707b21fd436d87530f662ee457987ae8ea706bc1138c0d0aa6326464f8c9d1aca08cc64b83d90db6313c3c08c8b0ea61ef461d84eb2b920ff43d7cc2512f63e6a3a9c1af044e30342a98c99193e32746b28233192e0f6436d87f50f021f0c5dc8af3271e309236dcc9d0fea313c3c08c7f2b4a1d4c78a8aa32182174c6718c8b1876296c45c88b70f7a07b45f98e0118c108ce11993ec89071ef461d84eb0c7a4c6a119c2271f36154c90084830465089e2a981af0db61ec43d79579044e39ea11ac9451212241444c846f08e2217c35880112985089e0d786db0aa61ec43d79579212e06bc36d93e5044e4f442a987af1d7650b43d887b3046a1e0468b9319280a30445d49647181d50163c09579263256fc85c93a191762ec285cc403035e4f44abc90b9088e242446286070c161a4c0589597154627cc19a8389288542e67328a0d2172510a98ccbdb1e12334a68bc7412c5622ac1928327031246845058a05148e225c1c4869326de35c40f690f6844f154c0d786db0f621ebcabc87b3046a345c1138e7aa5770dec1c78b86844f505c75d8943120a20fc3c095bf044e334c45d8fcf976230741218c629e273f3c9d04cd3978e2e945ec8cd31791089e4a18905130e11fc172885f044d345e2a981af0db61ec43d795791cf6154c0d786db0f621ebcabc8d17282d1c463888b2a9a2f154c0d787af1d7650b436d87b12af21ecc11a8781117631946028bcf1762311c62e8c1d1a2e4cf495d8f13172148a648489051d4211fc9144f13835e23143d983af1e26218447f885f1e7203ccac14f13835e0ebc3d987b100962434789847d08fe3c3c0079364a5773aec48489051d42111c23f885f00ee42e430a92fb26311ebe0d786db27ca08d489887af157f1954b258d2c8f5f4fb489881af0db61ec42a989330ec722d4a3c87412c5e563236dc2350aa606bc3b186db0c22195469693a32cb2584cabc8e6b0f7a4aec1c6851d121e2514303860b0f5e5524849936f01621d248c09405209e54e43f8823b157e40b45d55659835e1d8c36d8d2d0caa08d4b2c92bb2c9559660d787630f8e1b6ab25c60b0146222c9fdd13f27d91b6ea0b8e7b0aa608d49fd9131035e3aecb2545498d4a33ac2a492a11b02065436d53fba82e3e24b2c8e7a9cdb1034482890d118a598434993fb259a182c7368aa2acc3453436d5659acc2200c0d78763226259642a982350f023aeca1688bb180a30cc62e8b050ba62a8c5528ce31e5e3b6c6f2887118c620fc482890d118a11f423f860b13024f646d356618aa656fab2cc6a527a21b6c8e8917a8ec708d42a981af0ec65964b3095790f7a150c32f861d1cd6243c4a18945230256d6acc9093209e56d44018b051546338c6e788bd174d55e6abc81aeacc339ecb2cc763035e08d42a987811d76584c49a898712862414b2987bd2bba30546498bc117be30b494e8b4d10be4fcab29d41708fe11f47c48fc32b7e55bca5988bb183a2604619892d10be13acae48c62ac2706bcb0985430cbe03f407f861d0a3e14747358f0f05fe231c23e9174ac2706bcb098931118a24247508e9d08fe3ae249ac935282e592e3de95dd9176396e72d8bceab6b50b46088bbd12c22f6c61481f9071235c2941cc532b6a300a49ad307282d1d8e9f695dd035e1d8c3de82350aa61e0449a93f32262196c9048aef15864adc5828aa319c629d4941875518a613ac61f4935926a1d8aaeec553035e1d8c3de950d126b24d4aee564998a6323c61f8961190646c45ed953b09d618f405e8aa3147a17f2b20c68b0d0e0914a3a55dd9ef606bc3de95dd226258fe7bd8687115609143a48625133600e2ad9c37b20414fd645a8ac3195a305cad98c94926b4fd449a93eca0e331946298c8f20e230faa9bc51f0a3a15dc3244935ac7e154c0d795370f7a24d2a9bc7810f8619c4b208d512a6d59064ae9536ac7f154c0d7950d0f7a1d8a9fad3f527d958ee1708236ac5b321c5d08c2d17be53ec8d2553f8e9219243128e830b7e54fa9fac1af0ec61ef42a983ad126a4fd2aeec325064e4a6a9fac693140658b4b1c83972bba4fd43a4929b1336091474185bf23b14fd645593f50312525c75c4f119e222f52b1cc59b107958b6a0b9429116a32b462c8c95188a437c635561b98b231ac78f8ba29a5f31946298f1f1739193e41a864f06e91d8e9f682350aa606bc3c08ac3116a44c46568c59192a2f0c5f0913f1006391c5d14235846a34bc0d787b10f8e1d8c73d55e194de419a825c7452095570610a85f326221de2a6ec07d010201fc75a4aa19ed610bc300835894f306bc82683b92656) (ReplayFast.packedGroup 6 0x8d404a81af127224247be810d230e3a5c2dd86870d6637247cc84830aa655c49124483812a06bc11a8939021a461c7be89091d2e16ec3438dc905f2120c9128ddf87462d526e4c6b316463e6415f88f09acb05cc3454235812a06bc11a87b30f624f9489889311196231476182a11d961ad459188ed057a43dc935877911521d0ca6e93ed159f03f49594ab79d860a847cc462ba7ca18aa428ce430d5232dc68986868f7737e44a88eaf159d12f65f08c451786124c5d14235a7da06bc04a8851035e12f43de87bb10da08d404a9131227e24c431388c51d961a4c2a194d1156e2d0e6118c0b17aa32546268c7d172e2afe22791a4956f21b4a688a75154322d46068a79989e2f5c63f8b99184a55dc8d24a7590da53445f08c4518b230bc6448ba312f713ac2e980bd037627622a1cb230d6a1acc1d68df9196e0c24af784c708d6072a25ec7bb10da06bc04a87c32262150c32f80fd0c92187426a85b7007a0c9445587490979214e33b90ac8f8b254475747bb846a06bc04a87c50f7a1ee46298c8f17b61eec428c94f0d523b2a3ddcc11195a30fc27581af06b602543c08c831f76184449891b1118a02f476586931e9a28fc5218cf913061d544f487ba8f8b08d40d780950f8a303464c8c4f19162ee45eb87b712aa30ec612833787ee0cda3e2c1af22621f143db95608f8b06bc89f8235012a1f0c4a689551d961ad467688f107ea29d484688b5188a2f0c62c8c2f17460e5476647bb8fe237e461447af975a2f2c5a68c18846b08d49f6475f929e1aa472188ef1f32163c2764553877237e44a88dd929a657445918afd02624c4211ac23522620c6c0d787bd012a24c445588c5230e3b2c76286b30d6a2c8c1078850846b08d49f644bd8aee019c3598f6f0d15120e0868df912a20ed46fd84311bb22c8c17c82bf262225ec1a84235a2620c6c0d783a3012a04343e188ab1c02150c32481df09b24fba119cca70fe6377a113cc8911722fba086c94d0f4a2c8c9c64095835e154c1138c0d1932327404a823309064f943d887b327a255e45dc8c7f18c224ac0868bd7046a42e475d8548846b2ee45eb8933181a100c9e88c7f12561d044558cff141a12f45f982351686309225ecebb1a2d043624181af044e02549f293d118fe430464e8553193224ac3d98bb9046630343c084bd192e1fd43158bf30ebe0434612475f928a0ed448488990d5a4dbc10a8aa08c571ecc1d1875f1ea512f6825962b0e825032241c233035e02541138c9d0aa6326460687811916120c4018c7f125612f45eb879315462a9455389f31e5e294c39687bd187655e42e98c6110e218c441f8905121a2514b308c250d2639b47718718897b089c1198ab718c212f42a4c8bf17e512f62a480950aa608cc0d78227181a32742418c7f097a1ef41dc94c1232e16cc18d94912c2e22ac4628a2b03ca32fc3039041008a57a49b745498aa6025411981af044e303464e848318fe12f43de83b92982585453c44bd993224ac64588030f021f0c5dc866b29b630945799061107e2aa4482890d1306231c223939110a62e62119c1af012a089c11993e5097a2afc7cd44bd846606bc113809527ca1ecc64f88b7117231845f9925907460c6c3af86ad27824dba119c553044e32746b28095181a06bc3c08c8b090631fc1198bd70f5e1ef43e38f9a89071a9433393d10a9247440618599068b503ca804233844e32742a98c991916200c6b28c9f012a06bc3c082330f7a12f461d8c9707b2174c89c84328467089c64e8c8b0aa632644018d65193e06bc04a8c0d0f021f0c5dc83450cd60f644198af301863094a2286070c16012434986ad019a3c542e288b71172155c6308bf30a3a4f746ce4095844e32746068553193206bc3c0823309062f5c20187bb27ca1ec43d990b72af22ee46308933012a261c4a18447120a20fc172862b192e1fd43e2462b8e82217c03c96372c7a1de461281ed125a0bdc9d44095989e18ac64e840316da2cd457a8c7f2b4a24ac54f9125154602dc05f8a3d13e602546e4493386f60e245f98ebb18491eee1138c0d193a120c5eb8403046606bc627855319321e0464587bb130e250c48289330f7a30ecabc84eb18c2398c42f8c971cf6572475d892d1849398e4a1890505ca01e423f963d03322fcc612932f06f219d49288b98926708cc0d787bb1286241441f8227193a154c64c8c8b1006120c5eb87810f862ee497387c596ee4c2c61247bb844e322c2418bd7046632746068553193206bc63f95a512562a7c55189f30e5a1ef461d957912663182396cc8b17ae2ee4ad490211d760dec5f94483846606bc1138c9d181a154c64c878109064f943d887b32af22ee43e289871286241441f82e50e5a325c74b87f50f7616d45798c25076a4abc0e2842f00d6524cae093c112f7029c06c472d8e82217c03c85272c6e1cb23e2c227035e120c3d98bb9216e08cc64e855319321e0463f95a51256174c3e28c970fea3c6478a8aa5107e3cbc4828f77128a30923e2c1af044e120c85b8553193231fc2e98c9d1256569411987b12af24f943c092010e821f1441f885f1e2a149c3f8872d966e1de4106940c890706bc11982270aa632646458ab718c2120c3de8c3b1266250c4bd883301861cb24bdd29f1cf524ce6278c9d18fe569449590de8907089c64e85531932)) (q (ReplayFast.packedGroup 6 0x2a8c6718a3d1c1617e40588e691db242b45f38a0306363b9698983529cd322ec73d8c651cd2519a72dc31b214a42e46a2c69114061634989916b0d9d331e461887d285a300c6278c1b18a62e3c1fe880311be2a8c5548ce3130636fcab581ed12660c6cab894c919ea4ff406486cf214924ce60d954712662fa2461c87d285a331c7888ee51a8a230c5cb8c2318fa4cf45ea48c39a8a21f4a168cc71e223b941bb88c318123dc46414d45998e0ebc7eb8e7a918721f4a168cc71e223b9434b9597154628f445e88bb012a230cb2b83ad274a422c3c1875109ba396c32f8d449ee32f4c5ca88031ee13f5e43e942d198e3c4489f83c32b693d7e5ff933d17113c461bb8c0d1932322c5eb8f0b20420f0c5dc4ee5980631346258c1b179a314c9418b15075a0f0c55495471dca2e3a663c87d285a02547af86111db224c43318f0b117a592478888c318fa30246638c209e2301146268c4b18362f349418c3110061e0c58a8aa3154a48dc79781ed1fe22632663cbd3172a52cc401838b198d230e7888c2311862f52788c6971e222a8ca9d92912af93c4634b8ce3147a3c447eb933d173a38c45c64f5f90fa50b404a88d30c4e449464c8c4f1916569463f8c2517ae3d7c99e8c3b0cee2e62892c8bb18be311c62e8c1d179e4a5c94f8d4e90fb1d4c04a89411a3a2424949885d1be63d949858753128224249498d1d10ba02546f98f6510fa4a7473d487d8ea6250448492931a3a217404a8df31eca233c43e83a31cf521f63a9894112124a4c68e885d012a37cc7b288cf10fa39ec1d78f0a9ecb197c75c819f03463d94348487d9cf622ec23f89808ea71d4c43e908d224a4abc8985125a11a46c4a149125182a315c6598c2d29f64c649fa91ed17bd4c661d19502a24b42348d887e327ea0f0c45a912490fb1d4c8d8887d12ca4c4604a88ce90fb1d4c04a887d193a313c6458c991f36234c32f8dff96f630ea43ec753285244c456193ed116a21f495b913f18b232b45f08ba30d2e43846ff9024a6072f6c5fb8b9d2a76100c1be80bd1cdd4a7e33b88d29a8b3b7c2af487d8ea60254469865f2a1a21f4b20831b2c7d21f6826809511a6197c3a98a032c720e5c94d8321115654fc2c686cf085e45aa3a9cd450ea644c4957929f10f94abe1bb95a527f626a294fd1310ea6351456193ed116a44fc1d19124a3db46941e18ba0a367197c045861e8ea71d4c8d8cc7f10fb22d464447539a8a21f489891b1193a313c6128bd7267a1d4a8d8d13110fa351456193ed116a44fc892cc59220b30bc7fc8be090fb351443e90ad226142e64cd835306aa4ff4b2d50b7857a01aa856c09511a6198c32f9641214b0c6c34588ab133617cc1a99157041e577a6a2cd45211b0ea49f64d45812a35124cdc0a502e2036243ec0950d26280c43e890f12b64c4c8988ac327da44fc1709597154628f478588b518b232245d190e117c10b861d188d30cbe0c6c1a9817f01b2005c4cd80fd10ca148c69f82e1010a121a820cc891ff34cf45d14fd798322e2c05e8f4c9e630e3c5d1487d8d26025443e88cf06ee44c44668663135222d456193ed18b230bc6448ba307464cf484649a9a6f6303464e8c9f18fe3094abb8b992b0a4bec5af493387062d7a43ec0951aaa4fb2241c59b0b26229a11ac5290ab106be3ca8bb681bb3fe462c4095835e025406e8f490d5e2314304868b0c0e05c40618af72a65037604a81af046a04dc35480dc826f24e476540dd835e03743d887ab046a55e404a89391d862adc3d994bb27ca24242238f7d0d262c8c47682bd21ee49ac3bc8e97244a22a42dd864925660ebc69793b5026e30346278c7f184a3b8c4d44137917603a66028c4718ba307443e8b9081bb06bc04a82351272120c06e86a91c8603a4160957510a210ec4f081730e3503760d7823501ba1ef43dc9579026e24cc73d4a1d943a2fca772c9830fed395e28c85d31efd24ce0d7809512723b2c0d783ad012a24e4484847f0f723df435989331d2e389c2dd948a92672c8c35a82e510be22b457b8f2d1fae01640078a39057a429209bc1af01ba1ee411a87bd2af2025452a8e7a81bb02540d782351efa24e406e87c325ce04dc73d471b92723df447787d50d1904de09b8235012a06bc7be893901ba1f0c97384831212214c6fc8e970b761a1c3498d2f12661c6c7368ee31cae47b46044ee398fe24dc6124e57ab7a24dc1fb8c7d176a1fcc72b4e6d979224dc5e94d2f977a30445ed8c292c9a0e246974933846a02540d78939121203747be8483026e1f0c4298df91d2e16ec34386b31c4e0edc9738447107e3844736893317ae4e5c6124933812a06bc11a8f7d107e24e424180dd026e1f0c4298df91212111c7088f3125ce39b45dc8bd718fe30945cc8933220939b645d8e6398be2f3c60e8bb1037a318a713cee71c0138469818c529bf3242423f82e5088e48a442f91190c2a1a24918800f00ee443c583801b10fb24dc8d2413781ba1f0c11a8095035e24e44848f7d1bf238446fd8eaf08e23a5c2dd85b50d0e2c8c47682bb026e232c1e080490aae154eb2f8e26826f23442638677039503762418095035e08d47be893912120b943db834307a22554684804b10fa1acc35a85530902409c0cc819f1c02037409b88cb293504de46881370cf1380600b96330d21154e23f8eb48907) (ReplayFast.packedGroup 6 0x25644c38d531a3a4a4c42e829d0902067c0b1409ba12e018404a8acd189e569463f8c2518c224bc3148f372b0a13745518aa7147a294c2fc80b1013630ec3a98c991da2174c36986d70e3206ec5cc80ef0776570473d831b1ea60d4c9e38741088205cc77240ef98fe30944978c610c5256145538a530e3206ec5cc8aa3147a17e40588aa913062a744c28aa51e5e3cdc26e8c0d16da2cd45eb913d1cf60ebc07787730e421fc424884952972572c16689c081df22a43a18745145603bc1b780af088e571a3a9c09b226202547eb8e7a81372b34ad28c7f184a24bcac28aa9130644c46308061012a1d4c64c900101361522800cc7f184a24bc6068f0b237225ac1e1966917e52b3656691309b2b02f41c592511b2a08ea566c09500c22b3473d8fd7285a3f0c8188741200140c6a169001117622acb178325064e2c3a800c8bb12bd3f5e6f98941214e19e27b8d44b1eab550478dc0b50fd939f61e188ce959b2b348984d459a8a1a2a705c3bb23712b36ab7875300c2025473d809b1f8625ac56687412c5e22ac8d08325064e2a6c523933d14592b3677894b3285a58d47458a4d15462a9451e89f314e650ac7058bdb17a62b3458b8bc9170a2f3c5ec8f09037617e473e827904ee1c6438980bb0dae469a705d4b31c1622ec5c8409b87460c6c8dc809b217248047724b259bf22412570cae10e8258bc4558325064e2c1a570cbcd18360e2c62581bb07fa314c5928ae1285a3144b1a8e8b0fea210473e827904ee28345268aa5047643fc53980b92856469c38c47219ae21c8478d95969e231eb44864e69a096025472d8ee5217222a41908f5900ce01940ba88391cd21a1a772c68b0d22280c2c686cf262620e40bf835311520c84734c7230ee5396e0429643121a067ca19868b0d22280c2c688390aee38a63a187729c1749247268c1c9a1b0f0c8dc49b18e8258bc95c4753812a37cc33b89411212347442d885d012a1d4c66386890c2a11fc88c923100ee443c007959e8ea7250448480611a3a216c42e8d530902067c0b182679282242404a88cf1a3a216c6a9819f28661a2c348858d0aee1d0c455833f0eed058e34586910b1a15dc700826680c3058c030875312c22b0a3a9d09700c3058c04a87530cb62584030895d211a2352030c1630ea625844ef865b0c3e26c403092f092c3196c30f896113bd26c660692b712c3250c73540618ea6058c32d8061012a258464c8c4f184a200c49683fd20c22a8c4f9887d12864fb489f8b991c9a384c5eb49618ea6058c32d8061012a26c44a193ed12c2234a4d8c75302c6196c04a88cc8ea7058c3a9895d012a355473d4753a8824f0ca3780610ea626c464c8c251876200c496879909d6571483049b18ea601840b18e7b1e4226c40309131012a331c0b189872ca62412663c3a3119d1d4e0b1867100c202543a98c99184a3184401892d07fa237c55189f3117e2fcc4d888d51bda0eb4ad4475382c619c473d87531363250c8984961875a0e8c9fa475380c2025446a8ded075a5772030c163012a1d4c03083a9031a39ea461cc61260a2f5c5dc8b99001630ea030c16312b20254030887d8cb62332317c197039101860b1875310fa256404a8e7b07460eb41d78061181630145e38ba9171218bc00592cb180101863a98e7b274a0ebc1d683a302c621f4a5988c3191631845eb8bb9173218bc0058f2718761374338806091873e240b18959012a23343a98e7b074652cc1d6816310fa1c0c45d90fd1c5121f64ac8095119a313c32d8fc28ea7058c04a8959119d1cb61bc837d1715058e3a988c31d7646043a988c31d7621f44d88377076a0efc1e0904f0e5a5424a3b892b100631fc5e9816317dd1cb68278cc70e5a2584ad28a930d2e529c4018bd302c7058c5da472da09e4c0c8128aa313e61cb445e9030998f31345e68c5320422eba4d8c7531186251498848c390fa230c64e8c57136229ac5ef83a322ed29ae6558c2d190e3054a168a6b17420ebc8c04a6b87ee0ddc0dd91a5017a112419a8bfb13e20eb45068f55178126c64618c2d0ea621f4a16809511a6189c5358ba113624bd472d8bfa94d732743319416936330545ef83f7192632746558783190e315c04a91a5017a06ec1c5844708920cd44868bfb13ea27dc4f8883f14d637745068ead0232127c070803f05d20bdc1b78373178222a49de8327044208b476496451b421dfca4c8866918721f44618cc707460eec4d88d0d2b3126c6a168c0d18fe30944d88b9917e636ce55489831ead34364618cc70746568443e942d1186331c1d18d0d24fa025473d8ec91dbe44246d98c011f2a3c0a6d9c69707760e8c8008aa9130636cc5bd8b8d17ce3d5c60c4db398520ff46d94cc7918621f404a88d3198e322c70586630cee4c1a705ca93285a50945548983154628f463e8c23189a302c4698627172e3d5c5f8831b217239a42fc4cc7812a234c43e942d198e312c6048c7f1906308440190611546338c71888bb1c51331e04a88d310fa50b466386630cee382c34b92a31932318486f8c3a9c170254469866328dd331e461809511a6189c43e942d198e1a5c7058c0d193230944d88b9910060ff40dd8aa71552294c4c187191eae174c5f98c3b06363b6485c8c61163a39a634580b114063b92705ccc70d2e230c04a88d30c4e21f4a1688bd2002))) (q (q (ReplayFast.packedGroup 6 0x12f464a4a95981e3004535c7f317012786030894d13c21aa472188ef1aca33b24f0c061129a02544d888810e363b2a06ec94d1d86209406e88ef0e862c8c15e82b91c3e2a5445349b181d244c238dc6b30d6a2c8c67688f1057216d645390050bc9154e07493ec826f30744918c5c81d3018404a8939119e29ac0749187076a0e8c91240e994d601847be893912120b9404a8b6314aa429c23f80e9164a217c3548e43001e27fc38d40e980c224e44848f7d16c611fc68f8095119e4e941d690a714aa233453589b1088e278474b86790b6a156426e85531d8604dc1fa86931a5e03a45d08c0318122ffc5e38b8921c224dc8cc901297432e8445d8ee2974324e44668627119e0ddc48484471742334c5e98b8517922e949c890e7141d334e92888bb1731154e7be85bb0d0e1ad42a94ba19efa24e44848e970b76111c6258c1b179a2e3c3fb8a0d133e46fca314b6380c2025449c88cd14d626c473d4acd9cda2f6a074c0e9179d29ae0308f7d12722424172834325260a7403081e3868639ea06ec2a1104a364a04dcbe9178a2fbc8958b8680c3026c030809501ba196c469861f03c60d8c07e83dd115528ae45a8c4f184a2f5c64c8b99192e02f47f741e3813603744b093ec81bb026c06e81e307524fb4323c095128a23343a989b083c7037404d8061012a078c93e86471192187c30e8a2b1dbe24c432491091f9a147c56a8f909457037432381e3074625049f649c19b5a4bec5b147218e421922323c1e301360254466864713621f8c06e49b1920a1ed44848e9d10c23d92323c09503c603741d1809b119a1d4c9f641e381ba026c0f18647138226c446489309383315c5358bde936326c404d8095119a198c48c49b18136018404a88cd0cc6191c0f189050f6a37e44e046478c8e025404d88cd0cc61d4c9bd89338972246460a962d18ad246657084b88ea72414484929310ba3d920f1c0dd0136018404a865f119a187c30e890f0a3e14743a989650c921c843a088ab06c602ac17f81dd03c61ddc3ba85410fe2207c3ea890d088e4b0c136918121261d8cad28c992b0a4bec9cd4763a06a2c145548983117a56b2390d6311f2215dc1ee87208ea7026c32f8095119a191e4a080dd01364abc9f6913f116a12e65668c5881bb191c561809b00c20254467875312b61d8c323901528f20f6406e890f11a6198c02289192b4a31fc64c8c9718761fd42e98f150f4e22e45dc84b917e5246632380610136405404a88cf0ea6256ca8687638136018404a88cf0ea6256c32380dd202a4804b1796411c5a515a25cc2132ae212e413947538c8e2b0c32391b10c8e246404a80610136234c3319015008a233c48780dd0c8e52b434b8763184a327cabb8b99135256141fe81bb072a2aa45dc89830ea51d8e45a80950136234c33188cf121e037432394ad0d2e30bc5d18dad1552260c7ab8bfd063642e46a247538936084c7f8464781ba026c030809511a6198c4678945128239a43a09201136258bc4558d2b0c8e356206ec0950ea64c7c561809b00c20254467875312b64c7c80a876328f2243c469866301ba24cc77c47638136018404a88cf0ea6256c98f90150e8258bc4558d2903ba2e84196876314552e8605680ab1b5249a2499c697282651c45518aa5147a3cbc870904281bb02540308753263e026c467895b121e40546018c4f18962f34618840312661d04b1788ab1a520774583832701b924ce6298c51298e51ea3a9c09b012a233c48788d30cc61d4c4998acd174258b460a4ba1959a2b8645a8f0a959b30bc5f09041196524ce3a9809b00c20254467890f11a6198c80a80450c4e25044998c15193a321c6168bdf19562e8462183f7234a02f40dd85d30f1a3934223844913ea27dc4868bfb1e5e377441f92a919a621e46fa8e5b05d22f0472782709267026c0308095119e25043a9890f11a6198c80a8f0b1266334cb1a8a7f159a30246088c0f23e23002566d4131e1652cc7458aa315c227cc5664cd380c2025404d88d30e8258bc8c488ab064a3684a4b807f1ec92b86a098ae120864cf460c91f1184d2b86614933d173924ce04d8061012a233c4a08753121e234c33190152c821a4c4e0893328263d7c6044933a966565c5518aa5155227cc797898307b624cc566cc211c9a2e524e0c0950e8258bc4558d2903ba0cb405680ab1b52148c6ac49339bae1cb419a80bd20851d4e6278fbd18ae300c04d8061012a234c3318b8f1896313c467890f0c4e40544a08ae12c8224cc3498a0d12e2565a390c58f0ee512be10692a48137026c04a8e7b1aaa251489844919876174c8d44267895e09c204dc09b212d03be33a82cc8137018404d80ef226202544c38943120a331c172849104ce1202077c0ef2261125633a930081df510c04d894300c2025446780ef09220eb44668671130e2414172847f1c4219d41bb883f0e4212546328bcf1302217c7e74721920a20fc5e38c112452303c1218ba8892b11fc48282e5012a52cc24a874110be462488c8615221e1a24583801b125a365224ad4b3107e3a5c2da85bb092a1c843a986931a5e3c7c66947538e7653ac3464721970a2e745cd8243170512567898c52892302544a188cd0ce2261c48282e5244a12043a096370ee61dd4a258f1a81df026c03080ef22610b361e188d482c71cb41c18b8481df) (ReplayFast.packedGroup 6 0x303461283f7189e31fc1978f0b173232741c581bb1c9a24e44f89035141a55a21efc5ad07be44c437a86f7128a39ec45d83a908da35444c089071c9e0b641b68373098a0c9c09190449d3311bc74c50e5917e44da856c3c10cee4b22851d249174535d645f8bfc960f11bc85c4935801e004c58343df8b5a1b4419791311cf622ec37a86f7180a311c62e8c1d13020fdc23e90b918ca24dc85183af126a24e4856890710a6429c75090431d8620fc7278c330f02318c5d88d7506da174c17b869307be21e4477868f14fe1fc42b095e0926b0ebc62e8c1d18ca24dc62395a32c0e2a9c5298ed1186619dc4b5893511a5428e62e8c1d18ca24dc6238b9107164cf40dd8e4d18d227c449c90a2a1732504858c85d120d42b649c898118ba317c45e8beb1d42214c6318c33214b21045354a7b801e004c0088a7aa14740d450695669737443c7508b9aa09f0e2c5c3504387863f12583c011160d41064208c50a06b0eb4802867911a140c660d83f7175e55ac6f5909ea00b1ef49674137826e31aa800cc3307ee43f27f8c3f71c9a427c5c140dd929a1eac06e88cc9cfb25343dc8e7c9fdf1edc33b8df29faf16542f44fcd983624bc62545ad80c24d7a2d1c5ad0b4621da7dec0bf0d3217e27b8ccaf1a5e32421dec047077925b607f896c8a871aa42a14e37865e52e2155c64b055512d64a784b4959f00545674911925a2442719c6f328b9059e0d3816691db23b47f449219242467266cc86d19b1372e1938dca8c7700d431d497f864e45824abc74f1c651a564ab897f1c6e32da2c0c38b0d29117648a845c812302448834093812616023c2c0130f093d9637895d68e0b049438247dd8fba01aa7afc15721610ef633683bc9caf18f472b4f3799ca54622a1c9510a853c7e01b90e49e37340ca324ee588f65222765c381267d2aae3c48aaa855724dc15544b58cce12d238dc6a90e352b3e1938ace9d5b1abca7447338f0659c21cec39d0e6539b6231938a8a1f0c7428741678106059a22cd1b908b123b647693b89cd301a49aa47098d321c22289c7950a25384618e92449bf30b94a4f441d80d210726dec6052a65002e322800a9b2b19047564d7f8de24a625b7c70316dd07164a581c49ad71ac4b0042f387420bca6b2c86127592d8e376963c950b1944a954a79a8fe33ea456c8ad1ef529d618f91da8c770b049d544b1896218ea3e4c3cd0f91058e246816293c31b744b049d98d5e181a1c2c32f070926c61ce8dbc90231b9c4084851863e4f1a2bdc57b25610f7e1ef95628ebf23e472e468d89a22a1201ac2c1006910fe40d912e85c31e44115847d0401097e36b81b30e2504964098d7e81d30284165406180c203a4170809513c21a3409288511362097c9f6918706362744b27963e84bf197c30f88d30c9249f476e843f0abd049604a806113c20b8434689b101d21f14a688125126234bc31386631686097c5d0875f181a300c6048bff17122f1c60088490ba606ec05e84eb170227643f886930d0e1a2c47a941915291d7e12f809500c22784170868d13620494498866301d21f14a688a79116a097a132d587186e30645e591a51719097e074809500c22784170868d1362049469787c529a224c43318b430c4e316460b8c89195a29d45b18693224e3dec890963e824b1a343e2865f0c3e187446988cd0c92147476e856b0ebe10fc88493a5024a0f14045826504be1a2c59188eb11ce566c16182ff0fca02ac455475f8e82206c8db88ab01560d8c0ee832c8d1b1f144a786a90ebe390c4778e4915ee05cc0bc88cd0d1a1cec33885710bcd34be3a0881b0ee63dc43ba4ba19aca3042428c741103652bc3ba42e181d20b849fd89b08e4322d42c1cc8b189e154e63f8c99192e29ac61d42e185c20184428894f12a2243c07489e1012a154c4d8868b0d0e1c842b08a9501c23dbc054817307ba23d44558f530fe20d8c46986271542316464f8ba3194e30bc6448cad17c2419c2c18eac952b187c85186248aa70b842a989b10d161a1c4cd872107460c6c8ab94671156081426c874a8e4346ccb20455385c20184428895113c226c434586871dce154c0328f6f02b2187c31280850cbe4cca2a9c55311ea05cc21d45538b1e20da170c06110a203a404a855305c24fb41dd88eb1646593c18d88d306a20d4c104811f25650b862a9885100c223ac4a880e9012a44c417093ec8aa703a42a994bd152a154c428806111ce2c8c349894f12a2243c4f080e9012a44c439081ed041608445d08d95181a300c6048bff178e30445c48ba90c8206ec05e82f70f1e334c60092ff06fd334e32f861f299618725d0cc5917462f846178c89071635aa54ac55301d252f403086b30d2621444a7895113c203a454a8cd31a5e44c254ac0e900c221444a7890f12a22d0c2a9869313c202541d688d30c4e44c432f8ba107b236546018c09152a30426cac8b514f1364e6108c2714d630626b2cc29089e38426a2c66311a51c863ba877b0e8638b432f861f0c3a147c3904d2f8c3e1874a9b893090a303a44f08061012a21442a98d55198e429c46788cd075a3b2c34986b30d6a2c8c6698ec31b4a0af46c9877b0e8638b4695c65f2261334e31394d1168644c432f9421174329d465648518d521d7c72188ef058221446b2843a96c72e8c5f091a5185d2c96b0d8be0897b)) (q (ReplayFast.packedGroup 6 0x109c5038da5105e20c40a78a771b7638441458489034e1a2a6a7ca15084e0c741d1862b095e0d448f78da5029e384250ac741103647bc094c77901861dd2016c123005a04a46238c1d179e44c450a907a96eb1d0419e8e6308f6260437a90090ae2217c482881f16e928561508c6918ba11dc7318d4f0f5625048538a149a9f3174497895f12d6353a731c33d25f202644c046838d060fba273c78d25d504d685d896b1de104a6016812328da22ec63f8c2517ae44c41508c9d2b4a24bc20688e1154e294c65a81291932139c41f8e7b12d64efc61d86d11d9d04a63d58df3290225044679293025204d403c86f708f63f1a273c8bb024600b4a36913109ce39ea4ddc741067a36d423d80790dea217c597857116ea2412273c86d184a2f5c1508c9d081a31fc49795a50c522db459a8af508ee36d464b89bb12221fd45528aa7163a3cbc52980bf196a25ac61d825f1da2174c27386d31a7221da6dac33d25f2026403c4d6580b2004c787913720d63e025bacd2726e21fba5b0d24705292d3e9bd80dd29a12cf67fc8cb2965310348634b1f8816469a177c45105de127238dc71b243d2c6e191836c942b21b4a408941142a4a4c99e88471d212b963b987f11e2928565ce948112824a4c423910e8a5f1eac29748478dee11ec48448458d3a1a6c69c42a192723b0c150937c8b031bdc484402d805a44c22a4d4f319d10bd61918a14808748ec6e7402da8824ed4016812312722c5cafd87f12172010ca2141fb9d8a4622021d42f28de24e42a48ae516c22ca46308c6518c61e0c49b90a52ca230cc73181bd0f7a40147f388cf17d62e447788377037616045078a4f150221cc43882f505de172c02186930d3223cc8d383f503f5010e0dd80bd2bfa1c4c4da8d95023206440214581947a26dc4f985808a9351bc49c86291636283c5278a81217e24dc45d8c970a922ee41c482f7037a1e6c7bb8eef108e21142e883f50812102c4798b530d26097a2a4c9370c5224e42a48c3b14d613ac9388799107e29844838a2508ee22fc8e24549927240142a44b1b8c5224e46718a3d136e27cc6da8b1b11762db464b91f524e22ee461d85811fce2e6258dc629147a3ef46da89f3136e338c64c8b751b9e2ef458f869311e60fd459e87871e42160458d4b3d9b9e2ef45ba8b3d0eaa57e42759361163630fa58fd24920e22c6e7f38b9c962f23bc94088f0805b42e4091942d005a2f5c5e78bcd17a62f245ea8bdf116a2f8458b833d07ce1b6c8af4b1797ae2f6c3c186970c522c5c5a78bd9275e3c248a987fa805b00b484b46db88f60262016c02d28810cf66b2832b02ae4b6204cc155060a2d5a016d0b928de50b458d8b3516da318463f8c252b4a3264314840d100623945518a3d13e60cf465a85f909d600b461d80990cee2fcc1d788d30f021ef436d4b1ba85a56fc4018b1f15462c6a5abc0830dee04149074b1f9006338c51e8dbf1ee644ec60e8c21163e2d5c314869712f144eea0d880319c6373c99e88bb252e2ec45c8912b8cee0bb63de82ec820b15cc0824d6590c20a3c6b28747224b15cc3f743e78dea4be42b8885f19aa1a44501963907ce1faa883ca032c71215e2b88857208e349c0404ea986460dbc7548374a17342e489850fd8cee1edc46950b9824652044a092932172439e37b9494a17325049f08908a163020c0aa868b0d2216348088a030d9e0fc40bf8f5f216215dc00c8294a16315cc148807ca06b1ecc921412382464d7a79fc949206a4a4c7d28f3f216140d64a4890925263cfa7ffc213095e3efe139826f05aa08da297c741231d048e091852f00c23ffc5eb8fbf22613ffe87c913100c23efe37a86f71cf625141da846d26763e14ac145ad863e01fa297c1230a5e44c47df8c991dc631846278c7f0c522f5c6128c0d00c21b4437a86f700f239ec1d1831b08fa4f5c8ba933b17720b8c17b89071272550c64e83fd0b5a2a8c5538aa9147a294c4c185f924ca2cac0588c3b173225ac72a4fbf97ae018489886f50dee3efa297c52f2add3f0e37a86f715ba4782297c1231f8644c47ff80610dea1bdc2978e7b117624e45e78981206a11f49eb5035956e461c18d83a305f22d546e488ab22ae23cc762817d01b13a2e1dc87bd119d14bea0b80610da23ffc37a86f71cf650b445d8bcf18ba3074ad1898118ca581c1fe847d15462a9c55493d719c6294c4c18bb11da21e3c17b8c3316562e444b58c5f0a5e200c6df81ed22752a4e90089d08b5b0ff4a1685ad1b5a3a2c401920115253ffe89880610dee1bd487c8fbf9cf62c3656e8f0f00b234fa56ec47d217116b68308add11b914be9eb89d08247048c9af43ab875614ba091c5ad02461b848984879877e3efa384cc951036329a1efc14d03050b363dc82cc858b30bc7268ba28367308c7268b96824716b41ef913103661bd437b894500f211bc4838e4f05b239ec1d48d5106e612fc26281790246072a0d9d131184a30346308c4f18fe1b4419786f50dee01e41628e7b08fa42e464c8ee3206a0ebc8ba81b31272429c750890710a61e0464b883f1c9e30ec293836d0ba622a41938da114d6322c82193e51772136c17b85610cfe21e44778a7f0fe24d420d9cc7f0e1218a4aa18c9d1b5a46a48e48aa30ba2172c2e981ab036628f44f98b53187617e4586867701623ffc5dc50359dc6) (ReplayFast.packedGroup 6 0xdd2744c55b09a63a2285cc47316360b6c96091f7289e0f6485c88b517ae32640de8bb8a17322d464b506b8f86234c1d1942086333894191861d09ae36740f281e920d6147c909920507d60ae418c506b8c3e0c8c3e18c51119a234c475836507d5405e50a8227075a234c3de8ff9a95a53447fc8d6ca0131bbc37994e09d670c8c2398eb29ff30f648fb88b50aa53d8e0128f6318d13f7e64c8bb90fe63eb27d4ccd903793e065e28bf517ca2fdc0de8ba69d873b0c5fa4f63804a0f0c6a287bd0b4e4fb2761cbf117e62fbc5fb90a517cd35b664f8c95191232b462290a5194d28566b694870e8a1d0c4548a15044e0094331865f25363c0435986b5164638b49be8da51d862c4446282b10ef53c060ab8cfb25ee1bbc30b8577015e019c06f4ebf8d6a2c8c7168da504221dea6b6d4870e8a1d0c4548a15044e00946ce81571ada1bbc379800f1c464fb4719c1570bd603f423980af07da05f406f4e23a03637de1d693ec9b9337dc6ca4d6d8c3a187cb1885b70d21345630e861f09aa107e0458690844f0094113831d209a2b5445590470fba4a6caad81571dfa36a437993ff001e4b6c1478b11084a108c2b58d150fd5089ea568025044e236420f87470e924a6caad81571b524ffc9f64c698bd64fb2628c61d048a1a1a55bc65f13671ef4466441f844e107c01289b300b62ada5bac2d904e12ade75f929a93930cac07e847308ea01641b849b391b215cc73191071ef61a3cac4814f051e1fbc17294e305821112341c0f71ad9142e331913f219a11cc7194227883e00942858227158517ae191913f01ee0ebc86686ef24264aca113c8e90bd622ac113865f136517ae47488a90d06055c2f58da907e2554c7b146838e921d1c4548d9d00762a2c040803900fe01f4464837124c1089e4e488e91156389411384bd0d0622e483549c991d2198c4d988ab208e1d246ce80f102ae17ac30f8da92aa62c42285c025156e2b0c28588e9abf62c5a285c02516ba107c5ba88a90e8e1d24285865f1b3a055c2f58b111ec60fb414786f3091117ae475937d0ad64bda285c025083e2dd43a48747008a142c4e488c91b3a055c6d485eb1d0623a4310861d162206941478f0e93931d243a388a916ba31440ab8da90bd623a45888f6307da023402686f3139209a2474c8eb26fa23a4a7b4c519b3a00ec03f88c504012dd65ae88ab065226cc46288c90cbe01147df808d043a019441194e72bce4c242b891cb04e12d761918e25075a411c3a48b0d10ca055c07e84751b522d4602e8370961b00e401d8370956f2b0c1e186631ce6234c3de89b31156411c3a48d9d01e2055c3108da90a4526ce194832b1b3a1a0e2b9868315ee239c9294683843e573478045a78cc644fc07b8e250dde3a0c310441f8e82521a016c68329cd00960918025005a31842d3894508ce242442389070dea393c20f8fa892bf131425f81790395169e0168d0484af22d4630402d804a00b44ad81230b4e44c2016c025024600b412b44f188ce251421086cd0d664edc476402d805a009409187c5226225141f3833d09e1169e583929309e3211c7fc402d804a00b49118e7a805b0094091802d04af44c44a2846704ae242448386f51c9e39ec20fc3a9068d00b60128123005a44c44a28467067a211c97c90e483fb0f048dc402d8e82118419183a9208e46246dc836d00723f7caa7841f1e890096091802d065e00946238c6118ba307489885a718ca13c4711893718be257c6318dc927e65944ad18c692c4e3c545518aa50ea217442e58ce31e5e29cc2728dbf1f5a2d448338d250ac607540fe495f8b4e0cf47c083e71f8e2d5c4c045a7a90225049498847130113c60128123226200b450a8b7518c631a46238c5d183a24bcad1874d18c231944af87f51d023c647058aa5154e2e447788a7314a606ec83387130b4e13c44d945818426474a012c02d004a048c8988e7b12824a4c23b8581161926ee4a084a2804b26ec8048123005a0c748988dc9285a4fcc80b8ab7189e2d7460d8c4d18a6314462b8baf0f06210445e8fad17d229fc23b8024956f2adc73d4fe5a5f62caa334cc27289a19a2646cc8b18462edc6498c8d0f1e0bdc4209272956f048c0169131063a0e8c1a38fe5005a048c89883a3068e405c80489bb1b924fcc18e8e55046202c416d863f07ea22ec55b8c7ea02f51bc01683b9024626ec80491311b920c7445d8e7b18fe322c64c8c9d08ee2dec6d793d71876373433b8e9f00c6405c1f94e87991e322c63e8c931d0e30e26e4c31d084e24e447888f31f162c8c6e482b51622567283dcfb11f5941c61a683f0a013048c8049131067a25046a992930dee3fe277ec1571ec63bf434840ed818a03b405750099376048c0169131067a3e041f38fc716ae3fe645f8d649f8f0cf4008940101313e0649c91868fbb0c7421387dd2be23edc01d807f00fa00e492d47dd9646281c41087dc9dfb15ac2124d15907a58e468a4e638ae63bf48f4954129ae3b226a7c7450e864a2489949bb937639ea58ec06700ca20e24ddc123005a44c44dd831d074611dc1a38daf163a1d0c3a283dd2a92055c20e92c507e52c767128122956f2c7464e49bb942a22ec4dd4a778bbe156250ac31d156e109c1508a151a9e29dc47386b30d6a2c8c8f7959d254e055c58888c71b760a04a76877a94ef)))) (q (q (q (ReplayFast.packedGroup 6 0x142c1918e2507464e9454a89c91d12573c28f851d007a484c0f483eb21ca404430d86871d9215dc2c4910893930c8c32f87430e8a36744e48cd2952b0c8c012865f16d2411c6699019139338cc804486b914e227416c83108a9b1d143a180250a9a00f4435452f804a142c2978857a7da17ae18e88ab0bd60e8c5678b5503be2c343a191571bde266c838452f812e331428580250a5e31646178c8917c24fb42f58b3c8a5f4fb442b852f012e33147128fb90a1600944e48c25184230b460c8c2715421a5c9a78c230e861d1455e8c69152927262858025158634545eb8bd317962f645508697269e2f543a18745148e272454ac15701fa2a543484d159df24cf466dc8b5173133164a68b17243e1ad4676452f8a16025c012852f10ae5082634c6f30dde0c8c03b8e331579272637986ef0646457c7198a4690af0094634850b804a142c32f823327d91c6e6ce81011fa1142e4e480970f72009438d850b193e31646448cb3283e32546228f030fe2331418e8d610772413450a8b5d10ae411c30b804515163d947df8157069a02ba662c0970f721c6c2858cb3191231640128a152209142e28593ec971b51d43484857863a411c82688ab1dfa215c03f807d1d712da619491828e37253438d475b8c320eb419182f50c4a2a541b7822b0d2211d402e815728a918661d68eb316d24022285c9c9012e1a0c9bd80250a160eb419187b91c4a2d744698ec50c322da43128b8d1d3e07b410782050072451434988b5189e322c61d8c9d192e13ac3fc8f79198a1d6a5c6c025012e1a0c28588b5189e31fc6128b9917ae4cf464e4b69875a3acc6ef4683929a4b72285c3ad06461a0c28549c9804a025c06e89c927d92b8630e861f1a2a147c6b64aa1954230c43208b8c954318f43258b8e94f3187430f8245083d14be3a0852f1026512c83293350d221a3cac48e2c942b0f0c6a249c986460eb47128eb30e861d14586815701fa21940578475139229e437790988c5715742ad85910bd1025e04b93ec87572da45c240df94a6037a132c7b307723ffa113c2651801037e7618c26812f037c012809712ca089c1d5865f1bda2b0c3158f0b22264fd2315c65f01ee0ebc5d086210a8a23521d5c227012e037c03094d1004a18ac33186170756154c73b831b074658221d5c0250c56198c113809715260eaa315c2270096025c4b280251bda2e841d5c4b915c22b0a113c09712ca009406f80610de61bbca6883ad1f52336ca298553045a285430b88d0812f037c01283ab044e197c818809706360e8c5aa862b11562b3c8ab81df279d025ea688aa1182e31646178c89195a2f0c5d18be105ee0fdc04b94cea063197c07b83af1a8a2e842a28620844f0eac113802501be018437986ef2062198c30b8e771c83390469f50318756012c11380df004a2e8473b8ff9874618ac3e188d28c570e8c31588d29cef3884a688aa1193e31646178c89195a2f0c5d18c4517c2336402081bb0c8202f49768a8913260e2408c4ba185e603dc1d78acf26c90eae01283ab0cbe08ca1d5c3ad044e009406f80610de61bbc1d586630c2e01145d087b31ff135de6bb8e4180ba36ba5d0c721045a39dc1b9472180b208021d5c3ad044e534480d8720844f009406f80610de61bbca6882270cbe4024119905d13a241ac5a183ab182e31646178c89195a2f0c5d18be107ee063c72043ab9df2534406f8025044e197c11980610dde41744e8944f0de640248358ba116860eac5e6903118050eae01282270cbe037ca6880610de64024119906b0dde41744e883aa95435344550506b8cbe03dc1d78621142a2b3c28e822f007541763a0881b1156462482a83250ae63672119c3ad24fd089e06f8025044e08cc4e887c3202e0ebc6a25017a84212f662c84bd191108ce01280df00c21bcc37783ad0466185cadc8a1586e20dcc4548325064e121c16e82e5224a01fa119c3ad004a037c03086ef0da240241168233142a413418d8d77208e03f45864a15a9a22a8460b8c59185e32246568ba3188a2f841fb81bb0c82174c726871714a627da1d5c8b52aee2e645eb91a5181908ce07b83ab0c420b7417282451d061fba113c0610dde48043a0881b1a5e22ac82a93e5064a19fc3bc8b03057a3a3206fd4d1004a089c1198a150cbe154c06f93ec8a9b00942a696409e030a541f740df8646009450a8663046625941138e250e861d1494d815701fa02bc7d492b307463c040bf80de9f530eb47e24d6d811632d6348905d0d1528569f6822704662594a6880251bda2854a56855319b617ac65a8c9f185e32546568bc3194e3ea45f04cb587b247dc6b688b5196935b66528bdf185a32ac0de8bc099b70eb466d4553a95a50c4743950d07b2154a50ac8cd1c4a1ec43a18745124a03f46ce4233a9a2089c50a80252b9e08cc32f87219ada0f643904ec39902513486187169adb35b462c4d939836364c6144be99d862fa27b1cc81289a430c38c4ddf8dde1bcc30b805905e9186632f86191d06135c17a822b010108ce11993ec86333f7c64b42339ec6285411386c929a200941918e25202e0c64804847321ca186c8358c9f185e32546568bc3194e33643c181bd04662f840f68ddea0d7009480486ef0092389483590b91d12231c58b8fd70aae16649965133992e2f646508043177543966c190bf83ca) (ReplayFast.packedGroup 6 0xf74a43495f8f1e397a021cc9d192632ac6168bdf00862f0249ac7430e8a01fa499c7430e8a020248cc32b1c1d06be6f08c39035e322a461c37500c60fca432c7b91a791eee6ba8c6a850333ec1458281228a01fa086c3231c4a00cc3a18157021a4bda3adc3bf2a511d4e0bb84c68e7719d473987c311990bd645d88c31915017619183ad05ea01741b7410d8aee491c08645eb808a09ca2c1c5070ee6163c0354553a07635e22a6c8031c95150e191904716d24a6c0ab953d0d2215c49ff40339baa0c8c712874307ba00ca283c777057e1dca248d06d17f911161bc8e7087cf0cac56a43e5820a0554a9e830500f9041604180850209099e1e1901a821b019c22240dd929e1aa47218b170d9a10ac9be85951a261cec39a95c30cea0722012c02500b21bc40309287021a197ca6c861f0a3e1474735890f1272250476f80991e1e11e419e8fcb2a7a20fc72788ed0652375491e8ec927e60fd406e810104ce0a841f28c2519322ee464e8c971f5a44e453f43e5917a2fec5f28bf7174e529c83d88e485434fcc6468c8e84cf1ef450a40dd8cbe037411983470092231c884410d804a01643788061250e04344a082a70ea62332130c46712110436086802500b21bc4030826107ca0f9c13382a1285a2fa445e8c4f18fe32646ff8c9c87cb009402c86f100c2098404c82a1285a043475c8479067a3f2c5f4883f117a160a04cc08519fa11ec04c96428543009402c86f100c20984a16810d06464efc71285a7107e0a842f58ffb07ca12441f385bb27e6099ca0986871b264044899840d0c7e09d49bb44918de211dc48493bf1c9e3a0c1a388c929b10f9604290b08543009402c86f100c2169c02293bf107e098423b953d121250b408683ad0eb62d743c88eb301fe3c3c9f9858315ce50fc3498a03118a0c5413981ed04ce3c843ab8cf9154a237462b8507190d099e7438c4c84c31bc449c8f7d11d2242442384771d2e347c2dd8b8c821b009402c86f100c20a846ea810d2c82280c130826709220f945ab8eb88923009402c86f100c20a84b208a0304ce246414a89331a9e15348088b1087cb2b5497c83e51b51099e15086f108f20cf4a9e89191a9e24ca130c02500b21bc4030810d1baa0a843d98a1514f201141308267010e08dc10088c92c1616ec2df8b8c84cf1bc475c84791f96242472782d914cd09866ea808516ae396a086cdd505421bc423b8e252a7a2c843a1803c80b3009408680610de61bbc04b826100b2197c9d382670922514c419908d05e6234c06193ed20622b3c234804922ea4a6c28e85571dba17a42c980672071124604b802500b2197c4a8947c84cf025c012893500b34fb404b8059004a256c876810d00c21bcc37783a9060e514a02cc261004a0434030809700b2154c9f6895121da37ec37986ef1aa2355430b87c30e1a150cac494ef0f761a3a02cd3ed012e473c1308025021a018437986ef0da20ea402c804b159e2cf4133839d0e863d4a133d47928523be456188b51542504c64c8c0d2b4a124202cc3a920363ff43d986630c2e0114386958300b2099a130c025021a018437986ef012e1f1413093a7126a423443293ec926b423480a4261a7da025c3e28025021a018437986ef07520984432895b0b8643b44e88935060f0c1c234895e926b29ecae9893522b2443c8af849325a92196a29846910ca45d494d90470e8e15cc731910724ee186e03380651079098604b83a9004a043403086f30dde1d044559189064a09849f2945300fe11a42b98b370c362b92130c9a9004a1d0445583252312025c3e29201244650a41d4810d00c21bbc46990d10c2e512c82a881d04c211a4572c37305b60b8c3f749a9804a1d0445583252312025c3e2922328520ea408680610dde406c3d986170e1a21a47fb826092673754455831d042e1dd49f28b029233166c41c48ed807a00e431247a98cbe187430f851f0a3a2da417f95492ab6118c7af410d821a4fb230cc37d1da5170e1df895b0f72233a283cc9319562e0462142618de61bbcac487a91d2229ec03c95d3003643bc283878d0ba609845724553a852154a179c65f24fd043604b8461021a0bcc19183a9004a43340248b1b10ca36e471283dd03ca2c34118904709a6135c16a82db07d60fcc1fa8fc9098a243c4ad8553236252b432f8cd30aae1b442e28ac328f61a5c5538a530e1e1904285ccdb17450bce4a888ed0d9904360128097075236e407f846110ca2c6c19190cd0c323acc3c880591b3e15b429086910d0e053c2a186cf0b26165c2cd85c3166e1b244ad830f0f72229a06ec0f7075e2d448664097a7da025c06e810d004a142c03086f30dde0e8c48c8933169e0bcc720861711a61edc5be8c2517722e64ad2839513510bce33182f2969f0c6c1d187ab095e234c30b92b29267009404b850b00c21bbc3798a9312331ee46b086171aed037606e93ec91031ee450a40dd8a16025c01280dd11022b0c48c8b5491034dec3dc893281bb037404b8025129a1a0c4409123202d2466818891881bb00942858097169e1eac06e893315862d544b5891896ab2b0c012804b12322cf63318ba092672854499450b8a164fb254ac31d11562da401e81571dfa1bcc83b800f015e0d2c4e4d33107e114be30f861d01e214741ee805b1b39142e012852f0cbe025c3db88d3198a)) (q (ReplayFast.packedGroup 6 0x2f1a14ed1d104461fba06fc0df010a021c37a8909120a347cab993e105392c6e3378e72853b037c37a888f00f24a4c48285bb0d0e1a94a16869102861a4c04280871212347cab9883f088e489404a8cc7119a233c33583ad1c422c6c84b93b5240e27f206fc0df053a219c482960b21cd0a7614e82a7854e364214ec0df1cf60a748738908963b1204481819f0d2232d400b801909b23d1a4d9cd1d120e1bdc2404341925e31f45da8c091c8a2f4a06fc34101be2b7442e89a3ac1639ea4c3d03d15462aa44db89832c322d7cad0491d98fe24bc612475bab523032316c22301850d0635293d10dc2511a06fc0df120e582ca4740df85ca2424378834101bd12a67e089d8868342bc73d40df85be0b640418e4f05ca20fc06f8433095222ac316866b0606233446888330186222c1a0860a8c5b12a44558079010620fc1728e4f05b20b7c06f8433285a242437890450c5a0c8c7a78daf06e601fc21e8377075a388458d864727e620cc021821b160a4ed4a5982c3154608ec150936f19c602c44d191688c8f13f486888cb111518b69f3890889e3103419944a9810620fc1728e4f05b20b7c06f89090de222a48658e7a88671abca8b88f31f82442c30640df92121bc448c80df231239ea136c66b1365090eab6860c81bf01e47a4942d12121bc43688ec5060601141218fa90f663f1413682652786425c466837703da1da4108862726de183405893b51a7608ec06f89f116e630a45ce8c83141a3d5a06fcd3b047627dc3fa80de84873b1418180791e9224243788e7b2676425c8698e21276a3f3c45d8bb9184a090c64b40ad9bc6174c2194079928a01e437a92871b82191c73d4079815a01e44548b3d128a003c2378909120e1bc4727907f1cf50c0e3d88d48815b2cf44a280ad0dea4a1c31640ad895201e427880ad16ba2cf470c8945171a521423783031212241c02486f1107e0b6470a891d00fe1d143ad866b0c564c845d0475b8f861d6a48ec079128a386459e8b5d09522e34a42846f12121bc470a890705b220fc056830309e21d0c5b0891d0eb7363c5be44f1928a13c472944a980f22cf44a287490e8e3a6401e808116a902b635286670dc2261c254932a80f32cf44a288ab00f2005419480ad00221bd4316c9050b76407a056c945167a01e405688ab06523d240ee831f064a00545ae8e1908de261c484890706061bc441f82d90c5a2e84466866b16fa1dd43bb8b1d2aaa17fc93b462d8c5a035a056ce9900221bd474d407991562cf44a28079015a1d6c5f486f5221a24143568e0097d3251459e8079115602b43ad832b1e92029c8c48f25002e2d7470c800f196a11bc37886e1120e0c0c41f82d9174223343358b7d21a217fc3ce4ba197424f9441980c29743183430585f11e391d6e74c800f0dea369a03ccb3d00f21bd4040856d250e407a03ccb3d1c3225145c6875b1d32004c03c8a232a0d2e3659e89451d7611b41d486f1120e4114aa6475b967a38645c683bf1ed64cac32a949506070efc4a2846f0eb60c0c48484c502f2420a5c6c8ab16ba2cf470c8945290a11bc03f89871212241c378883f05b22d84293891d1b1e0cb42788b7d09fa43425bed09727e23884a2093f316fa4e845dc4b7d96fa43e445e8dcf2472375a5becc3b192e31fc5eb85d3125647d491c8870923b1f0c1a493e50cfe1834303862d119624725b0ce1909ea19aca6d888a96bb2cf44a29293160e0044009800f007a2d56ab993cc969f11b41d48f38967b251437b91489643253c4664b1b97fe30445d48c0f182a090c5e34b178ae6407a4f0c6910d0e05d4b2f489b82aa11ec37b808313c20c74345889b14063c022eec6f10dea1772581d5db03992b96625956b18a529ee68992f694cf020c03e832b13c128ae6f783f082cf059c7d149e196c20fca4e9ccad17863eb464a49a99846423c3aa497d98b2428c635485782ae215c67d489ba0221a2a448c067201d215e9c3897c908730bc8678bc28f53210c7c0473d916e30ca364c9510d991ad6009801111d91ace62c8c4517c22f0c5d1800b192900b6359937d16461ad457b828900591aae45594f91a22208c47a46a788f611e4a418d648b4f058c82740dd877634ca030c02501ba1b842d380608bbb502c6b245a793c24f844c345438b763754348815712665912245c8b5187501761f38f0f00b903be4ac87b901dd0f9e1d68eb2824316dc2aa40dd804a44c436e865b00c20374090895d21da482453c87a915c1048601291310dba018432d89df02420f9c18e88ab09ae122c6e688568917009436e8061063a277c32d8c51048a1a9c355903b0d2210940ab959d041200f2090c6dd0cb6187c4ef8959265223344688c51048a1eac3dc903b0d22122c2a18a7902421cf42ee889111363a0c9a388aa8a871b744ef9329048a1a444ac865b1c4a169c74194f10bba1cf21f3c02522621b7403080dd0cb6187c4ef83e71352147c28e85430d92573c01e8329115607a40f289d31e1e4fe4194920507d60fcc15c92f29353009489886dd00c203741f390b3295a2bbc32d8c510d2626a49f993ed0b4e2b0c46e8aa319c628ac64f8c45195a38c464a4a2b99b6513c1c58a2a9353009489886dd00c203742a1c54327d90f9e36e89df0cb637544d4852f0a3a334c57083e7007926a636e89df0cb6187c122869102ae) (ReplayFast.packedGroup 6 0x1fda422d3b52886190c3fa8c971902303c6318c3d2186399428c878d143e14ca3ccd415042209cc15d877a8c87333c5528aa912e229cc4c187990c86325a3ccc7cd20ce20fc94293628ec70254a2193b5081a234c326c377075a0e6426e8dbd0c121a4ca388aa3154a2aa45108f2f130619a43b187f51c42193463f8c3b0ba621123b1ce211906319461f8f3b173a2ef4318917e8c9b0f8c9d043998c0e182c34980b11ce104360788077127201e423b83230732055ca9e8dfd0dea2c4c086879d2961162e07880770cde0ebc46993e50c0e182c0638399012a1bd437b89010cfe149cac1834922ea01fa1ccc47700650a9e03c8077121e250c4a0944301e224e49f98833054e19bc38283af11a64ed43c087c30186181c3058693018e017c5528f2f073202549df883f2946529426dc8bb18ca31746f28c3287331bd437b89010cfe149cac18791045a01fc1b688a909b50a9e03c8077121e250c4a0944301e224e418c93b507320eb429782a7277e11dc19195cf2c86040c1b742a780ee03c403c890f128624e44a0944306324ed41cc83ad0a5e4fcc6678971012a234c313858b0ac2193457a8b3516da326463f8c611876322c5cc879903760a9a326cccf154a29cc4b895bf20ce190e57c8b3916e232046318c3d289a1e34153458b80ee250434386910d623b9c1db911102b114be37a86f71202560c116837306da0c9c8224399a7e60a846678e2115462a9491f8f2f177a2ed45d68bb91bca2eea18cc0f106360e8c4558ec50632079401d84d9073208b426991970a5e585c32686868a5f1bd437b8012873308c41718eb725664114486431987460c6c69f922f06d903c603b8939230203c403b89411272243c03c8e7b0de2195469693a30132261c2c58ae1071a14bc28e870505da0e6478793f305fe0a8423c828b06523f2c1f5883f07ea22447c085770d0e1a4c4728aa51e5e22f418c8c248b1703c473d86f11a5a01dc49c89410132261c9d186551286243c03c8a7918a2091438283990d26162c6ea826707ba367471084fd1dca4db47e580b1023a20fc3b18c29184230643218c268ec7254c4d18c9717e62f5c3fa876293474204206902d1ce1254e5fb844517b5162e9d18d2d0caa254c9b680b1023a162c3c08d44930f0cf45b4867b1e1d162e9f9858b184a30a46108c19184e174c4208f148b17162c4c38bf317ae11162068444930f261c4d1840d00be0de473749a397a62f547848bcb17b244e453f8de4930f2fbc5f38bc517ea174c206818692a7133ca7e458b8b162f6a422cc991c423ddc5dc476386f2103446993e50c0e182c34980b10d4f39bc02f42a1a7c60a8233dc6f510be15c433d86910e8e57b2342c00f002600da0bbc1cd02ee4da22c5c40d19322fdc6478ca106f23c84ae48ee9258d0f6e5ab8d64854f174c5268a7f16961c5c38c879f0dae21120c3c8411f6503c603b89411272243c03c93e7012a061c337870511a60f0c84991811cf634b49d187c701ea03c408e864909aa0e34787803919c24db42c5857710c2546c34984dd0a0624343f884470ec6261c64c4187a7ce025403b89411272250c48780791cf6195469687c701161924570868b26861a4c14c81c7030e46020e3c741228d061e76e865511a60ddc0c38c251852308c40187830ea21374305855f016249f435341878d0a1f2c32a88d306ee268c06f89b315462a7455482a709e2338c4c289830162182c26e8187181a30447ca8f731815061e1ed8a1d030e071c224880317e1061e2068953280627f40dc81d50142061a50ecb9d1eae2fda4d9d53b167a40947ca49a39dba012488484dd28ee261e4c38bb919161e6c3a84987ab321e0c3a841c78892071c5f94847865a01a4b218e27203e549c445432da6864dbcafb42fd802e0064196904685cf243404a82e725f216ec3488ee7203d0b9e3908e4f16e90a0e14182fd05cd1ebe063860a8e0b19bc97780d3077656ec33783bb197e030c46945dd8cd6464c28191470d5a38542f48554838f41845518aa9054e338c4c180b10c1613747b98b971eae2fc206fc66b1b9901de06f8077038e1c143d78ea1075a233c04a86f521cd071e06f8b69067a211c03b826d0bba241442f8d65001e004c75c81c691d3200c7d944f195462aa44f9898309e20f6a353c6a710332ffc11d8bc88d4f0a9c59e95aa854f2a8c55489f3130639841ed407781be1a9c1ad8ea100ee211c23b92f91ac901de06f86a71d4242bc15380791e921c1403b890925f2439a03bca931d4211fc03b8905012a217c467800f06be357c80f407788fe111c37a86e1120647847488077001e574c8ac801322be1a24887942d0fee006c1ca8a0d204245b43a092d48d4f037c3d7833d11d2211c35392f91b6a22f46b246a79346217c35347af9cf61c166c886f1120a195497389308683474414e87ea854f0a9c1a092dd1cf50d0606f8d530dee0a9c94983412c4639ea1a0c0df10aa241c2238d530dc21bdc9cc92930e161f2c03c8705068211f44e890af1f862e6c74880772ba6456496a911907162d7c0fc8a91141d0d0606f8d530dc21bdc9cc870510aa241c22382a725261c2c03c89b305ba0b5c8b287f1103234649b7829d232e181c3068627016219bca219097143a38244c3956f20c20d043d749879546261c6718b831b9e2e1259ecb050b8e))) (q (q (ReplayFast.packedGroup 6 0x2efc6098bf92b662f72153c0cd00850a861948ade8507179445041e9994632443fc8cae837322c44c0410d955227cc27889832c1e2ffa078d09f1aba47d203dc6490aee32d40338f6e80f300ec5e9407783721262021c31d158a108c15883f080771034353401b80f201dc487894312722504078801b0de244fc32a8d2d01fa03fc01d838d19a64e7c344896d1e1e4f6c8c28fcb267645d416f93f3107e211c8c8888b06ee18fc021869309ba0fd415088e515462a945548ce31e5e260c4d491690cd23c1c7ef403b80361bc49d1865501e21f1c23b8e2509ae565200dc0f100ee250449c8943121e01e400d866b273e01ec086824313a200ec1bb83af118e4e940f484dd0436335c97c85710d26111c84582a70dea1a440a18282854f30b45e08c93182a3a945ef4283854e0a0c5ff8c2320422eaa153cbd717aa1e0c1734283881a238454e8aa9130a260c4fe8499181206ec5c4421ba49e18aa0f4c0f100764e9403b88c7075e250c4a0801b00f64e7c08689d1230a086c335888b054e156c00b9072807701dc49c8943128203c400d807b273e04344e89185048619ac487807911a600ec37a86f7120223f40bb958303d20a0c27a80c300fe1fc48c487d92b621a4c84582c309ba1e0417382ab0ea2308a155c0c30fe2103402f8aa31552338c4c18edb18fa50445cb8b2b176d0a0e305888b064e028c1b741e983d213d42a8807f018e05020f4c6070c161ab46e980c70e8e3c7a03dc66b16621ec428193a500f61772086c0f100364e7c3358077128224e4487807927e604341d783a30506137427a81e91b7a1824349908b05560b0e64e8c2d1782324c60a8b4d17bd0aae15094710ea22a8c3c189f30eb507a623b8e2506461d2c0f481e51185043603b8941127220cc9f980f100364e7c335890f00f2234c06186070076240407c82830e0a043464e8cab194a2104021428381e207ec00d866b0632222a086d3f30cd6234c3c0939f1066030c303869309422a9479795f3154627cc38282e081f30c8c589403b812a4efc712834703ca4c3200dc0771272425c078835b00ee250449c8943121e01e40868243230a03e490087410b1622ac8c4803b075a231c1af8e210c8e434497c807f0312468459f801b141628b454d8b0f09ba4d9c31885d305ee1c4487a403b81f2162c02280f1021a1d048c488ab2402461403b8939048600ec141890111fa40dc6d0428380ee25047108741115603c48c49201230a24e4121835b1286243c03c80951a2e234c26e84fd0c4e46846d08b3f0036282c5168a051536111c47f85d321ea45b450f403b81e201dc4a080790f6614bc3cc84fd00fe00ec10040f981e204348c280771272090c4a08943121e01e414180f906ee0eb446483a31c42086c21e82c30da21bd437b88fd1c6a56c4349936f0d5a374c84588a90e8e4a541cc860b001e02c4051864f0fe2206418b8bd317aa2e145e582ab17490c5e11d805f18162b245d442c380ee24e407883a3230a0eb410d89411c4223241bb828304860d6c4a1890f00f20cb415384dd29fa474400b8b5b1ef61a4458b883f0d26050c84582e705862ffc61090b5184652cc47442e78ea22f52161c2990f9610344708aa3153a338c4f98985066640ccad494632a3e112c13a81d5241a3cdc4f187f1139a2ddc7b981fe854f0cb403c8077127203c4121843d1282182c445917323121a443ef87d90fca2434161847d062d03e6086828301e2461403b8939048625044a1890f00f20a9c46980f90da21bd448088fd0a5e149c4e882e723a217fc5ad868f0732018c19392b285cf10f410d8b3707320c9c959836d01461834349936f211620d43f882e72c062c1459e8bfe85cf2a8c5538a5305ce302460090e317110b9e4f982e1abba56a207cc077128203c449c810d04860a0c15388d3230a250c487807905ce0b844e8941500d201942f694350a4a400c1cc832723124acc32480f90fbe598c78743998036282c50b8a2d148e281455e839520410b8603b894101e224e41218283054e234c173918505c20c6c2d9904716190b9ea7e85ff1ef50b8603c80f100ee250449c824305060a9c02282e11286505403480650bda50d4292900307320b9c0c491a300f90e6623f847d0e410a9e3e1852f01290a0e03b893901e2090c4a0866f075e234c3e180950dea1bdc48088fd1c6a560cad8822d05064dba121c35b08ee0cf45b492f907b504360788077127201e4153810d27b6090c18d83a31ea61d0c58680cd28ce0d4c10a8769232e1102121c0f1054e4f6c03b810d0b1625044a1890f00f2190c37a86f712020e6446288c90a5e560c121918921a213f403f424380ee250407882a70b16190c03c890f128604341cc88c90a5e1bd437b89012b06189c36893db288622a449a92b300c6028c121869328e22a945538f2f14a63d8c86984db18fe30ec8718b988733510c9da840d0c9a103480d88d327ca0e641c5876387122e0a321c07900ee243c4a1894128864ed420680f1054e4f6c086858b008a02543b1862711922114a0a879900d2141c454874325662c3403186490d1638042b08693121a51c42238aa71552294c4c18f630c86320c8098b9c8c871fd4321484580f201dc4878943128203c4153858b021a1d8c31393b5288613742ff952f0d0e111c2b08845190630445ce8e65141a) (ReplayFast.packedGroup 6 0x32ec64d8841227229fc43885cb0b5a1a4c343868b19f615840a78d2314e2338c56381608b5b3c643a88aa514e60a0c69145258d1633ec0a7816089d3006c04c86af0d163ab434384cd9f22549c1c684aba77e2b5a1b0c47b02aa491a198c7cd1a42509a18bc7f5154a29cc833401d83760e0c00e42d391663592157d5231f1620dc7ac81c4854b32ec3a84283899a28642bd41258d5e545c47788f3024a0b0441b41c5aa463e649a941b78f8201242ac41618c0e2b2c306412589fe163c756868e813302641cc816110aa07140db8124838b02640b0885507320cc2092c09902c221541cc8847012a07143a08813024a38ec3f4877511420b4c05a41c58036009c04c839902c20f446578855108e304c04a8c91038a021441a82af0d261ac49b786ad17ba535468c85e51546227445089f312920c2c615909f177d071600d802701320e640b083d1195e21544238c13012a071434986b126de1ab468c82830ae221143f58bdd04ea3cfc97c84471c6d0a0e1419078838b02641cc88471051058642383990132006c0b094230d4a0b8466b85e7038a243ca46962908de218448541c58732058404c86a519ae071400d872126bd07160b080990732211ca1186a519ae179c00d802705c232bc6c081431ef6304c83c8861054a2fe418b874126b21fc47a281bf038a30aa18bc01b004e02640b086a519ae0e6417082a517f232bc6c081431952211c6098c91100624140df894b185505861cc8099003605841fc8d0282c3006c013884718260e6404a809906c2020c0b08741062e1a4c358936f0d5e3d142d98507195e1dd427e81ed042a084454c8bdd177e08c46e58d7106f62fe218bcf7b0d0e1a2c2b5814902a601ac7a285b3153105861b081850036009c6208ca9190a174c64d878d108e304c5bc8b4116020e6404c87cb192212ac349936f0d5e0a6465788030ea20c5c46e8f1509d22a74553883f109621344c28a530fca332431b89cb19d21c64906840702c20f5a255c01b004e326c1b080850732026439093c486c302641b087410956335c42f8b2f26dd12ae04c83610e82006c0138c41195232142e98c9b0f1a41e43348c670c6e149c28c8b3b09561ac49b78f452a7112ae1cc8847012a026400d802720f221847fb8651195e1d046098c410d16225c9ac84dd0b5a1fc42998bdd1ec21e4a1b0c027003632a44238c1307320264648887f010e335c42f85710a4a1abc34884ab1f9632bc0a18bdd088e200c1b0487f8036009c83c866926bd211e01383990132006c8aa833d0cf61a9c36d90788b5b1d049ac8f450ee205342d69048855f021441a86b126de1ab468c91010bca228415782b9056e3394776807c908b4404043857113c202043f5907d019a02d4a9248359ef61a1c345856b02923464a8948299ef653f444b4823a66e243240cc21521ed1f967e5890508e225a2255c0990732025482687e51262006c75c8e9d19ae36a497c89690d6218047ac84a509560d4a3f2c6af14fa19423e8c1530d211f1e3a085068cf7217c2b88d270cf51c867bd868b0a4606746ac45eda39a1a2a292c3990132335c2b889e10d5a14942f690028d4f1abc411900a8cd30e6404c833d012a2184041801b2c163f2c23789690ca31abcb338f7b29fa1414b2e843e8c4b24fc77a452da3a214243f585910a5914be3f582af114114b616988a089c30e841b7418b82fa14ba04cc01b07320264487888f0882582c48482e50316340c334892883171a943288c5081330e6404c86a50d0e0914542844081c7590c0cf890c81330e6400d80271882328c6428c9b0e4232bc04c8f3f1952174c420878d0fea379453f8a6f20ce158434386931e290266220801b004e1c846578c8518820e6461580991262025460986a70c4e195c1fe8b9f01c61a4c9b785ff0c020a64312850d03160854414877a83170c6c0dd8ca3195e326c5bc8b4116023244470878715462a9c5548fdb19c626dc529898309c2296c38c871303da1724296835529920ddc5df849f0316045c08c82eb03e2027c66546258376304c1fe8b7916822c045ee94d507162a9c5548e7114a6260c05c87190fee43fc2e485cd2385038e00d89310cae2e7c343868b048a050c312808b033a02a49ec80e313fe3f2c223836506ce0d4c3cccbdd12c645c480940998882006c390839901321e649b786430a191e66343868b19f6314412281550cae189404580e3277d1c861cc801b0d5e1a2c343824526be314431286570116067405483e12cce47449ed872287c31abc343868b029e0f849df84772582549c8b992bc8e23174c42088708d4f25a43da4669a52611c475c464388ee190a327cfcb10fe242204cc01b12d23e0c04c890908ee3a5c68f94e50b76189432b841e8c9b3bb4a6e464782ae215c70086910b5e228415782b91621190e1ad8323277e491c42e885b02aa3592315c949121117764a482608b671d14105877484fb25d43fc8d230fa205b413e458b80224222297cda500d623d415e877487c30f8458588f4896f0c8c25b863e89e324fc44744db90ba11e4486428386020a0a250cfa50933249cae9428b86520044145940107d5110600d935e87b73ebc4794399803651a21afc15319690c6661581bf17f10c5e6208c85195232446778cae85cf2414237896885c324f444742c391322432155cc91195e)) (q (ReplayFast.packedGroup 6 0x26402d802910ba05bc041839903d2407c35881590662598c17d893b04860a940808d5915ad0a96336922083d3016c1cc84da80772f7465781e918560e1401d4243804e07a45ee8c13192230ac64d8b4d177d08ee10a877a836f0b6c1f54187804e304c65781e9063104ae23e822f064a0dd2087c13b1582011c1e340fb877a0f1c09d40ed871608ea02dc0ed0dc202646c0866500b602948fc405b80b603b43708d810132478c17086a519ae3dec07d801b286e06746c2935e81f7020c430818700fe1d2409540ed80b6006c0768d030c4a22ba076c05b0132006c0db850309fe0a941cc810f064203341218401012a0aac16982e7010a054c163868b01da02bc34985ff01f6086c2b3804885cf003c806885f108a4dba169c099036e13fc152810f00b60e6412183e085570b9c41e4243802a1abc53e82aa821f02640db82a509ea016ca5b81b7054a0e641ef801b0132140c02d84f509fe043c16984dd20f23a443c2844119f2090c1ce8aa521f511067879079002200f46ac8f9c87bf016c04c84f509fe043c169850301060cf4430807f2a360c7c41e82c1057e41241ab86050d15043e04c801b0d5e13c4a918f992bb22bdc08780d5063e46141ab8353040a0f22173c2c1057e3bb2155c0cd01321abc31295231f32495c0e783df15ed0a961cc82ab00b6026400d82a508820e34329861f01f60b9c0074401867a146a152c3990556026400d86af0d16029415291ba865b011c97042ab80b60e6415582d38cf613a2155c01b013206dc27a805b05a60aaa157cca9192232bc40182ae858f55949a142ab873202640db84f500b60aac220865305fe187c8c2810085570b1c1cc8099036e13d402d801b0cda0aac17f82e700210aae04c81b70cda006c28182c7073213d402d832d012a0aaa196c33d286d0b1e00d8099036e13d402d82c705a701f48c2850c858f0e64357868b036e026427f805b00360b1c0328d6b054a0cb2163c06b0d4e0562155c21b006e011c8c2802705550abe6548bdd182632446578c9b2a623dca0dbc05b0132006c1cc82af0d264dbc35686af058e51141698017064203343058653080202543e385250ace06dc42f8844836f17a429481b68acf0334190820f14923bb4a6483f5004e32146098caf173e2fe46158db311c1149601a935288030cf433d8f5e85a70b1c1cc805b013211043298817209a0bfa163c399055e100404c82d308820e3432982c70c3d146e33d86db001d108e33687ae85a70b4c44580990ca61102169c399055e100402d86af0d5a026400d866d084613a42f4935f1d8e0b4a274c0850ae2407a155c2ab1951108e02d80990cf63f1c36d84e88803016c35783e180360b9e43082e712190b4e04a80990cda182c2aa855f018e046c58b861f0a510abe1cc805b19ae3dec345816f232e52c40c382ad296e225a156c01b02aa07261699078830f020c19e815882df02641cc81608257019c0328fe3107a15cca8a4125814e2b7a02dc0990036016c4878125055a340c35286650d0e1cd42ec8f9119d504963a7812480b7026402d86a50dc219946c091e305c21a1c41981871f22030c04285d90b6e1cd439b855d129605bc0e4812b23f1061e02d8ceb0131016e04c801b0732016c0c38027194632a41f084dd0a0613fc6488cbb055e326c3f98caf10821d4482f869314b2518434343e18036016c0138ca3190a32a40c38399013214ac2f78c9b108210041f08c9119761a4c35787f3195e16b42e58f14855f36f4357868b0d0e3d6c1574401812a465c82583e126de1ab410a85070ef61d0c01a864c87c31a2c0718896830f016c04c801b030e13742818027194632a464887f307c210045518ce319761d521f0c01b00b6009c6098bdd190a061c6de839901321abc34584f10d0e33840a18c2b2a4e2e7c1fb92850f31061e02d83990132006c0c381610d624dbc35686af012a141c3a2874329ba009c64d8ca3195232bc20088410fea2a9453987cd0ac21a44052860b054b194c9af418780b60264295801b0bde0a9434986af27e6009c6518ca919222f746578c130802100c5528a731976326c4209067030e16842d643318b6e135465a42a580b60e6404c801b0d0e1a2c2b081431d5a4fcc0138ca317ba32bc60993f70806111c7ec83308517019c2b3807d02b10586af585ec80b70e640b082a5197a0f8404c8503063a4dbc356821508460d842a1805b158a0a2c00986011e3d0f861cc82a502c20264281919707c2146c65e831d0d0e1a2c30681550a4a01a4211854300b65892292c8630b1e1494106926a8a4b451455643e18d5e369450342a582c20e6400d8027195232442f284dd07c232bc292869305490f8604c84ff09ba006c6518c9119521fcc642831d0d5e13c434395d91e1a30ac7c88b9f07c207141c68bf90162319c319801d19764d244da45e58036009c6518c9119521fcc64281610732026429585ef0bca32bc65d8c9b108244e453f88710b9616b434991bd26bd179600d8099288a1abc8de83e115a5149604c84ff09ea006c29286868a8711e47c64525ac663e0a140c28125d105861cc80990036058428185250d5e143428dc0990a06006c96b832308ee22ac2a188672a7a24d2274c0131e3d016e04c85031266016c28d416187320264295801b0bde009c6518ca9190a32443f984e9195e) (q (ReplayFast.packedGroup 6 0x6c01b89290dea1bdc79f803b10ba126201dc6f70dea016c49d801b1252243c79f890708de126201bc05b1276026400d8029073200ec01b82fb1292010c28184f509fe0584217816f0d0e1a44358936f061a370c0c39621076e130a021c39900b600dc4a482fb0076006c04c8029232e5114021936f0d5a0c346e18385085a0c7423383610be2130a021c39900b600dc4a48dc1013200eca2282c7232e006c01486870d163f24021889900c610bc3ac40638bbe163caf188a70ab20c3c02440438132511402d894905f6119c20d81551342242c2618adb0092216c4468234806f00ec1cc801b0132016c01480630d624dbc35680fb0a0613d4302803700860c6c7a9852527120484a93885b0e96192434490be8243016c04c9663121a2284a1985db1d69010e1cc801b03d20e6401d80630d624dbc356809901f613d430280370036016c021952710ba216c34886492c422b042a08d7f15ad010e1cc803b00c61ac49b786ad013203ec27a8605006e3c441cc803b00c61ac49b786ad013203ec27a8605006e006c02d8029008650cc486404389ea01ec65a86050d5a4dbc35881cd1eb23ad456085250602152c450403780b6026400d831d084a190c562804306c20d4c107820902ae07341e4803700722b0207dc06326de1ac401d801b00b600a407d8827047503ee07d80990076511403186ad26de1ac41cc801b00b600a40e48f530242217442d8eb508fe24244448159065a38520acc5550ab21804024820f2991048635686b100b60264b31890d08fe3ad40fd86b12cbe176ca2286ad26de407c0ac94dd0662048410485590c02532402441c98036026401d9445055503ee04c803b288a018c356936f0732006c02d802912760c74212864306c2150c16382430392216c07d42439c0a08ea07dc31d084a150c0e485db01f62b1429282b7114103ee31986930162009c6518c85192232bc6338c2b173e2fe47bc93cb0039018e01d839901321a1c34580630a063e44042808701f636f4a978ee709021c8c4ff831b1ea6077c1ab40fb803602641cc8687099a018e01d80992bb20e6434586870036016c01494b1232e46f403180fb10ba216c15688990486160c3a28743051656da121cad706363d4c1ba84d903ca1d2a07dc399058600ec04c91bd232e52c41cc868b0d0e006c02d802902aa03ec2c189330e8a1d0c49a8e150d0a29dcadb40fb87324efc01d83cd0c1a02c43038627013246f48cb94b12bb21a1c2b0801b00b624ec07d85f50aca020403581d10532009c5808b79194632146488caf18ce30ac5cf8bf9193600744da897114de3de434d827c81f71a2c0aa801b151a243201dc3990036026402d8029127600ec28184ff01f60bec4a4816102de1a1c34886b126de0c346e194ef286624220b7c9492a4e3e442ed8dc3113a0c3441d41618bba016a07dc099007613fc27a85030732016c49d801b02de36f407d952710ba216c34386910c92588435894ef0486061ca1994dd02c20b4c0c4822b06e905860238ac081f705bc00d805b12760e640b0869301f60b9c48640fb807605842ff86b102de36f404c84f50a060e6400d805b12762434a1981cd01f60a94a2d40fb8f5a01ec07d4161807605bc02d893b0132006c1cc86870d163e440a1838d063254bc22393c9004e05846424319813200ec0b78dbd19c105be04c803b09ea0e6402d801b02de549c42e885b0d0e1a4442b936f02aa190c2c5416f87324efc086c01b0a1900ee1cc805b021a00ec0b789490632216c1af86b10d5a0e168a48eb486bf016c345862b033e225a18cc05b129224120c3c35f1d6905be0c3816f0d5a1ac401d810d0732016c04c801b05a60c64486885b1d6a4d7c196c6531aad0c6601d816f0d26061c00d805b12760b9e223802705c332145ee8c13195e30ac5cf94d525f61fda169c01b05570e640f4418782de1ab49b786b100760e6400d809900b600a40c388270b66141c211874329b9061e04c866d02de1ab4358803b021a0e6400d805b005224ec0c390db05563ad423f890d1212222419682428557176c2af82a5808e090a0c3c0990cda00ec08683990036016c014893b030e216c12180470abe222458e8908830f026401d810d0732006c02d802912763db412182a5030e067c105c3310d21061e1cc890c82c330ac36f8799173d00ee1cc805b02c2177401d41618036016c04c80291c0a05843bd8e0726de1ab410587430c8e2baa01dc01b00b60e640c3936f0c8600ec0f4c2c715ad061e08683990036016c49d86870d1633ec0aa8adb030e58cc2dd806911220044aae82950c7d061e04c805b003600a41cc810d030e194c255403b8732006c04c805b005219b40f4803b02aa11ec09d869112120cc4444855483d3215c0ab81210d2100ee1cc805b0132006c014810d0cda061c9b786430d621a4c49d803a827711ec486403b8cda0734aae85db0abe011c01d838d078e02c4083813a8077009c01d41878d0e1a2c67d815515b604840088577007a1a142ef90228243176c090410d8036016c49d8399013200a4043808310ba0bec0b786930d624dbc0f496630556005cb188cb502864f6407d8187104e1dec0f68211214233dcacb810d15450b1e04c865315c103ee0e6866d01f50aae0f4816f0d5a1ac404180870732006c02d8029203e15dc26c85830036) (ReplayFast.packedGroup 6 0x3cfc61582a51b5a0ff445280f706ca0dac5548a99173e0b844c181bb16be126c1ca82e9177e0814135413b862e2c62095d35f00b600b409192a91f96009c6518c85003631540878caf0d2e01ec28f85b71e3624c4620869119363cfc313934f24de093c6484123804e328c016801b18aa32149af807b00b641e40f48fcb107e048c5fc8b6f01fe356430f8c9b012a219c4368f3f0c9e30ac0958c910412147429e8cb503121dec0a98fe1151d04ae00d810f004e321462a8caf0d2e00b46098dad154e294c5528a7307fa06145bc8b4126be016c9a793771a46310413c856104761a1c3488b9f140605240dd806b0e3215e42d085d682474d7c02d807b004e41e40f48fcb190a006c62a810f195e1a5c0168c130246356407a8b9f10ce3cfc6158db31b59048e013802d18264d7c02d807b20f207a47e58c85003631540878caf0d2e219c79f8c2b1b5a0ff42248a9d130a0f4c0a1820a821f009c0168c1300363154642935f00f6016c46c810f07a232a409192f910be15c474e8da919ae04ec22396551afe050c4738bdd1856144428f87eb07ee55e47b88c4104ea0f3c7914123821e00b4013935f00f6016c00d90790a1a03fc23f8d590c3e02547e58909046a048c3a08d2f0a7a1dca091c47f1f9620fc07f8d590a22326c52a8c2b07a2304c00d8c55192232ec091823b0a3a2e7c0c48243151e0dbc5ee822106ee0fdc05e8a650efd048e07f8d590a22326c642801b18aa2dbc1e88ca918821c842e986931efd043e013802d1826006c62a8c8526be01ec02d8123010a34249548fcb120a111c49f8c2b054a02540958d591ba222941b380f70ada2a645cf827d1a1646940878bdd02b20122095cd091952328c9548905127e326c4208095054a30ac7e58447010a304c00d851f0b6e148462086870d2207ec3c68b2311ce38b475f81430ef62efc10a92ed17ba29fc4cf94628247009c9af807b00b641e40f481231f9500b600d802718aa32149af807b00b6143423b93bf121220fc0168caf03721a5c651812b10b616fc65489691ab22c643fa80f715462a945cf8a3d14e61f3c13a863f083643845ee412b80b601ec286935f004e321401681b9030e3cfc15b402d88ee4efc00d8c55005a05bc615812b0b7616fc34386911ab21a4c59180e101ee2e7c4cd841d05590ade02d8f8300f6219a0c3c02700f6016c00d818720f10ab65ee8d952bfa26d2155c1551969093e02d92a91f9611b404a808500f6006c28f85b70a4216c480f86870d221924a4b8a031c5a053441388a10ef60c4412e824f06e10a9695487ad1f950a666128c3b25da2ee20fdc1fb203d0a2e36d801b01ea08ec6ac87212892148a13ec01b0cfa24c2121d2b9209a1f7c3e888ec847703d493c42358faa467a104ce830c261dca0f4c1a3033e082c6ac41c9801e1ad20c3c1551136006465a4161921a4b8c484413b90be59542b8890d0f5a24144569497010a04ec0b08cd70d221fac47593d9016a0d5a09dc57110be021459787ef23122c8c05a9049251900b60c39079020a11ec016813a83730d6c23b92f907ca35920c3c85f030e2412016c155060a00b403e87e1123100b601686aa830f15c466a94f911ce0a243f5400799ce001c73a89c304ee0ffc0a383d682df24fc1304159873e593c5738205045655c451c826a82574efc23b8123a64a219a079c31b01e61382090c159184d04366258ccd18f901ee00d80610106021c02d801b2556009c6428c6718aa01ec657810d08de3cfc484890d1952326c4308e4f05be328c58c87f5154a29cc83385610a1a12dc4bf901e821b01ec02d810d08fa1432086c909121a21744b4407b80b601ec237859e80f7009c0868c1300b604849558c67003631546428083010e30ac286966308fa2184727809512fe407c03d8edd1f2213546ac861d01c203dc5cf867d0ab201249eb8bdd07ee3724726410d804e016c0908ca92556319c00d8c55190a2de45a08083010e0cf423c8857021a048c651890d17ba30ac72782df0a1a0c8c31f837507ea038407b8e25173e4d746ca8c91197626d43f98de313e257f43aa95ff0ead01ee043807b025601fa0b0c7d9233d056660c92711845048e23c859e82432174683410d863a109c086410f9dba0e9a086c2810a862c8a017c2f7005d03ee00d8122813312fc2629381085e0b040bc8442805324fc2378421005223ca02dc01b00c251a201dc7f324e20bdc91c898c806f2f3c60e8c5f20023012014cb230d02343a00dc09900b6006c37089472369006e02d803710aa006c487810d0076241200dc05b006e215400d802902421ac49b78d19021e252407d410f82424dbc02d803710aa1ac468c91012b160e6404c859d021e058403e95130642033405781a31219043e090936f00b600dc42a86b11a324404ac58693021a0e6400d8099127605640b0807d004e2434223819908fe409c170866d018e043a0b0c0370036026402d802907320434090885526de1ac468c81612202562c83c800f11da06e20b0c5db0ae214ba0acc05b10aa006c33d8822824300dc66b801b021a0e6402d8855106a41e48068f7b00223c3c01e8d590371043601b839900b62154b31810c81f70c3444f40639d422b5a01dc6f70dea016c49d801b094100de00d805b127600dc494890f00763704286404389323cfa01dc05b1276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1d790db1b6e03dc77583250b7a12145a8439fa48e3aac1f643978d720f6a1c2c655070a02c430486932b2e0e5c554439d985e2f847308cb2870b0e1450788b913e62f145f290d717c50e6645c8bec872f260c1c2c8b907090e361af924086cb0fdc8818e84807b00f432a88d3075a0da41b2438597de2f145c38be513d22f8a01ec365129e254449c86550f7a231c01e836901ee436c77583610b7a40bc4ec92670dfe3bcc242825b06e50dd689a93a286d324e49f643678d26496219ecc1f08aa2fb201ec3650f7a24e432a803d24b20cb46bd88eb041e55c49f6403d86ca231c3de87b306c20cf41b3831b007a35ec475952c807b19541b2893912a21ecc3de88c706c203f407f803d0c3a0c6c4a78f4101aa0da47cc836baa5a01aa1b4c31b0b3213e40618a07161a1bfc3c880871c3900f68fe84cf0c2600f43608599010e1e44503848686cf1ef41b087b3067a03f41b393a323fa019c36080d71e810d9e32a87b30f7a47441b38361067a03fc26e8365118e253c4a88939121e0cc436890570dfe021c1b486090d261b044738509252a330c712836b195a322464a8c45193e2e8c65390e30fe6293c6718f7286d303f402280d700ce01942849295062a006410e826906d222aa1b5c3d9289e22d45cc957718fe2f5c60688fb156a1fda1b3d1bb0d5e45f21b0c65506c10d9632a826d1b22234458d87b307720eb4196833d06c34874696433d8caa0cf41afc085034a184c9d1433da482040430480170d821422198c7b9129a3642196c60b1116028c00b8d2d2b021882195c66f0f5d0c662fd85f7017a1a5c5d18e7d19650c5e013818719610c362d9806a8603085403542a186560a8217dc1f90f36200c91b42eb8f62327c64a81f91b7d0b9e4f98e4d18b10b866fa82f1017233a2169c95b1bb50b1e5508c370c8a2e52161c54500950ade01a9394855f069414542ad98f60a9645a8c7085171bf400d87008503166c363427d80363f52135c02718ed093e7828c788487005c083423b85d6112c8ea423591de165439f41fb83f6082482d80d50746384ca3383530ede060430742098bde2a5c6f841fba77613f48cb8c7a83d303541dd866f26d605020e4c3810eb906fe218895111e106e662c8c6b1be249649f288d2835330bc5d18dc90589062618e8353254e035415f806a830f018463d416f8e82206c0b785bf10d20914aa0416f8e8209143f341618dce25820acc40d05ee24b496f849682a723f447f81a88277006c3f781e720fa466c0438083270900e630e86210df21bec05580391e1e21845ac412390be148a07dc7411e8a1de410a820d23ce163403540e3ac3a0e5a03dc01b1faa4f9492c80608087006ca03402998b2279464a401b80360184014402d80f6314a014c0290dc200b4021885f0ae2038c48280fb26bd010e013804300521b8401689051212218483c847f2ab1010e016850d00864d7a07dc0290dc21982071c57110be00a43708d270aa61a44ac595ec808700a43708063008603fc0e4406390c2598a021c0290dc2379c6ac86590e563dec291402d808600b40138063252632a2031c02d0086021401486e110da4d7c6e289050f6a53942dd85bf021e048a021c02d004e328c014890f128e252c49e8ca9185632bc3fa935f0a1a018c6099061193603ec552872b14e652d4ac7402d804e00b401486e120f2010c07181e91b89038e013802d20f2010c09d8ad6808700b4013907900521b844a3935f01c6010a091cd590cba107a087c477121103ee01486e1295224c2031c0290dc2018a049c0931eed018e23b93bf0b7616fc1f4958e805b00a4370802d26be53146e2402d810600a4370890f128e252c49e935f004e328c6578ca918561fd40218143005a304c83081bf154a2fe4539847d2cc60b8c64d897f20ce158480f402da6be00a449e8027195e251c6548ca30fea252c615801b18aa243c3708479005a14347e58c9b15462a9457d8323107e27cc7978b9f247a257c1fa8bbf27ae39345ee404380521b84345820b0e561872016c02d1fe60c7436f402d80521b8478c8ff30d260fd4140402980360184014802d121e018c430960b0085018e014802d121e018c68180fb2c21018e014802d121e0fe437a86f71d5e043a021c02d121e018c014c02d121e006c01486f1120a242417281e903924aa4949806108ce22ba014c01b00c200a4016890f1a0624a456b813b02564a4c02140fb805a1bd437b84a08053006c030812302a62554016812302a6295437a890f08da241c433802901f5054e016890f027622bc949812b021d04ee37b8ea682572174b0f41238036018456b410fa0f21064ae9402d80360184016407b9e26315a02dceff2b3900b69af805b021e048c03d8027005a04ec83c812b091e356209dc01b25f2217c2b88da919ae13a40a68a030d9e13b48ec412b8246009c642801b18aa043c6578697005a304c9af807b00b641e428680ff08fe05846c38bdd080604ac1458b9f04fa02f428e8e7103120ddc1b7412b804e321400d8c55021e32bc34b802d0a1a01ec83c935f01fe016c091847f02c2361ca6a8aa3147a338c5ee8fcb10aa32a45b78c9b16f22d0464882af12f236fa091c027190a006c62a810f195e1a5c0168c1326be01ec02d8ca302464aa47e58447025635646bf85610ada326c04a813b1952) (ReplayFast.packedGroup 6 0x60a02dc3b51ae50136213831d0586253c4a88939129a013400a80170296016c06480cd05620d4c1a783a324fa231c46480690c160a9c28481510436021c24440c98296016c16180d9009a24e44a880f5063a109c0e2899b01462724455841f019212240428ff50992062630f865f1d05032621380f50586243c4a78939129a013406c814b0b1e0714051801513360ad40648af7140e1a4c18e841f074634fc4e8835104aa3584179862718da31d45c98c4918de30d40dd84428297062407a8427063a160402481db01b2013400a82c3129e22ac56a82b5029602a40528da506a61e8c50388c711921da436385930abe249215ac31d084e0fc4287806500d20ad43638a06838b036402680150586253c18e8427069e01a403286c703890ac602d804d01b20b0c49c8951129e0c7421380cd1dda195401e848522ae37bc24483f1010e02a4534418981b2062462d425987460d4a0edc04d05860c7421380cd1dda0d4c10a88c91af618220c4c2c31272106406cc04d002e0054161893912a201842d08cfb25ee52c43ee90f080b7013400a831d084e36ec052841d069d0136161894d01ea0c74213805b140e01340c481db06a603644cd8f8b07e21f6c45541db85860624026806100b6281c4a6893912a20c7421383b90746076cace806700ca0964455429591f6212463a41db863a109c15f8def04324b041f883e50b3a00640ef819f00ce3e2c24487ef010e15d20c4c18900b6281c418881b084e0134161893901ea266c28787e32b21062618e805b140e1e8c3b388aa809b016c50382c3084e01346d2882f01aa06243d188c90ee2183a026c2b100b6281c17f804d0586281c4a6893903b620dc2cc925913b216542cf88c71c263e8a0edcaf701aa1822026c2c3129a254402680f5063a109c46488c50cd60d440c4804503b637bc410829505b609c217fc2c30562016c5038939084e0bfc0c4859924b244c217fc31d07e2232430386090b32218a158c05b140e0b0c49c842700d21f8c0c4405b858624e407a831d084e239c2d0835d00b635ec15887e306a1016e02d81db05620bfc2b484df0e8622aa2b4c2ff01b201ac1a9834f0b2e231c71442c3884e23cc2b482c30b431abc0304569884e23c4479859b08de0c7400a84df1e5a01ac70880a51cd1137e032817f069d0b0e21388f111e6166c237831d06ba0ad46bd806b00b605fc0ed834e81eb0c7421383bb24aa0d441a98061019e03142ce82b100d603d4478859b11e503d618e842707760d4c062835124aa0184067859d03b60bfc158806b121e253c4a889390586168407a909d0b5a020c14a8af70ad21d1c3f3883f09be0cf447d44df884e0eec92a894f07d22ac451e831d084e0eec1a980cf24aa0184062859d06a2076c158895112720b0c2d68083052a2bdc5038693129e03d405884de8b5b0c740ad89c90912371a17fc08100fe01f42b240f5863a0eec1a980c5019e4954030866301ea020403e86ff05fd03d618e88ab1b061d1c07a815b0a1d167618e84270b39168649c83bb084e49540c342c39272109c1dd925500c231ec1dd8427129e254418e835105861d7a26fcc49222e316a161c4df0cc6149407b8263058618822cfc31d084e0d441a98ea31bde03542ced3832581165618e8427077229d4a9683530312033406a88211c22056c041819f052a4b022c7c9511272162ea278c2e88df0c7421388f111e6352c6d2883102ea3bfc106850e85f324e41da81bf0862536c9ad82f908de1a5433887c285f310c40df83b512720be46d285838eda5072237c46f098224240bd908288df11c423785f1098e0aec1894579993e15c600d8c708aab251474c8e9d229e15521bfc37f223643d22a9c1bb0c961c6221bc43711e1004e40d87412319004657b88f4801f0044009800f1446154a2b6c3a908da0dca2b3c66b05a515962aa800f0022004c2a98a23287115660098011001e4a6c2aac01b16cd154e0308b668a87150c468454b878639cc2a1c8d30f72259228fc5bd0a3e29e229fc60b0b2e3d02176c66f05d9040e0d28d3102050236046804d04d114f662c8697196514e618d93408a6317bc0308c348a5f4d6c0df8f8b050114a632a83bb03d2034c247813d02822544298452587760c6c77990cd03322c0a290cc4918da2dec63c44438ba6110a28dc8b518f51436987909084b322a42128ac510c60fc44e487db04b1141e35c84ef221623da278c3ad203513b64ae867110f113a601a81810e8e1de42cb84d10a7e01aa270c4fd0c1a00d43bc44db80362fb460f8c7518e6215481444d596ca006c5bf44cd97fa006c5f644c59e82182c28286ca896f3c9482593231b3a13f407d91408957195492c860906c20edc92086f30c39128617b878d0ba601040dd8719149e29444eb8a211e5e3af429c877d09cd12669f293d0891f19bc0f4870507964bbc2cb86ca8903199c8fc447d8036307a22ac01b07b5112e03286ca88871c64220d0e9149d108e6ad8118883f316c20cc8b718f5100645f8c5a87ff0e6463d43f9863a253490f842711e233b477f817514550fa60308c6c87cb0fc41f5819f25b50f8689387c92a410f7e8348cb287b731bc63c87f918e50f5e06c817f11ed0f4e5c88c5d1daa30721e8cc5b079f22fc5f643c992b221f21e3c8bf18b90ef63dc8d60876f0d8430980852481)) (q (ReplayFast.packedGroup 6 0x305c2f780d7174616dc61783891ae21a4c30480d1018e0c3206bcc1708061d043ba81ed1c462f0c466890f071e0ccc6b889f30d262a8c30488df01ae019448d830c828725644ae8cad22b630ba06bc7410eea1dcc19782170286035c0e041c78cd6071a0e0c7410ee61dd47aa8b270d1a16ec3f4419d89fa01f20cac8d311a21edc4b24171910e221439f819b0e69035e3f88019002a180c34980c302e2065403480650b66142406b8c95100632b4ad785e303821b8c39b41958c061fc406181710d26065464a8803195a56bc8b1917a832b180c3f880c302e21c0c2c380150d2617bc5bf8b090a0a0c34431815f1b021a8437188092b5e32b20b8c7030b0e1fc446c85ef16fe2c2465383df100216cc350815f0ad1050e46d85870d26322463d869d0fe2030c6448603016223640e88749032a050c0b8817d01a21a3c1b58ba3066a27c45068027196222ac8c281dd17fa1dd47ab8c9523a230bc40182d31959065646c81d10fe2030c301832f06ee0654345819d01a22e8c1c988d3196106763f880c3002a180c1868c95100632b41c895ae832b23640e887f101860054301817122e60c3464a8803195a56bc8bd819d032a06848e8813f0a82188c89841d18fe2030c1ef879d0a0a16cc43141438fe2030c0e880150c0602c45bf8b090f960c3464a8803101a32b473a95af137a45340a18c1702aa0c120a1c33513de261416581430d160e46379913086d7305c2c0879c857f08841128bfd075e03dc1b891210a3a330210cc94f203906263a6886d13a62f0c2d2879b1eed022e0c483b1063a021c14789c907d611cc172808b06d60d5c1a98b6911560e4410c82bf0e8e1954034909b00c215d21c8c087063a2da4455862104320afc3a38a9500d215d484d436b863a272414783eb08e6022c23c8083014a05c44cd85ad0caa411c69686dd16d240620c4c31d03120d441a98def07d60fc40cf84250ab106261d8831d07460e446f7829106ae22ac3a3807d2a9202941f684630ab2069c0c4836a88c70214231848887230fac1f88391033e022c2ac84638df23a74464861e884b02940b8899b02b6195437789d124d90ec618e8ab908360ed46f7835307d60ec41f8846108c6156405281711336022c0ad86550a3e18821a5c425069618242cb860a8baf11cc4fd424785ee1e6c12345bfa6fa2534360921e827b19bc1dd80d3027916de62c85a78cde167e1e088d2861b181c8a085051e8a0c3454541b98d2606e463d459d90da1c0c61794d125d914ce0c38c6b0a62311464f8cad0f1a32242e983c30cde234c1338c950b3a327c28c863109ba14cc50f8de31db631ea2cec9d918f514c624e8c59273e00f47d144f38cbe3e8a24ec5ef030d108633380611f2d0ffe179804480030184362800107cf24e4156439187e20fac0cf8488852b0f1c638400180c21b14000810b0d062fb4030840082170d0c34183fe800301840858001075a2fb2000c3e900c21b142108e79006213cc55b810b00020a5402686931f8a14c424e839117ee24dc5f2439187ce0e4224ecc6f093a30d2298d4d118de14c424ec49d17a10e460878391068d12762758b93183e02f40dd928b0bf910860308c7100c20f1e45d8c5a821700c4000829500c21a4c0858fe71cf242ec7f38e7918da0f0c61a8fc5288213ac2fb8d63149a3e5c6328c1d126e3b42085c03100020a5403086c5009a1a4c1e38ab718da2e4c5e88c75021624dc60f410ba1c2358c5268ec102150f1e0188001052a0184362804d0d260f1c5c988bf18ca2f3c60e89371d810a8e7c588f0821b2f4460f8c6d1d822e4a018c061189100060308c490da20a5403086c5009a1a4c2108905021e2424172844708f615646848e7b156e13cc73c810d1486358c4c98983149a167463a8b9318da307c2d38d950376154c49b8001006206445f3849d20261c6417782a3163d154e49b85528b3b2f6c5c28bd3159a2f242a98bca821b2f44086859ba1c22e4a210c061084231ea2a9c5d30aa5108603086c5052a01343498420821b17e42fb80bd021a410c5ca44f3956e189c73982c68843427455b8bd1183e31b461a89230c7a0e6496e91231f5231d45c9897b18dd0a5603086c509e60efc2108fe912a21fc42cd93b70d8e111c230846702f6131c174830f18e231ec6368c7517da212448f8295213a0bcc61a8fc5170231ba14acc75123e212414a8ab31e5e139c61a82f30801166633385690c124504065c0cb00f916567bd8cfb00f9163e00d83dd80c23f5208fc4af0636519c959811f0146552474f83dd09fa1dda2c0c2912ba915a691393d488cb1dd43b982150a0a01aa217c0d50d76182215fc2bf04310ec623283ea86d7069c7d0407f92a2363a03ec07d00fd02061d89087085e0daa03fc08100fe1562287c8dd18f105260a4868e89bf4fcc81544c997222ec46198c470016317a221c9451aa9109e00d8c74883f234c9d29094883b006c20e87e90fce466c0349166883b006c40e881f22ce466c3f744198df61e5a1f2d36f13d90d7635c88f285ff1ecc98f42db96c6250c74c82c38ab21bac74d42b5876a257446a42b18f622ccc281830324fa0a9e2af872f232509564a188cc83b72eec1d68bf4839f196c59041c588fe15620c1c8f30d7e3cb20aecc1f23ca2eca0a5d04118a503d63d689070b822422064c15d039e) (ReplayFast.packedGroup 6 0xda059c00b01ca312201bc0b31891002e01b800b27d903761b7836d208a0054118400b80160ea4003894d025623c447780dd0d7a32da06ec25d000e1edc4a680dd224600dc3dc85ef00160ea4567810b202d04ae4158893196e35f426340dda26200de00580070f7225341a18b0703c63aec8148439169e216c157400b83520d0c73d81a9000e2534095800b23d634240e2400b8352253409580dd006e089c1a185ef000e1edc3dc825d072219e46f6823d1176002a06ec03703520d0c2f780070f6e1ee412e83f905ea002a01bc1a9129a00dc0eb843a806f089c0d48343000e1edc3dc825d01ba08f445d8036847b2f5c6458c2517720cdc60640dd83520d0c2f780dd1cf5089e07280070f6e30d206ec94d0f4a4e341dd80dd0686039400387b9063604ac9d883110b66164c451885b0c5637e407941d7821e0ebc191847706de06949d941a981ca0ab209bc0e50529042e4d8831b0b6e0d3467a40e78d7213bc2839151242903964a6870b00c102ce4a685bf19e5026e2f18bec801713245e74007929a0ae4676810b243e4e344798435119a0cc4005865f001a19dc00388f9215222dc5e78c0518ba2e4409b8abf1839025e45b8c1c800f026c4a6810b271a233c15c8ced11e610d4466800b0cee003432f83310c4e0ddc1fa921f02be20543f8825d000e006c312400796122d1c5bf8be1192a32246358ca7182e2e8c6178bc318b22c9416281f903523c9c17380bd037616144f789f701ca039c2728a01000e3774723827b023208f40eb400b8662253446688cf01360ae4676810b11e610d49c6800b012e198c1d78e7a812f09744a683c5012e19e43598b45016604ac0e2409784ba196c1a184bc80170cc44a688cf06ee233404d82b919da042c479843507ea4e3490f87f104ba23e404b800b0cb6128c33183c506b6089c2a384b306322e2c5e4849318350c6625987a106320eac5e64319924613ac3aa8a6313f2260c18c90131fe22e22113cc31218a248c113400b929a233c47c800b075e3e8a005c94d119e042c47983f5271a026c15c825d066233b421a921f0fe20f8463783770e7a002c24143e186620182005c00b17a23b341d5ce451805025e47c8331129a233c1bb88cd01360ae4676810b11e610d41fa938d243e09741f0958729fe429c04b865b0756120e5c18baf17624ad45d243ab8016113c5e38ecd1805002e5c58bc90016306a04bc8f9012e307c2278c068663026c4a6810b119e0ae467688f3086a2334335870b06ee1fc412e8c6f0e162ecc385938d17a21c2c47983f5243e07e46038333066227d460c8cf90f421d5a198cb4d1c8a30ea18ccbd3178e0eac5e440af815e01f204dc94d25ba120c466809b0cb63e8a04dc94d25ba120c46684f3057233b44a6810b11e610d490f92dd09060f844668627119e0ddc73e938d07ea0974198831911722f945f78be31246026a18ccbe11912316401482c51ad20c62198c94d25ba0cc473d4483929a4b740f140b381660e44992410b857220b440a825d129a33c46bd810b110617f41a18907120a130c46784a705ae0a2c188800125ba03d2085c2b9105a2c8c4a688cf09060eb4301810b1f45180e241894d119e0eb40f144c3920e069c482448389062534467825d057220544168cf10bfa0d0c30186231fde130c315c5590516217468e44c3905a33b40bd8175164600d43f884c3078a37f4312cc711f12301c45d8bcf17622d3460e44c388e2130a311c94d0bfa0d0c46688cf057220b46bd825d102a33c433c83af03c5180e8038d088bfb0ae412e894d119a20b46bd8b230d261fc4695862718de31c461a8e4b1891151e6118923168512ce5d58ba517522e0c5d7844f12464692251c65f0c222f4c5da8c371c5630847228c088907253446783a30877078c9f642b9929a23bc4788181119a10ec0358cb70572229c39485b50cd616cc00d809688772534467818100d2120c35e86c10b2612cc4358001094610ea12ec94d0f5620942a388cf11de23c40c082b9096601ac2cb85931c3e09744354547904a1eac4a688a7119a23bc4788729090606042da806b0a8e0af470f45f7928a19ca2fad32f00ce05ec864430781060c1a21cc12b1b822d8c2fa439383760e0c1c9428191e60a0447842a388720a8a2fac6eb0ab117b674e8ea11f3e1562231cbcf17a21b5400d8be087630ec423145e580362f4212ac65b04a9160e2c18f4487af22f45f6434d869a0f5a2f1c8bd18e117763d98e508b6f10c4676882d11261d4c81f45b391de42f447842178e8a085a2d6c31f08df0c8403e400988de206c8b78d4b0012060407d43918dd60e422d2c7a725d9153e48489072c8615062e0828a8a3f1eac66344e992a23ff2260c7b31ffe406c3bb854f0089122626084c705ae0c4a231c7411036352c477818100d60af427491b6884b1d043f68f55164e4df40008e8c876320844778d130b2e004a1c9ca570aa50e46376855886d702d43f5430d8cce34f20e8c7b9075a537c469418ba5f6127a06bc1c7188a305c3a687cb0bde23344878e231786035c3f8870910263d1440f8cb3195a40bc20187930f4e137455189f31442062c3049227191225942e985b71746192c87a418b81620344798833481af388c3a0832f0ee6141406b8cb303821abc8dd818b1d19035e3a0877503da388c5e188cd121e))) (q (q (ReplayFast.packedGroup 6 0x1ce439f86eb0bcd065e06886b10c1104f60f4806a820f034c1dd866f009607a477d813d032e0cac17a8107223a0c84282925d216e0d5217ac2f51dc10cae09e83bb0cde3bec0cb832b0796041a1bfc0d31a850dbe07b836086d319bc4694343a3a20d0a1a6c0c316b62b8a1a1cb5b15c61f9a19fc37b0f12437219bc42719590cc618c8429131235ec477431991e61b0c79643118cde234217dc42705910bd61dd866325de14a43988efa85d7383419942df8d26452a164c96719590b1626e8a44855b10345208e031691080601e820081471ef465690b305d62f0a019c06111a2243c4698781012e006c24c8b330f564f9430386930066329c6598c9f188a322465687f50ba6336478a403380c2234c9f286070d26182c04b801b11a212643d589651666406c02582ad121e097477c8033012a44c4368832d1de606ac05194711585028e5538a530e2a22d4860403388c236e40518032855b018446993e50c0e4dbc04b801b11a20ab43d58965085a085472c93ec8573078c3e142ad80c2126411e89590f850a869b786070c121e7427f886284f7034c9474271917637c212ec01b27d909463358194847b0184333886503c508de53789710ff24ce47bc87cd063a1a4c2b09276845319541de41e380c2025c419822704521e043de80c30036025c9e891b127e6078c3df8d0524b21a4c46e8aa51e5e08dc6538cad193e1c446224237a7e60f642458a3b12cd08a600d8df7012e018400d8229040244c2101c20304e508a6030866711a5089e00d890f28522bbc33393d1077e030c46a42018caa364446983bf12c9078e04b801b1585075e5ca837d17dd04de09b8b87178a0e2c5f2413f8caa04fa0e6cc2f17c20f7c66741c5898e12fc0cc85f0827f006c7d1409780c2025c35792590237006c8984097812e1abc00d8dbd01b33d0489840978d5e1b2408d801b185e025c35786c90036046c6178c27000e30a406c8bc9038a253c487803d0caa49647a08bab04021e7405880d102aa07340eb813f18461ea40fc8d4d23e9046e0e2894f0d5e1b2400d811b194e078c337860723761e740688155039a089c114813f81ee04fa113c11b00361d7c65341e38236006c65380d904021954a87411b81b2001c00d811b195a078c10086551f0d078e08d8007003632b4357866f0c0e46ec0638227046e01f426981e2846f0e9ca3b42278036001c08d8fba84031abcafa41e39c4a527208dc11b0caa1d7c0f1411b838a253c35786c901b2006c30391bb0f3a053c0aa9173039a046c9f6813f875e3894469813f0aa218b208dd1bb01b21abc303879d22e6046c0e2894f03c60554364814f039a0da4779875e83c7071448780d90d5e006c5f081e30c0e46ec3ce814f22e6075c64a8201178606f4104ccd9193d08064a78007007a14ca0f1c01b0411075e2828da526fd07162d08061095223cc337937d14f610ca0e0c47b0ab106a632d8c5a81530c8c23b810f120e1704b21886726960b7c31f83f3085602a40ad41918f5637ca0b7cb1505f62a8a0b1c7b302c5049660f933d17250406506892081f703ec5c58763170903ee07d838f07162eaa07dcbc9072a2e92073c6f921e503965ed8ba5170a2f4c2508bca8027174c17b85a51502275c510837e80030004003874110360394073806101f60ec449c88c5129e040440d8741048a004c90d87e68203187431081a520ae1bfc2dc87e681f703943a08007001224e4462816f15aa3d4c30e8621064244b2073c81b000e19544ab8ad51272039c92c832d205e013407d40e78e8213f41b080ab14460c940f381010fda1fa404195e481cb206c00081cf087e0394073865511a62b5419f81dd024a0a848dd81c081cf1d0440d8773087e34bca25804d231503963a0881b0ee610fc27e84fb09a234bc0268424800300f43d981cf142a00043a18191008a039c072881b087e1dcc27d84d10849064600c801705e6197c28e83ad0c3a18840d2871a81cf00f40308c490f66285401e81cf058e13a4003806100021d0c02280e518e631c40c880e717a22e4c60f80bd071631d461a85fb126e21042e9878d09ba1ddc3b981ed0fe221c454089f31da5064601e87b3039e01846368d63149a290c4c98a3f1e5e1ecc50a803d039e0b1c274800700c200043a1804501ca31cc6388c7515d22cb45b28c1f172630d45e88937108236540dd85d30f1a154c27387170b9e0fec34c85ab032234e2072c7b304ca0ee429c400181ca00020b1c74505910396072906e80030394000803d00c21ecc0598c7b1272233c1288d290e8a08dcb1d8f8481cb00f403083e71f51000601e806109d21ecc0e780e5000231b2072ca15000e0eb4179804504e2080416b917512fe01f2000c03d00c22fb43d98a1509d204ac09b800101ca00f40038061183e2f445c981bb017a31d4603893706c904de0b1872d179104ae3d98a1504ca0ee41ff40e5807a00c2000c03d0f66073c00080e526f1039e01e87b3039e0fa2072c03d00c20f9a059cab7127214c201bc097185d002e0038667096a2342003c00719be02ca003c43b001603944a68137000e37b432a8c48800f253421d813722460d0c00580070f6e1ee412e80370256313c5cc8c25181a56a45eb8c9f0caa27c41968a0d06c227a407e80ff01ce31fa095c1370686039428d410b916a2f0a01bc00b01ca) (ReplayFast.packedGroup 6 0x2564947441f909621bc2a491c0883b197466043ff81fe544202ac66700a90fee05891c682571dd42328215041a04aa1f1c94f00150f7633793448643198c19043c98f62381a1c9c7ab1a790e160d58ef286cb03f41b042178a063f5c2f48e070ef601a410b43498cde235a14bc539052e12bc193c74300f90c564a092dc856f0c6415b916e81bb414470e80dc86270eb42a141378caa22041de85c30f7204dc1e4838485f33d5409442f5980e303400d92b685b71c1403042c7843e0b0e0668ad485731b6474742558bce16c4372861c8487197486c40a9803602a206dce2101b5086e49b8392811f24dc04741eb90b214b20e9c92f1ded071e48a89c08387001c17c4159871205620cec37906c905e63c783e282e70ae413e41638032058a00ec6350039052e0a58a6682b724dc2d24157863e07aa0a8c3230bad04963e28096819b0c94092407d819a01f20a5c15100f903f607e807c818f031c03e40c5818a01f209ac15700f9029e053807c814b029403e4125864e01f204ec09d00f9005e00b815a802b00540ad40db97722e6461d8c9915da3092016cc4f1806052c016408f872a1282031c08701060a2c031407980f244c43f8881310363d140af8027024e050401c8079011e250c7d48e7a819331d463c891318f5023e0928c49019231d412780db18f223745518aa5154e28f47978a53026a343460f90bb0bf2008462d8c6d011e1b5c3698c71165a30d43c6869f1a721e7a09acef10bf234042cd846281b7093c28780c918ea093c5538a531cf604d406d896b285e3b4461988bb1875036e5538a5318e222ec1e940c9877e0bfc8984079807205043d98127004e3d1440f881b10261fc43a08173049e049463c807909e2197c46e8aa51e5e03242aa81788193093c50a8c791c4a01141d686c5087a2f44aaf88ab064e036c0648c1f01060c5413981ed05d60e2c5c94125921e3ff4a1640799036009c01c8173049e05043d98a15024e204c3f893ed0aaa50b40ce8bd1026e049403c419d804e00e4624417998f631d46388c6d186a2124993417382821ecc12a865b1c4500e60a087b3024e009c7a2881d10261d040a98173142a195419684f109fa0d8401c82010d76498c1db92410dd24e8a01cc8ab255a00e20b9c0270529054e3d981c68283017c01382a480bf009c02f8c7a81eb009c63d40e58f6225ac1d48d55202a243c875897c81572a841638c4a80f32f4c5ca8c21017a01e202fc05f004e026a04cc9451d322414484885f08e2159202fc1270e82017c3d893db21a213dc8c4807c80bf039440d802701ea02ac36281271e8a1d0402f85ed0cc625144648e25159e10f40a0405f81ca02ac07a8127004e207c40e881b10261fc433c83af00be251474c846d06260262072c81b004e03d4055812710261fc409980e512d6017e63c8e2105f650b460f8c6d049e2ecc5e88c3505ee017c09dcfb10f3d039607a80ab027604d4409881b026650b4013824f024e1fc40248c5b02a631c463c8c1f01f6039402f840d15462aa451e898315ca49245c9415382764f6c0a987b101ea049c40f88130e82434410d808710be25dc149890d0fde107476e855c82a71ec409d80f5024e204c3a084771baa434410d841f03a504ee2f681331036009c07a80ab0d8a049c7a287411c4a22ac8c2843d064e01f409d90d10f62231c190814181b60324041847f01fe3ce209dc76b099e234c1b1862081573d143a080ab027622ac32a8325064e40bc27e8a2282770504055812301ea049c40f87411c4a22ac8c2832700fa13f486888c50276217c3ea8527069104ee09d89070ade18520a0c0ab1e8a1d044559185205e0c9c0ce4133928a3542055c0ab02471ec40e340ab804e3d1440e87411cf622ac32a902f06c213f40558a230072079c8b381230fdd0346068866f027103d64a183dd01ea3a8423f82c281eb0fec1ee82db1286009c7a2881d10261d0407a8133038619d4894804b0bea0bd437383910dda240c0bf82dd0fde04e412185748267049c16d894325a2196c73d4127ab262b5418d812702c239ea095c6bb0b31049e56a831d0636564c013881f1e8a1d040a083b904ca084c260901b1a1a17743d9812b0266049c09883591c7a1ddc0b9944b0276218442f815316cd050656a83ff1c16012c0a0831b1cf505061dd8f45019e198c6a2814102f2160a1ffc81b004e2b5418e831b2b26204c3f88e7b0aaa50b463a8bed183e0ffc5d9918105ee143460343ffa07a2e2c5d5838717c90fee4a183dd08f611e416141eb841a07aa1eec9431212241c430839087573c94823807c80b319c42ec855e804f207c00d83ab029a009c1fd83dd00b10fee01387411ea6010a1f0c53d19110f763a083e107b90fe63a083dd9156412c2374027804e006c7a283f907ba065c337865726990fe62c7801b103e4dbc1fc8fd502361954804919087f3207c1d583e126de006c7a280871faa464c291811b0caa271c25591852a39053600d83c5029a4614a0343e9803612b21f0c57309fa0f920a6c01b078a207c81d814d00fa51447bd414d903e40ec7a2814d0d1655141e2c3c5103e2074431848100c10f1640f903b0d161b7408d40d781ae2f821d5c27d00c23d140a7881f26de1a3c2b983a795aa0ca6194871e865722a41b881e525650c8607b83af00962b3c292936485eb)) (q (ReplayFast.packedGroup 6 0xa6c64f88bd27a62ff214dcc9f152e22f4635843b17f9015e24e8c59066e07340028237188a1d345d18ca7195a32cc3fa942919122dfc584820917c2104c20a88dd0d36015c50d829b17860ede3d98201223d0a6e32585d30f4e010451d94ab099508de1818b3312ca0ed41df8049042d00160e68ba3194e32b424e833719661fd4a148c8918b22dfc5848209192a20cc7bc8c7b0d261a7434d81e317861e6c11b8c450cd6181c26e80c30eaa29646f18a6d14fe348c69291ad2afe21c47d6899500ae172c61789e7145e158c002829b079a51cc1da88d2846f1e6c3fa83b714762a0453f8ce323ea1d545f084dd076a465c11b41cd994e32b424e833719661fd4a148c8918b2082420e8bc3039a31143d38a3b1502338c2128c951ef247d43498cb917c110961048cad066e32cc65387f5083a2f0c0e68c450f4e10941e083bb185e2ddc5f04425893a3164337803318f5073624e833718b2073418187b10b4e25920e6c49d18b219bc6538337196650a464a88331ef231ec3498cb90c0e0734061859e883b127419b94291966322462c83c3083a2ccc1b9441d994e327c65687f5188a2a5c6f2878d18d629fc1768e3d192904be3d885031b2e04bc9b6419992a20ed421884bf098e066425881ca876f30bc3d3859d072e2a1a183c8bb117a31ac1838bfc82771fd409d4397872a01043d381bb0c96174c6ee8a2514a6046487a855301623ac21c8c3af06d10dce0f18c7a86bb19547a084650c1509a64888c72838b0c746cb865511560d2c32a82690c161da41ab412d8cce253c46886b9072e0d74005860f025a4df20e1c93902c2025c0e183b90bba14bc9ad81bf163600d209cc66f02ee031c09c40359af600d415d81c4807731cc61a8bb318de307c01d8c48866f025c63d427b8cce1c9209dc13b1e3107a61dd866f03d209ea104c3d9066e082400d8c71108231ca19bc3d9066d0d8e13487610c150d4e19190471c4a46142ca813502a21a3c8868559229a3d72193c6550cbe2364a3c43178caa196c0128f0485d303a4a4642d9a2e60e7a16bc2d7042a36c4305835309fa16b216bc35505ae0d62074c8d915de058479440038182000c07442178a061ec4335855f0ab616c410b42598636096216bc8a909c216b2134c745064d08761c88c72811b017432d822b05ae023438e86b70d7634b49d1921123f6182a046c22b00ba4964931808d099e142403382492a920d82046c05d0456498c92c91d105ae253c4ae865b02c2277c31083730dca1ba403380650ab2490441e8509252a006410e808d11a60d8c455422d916a05bc5dc40ed996630bc64a847119590236058890f008a231c3e18eb3045a09a4859850b05ea023417482d90fd64fcc18b8cb301da30ba18bd44f07ee113c1c583351bd6125a16bc05d0cb60c5c4ef86210dd20edc16b924108550ede32d8d91076e23421b9d3450492547218bc65b11a236441b98317076f0eb43e143738cb647fa18bc05d076e196c115805d065908ae32d822b1b22528446842d78cb6277c31086e904a749044cb85090c1508ae32d842f00ba011411589df0c421b94374871d04a6156493192410746384c3e18205845a4f5c16b8269041e081403584f901f908ae32d81610456384c9f6422b8cb6017402288c7062e094c3039227076211a43e1831b2a5a57a4116822b28b10c5e02e91fd099e1adc2c885ad05ba1b9474188aa85bb196c21787251a5a18bc950425b985e2f0ca358c9e8487411c062412180c20a9202ec42500ba253c39d405d82c211e409093ed0cb611a412186e500b904860b08ac305ea10940b0846f08f611e41e1865b1ce62bbc17d847f092211a407b841d048611ac12286d10dca096c3098e830ab20dcc12984471a3e0b7473f87ef02422abc18b848387b223ea23fc35b27d911ee4ae90ec88f311bc21287c288e305bc5e14425884a11be24a83b0884b196c133804b084a231c23580f7076111ae393861e884b40741d8c16127d90e465d981798fea05e20b0c161072108d640194f4825b04b411a412192e2378ca7a81211835002600483b08723006c14a4387a5762e141c38bc486cf2e4c05e8c488623179485943078cb64822083c10702e2297c2e1945f0caa0c444ad83a9060e2d3c75d90290b820aba188c17129be517a0e0c85b03822422176cde312e21d5446e84dd06cd05c65f988b50999041e216842517e2041c0b88bf305da1e245d34171a15a2f949cc8bfd122e43f408483c307762e9c4f58fa6820f10945f8866f021210b45f3810707820f0c1dd8be5174e3e9c3d08e45247e10344f582f51546243c497891711c62fbc9ef88cd0d260e44a40817110b61562083c42517ce2fc42168bf30f0e11ac5f28311121e22ec5f58881020e2e9c4f58bc488d7256c87688bb17d5109633783af215e517c46990fd12821ee402584252166162c21692f1215e243c33783af11a61e044f5810b177111a63748d5688cb165c94a43a187424972231cf7511c1115603385e10b2e48d221fc655075e0e8c196443b8caa234c70983af065910e606193d0886719547b3442d91b210b41ef88b50865039e7b3832c801f2c1c073914f001d0e464a38d670722241221ac6f30dde1562219cc8b0ff2325a09bc655273a04da216c8d908a910ae35b8f40884f11a42358558884b034c33790af03d2) (ReplayFast.packedGroup 6 0x192c308851100b213742678c9f06c21e540708537143e289c4b88993012630bc6a883a928be25444878d97000a32cc3e183a7037214143b782f525a62a7c5f0409383760e5408b40598caa182c058905b178631145d18041001232243258c9f087610fc196879511a20c6c4878059192a1f0c0038057196630bc0dd8395023226d499c89d1194d016632a843b0f563fe463d40578caa039a00bc655274618840d28252801300246568959030e199c11b8017188a2f0c0048cad030e25645f080590126015c5d14093995a327c6358519061a1eac64a81f9008218e40cf87951b1a291202ccbc317c200246568187061a1eac64a81f9000e32cc64f866712b2005c62288d106ee01645d1832d008213745558a45044a298c5fe89f914be3d4422a82f5252a389202cc009195a256402bd01d20b5002602b818710da001402c8c95001232cc049895d185e04545f0840d17860e2406282f7121e1d0402f812b03da2c9c0ec81dd025a416c06b93a9118e3cf2096c1dd0eca1fa42dd886905ca3fb492583048257031400c886d000a016464a874102521de4282812b052207f2095c059192a21b400287410ef214140498775118e04a4062801912ba416c19281fd051a07841b683710346121a08ac0c501262574617890f10da001402c8c9500121d0400b8c4517861e9c096820d063e1dd43bc88c710a20d4405883f502fa04ac28280d30c0a15a45d1905b050e01041ca8157044208bc75e89db1b5637745088843088e36bc07081150c7231ac12a881105b904ae3a08779003246dca25876527f90316049886d000a016464a8741018a04b40c381fb025615a4463821505ae1de427e807c825b21b40028059192a053463d40c590da001402c8c9500be21b400280c518f6018424080610d4a087c06340c590da001402c8c95001232cc049895d185e2f842068bc307121d0400b8c45174603143bc81ed028633444ea40c5974621b40028059192a03140c384fd074d031626e886d000a016464a80091966024c4ae8c2f17c210345e18389121e005c0628c59289602f49288e7118d631ec349958e818b21b40028059192a0a6c06b409380b232540c38667076d00264a78957001101660c3886d002e1d34046911e802f08644ac8cad04b632544a78cb310062574617890f193e2f0c3c4852b0e062c2400b8cf91bc62a9453f81890125005e64f825b043225644a7895d01da2f845a38b0916fe2f0c381852b192a243c6598c2f195a00143e58145063a200c3c486711b7e1f5c3aa81ed09ba005c46f83f506a2231c1dd927d00b2156c0458e151155005e18e8bc3195a30bc17b8cb31006001464f878916fe2c245a38aa515523cbc4c1812d10f6062441f884d0afe17545188a33133233a40c2815f035a104424f849b06ee0e541c0844706aa2e8c5fe933b1c5e034c062823100c2005c0a8414585ee200c3c482f507fa53d4579873315462a9454e884b19c63cbc4c28dbf0fae1d5443d81f10afe17545188a33137a2664674827f089a05141ea419f98f613749e84015833e005215ac31d0e920d2c03e835685070c741d5829115fe160210cc21917c219c411bcded20b5086612d92cb0f6e08640768671046d096e8f98959000a017c3a087b11c0e061a11bc16d18f507f63f487ed0b7615d20c6cc79183e2ecc4018b7682db12a4030400d92b20032078c67712d61ec46f993ec8147028c349919281470fec222400b946a0bd2002c337223e002c0c380e5194e00145518ce313e6028c5f08c45011a08646178cb3081a2bbc32d8cad193e1e34711825a814732cc07880a3031903c66568be1196603c45d1865b0fea30bc1c5839d0162182c8e384dd192a3dcc64f40f1a41644ac6178bc302f2327a072cca7195a32cc0028aa51e5e32240728c451bca327a072c0e51786061c014837281cb002c5f08ca7195a00145518ce323ea325401483e118b2322465980e5185e259499e91291745039665687f501ca416a014c303046e07f44b2400b800a2a945398f2f1546338c6538cad0412002c5e180f1192a1fcc95f879b066e32cc096906300523224a14816d10e2172c0c385ef050500a613d87250ce200a2078c209194e00145528f2f00162f0c0788c45066e32b43d38cb30fea04b40b68219860e327a0b6ccad191250a451d412d995a30bc5778e5e81e31ec464f88bd17fa34ac709400b86e6073463d809700ae002c88f40578cb6447a005c3271965001624e8c59000a199c0058057106604b410c816d01e20ad210cc005001608f463d416d80ae32cc6178cad0016329c1748ff3081e32543f988dd02da0014381849d16fe2c241048bc313a61e6c5408ce32a161a82096c00b00ae20cc24e8c59000a199c5f08cb3195a329c4888c2f12ba2334078c43918f5015e6538cad0016325424e8c59000a199c4a7805717c204b41f182f5241639cc61780f11785015e002894f093a31643338afd093a31641f180048017127462c800500ae253c9f682190015015e24e8c59000a199c6538cad1966015c5f08911185e25741dbc8cd0537126463d4057893a3164002866700ae07361dc901a80af001424e8c590cce416c9e98e12800b127462c8c89066e50a40e68ba3000a08dc02b83b7188a32b45e187a70ba601043258209194e32cc3fa8a3b1502288429d84dd18b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c3dc813680a712344f88971080617bc9728e4d00c227c40ae8c6d01de2e4a028c0510bde0482028c9710fa627c40288403066a02c434988f9116a44c47a08c4e80a300844b887d3091a0cbc1bb838900a2014c5d780fb176e19bc7b4405392e21f4c010805107160de41bb88d90f72014c0778d4506d2569a029cb87171e2e5c27888b7003d01461c58379091a27c44b8840311b217bc972805100a62e1c0d98b9512b23ea2029c0ef00c2093a028c389091a0cbc07d8bb7176a19d41c9402192e21f4c4cf844f13fa059468d85872806245c14f848d11f2013c4f88403065e014401080a1132a264473a89e7134a26fc02982fb162a01b4199837707120e2c06092e5116e01bc5d9902d01f652fc5d8406f80de555c7d187fd172219d4278406f862e406c0308c6e80db1f4c0b2896712224834039814680a725c468d87d30b0e267c22789fd02ca245c14f804f080627c4a01805101621a4c47c80d880a30cd419c83890046075417d8995162a03c2027c4d500e201bc0368053009e014445a8b52825b04443dc83bf061e19bc33585ea825702c419c81ed02521dec3a08dbc823b006c59640d78036035c9f6411589ea4d1430540d78036002406b81d100c1035e00d800901fe325465681e3022a1e043de8061188a1abc3528cb3191250a440185d3023a22a4066857301ad047600d80ff0012045403087bd03c6411c455811d06ba44c208ec01b00120eb407f81e3022a01849b79185023a2f8465687bd188a1a9464485d30d5e50a465986ad0d2618040638543174654143258c17012a1b448d4411d841e0c6c1aa904700f9045603080ff0036002465683ad192a1a4c357936f0d4a0e449cf8cb31912233c622804512ca0c2413981ed19dd03fe00d825d022a045c07f80091f5213c4395811d000a1d0401387730bfe018208ec01b00120eb4911812b17c204741b4818682570eb414b8060823b002419781d10971045e00d827d00121ecc13e41158d52006c35780250f1503fe00d878a81eb45ec145868681e3273c0ff402f932a2644504898b005e105a057c18102fa05242b980ae81db031c30540e38e8204a407180e7027e006c45581dd014e46ec305896501862332073c0cd1155028e151828080b3307c10e8c70807f048400440118f62362a004c01100b21ec401f80050e82039c3ba877309ee140400480a301da2c9c03081fc81db0164008803f000a1d043d880e70ee613dc2d688aa81cf004401f80f50009028e3a087b10052206c703403f80b200443d8803f17c2061c3358503166607ec93e88270abe387c2ef8300807f004402c803f185e488c9d387ba807f001c659801100b200246448bc30712103401f83e114822a8c17380f1174500fe0038cb3191224bc01f80a317f900fe5998503060619ac0038cb3081a24bc3d8896b274a2e8c2ad860b0abe02c42e285db112a0f2470f87451c2a07b48c98cd306761a4c36889f714a641d2008c05900122f0c64a80e717c207e464f8789030e045461780890712004400387b71966416c1c8804901da00fc17a8d3b1ae244c44fa869319f20b1492c40ed996632541ef89ea807f1edc1c88be1185e001c659840d0cd60e240fc803f09ba3e4c522403f8646182c2af91730bb60e7c0a884750ab1004608a8059030e19ac64a8c9f1786039c5f081f9195a0014076801114c6291426e80ff05ea41643038d7b085200fa07fc0e717c22f0c08a8c2f071200240448059030e19ac64f8c9503f232241fb909f226227d44f88dab141a091c86380fe807f0c8c14490471c4a0fc43a480a50c1500465e18c9501ce2f8464f818700b20454617800501da32b417b83890f1207e40048c8913ba27e44c18247049a427c112803f05ea2ff41988323208e00446bd88eb05123edc71283f1088e11d43a4957b272204e45d140118cd600441fa937d067613fc058860e80230c8c8238011230a032c304411580b2061c33582d3000a04549c98cb2822b01640738be1030e19ac1698005195a327c5e18c9503f2002471c88031b7e33e463d8aa50f260bd482d95050d5a0d4a07fc2bf174503ae19488aa81cf03ac02c800927da44c41d1865f032a001c07340eba7da31ec02c80610ace039e4e8800481af1a4c3568f15107e3f8a062caf71e2d0226044937a80b30164898409f81a60b5a02cc04b00120164331849d18b2416c857839106de0ebc7758ef301ee4364817824503360cac2de92670a46109c37f895b1b7200640b483e5000a1f0c40f8aba8113001ca684075823a0d8202cc059030d017e1ca81bb0082192c4da89d5141a287c52681b5012604640d8853721ea1c4c04f80eb0b5617344d589af19d201d404482cf1f5501665e18c45174601040048c890c962dfc5848b470caa416c02c862127460384368805f185e06ec1ca8093136a26e44db8de313e2366c52780c5000e32cc9bd90d50e26327c3498c7b0d3a1e5492c8f4109ba02c428980d70f56384c5f0840d06764d848a140d789ba32cc8e8906306a656c2062cc89195a534429a405fa746195431080ff0bde35441d4945f12a2243c6cb8cb3001232246228cad0ba61e0400286d10c9618445e187c300be1d040dc8e250e1e0bd452791a914422f8487a8ff909ba1bfc82b8779010e16e41b54059a0b619542f78bc3188a2e8c02080091912) (ReplayFast.packedGroup 6 0x2ff403787bd0c1202c46358c891746007461783bf11a5011e3de83c3032e011c063820300d502860c38079000a32b40378c890012080401e87810f661ef46599429192a31144018c7b01ae181c1a68edb107e02b203cc187001201bc08880070a96002403783bd00de01e463d80d72be901e663d800900de04440448c2f1912035c30480b100f2305cad8856b0ae602845d181bb01d2039c5f040e9801207440ce8bfc81cf1ee4709825c814304440038705032e031c21e8d1900d60c2cacd407980de0024088800700f2152c5d1407981ae0d4c037860917fa00240378111185e0e0c08480b101ae02240038cb319120ef45b48be122e61654206868f073a15cc4f880eb141a35047ae40718f660a5a037cc9f030e17bc1384003800600c47ea406d8e8204a2018c01b04d6000e4cf89710806019c036800302c20394487803111c61fc4216806f1256290403c807100e501e60b08c8f184621542aa807880e300c44b8806f1482000c033840311c610b43f880e5121e0584050899f10aa01e42aa86551b2217b45f28c250f720cfc5d5406f8006019c4b884030062238c21687f101ca243c0b080a1133e31f44018c8310aa01e432a8d910bda31fc3dc8bef067e2ed2018c0e500060584036807300ce01b40018c6f01ce02844f8806f020e38642e1835b00623d445d9406f800601b420189f101420394487869300e2316c0378315117e05c2038c6551e8201c4468406f80da019c03740e78d260394487800302c20284033899f01ce03c407493991aa6215468c8907088e069ca018275053a496414585b90fde1d1c3a480cb0c1903c607380030d26028403389f108060cbc1e68e1901e24e6442a85c320520bf40188ae3066a02c430640f180060584036807301c9039e34980e500060584050806d00ce267c06c807281cb000c03389710f2610b4036899f01421fc420188e10d2603647a5407980f2241206cc16112824e646a98855120e111c0d3940304ea1fac1a085b924b218aa001c06d000631ea050c06d000631ec0368067133e25c420188d902c2093c4718a9f0fe210b448780a11aa621544838447034e500c13a87e90fd61d1c2dc85650aea16240b540a1aa12200c63a4079920e111c0d39403051609d42dc87ea80db019c001801b192a035c4f88de30806018403686071db60282036c067000632544b888d90cce01b465694292a6901b62f78df101ce0022033c00313e22364033806d0036002406c831718d60184333807901ca039e0e88d7480f3006c030866f174600243d9840300f21d04094877301ce07b45fe837d06650366001806d0036002406b806713e225c420188d9079a238c54f87f100c2243c3d9801b0cce19ac095822726f6183418785050b6901b604d800318f6019c4b8840311b20cbc0b080d910da01b4074879311c23fcc3f8824f18e619bc3a080e719fe1dcc3d980fa81cf13f4073406d82c225c41d482ff00da11b44a2816111b223847f9824f18e6195404c8ea101df241c5a7885f055d036663a87ab1282233c8538377018327c4201833500ce0d9c32a829480cf000c03384f10012006c06087ab18ea019c4b88403000613c4004813301821eac07488e10d26058446c801b049e45047f982c318e50306033800309e2002400d89f112e2100c46688d31be6243c1bb82fb0f2634ec7f987f103da02768978c7280cf000c4f889710806236403388cd11a6243c1bb879311c234ec19a87f10d2607b405887750e8218240308c73049e1fd40b089591959019e033800313e225c420187ab0f6603a4004811702c2027419a902d183d027647088d9049e1a4c70d4067800600840048945119a1eac03380030012058400d807398ea01b64958c6c80cf27c42018003004200247b58377066a02c40b0801b12e2236447086930c12093a010c3bf2035000e09080030042297c83740218042513a029c667072500c61978387174e0df45c14003824200844f8840300a6000c610895b006231f4033833300da2ed43dc92dd0692075a036c38f06f62e548578bee80cf07b40fc812d176900c60298021000630844ad812111f21eac9118d911f45000e029886d0042000c3a680308047307c9118bec800725c4201891511c21a4c3c985870fe21054029886d02420084027899f13e210b43e58003184631bc578895b101e0aa414f833908b602c45f8860d01863552001c971122a1e4c21687cb080623842c3841500a60484010804f245a008c5748c1f132a25cc4ad89e7134e000c0f681f9025a2eca001c5ef133e27c420183330672000c1be838f17da4b745d9402392e224543c9842d0806238434987f100a604844f883cd043e008c19c80b10c1a3d0430480c30cd614248e881eb29fa019c03480f5243245ec2e0931d05260d02011c971122a1e4c3f8840311c21a4c10f8121245a1f2c2c384150042013c4cf81ed004607e40f9899512e6279c4e282cb117201b48c2809d028e01cc22f827f280501b65f2812d174d014e4b8805300a20bea029d1f720de0bec20188d911f250a44b888e10d261e4c3f88ff3116a31c41638c9680a3244ca9a403191f222d416493ed1916488c6124021804201443a68053006201443a689f1213e123447c832f079a01b4085875a8143234c304807186ee3faa037c9f102b901b60108917079a)) (q (ReplayFast.packedGroup 6 0x31d4636893918f2243c32a84f117660124594821714260e5c61a403192d6198c278804b00de0c82009c1111892004c2818c3509ba00441528005128231d40b08c6d127231e4638878d1e56287c4b8803104d203ec17a4013822231243088011054a00144a088c118e202d45c98039002630d47c787b116664e940b2401380220a94002894118ea1e34009403982c220fc104874100c600e471285a8802700441528005128231d40b08c6d0ba624e463c840d121e3ecc3f887f518e61d043b980130f662eca05acc7100220a94002894118ea0584636893918f2243c71e896b176630d40bc8c730e82018c0a080fb0ef20bd405a80e50fd229fc41f815a822300441528005127231e44a08c7502c231b44878ae90d2e18a479a8aa3154a2a9c51e8f2f14a64cf47de825f172625ac61a869f1d9e1b4c09b8c710f1a139c4c68809028500fe01f87b10cd6140c15340fb8e823892060c2130f660ee4137827305aa28e472c8fbe817322d400240118022013a054cc5b004722dc00240118046307c0b08c6d0152004400387ab18f2233c497837701f62e4c0dd810507fa02e462d8d911892093c231844917da4cf40bb8bd08173008c60f8011000e31e4054810507fa058463680fb172606ec3d588cf06ee24bc6f98627030e31cc4608ae9117e2fb47d4817717662f4499e80c1189226d45068a4d1f1e37d459590ff04762d2c05c82f1022203fc0a2869b0b9a074a082c2f52902070448240fb80221eac6f990a70cc639ea008c187041231d4054816118da008c60f8909088e31c407d8b93052a004445e8c3517da3ea45d98105272103ee63888bd17da448c1e340a9813631c4368818718e6008c60f8fa9176603ec17a8477120e170408e8c750152590c63c8e4f02f24cec5e8411d88ee241c2e08add2c4606940d08ea881f73ea45d9816118da008c60f88c115d2063c00387ab1be605dc63c90a70c4e2f4407d892f07fa00c45c9933d136a283452681bb189243fc11d8b2b22f21c5c7c7813f0b9204720c7cfa91766061c0b08c6d0046307c63a8209126e0a540089123186a2e4c2e9815b0376192c541418798e2026c2f683c68047013c63880230aaa0f1a077c5551d32058423680ee804731c40c38c35009e0584636848d18e6178c5f680231aa2060c63a8c791d02312445d865518b506266398c6d18ea01cc10487a70fea28ea0c3c04f00221ec462d8443079d06166cc83c683070584003846d14aa354466e854f0832185c171856c815b1e9c3f980ad23e9057660f83f7126e2ecc0c7815c82fb3f741a7411983760e54049839b023105de4a0851e82db11f4002416b92a242aa0b4c38d06c1004e325801282cf199c4ac8dec81fb19540a684f1019a1d0c27e8f530659033606680fd25650596281855b0abe16c470a914682af0d7c1b041558b2e47f400b41139e824964058811306c1054e514857a813f19bc1dd809e827b0eec1b484ff0aa204f2043c9512156021a0a6c14d09fa10fa0a6c43f27b60d920a5c743287a0caa0a4c069089504be3a0802705f104167a1815a810f06646ec82bb1af5021657781612859020e097821680d71a9403585770b5e021439a873709764542035c6a50689010e04383a5084e2b4200cc06b003204140aa80830292006c021814702cd05260418155020a010c0a3801b00d61a4426c9372828f10d410593a2808701ac0aa808307d210d434884d91c4a010a082c06b020a15cc3a3917b26de0a24a7382c11c2d02be21688dc80d70554035934300360ca49238475280e0554035934300360ca40a3924680d702bc19481a7034a2c4c035917a815f0ca40aa80850556069c1f99275029501ae0aa83ed248e15ac18280af00d5051e23a84851f45051640087ff01fd032e014803e80ef102c03b404f854a0012017c04f005d017e02780cb00bd050e02780cb083d04fe02782e08273013c4c741378196013c69c4133809e032c22e412d809e032c22b412b809e032c3fd41298196064a048c0cb01210486065804f09c5047e06591a6823b032c0278cc8822f032c027899c8223013c0658998820f013c67440ff809e39d207ac8b5177103c60d085408147006c218893f014503ae2188489086e131c15d8488801316b406980088197032c59a40e9872e276a065c8b50195039e20d831d04c239b420c40d795fe0a4415940cb823a2d1a063c0610cce253c0b640c5821a3122050cc75000e31da03cc32326e901be33790db1de6066c0bb406d8746047c7094047929e060a004c4f50c1500160c38009008e01b42768c2f0a6232cc03c840d0ce201bc9cf8cad000a2bbc5fe815306f2325440192c70162493203cc00900da011c3388dcd17c101b6036818680df011c3338865001101b663d80470cce01bc64a806d078a0282036c009008e1a9403c866700da02861c9800480f3081c108859880df011c9e886a50e9a4744ac7911e808f061c03c800500de00240238c950f6600e43a087750ee6081c10884fd0a0a01ac065860901fe31ea023c0a1030e01e4002806f00121d34023853118f6035c4ec91d10d0e1a3cad89053029e349c0628134808f31ec03c8cad1966200c64f8783014231ac0c3806f1912002406b86070c1213743aa8a611bba28947958c4509ea13fc06381971fce011c035830912c9031e0048187273e) (ReplayFast.packedGroup 6 0x11c5e88013189222d40028161128a31b460f85c715462a945538ce31e5e294c7b984dd003e30d49cf83d6803f31d40088c6f116a00140b08c6d0f06200c46c8de51476154c45d8c73107e2e4c00f8c5b24b201340a496390b1a1f9c3a4874701d901664608c351f1e49fa026c65524b240bc3654047802631240088c6f0772037c61a8047121e0a5401e82290456365c63c8c7518da31c445a8005128a307c0268553172607a41e580d31972098c2cb86cb03020d62026c80323ad011e0098c490772366414a4013805631b40098b93009a3f9c61a863d008e31e40088c6f052a198c1668058809b31c40268c7500c7250405c404d808e31e40158c6d00262e4c0088c6f100631c4781912b1869011e1f38013172644ac61a88c1014200ac636801118de39e46388e5718b5004e0098bd10772018c63c804718da253c46884210351011e63880b900262f441dc806d18b60bcc61a804d0da2018c63c80071182028402389391ca201c404c81c280e300446378c1f0882154a036c04d18e21c0c460806318f202840098bd1002231bc3088e57213a30d449c8e8a809b31c41e38c71009a293c0318c79000e2304050801317a20ee41798c350aa63b4460f891f00fe00142aa81c2809b23040318c7901420044637878300262f4402682f507722ba46718a3d144222ec62d82f3186a13ac69b8f4d1e463dcc0f680b10176145c3f88805100e0d64a338107037e0fd45f6812d0436307a031c01317a2018c61a8dcd0cbe0a52031c01317a2018c63a89bb009d018e46c886d00c601cc0b080c880c70044637806311b217bc290801118de196c86f8c5a80c7004c5e88047002231bc1de805998ea153463840478c4e19146e68c348027004c320803998da00ae0b0804e802702f40088c6f118200e461a8f4d147e290c6b18cf913f229340158c1f0716004c63c80a124e2154c6398c6d232a011a009ca3d154600446378013081a1ee49668c748057004463780bd007230d47a68a3f19f2170c63a802b18f238c4638402b802231bc05e8039186a3d3451f8cf90b8631d49388c73077e04242f78d73005619e46388555017100e63de803918f201641df931680b300e463c80bd065e04240088c6f183e0e2c7338a431ac627e44c18a4d03ee016462d88bf17da401449c894f213a243c0864059983e0e2c46080a10f7a2ba40e78ab701660bcc636890f05720eb40dd8bed067a0bbc38c8077023d00e63de80bd0bf2004e5218a3d13f22a8c00985c3183e1f4c206800512de0c545f6401391b200446378c75100623744878da3010900460088013183e2514027401380262f4401c83a3013500e601c8c350f623b6414a403980262f442958039013e011402c83b900e2099202cc011054a00144a08c7518e20584636801317a200e404f8b9317660164463806327d22fb2031c39500820bdc3c6822501d2092a02cc01317a200e404f8b931766010400882a5000a250463a8c710f1a0584636893918f201645f688bb044a316c76581c505e9016603681ed01d2456a01cc52b00262f4400882a5000a250463a816118da24e42468c49049e18f401c8bb300b22e4c0478c7080b300441528005128231d4246893900262f44295803917660bdc4878c7902c2093c63687a7027631cc3a083bb18e2050402c944b0ef220640f6820d1576020c3f483d702c200c41a380630525020e4a08c750f4e0bdc0b08c6d107e23fc0ad933b15022fb44eb81c880b3123400882a5000a24e44a0801317a214ac01c8c7517660bdc4878c7902c2093c63687a7027631cc0a08c710e8255043f388ff10be156407983d680731ecc0b183b90426073406080450262292c2f983590b5a40d43bb82c109f6049c41c401380220a94002893918f21034197894118ea0584487801317da0de401c8b93016a316c331826717660bdc02c80a715462aa44f989831cc228d424f80b105ea06ac041405980b200441528005128231d401c8b93016a316c331826717660bdc0098bed06f224e463c840d02c231b44878ae91892093c79a82eb088a05645518aa5154e2aa40f681ef03ea02c405f80b708a2114c51e8f2f14a6260c090811f093e1c3c0d585a308b21fc43fa88c70139016600882a5000a250463a8039172602d462d866304ce2ecc17b801317da0de449c8c79081a0584636848d121e039479a82eb088a2aa40f680b11306127c0d58459118e03443bb874100b10346152800502c231b4008893912820cbc01c8b93016a316c0098bed18f2243c63a83790cc6099c5d982f701ca1114058815908920bd42068f351552260c24f81ab0106312431e8c3509ee0a94002816118da004449c894100722e4c05a8c5b00262fb463c890f18ea0de4331826717660bdc072815908920bd424683a700b1020e331826701064db42628dd5009613f4b0280d081cb10340b0824f0e0e062c05340b580260f3a01cc01317da1004152800502c231b4008893918f2004c5f6933d18920de44a08c75121e195401c8a53014e2a8c4f98e61016218248e386930aa630d2053c655081a23841348ccf0d261d043f886071e824504455850503fa079c053403986f2103455389f711c20b7c7304013854a00140b08c6d002224e463c848d0026316c0188b9300724cf46244039891a0a94002816100622e4c19780111282))) (q (q (ReplayFast.packedGroup 6 0x236402c8c6d15d20024624824f1a8e2a945538aa91e5e294c4c18e5f1eee174400a800b172500561ca8ed700e228dc8ea840f020e0b44094400b809e0584636800f18ea004463788030012351c55489831546338c0098bb3183e05bc5e883bb18e236fc0f680151cb20d445f6831d001500560098bb3002231bc60f800f18ea05bc5e88c71002a0c6c1eb4015809e0584636800f18ea004463788030012351c5518ce300262ecc60f816f17a20eec03988d918e236fc0f68059154a3cbc72f883f003a0d5406782430e92035a004c013176600446378c1f001e31d40b78bd1009e007446c8161002a07a406983bb0cde012c1b480090aa2497c1aa8e550c1e37bc0ef8d34802b004c5d9801118de003c63a816f17a20bdc027801d10060584039805918da23045c9805f107e01b44c68f8f00e20fd41fe82f50116005462d8a6319f2260c55291d511ba111c349890d117e040c6d78bec80e33f9446f4015863a411c1fa875703da0d441ab82b501aa01f414180151fa501b617b880314fe2a244b88983046a237c8ea82f507ea111c18e8e2f07d6411c1d5807d05120a3c0be405f85ee2bcc72f8fb505ea2a241fa831d1306411c8ea844707da0fac7e980a505120d3a00ec00f18ea00446378803009e0584039805918da004c5d98c730412017c5e8806d183e0bdc5798e5f1f6a0bd45408a7f07ea0c7467189b712e24ce452d8d4707760e8c0f682ed17262fb41ab8c5b01620072036c05f17a2003c1048c7318ea00446378803009e058403988d900b231b40098bb329b6189c0368c49049e351c535812b15462a945538c3519c626dc7978a530cee296cabf8b93047e09040d8406d809e017c5e8806d05ea536c1da8945002231bc639800f041231d4401816100e6016463680131766230457490ab1f1e36645c985d30312010462d8fb31e2a2a0453f8407080a1a6c6718a2114de03fc3aa851502a61f32036c3b5128a05846c4826101ce03c42fb405f801e08246398c75002231bc401804f02c201cc46c805918da004c5d9832f23ea06340568a5919f2251461a8a6d154a349426f8ff31a8e02bc13a846707ea19ac85586932bee0fba007c059009e0584636801317660044637800718f2017c5e8800f183e24bc03683db13d501b60098bb300be2f440078c1f002231bc0038c79009e250402c816118da2154483806d05ea11dc04d406d871224bc0fc8f511ae227ac4f7869322ba1fc44c280d8801f013c436848d001e316c03688bf09b501b602f8bd100262ecc0368b93071e004463781f9000e31e4027894100b2533453189f91a760bd4082811d0135003e007804e80db013c915801118de42b461a804f1c3231242758161000e093c0098bb300be2f440fc805918da35bc62d405f98e20f1c027805f001f2504007405f98e20044637800718f2013c4a0805902c231b40098bb315d2307c497806d0f6e30d403882f50bc62fb46f68077172622ec62d86551892093c2758dad12e2017a03bcc1f00e20bd4009806d0f6e012c61a804f02c231b40038c79125e0044637894103d23b84624824f18b613ac93d8dac80e331c40278941079a359c0828419078d01b6638804f1282331c1eb405980262ecc0088c6f0f1231c2028c80315920142023c80325f900ae48a880a803f001c4a883b5086203ac8b7817b0501004e02c8c710056004c00f8b20802731c402c8c6d002630d405c88f9127202cc80283d0802701640098c708057016463887bd186a00ac6368013808e004a00fc65b078d004e038805911820044637801f189213ac0508c1f00261a4c49b90a518e645bc5e888ef11e61fc41fa88bb1ee6316c5318e7913f201b2038c059000e2304050801f1892004c3498239002231bc574848d077e25446b993170d9a38fc3c087bd05ea31cc1048c71186a49c43f988bb14b2378c62d8a6d14fe196c3e68d2518da15f413c82770ba61a6409c887480b30164638406d9c9a2e4a02cc01f002600e4127401f98e2007c636803982c202e200fcc710172007c5c986a30f7231d40088c6f18e21e041e180591636243c0098693127231e44018039117628ec62d8a8114ba496201cc01f17261a8c3dc8011163624e40098c7122561a4c41f8209078e49647a0836106862d6caa5401f98e2007c04d83ad0309007e04d8039003e2f441dc80590c96042406f804518e20f1c0088c6f07720164638878701be004c349803d045249647a0836118f231d426e80d50ba6200c45a8f73040a00145308419144a0dd2026d25902d23d02023c9390171007e63883c700721c0c0098693007a195492c8c7909ba31c400f8c7512b6250400283130731007e0088c6f100622d47b9800519f225145528b15183d004e00880131892007c136804d18e2011c636808d078d011e63880131892007c0238c1f077e0612023c0131892007c58d8b9304da30d4325806d18e2013463a804717a200441c585530376293c4db83c7163609b432a8d99065a044c1d6815480db004c624801f1b22233c62d83ad079d01360098c49003e1ee496e8d9107a1007e0238bd100263124487801f000e1ee44ad894112b231e460f800518da10343e98aa71552294c4c186a3172606ec809833d075a0c4c6cb8627213a1c4a00fc0131892007c63c803d127202a200fcc7118ea00446378803121e) (ReplayFast.packedGroup 6 0x22f40b84009803e0584004801902ce4fb2004c0090cce005400c80df039a011a004c0750cce002400584991c260ec2004c00d02c20b2401b8009174900de00a82f5009e00340b0800500ea017c842400d801601d40068161006e199c24c88d327a21414352914123f2005402e86dd23220fe40354047808e002a03ac00b002a00343338047a3f21a94aa893d0801b199c02788d902c2001400a8019001a513c07a8381072a05c4285831b06fe0e840699315057a04f4307400d801a005417a804f02c20014a2782c907fa113c07a804723ed01c683780048033013c0b08018801b199c02782b100720034849404d8caa182492c8075009901b6029808880d3058402789170009019602980668047078c00540178caa008c3058509099e005a01dc0970015005600a800a8047195429f4019807242ca00ac01b000a41bc191801f0016006c00c8005002a411c8c2813502a215646d48e5c802b002c04b8323003e22ac032802300760ea41d783a3002a0b641ae811a802b00ec1d1800b012e00440118065075e0ea40388323003e22ac00d80050032111c239855900ee053c8b9848106ba4dec00a80790c1201b430688c911961374284822300d2164443581af2812120a03cc6930d5a02bc94a8aa70c16294c31388b707a501de04b8011085a006c0028147221a1a4c352937b015e2a8c79988b70ffa2f3c61987a1247d008e005801b003e019401d814d0045019601d93a5075e0ea41d1800b012e0c8c00f88ab0cd60a84032811500ee1d148d787b1026a0b640b28473028d01de00580970022006c01d83a9003e0e8c1d7866b0542019403b8249090218243498071000a3be407a88b5184a322c1568bd680ef00ec1d183af003e19ac00582a100ca0454a1d403b80e2002c04b8323003e22ac00d8077166619ac46982a10f6e01a4419843904a2118403c9381007501de03883230016007c45580730caa365c6cc862d24b2182c817936f00ee01fc26b8e830b7a03340b9913f050a092203fc01f00160064ab993a308e603e203bc745029603f2039c11b001501c600f939f075a002c0388d97023501c63d987b902e5009e325802680db22ac269860707ba1832033c0051961016618d837126ae4aca029c01b00150026004804e807f513c0b6403982c20014004944e801b199c278816116660c0c9d2803e80130584002803927d6014c01c8c8b003e199c0b08005001208cc116800d193100260298059003e002435293d109020d4caa84059807205840028053085a346c5518c8b00b208b45dc8c99247e00340d7405980a608f4004405382c2007c3338e2302c2001445a83b1003e014c0b08005122e199c64c8bb905ee017c17a80590d2603ec3e983d9192e2a943fa8f2f16ee21dc3c08e212356171428193a50abd01660b08005003e014c64c8bb900be0bd41d880fb00b1017e033810080b32ee464c83d9192e1fd45bb91931c4101562f7801e809f00440b080c7009d010e335927e807707940db8230806b19540f182010626461401a83650186055c27c91fd0c76186c0e580432ae500d632a9259065a1ab418d8080805f126402a401180222b0a010c7b1005e0b4c01080ca805f257496540278082024a011c75f0009007e0308008803b009c07140158022001400a86d504ad003e020823b001e046200acc5d0027008c008c01b0011003e4d68116801709ac004c01118de004c5d9804f02c231b402c800f18ea002463c8939002a307c49b82f7003a31cc10487f3037a21cc5e88a890546260c005803b05020fd45958b930cee2bf2005c00918f20074639800f18ea004463780131766005460f804f02c231b449b8209037a2f4449c809b1bda002c663401d801e31d40098bb3002a307c17b804f02c231b449b800918f224e40088c6f003a0adc198831917a20bd41fa81f9071205749d48b93089242bc5f6401d809e05840048c7912720074479828102fe007c5e882590135007e0048c79009e24e400e88f302c20a040ba815f11e21fc4624800f18ea004c5d98015183e0bdc636893700b200446378ae903f20e2400f83f708120bd46fe8bed006a338c4eb89f315b2445430c802e806b002463c804f127200744798161050205d400a8c1f002231bc02c800f18ea31b449b801317660bdc47887f103f20e2400f83f705ea37f45f6840902be2ba45078a811d2a397c7bb811f109a31c200ec00f18ea004c5d98015183e0bdc027816118da24dc0048c79127201640088c6f07ea00743f888211f322f440fc8389003f48dc5078a811ddd0076009801118e200745e888bd13a22fb200ec011009e002463c893902c216cc63888ef0d2631b40078c75002a307c49b8013065e392445e8bed021e007436880c4803b214c3e190a6802b013c0048c791272004c00a85550132316c07783ce802b004c5d9801118de013c007800918f200545e881f902c224e463a8c7323ea298c4fc801d02d62e4c1c7833307ea23c447980350752026a00ec04f001231e449c800f02c2004400e83f511e23e2c140401d802231bc0078c750026013c0048c79002a2f445d98c7323ea298c4fc81f912720ccc1bd818317d900560b081bf010e007c0514009803a013c0048099128a004c63880ef07ad002e33587c28013003c63a80131766307c17b801118de200c027816100e6)) (q (ReplayFast.packedGroup 5 0x494005400180a601c402a8017189e014c00b8073000e002400a8005011255dc000839100620ebc00680270f8500060008bd7000e002400a82f526c6283c50689f30006004401e8049001e085c3ad401780a602e2006c07300120e4403785451dd5001e00f8053000e00149f6875f075a009a003c00900a60224002801f000e0044000801505ea003445a93ed2aee2f5c1c88018801b014c00287b7001a1d7a000c03900020074012801700450096039801d0452007a00bc01d0772005c02287b3095e030200ec053002e00740069130803b007402a80170002002400a8e21005a014c0028965004a19546f6906e804b002400e805312ca005403883a30636002c66380dd01290076000803a802f002c00080090036009404b8251074600da000c01f006e000409180df13a1000601c801d000e00fc01e8001209a1f0c4e880171b2e583403e403f803a3a4c15b401d80a644c401f8015001236646c883b9001a1f0c00e800a807f002402989650fc601cc013800c80730b6c005403780a601c2013c009007a19542a1400f801a012c004801505ea309463f8bb91932003c013803717ae14945cc9391089e15e201bc0091dc62ee463f8c25002a0bd41fb8389218e55a41c28b98804f003c004800d19323b8c63f8e21002a0bd45078a0d142227cc79782990412009c5eb875b000600c40008010804f275c4db800f18762ee40048c7f184a0034025852507462e6406d83950376192c0208422801f2304837857100cd003600a80070022015400687ab001e313c32a8191000a55dc9f68055189e1954004891d002a0bd40188e1317ae00669b180031419003e0038011001e003432a81910171003e02a86110012005417a8c1b18963f345d78061186245743ca8dad15462a9c55489b71442294c4c188bd02e20c845c780ab072a010491981b1001d0036003801100aa012c004801505ea003460d8c4b1f9a2ebc0308c4f186231348ae8dad154626dc4f9909f117a2f340b88525074601645c780e1004d003600380110096002400c848f001a309463f8bb9173230ec325857903760e5400a82f516d6071c5078693136e044a006c00d00c63662006c00d00330c4400c80070022012c004801505ea00fc0018a0d006e36644a08005089e22d4837806f26c500de460803702e222e40324037802a0bd40038011000626d401f8019035e00241d7843f09ba0d840708037008e00e45dc8b99004e30ea023cbb7172e009c61c403986b6001c00880152abe0bd4ae492170216076c4a085ec806f31fc5da921718f900660368009809e0154004890f00d2306c3338039184a23445e4800d8746) (q (ReplayFast.packedGroup 4 0xc29586551b2e536c02d800500161c1400487c3006a41ba006c00b0036001c000801f086644c2003c00b0036001c89880610002256c85580030a56195402b8d991b22517c9f281550099001e0058015001a01cc0038095001e04bc33f807a801f003400880730016005400d800500c2001c04a84350caa000409280030a56003c837803501ee1c32008c00b00c2000c2958001005e482c3339202801b002c00d80050ebe002c03080030a56000432a800702e600cc9f283c10659001e005801b000a00040308d97075241ba001c01f0026001c0298005001a22d4001807100320004335805b0ace09ec01491b12852001457a8c9919162ee4010801505ea117c000866b00b6004440183b51b2e1e04176801d14fe33e4552802b23ba477c099884f012100860008567193219ac001805b002209ec0148c8b100601c41da8d970f0250a400c8005002a0bb4557800b012a2a4c3688482803b00041da8d970f0200641d980490cd637a43ab875503da13749698e59237a164c252855707fe36ba001c0190002159c335800300020084007401980020efc021400fa16600440028001002a0bd44b3906f116a03d41d48c8b23560142001c003000100360298d04800f014c00340098caa00041da82d701aa365c1b184b70065001e24580048007) (ReplayFast.packedGroup 0 0x2c13e800b002e006c7cd800d0002001c00f827b076a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1872515 : (runProg 6 (evenMask 217) (s1872515,get4 s1872515 0) p1872515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  intro h45 h58 h59 h105 h115 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1872515 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z870,Z3593,Z870,Z870⟩,⟨Z1487,Z4078,Z1487,Z1487⟩,Z2156⟩,⟨⟨(R u71 Z310 71),Z2888,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3828,Z1032,Z1032⟩,⟨Z1581,Z4142,Z1581,Z1581⟩,Z2306⟩,⟨⟨Z521,Z3247,Z521,Z521⟩,⟨Z1193,Z3933,Z1193,Z1193⟩,Z1731,Z2433⟩,⟨⟨(R u70 Z679 70),Z3337,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4014,Z1380,Z1380⟩,(R u6 Z1920 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3654,Z898,Z898⟩,⟨Z1511,Z4094,Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),Z2908,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3875,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1614,Z4158,Z1614,Z1614⟩,(R Z2351 u45 45)⟩,⟨⟨Z559,Z3273,Z559,Z559⟩,⟨(R u121 Z1252 121),Z3954,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1783,Z2466⟩,⟨⟨(R u71 Z727 71),Z3390,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1404,Z4030,Z1404,Z1404⟩,(R u7 Z1962 7),Z2663⟩⟩,⟨⟨⟨Z161,Z2807,Z161,Z161⟩,⟨Z963,Z3713,Z963,Z963⟩,⟨Z1531,Z4110,Z1531,Z1531⟩,Z2236⟩,⟨⟨Z443,Z3052,Z443,Z443⟩,⟨(R u70 Z1103 70),Z3901,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1636,Z2372⟩,⟨⟨Z579,Z3295,Z579,Z579⟩,⟨Z1298,Z3973,Z1298,Z1298⟩,Z1829,(R u121 Z2519 121)⟩,⟨⟨Z772,Z3443,Z772,Z772⟩,⟨Z1420,Z4046,Z1420,Z1420⟩,(R u71 Z2004 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2847,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3782,Z992,Z992⟩,⟨Z1561,(R Z4126 u115 115),Z1561,Z1561⟩,Z2258⟩,⟨⟨Z474,(R (R Z3181 u58 58) u61 61),Z474,Z474⟩,⟨(R u71 Z1153 71),Z3917,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1696,Z2411⟩,⟨⟨(R u6 Z635 6),Z3312,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1350,Z3995,Z1350,Z1350⟩,Z1852,Z2570⟩,⟨⟨(R u65 Z830 65),Z3519,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4062,Z1462,Z1462⟩,Z2051,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2768,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3603,Z876,Z876⟩,⟨Z1492,Z4082,Z1492,Z1492⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2893,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3832,Z1039,Z1039⟩,⟨Z1585,Z4146,Z1585,Z1585⟩,(R Z2324 u105 105)⟩,⟨⟨Z527,(R (R Z3260 u123 123) u125 125),Z527,Z527⟩,⟨Z1200,Z3937,Z1200,Z1200⟩,Z1742,Z2449⟩,⟨⟨(R u7 Z694 7),Z3352,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,Z4018,Z1386,Z1386⟩,(R u70 Z1935 70),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3661,Z925,Z925⟩,⟨Z1516,Z4098,Z1516,Z1516⟩,Z2224⟩,⟨⟨(R u65 Z405 65),(R u121 Z2943 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3879,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1619,Z4162,Z1619,Z1619⟩,Z2358⟩,⟨⟨Z563,Z3277,Z563,Z563⟩,⟨(R u121 Z1260 121),Z3959,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1798 u115 115),Z2472⟩,⟨⟨Z735,Z3422,Z735,Z735⟩,⟨Z1408,Z4034,Z1408,Z1408⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨Z188,Z2811,Z188,Z188⟩,⟨Z975,Z3757,Z975,Z975⟩,⟨Z1535,(R Z4114 u45 45),Z1535,Z1535⟩,Z2240⟩,⟨⟨Z453,Z3097,Z453,Z453⟩,⟨(R u7 Z1118 7),Z3905,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1640,Z2378⟩,⟨⟨Z610,Z3299,Z610,Z610⟩,⟨Z1306,Z3978,Z1306,Z1306⟩,Z1837,(R u121 Z2532 121)⟩,⟨⟨Z786,Z3477,Z786,Z786⟩,⟨Z1426,Z4050,Z1426,Z1426⟩,Z2016,Z2699⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2857 u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3787,Z998,Z998⟩,⟨Z1565,Z4130,Z1565,Z1565⟩,Z2262⟩,⟨⟨Z484,Z3199,Z484,Z484⟩,⟨Z1163,(R Z3921 u45 45),Z1163,Z1163⟩,Z1705,Z2415⟩,⟨⟨(R u6 Z650 6),Z3316,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1362,Z4000,Z1362,Z1362⟩,Z1884,Z2577⟩,⟨⟨(R u65 Z837 65),Z3531,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1471,Z4066,Z1471,Z1471⟩,Z2061,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3617,Z884,Z884⟩,⟨Z1497,Z4086,Z1497,Z1497⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2897,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3861,Z1048,Z1048⟩,⟨Z1593,Z4150,Z1593,Z1593⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z545,Z3265,Z545,Z545⟩,⟨Z1210,Z3944,Z1210,Z1210⟩,Z1746,Z2457⟩,⟨⟨(R u7 Z704 7),Z3375,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4022,Z1390,Z1390⟩,(R u70 Z1944 70),Z2655⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2797,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z947 u115 115),Z3689,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1520,Z4102,Z1520,Z1520⟩,Z2228⟩,⟨⟨Z421,(R u59 (R u57 Z3002 57) 59),Z421,Z421⟩,⟨(R u70 Z1089 70),Z3883,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1623,Z4166,Z1623,Z1623⟩,Z2362⟩,⟨⟨Z568,Z3281,Z568,Z568⟩,⟨Z1286,Z3964,Z1286,Z1286⟩,Z1818,Z2477⟩,⟨⟨Z746,Z3430,Z746,Z746⟩,⟨Z1412,Z4038,Z1412,Z1412⟩,(R u71 Z1991 71),Z2687⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2817,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z3761,Z979,Z979⟩,⟨Z1539,Z4118,Z1539,Z1539⟩,Z2250⟩,⟨⟨Z460,(R (R Z3101 u122 122) u123 123),Z460,Z460⟩,⟨(R u7 Z1130 7),Z3909,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z618,Z3303,Z618,Z618⟩,⟨(R Z1317 u122 122),Z3984,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1841,Z2557⟩,⟨⟨Z792,Z3496,Z792,Z792⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4054 u45 45),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2025,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2880,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3805,Z1002,Z1002⟩,⟨Z1570,(R (R Z4134 u45 45) u115 115),Z1570,Z1570⟩,Z2266⟩,⟨⟨Z504,(R (R Z3206 u122 122) u125 125),Z504,Z504⟩,⟨Z1174,Z3925,Z1174,Z1174⟩,Z1716,Z2420⟩,⟨⟨(R u70 Z664 70),Z3320,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1372 u123 123),Z4005,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1892,Z2586⟩,⟨⟨Z849,Z3564,Z849,Z849⟩,⟨(R Z1479 u125 125),Z4070,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2128,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3632,Z894,Z894⟩,⟨Z1506,Z4090,Z1506,Z1506⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2903,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,⟨Z1610,(R Z4154 u115 115),Z1610,Z1610⟩,Z2342⟩,⟨⟨Z553,Z3269,Z553,Z553⟩,⟨Z1215,Z3948,Z1215,Z1215⟩,Z1754,Z2461⟩,⟨⟨(R u71 Z720 71),Z3382,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,(R Z4026 u115 115),Z1394,Z1394⟩,(R u70 Z1950 70),Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3707,Z951,Z951⟩,⟨Z1526,Z4106,Z1526,Z1526⟩,Z2232⟩,⟨⟨Z433,(R u59 (R u57 Z3012 57) 59),Z433,Z433⟩,⟨(R u70 Z1097 70),Z3896,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1628,Z2367⟩,⟨⟨Z575,Z3291,Z575,Z575⟩,⟨(R (R Z1294 u25 25) u58 58),Z3969,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1824,Z2484⟩,⟨⟨Z755,Z3436,Z755,Z755⟩,⟨Z1416,(R Z4042 u115 115),Z1416,Z1416⟩,(R u71 Z1999 71),Z2691⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2836,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3775,Z986,Z986⟩,⟨Z1546,Z4122,Z1546,Z1546⟩,Z2254⟩,⟨⟨Z469,Z3158,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3913,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨(R Z627 u69 69),Z3307,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z3990,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1848,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3512,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1455,Z4058,Z1455,Z1455⟩,Z2042,Z2732⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2884,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3817,Z1019,Z1019⟩,⟨Z1575,(R Z4138 u45 45),Z1575,Z1575⟩,Z2271⟩,⟨⟨Z512,Z3211,Z512,Z512⟩,⟨Z1184,Z3929,Z1184,Z1184⟩,Z1724,Z2425⟩,⟨⟨(R u70 Z673 70),Z3328,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,Z4009,Z1376,Z1376⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨Z860,Z3570,Z860,Z860⟩,⟨Z1483,Z4074,Z1483,Z1483⟩,(R (R Z2140 u41 41) u58 58),Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3594,Z872,Z872⟩,⟨Z1488,Z4079,Z1488,Z1488⟩,Z2158⟩,⟨⟨(R u71 Z311 71),Z2889,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3829,Z1034,Z1034⟩,⟨Z1582,Z4143,Z1582,Z1582⟩,Z2311⟩,⟨⟨Z522,Z3257,Z522,Z522⟩,⟨Z1194,Z3934,Z1194,Z1194⟩,Z1733,Z2435⟩,⟨⟨Z682,Z3339,Z682,Z682⟩,⟨Z1381,Z4015,Z1381,Z1381⟩,(R u6 Z1921 6),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3656,Z902,Z902⟩,⟨Z1512,Z4095,Z1512,Z1512⟩,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z396 65),Z2909,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3876,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1615,Z4159,Z1615,Z1615⟩,(R Z2354 u45 45)⟩,⟨⟨Z560,Z3274,Z560,Z560⟩,⟨(R u121 Z1255 121),Z3956,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1795 u115 115),Z2467⟩,⟨⟨(R u71 Z729 71),Z3412,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,Z4031,Z1405,Z1405⟩,(R u7 Z1967 7),Z2664⟩⟩,⟨⟨⟨Z163,Z2808,Z163,Z163⟩,⟨Z964,Z3715,Z964,Z964⟩,⟨Z1532,Z4111,Z1532,Z1532⟩,Z2237⟩,⟨⟨Z446,(R Z3078 u58 58),Z446,Z446⟩,⟨Z1105,Z3902,Z1105,Z1105⟩,Z1637,Z2374⟩,⟨⟨Z580,Z3296,Z580,Z580⟩,⟨Z1300,Z3974,Z1300,Z1300⟩,Z1833,(R u121 Z2522 121)⟩,⟨⟨Z778,Z3445,Z778,Z778⟩,⟨Z1421,Z4047,Z1421,Z1421⟩,Z2005,(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2853 u115 115),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z3783,Z993,Z993⟩,⟨Z1562,Z4127,Z1562,Z1562⟩,Z2259⟩,⟨⟨Z477,(R (R Z3183 u58 58) u61 61),Z477,Z477⟩,⟨(R u71 Z1155 71),Z3918,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1698,Z2412⟩,⟨⟨(R u6 Z638 6),Z3313,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1351,Z3996,Z1351,Z1351⟩,(R (R Z1874 u5 5) u45 45),Z2571⟩,⟨⟨(R u65 Z832 65),Z3521,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1465,Z4063,Z1465,Z1465⟩,Z2054,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2770,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3613,Z878,Z878⟩,⟨Z1493,Z4083,Z1493,Z1493⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z315,Z2894,Z315,Z315⟩,⟨Z1041,Z3854,Z1041,Z1041⟩,⟨Z1586,(R Z4147 u115 115),Z1586,Z1586⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z533,(R Z3262 u123 123),Z533,Z533⟩,⟨Z1202,Z3938,Z1202,Z1202⟩,Z1743,Z2450⟩,⟨⟨(R u7 Z695 7),Z3353,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4019,Z1387,Z1387⟩,(R u70 Z1938 70),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2793,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3663,Z926,Z926⟩,⟨Z1517,Z4099,Z1517,Z1517⟩,Z2225⟩,⟨⟨(R u65 Z408 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3880,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1620,Z4163,Z1620,Z1620⟩,Z2359⟩,⟨⟨Z564,Z3278,Z564,Z564⟩,⟨(R u121 Z1261 121),Z3960,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1799,Z2473⟩,⟨⟨Z739,Z3424,Z739,Z739⟩,⟨Z1409,Z4035,Z1409,Z1409⟩,(R u7 Z1976 7),Z2684⟩⟩,⟨⟨⟨Z189,Z2812,Z189,Z189⟩,⟨Z976,Z3758,Z976,Z976⟩,⟨Z1536,Z4115,Z1536,Z1536⟩,Z2241⟩,⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3906,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z612,Z3300,Z612,Z612⟩,⟨Z1307,Z3980,Z1307,Z1307⟩,Z1838,(R Z2537 u115 115)⟩,⟨⟨Z787,Z3489,Z787,Z787⟩,⟨Z1427,Z4051,Z1427,Z1427⟩,Z2019,Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2858 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3789,Z999,Z999⟩,⟨Z1566,Z4131,Z1566,Z1566⟩,Z2263⟩,⟨⟨Z500,Z3200,Z500,Z500⟩,⟨Z1168,(R Z3922 u45 45),Z1168,Z1168⟩,Z1707,Z2416⟩,⟨⟨(R u6 Z651 6),Z3317,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4002,Z1365,Z1365⟩,Z1886,Z2579⟩,⟨⟨Z840,Z3546,Z840,Z840⟩,⟨(R Z1476 u125 125),Z4067,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2062,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3618,Z886,Z886⟩,⟨Z1499,Z4087,Z1499,Z1499⟩,(R u59 Z2180 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3862,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1603,Z4151,Z1603,Z1603⟩,Z2329⟩,⟨⟨Z550,Z3266,Z550,Z550⟩,⟨Z1212,Z3945,Z1212,Z1212⟩,Z1749,Z2458⟩,⟨⟨(R u7 Z706 7),Z3376,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,(R Z4023 u45 45),Z1391,Z1391⟩,(R u70 Z1946 70),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u115 115),Z3690,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1522,Z4103,Z1522,Z1522⟩,Z2229⟩,⟨⟨Z424,(R u59 (R u57 Z3003 57) 59),Z424,Z424⟩,⟨(R u70 Z1091 70),Z3884,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1624,Z4167,Z1624,Z1624⟩,Z2363⟩,⟨⟨Z571,Z3282,Z571,Z571⟩,⟨(R (R Z1291 u25 25) u58 58),Z3966,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1820,Z2480⟩,⟨⟨Z749,Z3432,Z749,Z749⟩,⟨Z1413,(R Z4039 u45 45),Z1413,Z1413⟩,(R u71 Z1993 71),Z2688⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2819,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z3762,Z980,Z980⟩,⟨Z1540,Z4119,Z1540,Z1540⟩,Z2251⟩,⟨⟨Z463,(R (R Z3102 u122 122) u123 123),Z463,Z463⟩,⟨(R u71 Z1139 71),Z3910,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1676 65),Z2387⟩,⟨⟨Z619,Z3304,Z619,Z619⟩,⟨(R Z1318 u122 122),Z3986,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1842,Z2560⟩,⟨⟨(R u1 Z795 1),Z3500,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4055,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2028,Z2727⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2881,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3806,Z1003,Z1003⟩,⟨Z1571,(R Z4135 u45 45),Z1571,Z1571⟩,Z2267⟩,⟨⟨Z506,(R (R Z3207 u122 122) u125 125),Z506,Z506⟩,⟨Z1176,Z3926,Z1176,Z1176⟩,Z1718,Z2421⟩,⟨⟨(R u70 Z667 70),Z3321,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4006,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨Z854,Z3566,Z854,Z854⟩,⟨(R Z1480 u125 125),(R Z4071 u115 115),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2130,Z2754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3641,Z895,Z895⟩,⟨Z1508,Z4091,Z1508,Z1508⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2904,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3868,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1611,(R Z4155 u115 115),Z1611,Z1611⟩,Z2343⟩,⟨⟨Z555,Z3270,Z555,Z555⟩,⟨(R u121 Z1246 121),Z3950,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1773,Z2462⟩,⟨⟨(R u71 Z721 71),Z3384,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4027,Z1395,Z1395⟩,(R u70 Z1951 70),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2804,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3708,Z952,Z952⟩,⟨Z1528,(R Z4107 u115 115),Z1528,Z1528⟩,Z2233⟩,⟨⟨Z434,(R u59 (R u57 Z3013 57) 59),Z434,Z434⟩,⟨(R u70 Z1099 70),Z3897,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1632,Z2368⟩,⟨⟨Z576,Z3292,Z576,Z576⟩,⟨(R Z1295 u58 58),Z3970,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1825,Z2485⟩,⟨⟨Z758,Z3437,Z758,Z758⟩,⟨Z1417,Z4043,Z1417,Z1417⟩,(R u71 Z2000 71),Z2692⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2840,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3776,Z987,Z987⟩,⟨Z1547,(R Z4123 u45 45),Z1547,Z1547⟩,Z2255⟩,⟨⟨Z471,Z3178,Z471,Z471⟩,⟨(R u71 Z1148 71),Z3914,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1687 u105 105),(R Z2408 u45 45)⟩,⟨⟨(R Z628 u69 69),Z3308,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z3992,Z1322,Z1322⟩,Z1849,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3514,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1457,Z4059,Z1457,Z1457⟩,Z2043,Z2733⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2885,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3823,Z1022,Z1022⟩,⟨Z1576,(R Z4139 u45 45),Z1576,Z1576⟩,Z2274⟩,⟨⟨Z513,(R Z3235 u61 61),Z513,Z513⟩,⟨Z1186,Z3930,Z1186,Z1186⟩,Z1725,Z2427⟩,⟨⟨(R u70 Z674 70),Z3331,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,Z4010,Z1377,Z1377⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨Z863,Z3575,Z863,Z863⟩,⟨Z1484,Z4075,Z1484,Z1484⟩,(R (R Z2141 u41 41) u58 58),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2765,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3596,Z873,Z873⟩,⟨Z1490,Z4080,Z1490,Z1490⟩,Z2161⟩,⟨⟨(R u71 Z312 71),Z2890,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,⟨Z1583,Z4144,Z1583,Z1583⟩,Z2317⟩,⟨⟨Z525,(R (R Z3258 u123 123) u125 125),Z525,Z525⟩,⟨Z1196,Z3935,Z1196,Z1196⟩,Z1736,Z2444⟩,⟨⟨Z686,Z3341,Z686,Z686⟩,⟨Z1382,Z4016,Z1382,Z1382⟩,(R u6 Z1923 6),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2790,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3658,Z907,Z907⟩,⟨Z1513,(R Z4096 u115 115),Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),Z2910,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3877,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1617,Z4160,Z1617,Z1617⟩,Z2356⟩,⟨⟨Z561,Z3275,Z561,Z561⟩,⟨(R u121 Z1257 121),Z3957,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1796 u115 115),Z2469⟩,⟨⟨(R u71 Z730 71),Z3415,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1406,Z4032,Z1406,Z1406⟩,(R u7 Z1968 7),Z2665⟩⟩,⟨⟨⟨Z164,Z2809,Z164,Z164⟩,⟨Z967,Z3746,Z967,Z967⟩,⟨Z1533,Z4112,Z1533,Z1533⟩,Z2238⟩,⟨⟨Z450,Z3095,Z450,Z450⟩,⟨Z1110,Z3903,Z1110,Z1110⟩,Z1638,Z2376⟩,⟨⟨Z583,Z3297,Z583,Z583⟩,⟨Z1301,Z3976,Z1301,Z1301⟩,Z1835,(R u121 Z2523 121)⟩,⟨⟨Z781,Z3446,Z781,Z781⟩,⟨Z1422,Z4048,Z1422,Z1422⟩,Z2011,(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2854 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z3784,Z994,Z994⟩,⟨Z1563,Z4128,Z1563,Z1563⟩,Z2260⟩,⟨⟨Z478,(R Z3184 u58 58),Z478,Z478⟩,⟨(R u71 Z1156 71),Z3919,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1701,Z2413⟩,⟨⟨(R u6 Z642 6),Z3314,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,(R Z3997 u45 45),Z1354,Z1354⟩,Z1880,Z2573⟩,⟨⟨(R u65 Z834 65),Z3522,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1466,Z4064,Z1466,Z1466⟩,Z2059,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3615,Z880,Z880⟩,⟨Z1494,(R Z4084 u115 115),Z1494,Z1494⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2895,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3859,Z1043,Z1043⟩,⟨Z1587,Z4148,Z1587,Z1587⟩,(R Z2326 u125 125)⟩,⟨⟨Z537,(R (R Z3263 u123 123) u125 125),Z537,Z537⟩,⟨Z1204,Z3940,Z1204,Z1204⟩,Z1744,Z2451⟩,⟨⟨(R u7 Z697 7),Z3372,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,Z4020,Z1388,Z1388⟩,(R u70 Z1940 70),Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2794,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3668,Z929,Z929⟩,⟨Z1518,Z4100,Z1518,Z1518⟩,Z2226⟩,⟨⟨(R u65 Z411 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3881,Z1079,Z1079⟩,⟨Z1621,Z4164,Z1621,Z1621⟩,Z2360⟩,⟨⟨Z565,Z3279,Z565,Z565⟩,⟨Z1263,(R Z3961 u45 45),Z1263,Z1263⟩,Z1812,Z2474⟩,⟨⟨Z742,Z3425,Z742,Z742⟩,⟨Z1410,Z4036,Z1410,Z1410⟩,(R u7 Z1978 7),Z2685⟩⟩,⟨⟨⟨Z190,Z2813,Z190,Z190⟩,⟨Z977,Z3759,Z977,Z977⟩,⟨Z1537,Z4116,Z1537,Z1537⟩,Z2242⟩,⟨⟨Z457,(R (R Z3099 u122 122) u123 123),Z457,Z457⟩,⟨(R u7 Z1126 7),Z3907,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z613,Z3301,Z613,Z613⟩,⟨Z1312,Z3982,Z1312,Z1312⟩,Z1839,Z2541⟩,⟨⟨Z789,Z3491,Z789,Z789⟩,⟨Z1428,Z4052,Z1428,Z1428⟩,Z2022,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2859,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3801,Z1000,Z1000⟩,⟨Z1567,(R Z4132 u45 45),Z1567,Z1567⟩,Z2264⟩,⟨⟨Z501,Z3204,Z501,Z501⟩,⟨Z1170,Z3923,Z1170,Z1170⟩,Z1710,Z2418⟩,⟨⟨(R u6 Z653 6),Z3318,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1370 u123 123),(R Z4003 u115 115),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1889,Z2580⟩,⟨⟨Z845,Z3550,Z845,Z845⟩,⟨(R Z1477 u125 125),(R Z4068 u45 45),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2063,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2781,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3619,Z889,Z889⟩,⟨Z1500,Z4088,Z1500,Z1500⟩,Z2201⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3863,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1604,Z4152,Z1604,Z1604⟩,Z2340⟩,⟨⟨Z551,Z3267,Z551,Z551⟩,⟨Z1213,Z3946,Z1213,Z1213⟩,Z1751,Z2459⟩,⟨⟨(R u71 Z714 71),Z3378,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4024,Z1392,Z1392⟩,(R u70 Z1947 70),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u115 115),Z3691,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1523,(R Z4104 u45 45),Z1523,Z1523⟩,Z2230⟩,⟨⟨Z425,(R u59 (R u57 Z3010 57) 59),Z425,Z425⟩,⟨(R u70 Z1093 70),Z3886,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1625,Z2365⟩,⟨⟨Z572,Z3283,Z572,Z572⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z3967 u115 115),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1821,Z2482⟩,⟨⟨Z751,Z3433,Z751,Z751⟩,⟨Z1414,Z4040,Z1414,Z1414⟩,(R u71 Z1994 71),Z2689⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2834,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z3763,Z981,Z981⟩,⟨Z1541,Z4120,Z1541,Z1541⟩,Z2252⟩,⟨⟨Z466,(R Z3103 u123 123),Z466,Z466⟩,⟨(R u71 Z1142 71),Z3911,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z622,Z3305,Z622,Z622⟩,⟨(R Z1319 u122 122),Z3988,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1846,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3509,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1452 u61 61),Z4056,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2033,Z2729⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2882,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3809,Z1004,Z1004⟩,⟨Z1572,(R Z4136 u45 45),Z1572,Z1572⟩,Z2268⟩,⟨⟨Z507,(R (R Z3209 u122 122) u125 125),Z507,Z507⟩,⟨Z1178,(R Z3927 u115 115),Z1178,Z1178⟩,Z1721,Z2422⟩,⟨⟨(R u70 Z668 70),Z3322,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1374 u123 123),Z4007,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z856,Z3568,Z856,Z856⟩,⟨Z1481,Z4072,Z1481,Z1481⟩,Z2135,Z2755⟩⟩⟩,⟨⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z896,Z3652,Z896,Z896⟩,⟨Z1509,Z4092,Z1509,Z1509⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z368,Z2906,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3873,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1612,(R Z4156 u115 115),Z1612,Z1612⟩,Z2345⟩,⟨⟨Z556,Z3271,Z556,Z556⟩,⟨(R u121 Z1249 121),Z3952,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1774,Z2464⟩,⟨⟨(R u71 Z723 71),Z3385,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1402,Z4028,Z1402,Z1402⟩,Z1952,Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z3710,Z961,Z961⟩,⟨Z1529,Z4108,Z1529,Z1529⟩,Z2234⟩,⟨⟨Z437,(R u59 (R u57 Z3014 57) 59),Z437,Z437⟩,⟨(R u70 Z1100 70),Z3898,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1634,Z2369⟩,⟨⟨Z577,Z3293,Z577,Z577⟩,⟨Z1296,Z3971,Z1296,Z1296⟩,Z1827,Z2486⟩,⟨⟨Z761,Z3439,Z761,Z761⟩,⟨Z1418,Z4044,Z1418,Z1418⟩,(R u71 Z2002 71),Z2693⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2841,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3778,Z988,Z988⟩,⟨Z1549,Z4124,Z1549,Z1549⟩,Z2256⟩,⟨⟨Z472,(R (R Z3179 u58 58) u61 61),Z472,Z472⟩,⟨(R u71 Z1150 71),Z3915,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1693,Z2409⟩,⟨⟨(R Z632 u69 69),Z3309,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1343 u25 25),Z3993,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1850,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z826 65),Z3515,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1459,Z4060,Z1459,Z1459⟩,Z2045,Z2736⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2886,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3826,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1578,Z4140,Z1578,Z1578⟩,Z2275⟩,⟨⟨Z516,Z3245,Z516,Z516⟩,⟨Z1190,Z3931,Z1190,Z1190⟩,Z1727,Z2430⟩,⟨⟨(R u70 Z676 70),Z3333,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,Z4012,Z1378,Z1378⟩,(R u6 Z1914 6),Z2613⟩,⟨⟨Z866,Z3589,Z866,Z866⟩,⟨Z1485,Z4076,Z1485,Z1485⟩,(R Z2143 u58 58),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2766,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3602,Z875,Z875⟩,⟨Z1491,(R Z4081 u45 45),Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z313 71),Z2891,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3831,Z1037,Z1037⟩,⟨Z1584,Z4145,Z1584,Z1584⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z526,(R (R Z3259 u123 123) u125 125),Z526,Z526⟩,⟨Z1198,Z3936,Z1198,Z1198⟩,Z1741,Z2448⟩,⟨⟨(R u7 Z688 7),Z3351,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4017,Z1383,Z1383⟩,(R u6 Z1925 6),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3660,Z924,Z924⟩,⟨Z1514,Z4097,Z1514,Z1514⟩,Z2223⟩,⟨⟨(R u65 Z402 65),Z2911,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3878,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1618,Z4161,Z1618,Z1618⟩,Z2357⟩,⟨⟨Z562,Z3276,Z562,Z562⟩,⟨(R u121 Z1258 121),Z3958,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1797 u115 115),Z2471⟩,⟨⟨(R u71 Z732 71),Z3417,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1407,Z4033,Z1407,Z1407⟩,(R u7 Z1973 7),Z2666⟩⟩,⟨⟨⟨Z187,Z2810,Z187,Z187⟩,⟨Z973,Z3756,Z973,Z973⟩,⟨Z1534,Z4113,Z1534,Z1534⟩,Z2239⟩,⟨⟨Z451,Z3096,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3904,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1639,Z2377⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3298,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1303,Z3977,Z1303,Z1303⟩,Z1836,(R u121 Z2531 121)⟩,⟨⟨Z784,Z3470,Z784,Z784⟩,⟨Z1423,Z4049,Z1423,Z1423⟩,Z2013,(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2855 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3786,Z995,Z995⟩,⟨Z1564,Z4129,Z1564,Z1564⟩,Z2261⟩,⟨⟨Z481,Z3198,Z481,Z481⟩,⟨Z1158,Z3920,Z1158,Z1158⟩,Z1704,Z2414⟩,⟨⟨(R u6 Z648 6),Z3315,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1360,(R Z3998 u45 45),Z1360,Z1360⟩,Z1883,Z2574⟩,⟨⟨(R u65 Z835 65),Z3524,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,Z2060,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3616,Z882,Z882⟩,⟨Z1496,Z4085,Z1496,Z1496⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2896,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3860,Z1045,Z1045⟩,⟨Z1592,Z4149,Z1592,Z1592⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z544,Z3264,Z544,Z544⟩,⟨Z1207,Z3942,Z1207,Z1207⟩,Z1745,Z2456⟩,⟨⟨(R u7 Z703 7),Z3373,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4021,Z1389,Z1389⟩,(R u70 Z1941 70),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2796,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z3670,Z935,Z935⟩,⟨Z1519,Z4101,Z1519,Z1519⟩,Z2227⟩,⟨⟨(R Z417 u105 105),(R u59 (R u57 Z3001 57) 59),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),Z3882,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1622,Z4165,Z1622,Z1622⟩,Z2361⟩,⟨⟨Z567,Z3280,Z567,Z567⟩,⟨Z1269,(R Z3962 u45 45),Z1269,Z1269⟩,Z1815,Z2475⟩,⟨⟨Z745,Z3427,Z745,Z745⟩,⟨Z1411,Z4037,Z1411,Z1411⟩,(R u71 Z1988 71),Z2686⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2814,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z3760,Z978,Z978⟩,⟨Z1538,(R Z4117 u115 115),Z1538,Z1538⟩,Z2243⟩,⟨⟨Z459,(R (R Z3100 u122 122) u123 123),Z459,Z459⟩,⟨(R u7 Z1127 7),Z3908,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z616,Z3302,Z616,Z616⟩,⟨Z1316,Z3983,Z1316,Z1316⟩,Z1840,Z2553⟩,⟨⟨Z790,Z3495,Z790,Z790⟩,⟨(R Z1449 u25 25),Z4053,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2023,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2862,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3803,Z1001,Z1001⟩,⟨Z1569,(R Z4133 u45 45),Z1569,Z1569⟩,Z2265⟩,⟨⟨Z503,(R (R Z3205 u122 122) u125 125),Z503,Z503⟩,⟨Z1172,Z3924,Z1172,Z1172⟩,Z1715,Z2419⟩,⟨⟨(R u70 Z661 70),Z3319,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1371 u123 123),(R Z4004 u115 115),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1890,Z2583⟩,⟨⟨Z847,Z3563,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4069,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2117,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3620,Z892,Z892⟩,⟨Z1505,Z4089,Z1505,Z1505⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2902,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3864,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1609,(R Z4153 u115 115),Z1609,Z1609⟩,Z2341⟩,⟨⟨Z552,Z3268,Z552,Z552⟩,⟨Z1214,Z3947,Z1214,Z1214⟩,Z1752,Z2460⟩,⟨⟨(R u71 Z717 71),Z3380,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4025,Z1393,Z1393⟩,(R u70 Z1949 70),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u115 115),Z3696,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1525,Z4105,Z1525,Z1525⟩,Z2231⟩,⟨⟨Z431,(R u59 (R u57 Z3011 57) 59),Z431,Z431⟩,⟨(R u70 Z1095 70),Z3895,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1626,Z2366⟩,⟨⟨Z574,Z3284,Z574,Z574⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z3968 u115 115),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1823,Z2483⟩,⟨⟨Z752,Z3434,Z752,Z752⟩,⟨Z1415,Z4041,Z1415,Z1415⟩,(R u71 Z1997 71),Z2690⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2835,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3764,Z984,Z984⟩,⟨Z1545,Z4121,Z1545,Z1545⟩,Z2253⟩,⟨⟨Z468,(R Z3104 u122 122),Z468,Z468⟩,⟨(R u71 Z1144 71),Z3912,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨Z625,Z3306,Z625,Z625⟩,⟨(R Z1320 u122 122),Z3989,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1847,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3510,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4057 u115 115),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2034,Z2730⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2883,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3816,Z1013,Z1013⟩,⟨Z1573,(R Z4137 u45 45),Z1573,Z1573⟩,Z2269⟩,⟨⟨Z510,(R Z3210 u122 122),Z510,Z510⟩,⟨Z1181,(R Z3928 u115 115),Z1181,Z1181⟩,Z1722,Z2424⟩,⟨⟨(R u70 Z670 70),Z3324,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4008,Z1375,Z1375⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z858,Z3569,Z858,Z858⟩,⟨Z1482,Z4073,Z1482,Z1482⟩,(R (R Z2138 u41 41) u58 58),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3653,Z897,Z897⟩,⟨Z1510,(R Z4093 u45 45),Z1510,Z1510⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),Z2907,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3874,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1613,(R Z4157 u115 115),Z1613,Z1613⟩,Z2346⟩,⟨⟨Z557,Z3272,Z557,Z557⟩,⟨(R u121 Z1251 121),Z3953,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1777,Z2465⟩,⟨⟨(R u71 Z726 71),Z3386,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1403,Z4029,Z1403,Z1403⟩,Z1958,Z2662⟩⟩,⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨Z962,Z3712,Z962,Z962⟩,⟨Z1530,Z4109,Z1530,Z1530⟩,Z2235⟩,⟨⟨Z440,(R u59 (R u57 Z3015 57) 59),Z440,Z440⟩,⟨(R u70 Z1102 70),Z3900,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1635,Z2371⟩,⟨⟨Z578,Z3294,Z578,Z578⟩,⟨Z1297,Z3972,Z1297,Z1297⟩,Z1828,Z2487⟩,⟨⟨Z771,Z3441,Z771,Z771⟩,⟨Z1419,Z4045,Z1419,Z1419⟩,(R u71 Z2003 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2846,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z991,Z3780,Z991,Z991⟩,⟨Z1550,Z4125,Z1550,Z1550⟩,Z2257⟩,⟨⟨Z473,(R (R Z3180 u58 58) u61 61),Z473,Z473⟩,⟨(R u71 Z1152 71),Z3916,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1695,Z2410⟩,⟨⟨Z633,Z3311,Z633,Z633⟩,⟨Z1349,Z3994,Z1349,Z1349⟩,Z1851,Z2568⟩,⟨⟨(R u65 Z828 65),Z3517,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1460,Z4061,Z1460,Z1460⟩,Z2049,Z2738⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2887,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3827,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1579,(R Z4141 u115 115),Z1579,Z1579⟩,Z2304⟩,⟨⟨Z519,Z3246,Z519,Z519⟩,⟨Z1191,Z3932,Z1191,Z1191⟩,Z1730,Z2432⟩,⟨⟨(R u70 Z677 70),Z3335,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4013,Z1379,Z1379⟩,(R u6 Z1918 6),(R Z2617 u49 49)⟩,⟨⟨Z868,Z3591,Z868,Z868⟩,⟨Z1486,Z4077,Z1486,Z1486⟩,Z2154,Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1872515 ok1872515)
