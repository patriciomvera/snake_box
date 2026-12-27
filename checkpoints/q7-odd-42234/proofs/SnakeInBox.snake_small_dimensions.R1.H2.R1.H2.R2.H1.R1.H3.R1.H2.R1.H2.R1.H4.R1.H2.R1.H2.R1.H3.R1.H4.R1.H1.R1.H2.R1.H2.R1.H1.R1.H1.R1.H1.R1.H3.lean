import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835067 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 1900760) (lf 141841429446674) (lf 141841429446674)) (node (lf 8781505959783715651750) (lf 138551887888456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527523827993837576) (lf 8265145767599913156766)) (node (node (lf 50031738740763) (lf 3522835) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 13893198023) (lf 1062977070778040484)) (node (node (lf 11476983971) (lf 3375461) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 990909030104334484) (lf 131407411962059)) (node (node (lf 101716168319113) (lf 125355600674856) (lf 101716168319113) (lf 101716168319113)) (lf 13356277955) (lf 68725987057755) (lf 132507192058031))) (node (node (node (lf 1695903) (lf 8523735103) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (lf 8560226109437932765320) (lf 123709890961569)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 123709085556937) (lf 131407277777063)) (node (node (lf 99517413499043) (lf 3285391) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 118211661586583) (lf 68727060930661)) (node (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 121510733455565) (lf 1974385))) (node (node (node (lf 14161240211) (lf 8389533761) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 126459138850916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 2080595991) (lf 3277119) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 6107586627) (lf 62129454227529)) (node (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 15101272279) (lf 139104396091621)) (node (node (lf 4094009387) (lf 139650191573046) (lf 4094009387) (lf 4094009387)) (lf 1026937276964839618) (lf 9298154428528259072156) (lf 8892402629997261095088))) (node (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571364) (lf 14832771277) (lf 57731139018789)) (node (node (lf 106113677910173) (lf 3359063) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 102762974726248130400632852) (lf 132506789388457)) (node (node (lf 1035923583082487970) (lf 1835104) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691421873) (lf 122610379350219) (lf 62129856929839)) (node (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 123710025195727) (lf 1859763)))) (node (node (node (node (lf 13020446866) (lf 15571026104) (lf 13020446866) (lf 13020446866)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 120407194837147) (lf 3277089) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 16040714439) (lf 1892455)) (node (node (lf 15235113123) (lf 3506533) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 52232641372183) (lf 1071986469458690250)) (node (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 68725718605901) (lf 131407411994831))) (node (node (node (lf 1812111379) (lf 17114710238) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3359031) (lf 10805813403) (lf 10805813403)) (lf 12953526453) (lf 1008921229322191048) (lf 1071984270166999238)) (node (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 972895731106496662) (lf 68727060930605)) (node (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 139103053766813) (lf 7584194609))) (node (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 139653278580836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1053962173398221003) (lf 15772459235)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 14295916739) (lf 132506789404901)) (node (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 14564368585) (lf 139104396091565)) (node (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 69825498701915) (lf 974965))) (node (node (node (lf 118208171532435) (lf 3195149) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 15906611405) (lf 107598678058756990325784612)) (node (node (lf 105563922088092) (lf 3490135) (lf 105563922088092) (lf 105563922088092)) (lf 35738221977645) (lf 119311307530437) (lf 16175145161)) (node (node (lf 1384489) (lf 1966192) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 121510733373595) (lf 69826438324327)) (node (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 140202833862871) (lf 8389566549)))) (node (node (node (node (lf 1638537) (lf 139104127525053) (lf 1638537) (lf 1638537)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 106389051217826615441096736)) (node (node (lf 102815008776339) (lf 3408169) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 62128917192777) (lf 108203214782563847118798886)) (node (node (lf 55528088969251) (lf 3424615) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 122610110882003) (lf 1071985919098699946)) (node (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 53332555767837) (lf 140203773452495))) (node (node (node (lf 10134659219) (lf 140203706269886) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 138553095848026) (lf 12550840499) (lf 12550840499)) (lf 12175256455500821782594) (lf 1013430876934635680)) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1728595) (lf 1071983720075411622)) (node (node (lf 1026915284316102818) (lf 3252619) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405471) (lf 53332287348821) (lf 139104396091627)) (node (node (lf 129204361715875) (lf 117659958689846) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 139103322218701) (lf 132507192074449))) (node (node (node (lf 117108525670547) (lf 3293443) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447603) (lf 139653412798566) (lf 103916265447603) (lf 103916265447603)) (lf 5436448837) (lf 15504007363)) (node (node (lf 10671579287) (lf 3490121) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 14430134419) (lf 16175145191)) (node (node (lf 127004935774371) (lf 1474612) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548574) (lf 52233044189259) (lf 9298240007368016167084)) (node (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 52232909938767) (lf 974947))) (node (node (node (lf 117658348609682) (lf 3326221) (lf 117658348609682) (lf 117658348609682)) (lf 93696104730989123407855638) (lf 7449731147) (lf 128108474425541)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 117112149942421) (lf 1925227)) (node (node (lf 89464347826474012186542088) (lf 100066832859176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115288670369) (lf 120410684874907) (lf 69826438291535)) (node (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 1035945575865450695) (lf 122610245099727) (lf 7852433461)))) (node (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 864788446912544936) (lf 123159664394326) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 837756402579759250) (lf 3309867) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 132505178595533) (lf 131407277777123)) (node (node (lf 55528894308389) (lf 3359083) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 122610110881943) (lf 68726792478821)) (node (node (lf 58827026554915) (lf 119858847760436) (lf 58827026554915) (lf 58827026554915)) (lf 55530236715075) (lf 123709890978005) (lf 8855513644349823500462))) (node (node (node (lf 10403111059) (lf 8523751521) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 128657893703776) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 14832345237) (lf 3440955) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 5704933395) (lf 57731273498665)) (node (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 123709622509781) (lf 130307900350669)) (node (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 9298167940976811344076) (lf 132507057660081))) (node (node (node (lf 116558702747794) (lf 3449251) (lf 116558702747794) (lf 116558702747794)) (node (lf 103915996995733) (lf 138554572243056) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 8634112179769926238370)) (node (node (lf 14966579351) (lf 3391829) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1744981) (lf 15638257833)) (node (node (lf 127005338427555) (lf 1638472) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 12765570287955625001034) (lf 9298240007367613317292)) (node (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 69825364418639) (lf 811059))) (node (node (node (lf 50029859676187) (lf 3260687) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957927) (lf 14027448523) (lf 130307766132901)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 121510330671253) (lf 131407546245323)) (node (node (lf 101716705222823) (lf 116559507521576) (lf 101716705222823) (lf 101716705222823)) (lf 869299194036617376) (lf 990912328639266970) (lf 132507192090831)) (node (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (lf 48933166964805) (lf 140202699612319) (lf 7986798679))))) (node (node (node (node (node (lf 1335443) (lf 1900728) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 139651399532616) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 9371954918371161194654)) (node (node (lf 50031738707987) (lf 3178773) (lf 50031738707987) (lf 50031738707987)) (lf 105015642841239) (lf 14966972619) (lf 1044961022799544484)) (node (node (lf 12013854883) (lf 3391845) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 990910679573102740) (lf 131407411962027)) (node (node (lf 128105521160357) (lf 126455112319016) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 53332555816989) (lf 140203907735759))) (node (node (node (lf 1695919) (lf 8523604031) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (lf 8560262138234951729288) (lf 123709890896033)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (lf 12953526455) (lf 132505178579145) (lf 128108608413863)) (node (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 122609976533143) (lf 62129722662989)) (node (node (lf 96218878664867) (lf 131953475846196) (lf 96218878664867) (lf 96218878664867)) (lf 55531042086981) (lf 139103053766869) (lf 7584211053))) (node (node (node (lf 7748434236364146507923) (lf 8389402689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 6107586579) (lf 62129454227497)) (node (node (lf 56628540153895) (lf 3506557) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 14564384969) (lf 132507057823949)) (node (node (lf 4094042157) (lf 105565599039546) (lf 4094042157) (lf 4094042157)) (lf 1026937276964864197) (lf 9298167940976408625308) (lf 1085498367919390896))) (node (node (node (lf 47832447049751) (lf 3178761) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163571348) (lf 15906513101) (lf 107598678076773038304280644)) (node (node (lf 123705863954589) (lf 3408215) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 102762974708232082422267924) (lf 15638241481)) (node (node (lf 1035927981128999074) (lf 1867876) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691421857) (lf 122610379350171) (lf 69826572574823)) (node (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 140202833862875) (lf 1728691)))) (node (node (node (node (lf 17717067785) (lf 2072701) (lf 17717067785) (lf 17717067785)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 1843297)) (node (node (lf 102814874558611) (lf 3522851) (lf 102814874558611) (lf 102814874558611)) (lf 828762948696850582) (lf 16040845519) (lf 61029942616103)) (node (node (lf 8338730055520019054755) (lf 3539301) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 103367511432038939215151174) (lf 1071986469458690218)) (node (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161600707) (lf 68725718605853) (lf 131407411994799))) (node (node (node (lf 1812127763) (lf 17114710206) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 1013431976714764448)) (node (node (lf 10537361557) (lf 3408183) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 1080978823360118984) (lf 1071984270166999206)) (node (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856825886) (lf 999917878962077846) (lf 68726792429645)) (node (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 123709890928845) (lf 132507192107241))) (node (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 128658296356966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1053962173263995074) (lf 15369789635)) (node (node (lf 10805829783) (lf 3375433) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 14295916691) (lf 15638257893)) (node (node (lf 10847144907794660253730) (lf 3441023) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551833759) (lf 15101272265) (lf 139104127590605)) (node (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 53332690001999) (lf 958563))) (node (node (node (lf 118209782145171) (lf 3244301) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 8707854109071898132676) (lf 107598678076771388835266596)) (node (node (lf 123156108132508) (lf 3539287) (lf 123156108132508) (lf 123156108132508)) (lf 68723839311925) (lf 119311307530389) (lf 16175145129)) (node (node (lf 22542605918217) (lf 2064508) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 122610245066955) (lf 61030076833871)) (node (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (lf 963883583378350274) (lf 123710025162911) (lf 8389566517)))) (node (node (node (node (lf 147339658756124) (lf 16980476124) (lf 147339658756124) (lf 147339658756124)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125705) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3457321) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 12396716473473078771788) (lf 108203214755541699262988326)) (node (node (lf 55528894275619) (lf 3457383) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 119311441748167) (lf 1941613)) (node (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 68725718556749) (lf 140203773452463))) (node (node (node (lf 10403094675) (lf 8523849841) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (lf 113813212455107) (lf 1859683)) (node (node (lf 12684894365) (lf 3522871) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 5839167571) (lf 1908841)) (node (node (lf 1026919682362613922) (lf 3449251) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200686117051) (lf 48934106603593) (lf 132507057873101)) (node (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 139103322218653) (lf 132507192074417))) (node (node (node (lf 117110136283283) (lf 3326211) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 131957099724906) (lf 101716973740197) (lf 101716973740197)) (lf 6241755205) (lf 15504007331)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 14698569923) (lf 132506789404873)) (node (node (lf 100617059377319) (lf 1490998) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 52232909905995) (lf 8855504637150434525356)) (node (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 69825364451415) (lf 974931))) (node (node (node (lf 117659959222418) (lf 3162383) (lf 117659959222418) (lf 117659959222418)) (lf 93696104703966975552176150) (lf 6375989319) (lf 128108474425509)) (node (node (lf 2886000675) (lf 3490139) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 121510599237829) (lf 13355938164705535475786)) (node (node (lf 89464347826477860678582280) (lf 102265856147496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118384) (lf 999920078253867210) (lf 69826438291503)) (node (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 1035945575865442498) (lf 140202699612375) (lf 8523800679)))) (node (node (node (node (lf 13691617436) (lf 139104060407996) (lf 13691617436) (lf 13691617436)) (node (lf 1080961229026328744) (lf 125358687682646) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 119310502109321) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 123709085573321) (lf 128108608643271)) (node (node (lf 55528894341157) (lf 3391851) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 119311441649815) (lf 59930565189709)) (node (node (lf 58827831894059) (lf 123157382692916) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 123709890977997) (lf 9372026984762365821102))) (node (node (node (lf 12013723795) (lf 8523751489) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 14832607389) (lf 3506491) (lf 14832607389) (lf 14832607389)) (lf 105016045559987) (lf 6107619411) (lf 62129454243913)) (node (node (lf 30239321546787) (lf 3391869) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 119311441764553) (lf 130307900350637)) (node (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 954875284611965122) (lf 8265136760400524181660) (lf 132506789224625))) (node (node (node (lf 116560313360530) (lf 3482023) (lf 116560313360530) (lf 116560313360530)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 1876069)) (node (node (lf 14966841503) (lf 3424597) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 46734814781461) (lf 128108608430249)) (node (node (lf 127005875298467) (lf 1736788) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 12765570287955625000986) (lf 1957999)) (node (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 105784551419033653416149022) (lf 679987))) (node (node (node (lf 32437539397651) (lf 3293455) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957911) (lf 14027448519) (lf 128108474179749)) (node (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 990910679573217476) (lf 131407546245291)) (node (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (lf 869298094524989600) (lf 999919527894007962) (lf 132507192090799)) (node (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (lf 57729259987013) (lf 140202699579599) (lf 7986798647))))) (node (node (node (node (node (lf 1597587) (lf 1769656) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678124) (lf 117661971955796) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 114912455614661) (lf 9371954918371161129118)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 16040714443) (lf 1062975421309026468)) (node (node (lf 15235080355) (lf 3424613) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 1761367) (lf 131407411765419)) (node (node (lf 101716705222793) (lf 128654135607336) (lf 101716705222793) (lf 101716705222793)) (lf 14161584323) (lf 51133398294605) (lf 140203907735727))) (node (node (node (lf 13825851550) (lf 14093884494345342271550) (lf 13825851550) (lf 13825851550)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769480) (lf 123709622460577)) (node (node (lf 6241361941) (lf 3506485) (lf 6241361941) (lf 6241361941)) (lf 12416639145) (lf 132506252353741) (lf 131407143526599)) (node (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 999917878962176198) (lf 62129722662957)) (node (node (lf 102816082665643) (lf 138550545711156) (lf 102816082665643) (lf 102816082665643)) (lf 11953940561512800755778) (lf 121510733455517) (lf 62129856946257))) (node (node (node (lf 1220629) (lf 7584096321) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 131956697071716) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 14430150867) (lf 57731139051561)) (node (node (lf 56628003266595) (lf 3359103) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 123709622493385) (lf 132507057823917)) (node (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1826911) (lf 1085498367650955440))) (node (node (node (lf 1252030385236402194) (lf 3227913) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 828761849185206420) (lf 14832738501) (lf 107598678076773038304280612)) (node (node (lf 123708011454623) (lf 3424599) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 102762974726246480931749908) (lf 15638241449)) (node (node (lf 1035927981531660455) (lf 1884262) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691389105) (lf 121510733439179) (lf 62129856897103)) (node (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 123710025195679) (lf 15168323762)))) (node (node (node (node (lf 17717329929) (lf 8389501021) (lf 17717329929) (lf 17717329929)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013063) (lf 6510338141)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 61029808365607)) (node (node (lf 1351717) (lf 3359079) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 103367511432038939215151126) (lf 1071986469458493610)) (node (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235342531) (lf 53332555767885) (lf 140203773485263))) (node (node (node (lf 3422740499) (lf 17114579134) (lf 3422740499) (lf 3422740499)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 1013431976714698912)) (node (node (lf 12684861595) (lf 3424567) (lf 12684861595) (lf 12684861595)) (lf 12953526441) (lf 1080987069898670284) (lf 1044962122311188646)) (node (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 999917328870719638) (lf 68726792429613)) (node (node (lf 129205167038635) (lf 109963377180726) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 139103322218709) (lf 132507192107217))) (node (node (node (lf 1243039678521843730) (lf 3219847) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 93091568007182266614972436) (lf 131956831289446) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1679437) (lf 15369789603)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 14698602707) (lf 128108608659657)) (node (node (lf 96218610196643) (lf 3473791) (lf 96218610196643) (lf 96218610196643)) (lf 7084410014100092207262) (lf 1008925627905638600) (lf 139104127590573)) (node (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 69825498701911) (lf 958547))) (node (node (node (lf 118209782210711) (lf 3260685) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 1695823) (lf 107598678076773038304034852)) (node (node (lf 123158188531870) (lf 3359067) (lf 123158188531870) (lf 123158188531870)) (lf 95509714830349899919622172) (lf 121510330785989) (lf 15638012073)) (node (node (lf 89464347826477860678582308) (lf 2080894) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 122610245066907) (lf 61030076833839)) (node (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 1035941177416278210) (lf 140202833862863) (lf 7852564565)))) (node (node (node (node (lf 1417373) (lf 16980476092) (lf 1417373) (lf 1417373)) (node (lf 132504104607917) (lf 139652204838996) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 114912858317001) (lf 108203214782563847118569510)) (node (node (lf 29140078370853) (lf 3506535) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 119311441748119) (lf 62129722712165)) (node (node (lf 58826892337187) (lf 116560312827956) (lf 58826892337187) (lf 58826892337187)) (lf 1613893) (lf 68725718556701) (lf 9372026984762366017742))) (node (node (node (lf 12013707411) (lf 8523849825) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 125359358771296) (lf 12148170899) (lf 12148170899)) (lf 120410416455883) (lf 6913040483)) (node (node (lf 14832378013) (lf 3359035) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051498) (lf 6107603027) (lf 62129454243941)) (node (node (lf 1026919682631049378) (lf 3187075) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691372719) (lf 53332287348809) (lf 132507057873069)) (node (node (lf 129205167022243) (lf 123157516910646) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 139103053717709) (lf 132507057856721))) (node (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740181) (lf 138554169589866) (lf 101716973740181) (lf 101716973740181)) (lf 7315497029) (lf 15772442819)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 14698569875) (lf 132506789404841)) (node (node (lf 127005875314855) (lf 1523770) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 52232909905947) (lf 9298240007368015970476)) (node (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 12027664488512367419458) (lf 52232909938719) (lf 974899))) (node (node (node (lf 117659959279767) (lf 3211535) (lf 117659959279767) (lf 117659959279767)) (lf 93696104730988573316399126) (lf 7449731143) (lf 130307497681093)) (node (node (lf 3422904355) (lf 3342685) (lf 3422904355) (lf 3422904355)) (lf 139101174472891) (lf 121510599237781) (lf 13355938164705535475754)) (node (node (lf 101716168335525) (lf 105564391079976) (lf 101716168335525) (lf 101716168335525)) (lf 869299194305118368) (lf 999920078253867162) (lf 132507192090855)) (node (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 122610245099679) (lf 8523800663)))) (node (node (node (node (lf 148439304618014) (lf 2089087) (lf 148439304618014) (lf 148439304618014)) (node (lf 1080969475564880044) (lf 126458199326806) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 981886983818403986) (lf 3375413) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 132505178595529) (lf 128108608643239)) (node (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 122609976631495) (lf 59930565189677)) (node (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 139103322218715) (lf 9372026984762097385646))) (node (node (node (lf 14161207443) (lf 8523620417) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 138553498501216) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 3522875) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 5839151171) (lf 62129454243881)) (node (node (lf 56627600613411) (lf 3416479) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 14564384981) (lf 139104127639757)) (node (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (lf 1026932878649893058) (lf 9298167940976811344028) (lf 1085498367919587536))) (node (node (node (lf 116560313417877) (lf 3514795) (lf 116560313417877) (lf 116560313417877)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3473749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 102762974726248130400632900) (lf 16175145189)) (node (node (lf 127005875364007) (lf 1753174) (lf 127005875364007) (lf 127005875364007)) (lf 4362477601) (lf 12765570287405265141786) (lf 62129856929895)) (node (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 105785658228184424664121374) (lf 13651122103079349665842))) (node (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 14966989007) (lf 130307497435301)) (node (node (lf 12013838499) (lf 3490145) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 990910679573217428) (lf 130307900334251)) (node (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 1810525) (lf 140203907735783)) (node (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (lf 40136939708425) (lf 140202699579551) (lf 7986667575))))) (node (node (node (node (node (lf 1597603) (lf 15571026104) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 9371954918370892693662)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 14966972615) (lf 1062977070777794724)) (node (node (lf 12013887651) (lf 3457381) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 52232641470487) (lf 129207851638955)) (node (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235326147) (lf 68725718605909) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443753096) (lf 1013431976714764496)) (node (node (lf 6241624093) (lf 3522869) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 132506252353737) (lf 131407143297191)) (node (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 999917878962176150) (lf 68727060930637)) (node (node (lf 129204361732267) (lf 139650057355316) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 139103053766861) (lf 7584210993))) (node (node (node (lf 46731190509587) (lf 3162371) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 1053955576194228418) (lf 15504023779)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 14698586323) (lf 62129453998121)) (node (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 15101272277) (lf 139104396091597)) (node (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 53332690034775) (lf 1085497268139327664))) (node (node (node (lf 100615985488019) (lf 3178765) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 15906480325) (lf 107598382910851810972958756)) (node (node (lf 123708011454621) (lf 3473751) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 102762974726248130400518164) (lf 128108474212521)) (node (node (lf 1035927981531652258) (lf 1917034) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691389089) (lf 121510733439131) (lf 62129856897071)) (node (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 123710025162959) (lf 8389566565)))) (node (node (node (node (lf 1376393) (lf 14020088509751603462204) (lf 1376393) (lf 1376393)) (node (lf 132504104607919) (lf 128657088397396) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035271) (lf 6510321745)) (node (node (lf 120409073885339) (lf 3375401) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 1712209) (lf 108203214782563847118798918)) (node (node (lf 29139809902627) (lf 3408231) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 103367511405016791359471638) (lf 1062978719843958954)) (node (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161633475) (lf 68725987057749) (lf 140203773485231))) (node (node (node (lf 82814444134824463330082835) (lf 140203706269886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (lf 58829979607107) (lf 1013431976446263456)) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (lf 864792845495992488) (lf 1080987069898653896) (lf 1071984270166769830)) (node (node (lf 810742502202319010) (lf 3539315) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691405487) (lf 1777753) (lf 132507057873125)) (node (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 123709890928797) (lf 132507192107185))) (node (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5167996997) (lf 15772475619)) (node (node (lf 14966595743) (lf 3457353) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 14430134467) (lf 128108608659625)) (node (node (lf 100616656707747) (lf 1376296) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548590) (lf 1794139) (lf 9298240007368016167116)) (node (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 53332690001951) (lf 958515))) (node (node (node (lf 100066162565266) (lf 3293453) (lf 100066162565266) (lf 100066162565266)) (lf 93696104730989123407855654) (lf 5302214727) (lf 130307766132963)) (node (node (lf 123158188531868) (lf 3391835) (lf 123158188531868) (lf 123158188531868)) (lf 106115557187765) (lf 121510330785941) (lf 8855486620552901755048)) (node (node (lf 89464347790445215167578120) (lf 98967321215016) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 122610245001371) (lf 69826438324303)) (node (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 1035945575462789314) (lf 140202833862815) (lf 7852564533)))) (node (node (node (node (lf 1679517) (lf 16980345020) (lf 1679517) (lf 1679517)) (node (lf 132504104607913) (lf 119861129461846) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 120409073868947) (lf 3244331) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 123709085573325) (lf 108203214782563297027211302)) (node (node (lf 55528357437477) (lf 3539303) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 122610110881991) (lf 68727060930667)) (node (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 105181121531399715726917660) (lf 9372026984762366017710))) (node (node (node (lf 14161191059) (lf 8523849793) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 126458870415456) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 12684861589) (lf 3391803) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 5704933443) (lf 57731273498697)) (node (node (lf 1026919682631073957) (lf 3219847) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691372703) (lf 53332287332425) (lf 139104127639781)) (node (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 139103053717661) (lf 132507057856689))) (node (node (node (lf 98966516703378) (lf 3416479) (lf 98966516703378) (lf 98966516703378)) (node (lf 103915996995749) (lf 139653681234026) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 15772442787)) (node (node (lf 12819095703) (lf 3375445) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 8043744303020015894674) (lf 15638257865)) (node (node (lf 100617059360931) (lf 1572928) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 52232909840411) (lf 9298226494919463764140)) (node (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 69825364451359) (lf 811091))) (node (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (lf 105015777091763) (lf 7449862223) (lf 130307766132933)) (node (node (lf 87650737709102135901454371) (lf 3318163) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 119311307415701) (lf 131407546245347)) (node (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 869299194305052832) (lf 999920078253801626) (lf 140203907735787)) (node (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 140202699612367) (lf 8523800631)))) (node (node (node (node (lf 1433759) (lf 8523735135) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880040) (lf 128657222615126) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 132506252353743) (lf 131407277777095)) (node (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 122609976631447) (lf 68726792478797)) (node (node (lf 10994520702001000833058) (lf 126455917625396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 123709890977949) (lf 9372022478413690945710))) (node (node (node (lf 12013756563) (lf 8389533793) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 5839151123) (lf 57731273269289)) (node (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 123709622509769) (lf 139104127639725)) (node (node (lf 3020251173) (lf 138550679928886) (lf 3020251173) (lf 3020251173)) (lf 1026937276696404162) (lf 9298167940976811278492) (lf 1085498367919587504))) (node (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 14027432133) (lf 59930162520101)) (node (node (lf 1297071879269629980) (lf 3490133) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 68723839311931) (lf 102762089264516544363790356) (lf 132506789388489)) (node (node (lf 819750800968704162) (lf 1785946) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691421881) (lf 122610379350227) (lf 69826572574827)) (node (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 123710025195735) (lf 1859795))) (node (node (node (lf 32437673615379) (lf 3490067) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091735) (lf 16040730831) (lf 1062977070778040516)) (node (node (lf 15235063971) (lf 3514795) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 972894631594852500) (lf 130307900137643)) (node (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 53332555817045) (lf 132507192058063)) (node (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877828) (lf 9371954918371161194702) (lf 15638143161))))))
set_option maxRecDepth 524288 in
private def p1835067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8426e4c2585b20922611c4b309b9308626a809896f72dec3324c1f8eb620a260ec2a50515306e1558802983312cc2704c1782b61ac260ac15b0d59304e2ce88169823111c2bd4c0f8cb21f92606c7690d1d2aa65548924981708ac1384859901e21644824c09879e1a4a603c7690d21301638c880e98070c741384c0182861a4a5ffc6d110052ff611587dc909724dc425486990d200725fdc22304e1219e433801297f3046457b4bf78742198a5facb250cc521261ca8420908f21244234bf3879e142a5f8c3a117df198c59184dc96a313345a8419d832e06742ad855917db01f4041842f08562a025f5cb1b0cc90c4e1c1845907810c46189801506212fa607c828104c92f9e2638574968b2f94594874716892f9640b88150b6e2dca5f1c24d049e0a4416c837a96eb12945ba4be1807601ba5efc155031d2ca61848b2897bb118c22f867e97b71e040ac86aa97b32f642d8874b10252f665a68813102a16cc5944bd7959e11125eac829105a0cf45744b9787d22e5a5e9c469003616cc3ab4bd188ca0eea5e7c4cf07ce2f2c354852d0f021dfc5e6c06d00492f2e00383e717931aa45e3c6ad0f02057a5e2ca350a82286a5e1cbc313ee15044f94bc38a86152c50c4bc188ca0f025d8cbb1178225dc36189f897831b1c3608980977f1e043e24bbd94361ad450e4ba19742261c4bb80250d761e444c14ba1977a1b1c35f8ba114992ef64ff80250d7a1e444fd4bb1976229125dbcbb30e961d345db4bbb8c8e1a0a5dccbb30e921d1c5dbca9f00362ed618488169767204c40a8307153d2ec64ff86c5130d2ebe5d789fb0d8a260a5d7c6b70d7225da5d6c0cb01ae0dda54fc5a9153d2eae24284790f892ea63c1849d0f892e9e19c882c974b0c141314ba387be1aa25d0c79100492b7e3c08ade973f1b4c3554b5d816a11a45ae4b9d841a1f125cdc7c703e61ef25ccc1d90035233e49188ce972f1dfc354494583ae006a430c9010ec621844a28824972b1ddc4144b93928e2402472c93311c923864a388e097232bec48048c190f224844604b8b861a0c2c5c54b8f879e1a3a5c6c6490fc92cce1538b3297171d1c00d4b8984620bbc130487d91f2215600e885510f92e1e17282b6970b24344a388ca97071f843854b5f899a2d7a5c0c38107d92dfe04b82d696fb1d0c00d4895860a205a42fc85f11292dee58c890096f32c9457b4b77876e19fa5bac7430f8d2dce3a38b5c96e318d4347466d8c6a1a4a333c6670f9619b25aac32d16a92dbe11b834305a12db624487c496d717ec5b4c79110512d9e1f086a8965b20ac596882c96cb07ec0124b638da2200245fc29f10090bb645f82ec96c30aa4402489f927a227a5afc5df0a4d240e49e890296bb1d2400d4b5b8dd22002273c6ed1639137e26f87cd09cd2d6611b82f505a12d5e182829b06e92d5611b8288912708bc14f828890b7216c4494b538fba22744a3892496a317c45a7c4410af52d363a6801a96971b645a4c2ad10052d1e3be882a968b16d4409493b927a24ea5a1c54110012d0629e8806967f14f44024b3d8a8217a431785270a56133c23d8801081e0fb259dc54310012ce653e889c966f0ccc53b485790ae243a59ac5e90a4d2cce10b837a965f131c5974b31888615ea597c5990ae9229e42f88a6965b17f4595c78500492ca6183801a964f08bc14e828a90bb217446f4b2589c62c8e483892311b92c8646f88a591fe229258fc8cd11b324f446c4b1d8556201a58dcab511452c664a38944962f17cc296488d9262223258ac2a3100522d643088b496270a8c4024b1185520dea587c6cb1001234642e88d0961b1cdc40a4b0b8a92200223bc3d30a1611dc3474b098a162c1e41288e51266252a582c2a910052c0e3fc84bb0ba20f4c285453b898a14ec2944b01845e0a7c1454aff844a0b941244afd913a2bee4a3890c95f3119400d4af78fda0e843344af58c6a1992579c30100352bc625a87dc959f116c5674aef898a14f42934aed8d061a04233874500352bae341868108ce0eea574c48915b12b9e244802495cb06d43884ae38c6e1c5437a4ae182a21b643564adf8efe009256ec7750e212b6e31b87190de524664a3891895b307fc0124ad788ba073c00d4ad58eba28da569c45d0af12b460b6890d128e223a567c45d10252b360d282d295970d1c1a28024959319343f24ac78f0620a2562c06300c22af2561c26f0d222b064578abf9246244a55ec147029229b65368000957703bc06e4ab9808a093255bc0970ae92ad642d89069567050c1374ab195522382557c5f9155b17dc0124aab8c9e1f92554c86111ad2a9e342867f0dca04ba53fc001023629fa552c57915471354550c4d300112a7e2d3801a953b0bfc53c4a9b85fe0bf400d4a99847a2a5e11f8008952b1c2c38881db1527117400d4a91811e29e2547c10d02152a3621d801a95171e3c43ac78d004921a643a884d802621344344a898eba1a42423c84700012a1e32a84430e1d2a1632b8008950701240258a81800229fe0098847126a219a53ec947115129ee486868e94f31cfc39e801a94ef08c417782d094eb1f845314a7387c21492538c3a113ed29be3fc868e94db0074425893710e929ae43a801c90b3216449f4a69870e0e0c3844a67899e2996268800894c705543564a61876213fa52fc0ab0035) (q (ReplayFast.packedGroup 6 0x1df463d8b630da220ac2fe8cc58a2e2d943574c2d99b61cc43bb881510562b2c662490799b6241c29e8cdf1859241e66d8ccd120e1c4c40a8cdf0335241e66d890719bf32b466ec785068a20aa483c7ef199a30b40cd852f102e15f44834cdb8bf62b1a483c95b120e256435b8964920f32a44838cd987422562483c663120e248c46e84dd19af12d44af4cd5841a1e143e24cbf8bfa17ec0124c2d999a066c40a87410e621c4c40b857d16c6200435986eb0f5620a441585f30bd217ec2fe8be5004a330418d833b0692330c6168ca9197a32fc08c8665120e248c46e8cd505b627844ee89e3184e276a66ac9c7138a27344e58c278a6e12d46134c2d9982273c4f282db044a30b2666c54316b5066e66287850f061ddc0cd8ccd0be613342d3882d004a034c06b857b0a5a334e1c48446999b066c05d8cc50f061e143be8ccd003200942fe882d019a035c59e8aef0b7533360cd80bb198a1e143c18243061e3334668c5fd0049333e36e8686999b1e0c3c28cc9905a32ae19e8024833733143c187851956066c4094cb1869620b20cdc741033532ae11282231961066e405819b12c61df46558964996f1eb465b4cc5905220ac2f485fb0bfa32d466288031002150c66482a5069a07c4665c7bf0f8a1d1c2544cc98486331c1574cc5905620a42fd85fd196a17a42f986b30da21b7437486eb19723314663c3490049331618d82d9069a07c43e1871310221cc46508c99198230b4661c225044626a2660c7f10fde282a616ccbf1482290c50589b713ca28a44c087fb028618f45788293185932fe6548cbd197e0a6414a89aa997b32f44b84cbf98ea283461989fa997b32a44c1897712fa25e43fd8cba9933131464c4cbb87422bc43318ab5125532e63da8cb7895211844094cb586760092659c4610f8532c66588cad804a2b2c6564cb1935232be012834b195b17f44164cab90261eac40182910f5e1c4c3be877719521fc416c89590d6e0e8461986631202241c4a3892311460924086894f00220a940c5895302721fec454419b8336256c40987ab1002327629e895c98eb04646568c46926b31d42964885800a001c639419b8efa1ddc64e8ca9110a1e143c1875b126a283c50680250ff2204c05f87130f561d1c5b98801013e0bfc056852f138e08946558a070976066a655caaf194b15d42bb838f088d24d63be877719521e0c49a8ca5102532a631a8637149532966508747098e14046538b73151f02b42bc49358eb61df43bb8783110a204c6558ca10f0a24d428085030fbe1f8c26484cb12ca151c2a487f90a5e076c3898b7305fe06ec54789cb194a08941e786b70fba215c3474a8f8ff22a3c65983cf0d6e31e42e38cb113992a3e3fc892b1246241c4898ca90d2204e40048a8f15e932a635b895883371f744958927124624f448f88e30de61bd4581842b032e066a49ac75b0efa1ddc3c18885102632ac3a387ab0e260b641ca8b7305fe32bc3fc8ca9196a20020cdc19b10d121ce49a8872996b0e5412184e9196a24ac49189070cc615241de8baf100600140038387054a31ca65ac54919672714658c2250fb932be1ca824313a220044018549044a13a414883bd000a001c1c387e504820a944c18baf0232198c656cb1b049132ae65087470e2612c43e984bb0a020e545b98ca709fa02b42bc8ca5145632a61e786b71945329e1c18446994b15244fa4ca38d1e2e443314ca1816e2dca64ec8850f0a1ddc3be8a411486282c31e88130f562dcc40082ff015a14bc29e85490a8e273c50d89f9146a08943fc83cf193a30a425884bb14522abc2ba4c298fba30a4285488592d622143f78962993b17142e38be71451221640b88130f9a1f2c64f87ed192e32744424c9f9716267264ec8130f56205c3be875b100214bc2a485471716267c4ce899313362dcc1e786b7015a31e42e285c717ce266264bc813102e221464b8b731937131405b8c998a7a13f264bcb8b132d22165c5899480cb007403288791242221264ac2250491324e26e8b230cd131e63fc8c7899232b041374b1f8d6a0e841ff8b1f09b9323e1728c8d927e203a645c6b50cc5322611b828e94f7251c53d48db9266236a643c7871051321611b87e4920b24cc48248b3918a22ca641c70705ad320601f809898ff08bc3f24c7d8c6a1c845fb4c7b8efa20a263cc50b0d1e31de55f88e698eb0fb40028007071a31ce12087e498e30bec1a64c6f8d961aaa636c6730fc931ae1e7849107fd31a611a87e498cf11143874c65898a149246fc64702561b3c34148a591be22941254c638e2a3172630c003000e135a62fc2d91029317631b866498b709c4562826e90ef21dc00e48fd91fe23f2608c005012e304262cc7e308862a1c166857a98af0a8c1bc4c558f3a1c22629c23105a131463ae8c4f8c7a1a3a625c223049124360228c4a915322a4486826f0d220c6c3ad882a989b014c1334c4b872a13fa624cc2b0fc9311e3f7811915e92e4e5c988a8988b1c0c16b4c4395f6235a620c3e10dae150c2124c3f82861a4261ec2231877050c3ee8c398d22215e42b8926986f252c456c933115930d64a5891192662442619c7ed0232092458d8af69863193c3844c2f91d223fc4584c2d84de249c49e88aa9857000c00286589853238c49e892695631fe425983cf0742142c55884dc984f) (ReplayFast.packedGroup 6 0x11c635b847088ef1fe423b4c49807e312263ec6bb18f9304626a8c1095631fb45584be984722fa264dc6b5193534ce3728b4897e308e45f84c478d72311a5edc65317b52bfe3f58afe95bb193c56e4ae18ca62b825c4c2a9171133ae1538cea994f11646534d318dca201a697c23718e134b605d85c31a57006418c4d29888215ca5aecb5d06f5349e17a8c129a4b1cc440a4d23891611f43e24d218f7e11fc3e34d1f83aa0dea68ecaa30ae5346e220848c92470e04356491f9246247a450c9331141246e49e891a9a3302a41ba4d17834a080268ac0af05a1344e06a82d09a2312943164b5d902a2d7440b4d0f8e661cd400d4d0d835a0b3a685c3e9091921ce439801c9a13073c0dc4d078bd220b2627c3cf189d07ae0f581e904dd21be00988f710dd34163eb8662812302440044d038b02281a680c6250f8d33fe3df84630f8933f605a801a99f7039c1bb484b909600025c1cb83059d33e6022824a99ef0bd440a4cf58e2a283a679c10302020b3a460c1cb059d1d963fd81470c821a42195c7650ece0074460832a99e306d41674cef89160092676c3d90a5133ae0958b8899d313343f24ce7819202a40754ce581ca025406e4ce380220642670c6e51005334e1bc8373016603aa665c4bb140d32f625387c499730ed433f4cb785ae0b3c0568a9496fb142413947518e8a2df23a7c74f00321d42624c0411891327e1a38a8a993718d43f987630d21325e132803111f531c60aa8286987308ac19282b6982b30543fb87fd144930564d887f513812ff652887f514392fc60ad828e97df005c00a8752967b131c2d1881717ce2cb62b981db015a2b3c00d435181ae036c577434f86a2007c1a74af18ca63052554c5b70b6a006a493c5b10b66006a0c0c1830302109a489c01700320c3a483c531184523ee1328261115302dc02c485788c612a2238c63517e10fe61828c7085bb0a5c1158251863a09ba0cdc6eb183505ce66d8b2d19b63334128878503e220a42f48ccb0dd609440f88785105217a466d8ccd199632e43e187310e261acc2e283490676077c565831b120e066c66f82dd195205cc4cf8a2b146e27ec5b9830d102e2f942be8a0d0fda0e841aec4b506b905ce6668cdb19be066c483831b159609440ef878503e20cec1a488290b8a17a466582dd19721f0c3988ca90e261acc0b987c90fa61fec4c689ad136a2dcc186881717ca15f44d783a106bb14dc5f74173999a336c66f819b120e0c6c565825103be1e140f8833b069220a42e285e919960b7465c87c30e6232a438986b302e626344d689b3136a2dcc186881717ca15f44d787ed096a14dc65d822119a505ce6668cdb19be066c483831b159609440ef878503e20cec1a488290b8a17a466582dd19721f0c39886b306ba27144e6898f12e62dcc0b9830d04421f6c40b8be50afa271c29b8cd286bb333466d8cdf0336241c18d8acb04a2077c3c281f106760d2441485c50bd2332c16e8cb90f8608ac0b9835c87ef249c3ee435d8e621c4c65e8b7317ca02ec64d417384a20cec0b9829712ad05ce0a18cdf04a207c43c288290bd2336c6668ccb19721f0c3988ca90e261acc2e283490676007c18d89070336141413788a9115622bc4a3893d1246240447d888f124e244c3498471192e20445f289dd0e262dcc05d83c50d66333440b8be50afa02e44ca89f1141205cc333810d04d2099c3ff87e317c214a20b9c3f907ee0ff4308835d02e511c63f68af10cc60e844fa42dd8d661b7465c8a2913ca26dc52089cf13021f0c5b9822b052e1fec0a18731193e027c1378a43102e2f9445588af0c7a15f4505893d124612d445b88ef1226156c0ce85590d22020415a847108560b74434425199b6337c66680250bfa0cf41a580cd01ae20a459e8cb704a2215c5548ac38dba258a554c19b1552200c1578ce119c52aa63ef86eb10060aac4ce8a670e82047c340485799b6009406b85fd199a337c12884cf07da14ac29784b115de033459e8b9506962b2c483819b1952215c37588030556267c4c9898f131a26644cd899507421fec2bf87ed09ba2aa45fe485799b600942fe8cdf01ae333412884cf07da14ac2978aef019a2cf41a5833d1596215c4ad493582862b0a42bcccd19be241c66d80250bfa20a45ca8857126a2ebc0b28ca90fc612c43ef8cb70eb61fb467287ab102a02ec2dd801914ce06ec085810d19260e844fd89c512ee26b43fd814318722ff2672cbaf10060abc6698ce3902a1f1c185821899a71fb4654871310221d1c2dd80b904ce04346498665074224044fd89c5135a251c3fd892517f924d62be88579026205c3d5880317160aba128c5fd10521d6c06b8aef172a0d2c19e8cdb15960c6c4838cdf199a24d429683c517020fb41c687e50442334c40a825704a2333c40186b30dd6258c654896519c625c44be89790ff61fb4347885715e1338e4a98957052e30b2669c75b0e261d043d5880305220aac6698ca9175e32f44a98965185b1fec6164cbd975e25e43f68cbc99a726dc52089f9148626043fd863d0d7e30b60a18c910d1d241e66d85f3099a20b44148b950f0a009406980d70aea15ec29685a719a5066e66f8cdb199a090c0cd85f3099a20b44148acb0f0a00941a580d71269066e66d8b2d19be30b44838cdb199a2b2c0cd881519c31d044b14cdf99b6))) (q (ReplayFast.packedGroup 6 0xef2733ce6707fd39be3ef85009cdb1a0434286e3077539ae02284b109fd39a643788989ccf23844654e6592561f92731c6cb100d3986259850a94e7150c5394e5f9ac615e272ece491931396e2a48e3a90db21b42b94e598e5e19fa72bc6851cab24b43874e5389aa393611d87e48b07160c7264e518472393e32b87e49c9b01f42ad488981aa010a436c0d50af1037e06f886d1111392e22180089c9302ac01980569c8f02ac280458d8e6e2062194c58d14d50c9e194832714d5391639689289b6f08ac6db4e4388ae12a2681c58f1a05390631a86b90cd138fe01384bf0a1938f636e8b149c770edc27d4e39992a0b8471bc10f150138d61d884fa9c672d4c63a4e318096093a25cc4b900921382717cabf10f138b631a8c329c571b8c2a6439b90e60e6c5354df78b46204c40b84c71bee2cb2714c9a10ebe268a433c817102a1d3454f439b90ce0e6c4254e27946e1da451c4e258c921a02711c101036d38867038a791765387e2598a249c3b27bc18e89c0914b229460c4e1b90f624043324e19956a199270bc5f1004938561f48024896f0e8427141e183c207a40b6439b896e0e6c26e4e1392ce38463af89688ccf0e843334e0f8a8636a2706ca450ebe290a705c637143d382615189529c0f16a45da42e185c2045464a4e0589661432701c22505c6012c1254e018c921cec3424dff8c8e1b243404dfd8232199a6fbc30916522b3c23385791bee1402596c81710262cb42ba4dfb98ba283a59eca7910292a3e2d188171026076c2638b3d151e1cdc3a5801b015a02dc2bc85011bf3120c6534a8f8b46205c40981db098e2cf454780b700362b3c2bc8df78066358a547c1db098e168c27e85010a92119c1de801b07062a3a6fac3a1132537ce3208a6c9be31dd4354458d8b2216344264def849a136e3eb84db0cd137b658d824c9bd71b744b44de993ca1b2c4f34de78e2620526f2c4b512b5378e4f48de1902a205c2db8a789bbf14f4400490d9206227c334890d049937763218ddb89820fda6ecc141027a29b26ebc6830cfe07640974dd597ba12a25ebc73717ae2aa44094dd38286301a6e8c9db054626b25ebc74d0c9220540eb81cd0d0a1c2c38783b1090a2f5a6e7c815159e37226e6c8b911e2067415a4dcb8c921cdc40988150cfe11946e4c0bb0b75371e2a688009b8b057c00380f915d5370e6e18a090a6627da6e1c5310a6a27c26e0c3cf18f136fe36e86809b7b0c945594dbb8dc620026dcc295156536de19282709b6b12241f54db38c8e1b2c3544db18e8219fa6d7c4c907620e4a6d6c6470cfd220e40282a312ad211e110805f0511020e0418a80809b013442388829b5715246d4c6d71001369e6ce85b70b6a29e459488149b330d2c01248c7946a286c2e38a28874b36644ad4001874a00044634da5844a0fda6d1c8c51232067437a4da1942a1fd45024d9f92ba1fd44b64d9d9026205c1848a789b3708e40b04d9992ba14c44b04d9787ee25226cacacf0726119c23288129b2715f438988129b2300044644d8f8b1a0e8c26e4d8d9332171c4cb493d85b624f26c5cd8b1b1a289c2e98a189b1b17242e68a169b1728fc51285c714653626115826e9b0f069c3864d8589fe0e042944d8388fa121c2124d81836a32da6bfc0550606098a6bec9bb0e3226da6bdc0cf01d535e61dc86849aef07e40fe810a9aeb05643584d739a1e1c226b8c02309061c4449781b69adf1b4c3544d6d907e25a2603c63d0fe6301a6b5ca390b0228b26b4c31f064a26aa6b0cd611acf295c38c8a489acb1d743794d6381aa02626b0ca571ab629226afcca91abb1c643314d5b8c6e198a6a4cd4914a61c645224c019492262c52889c10c6a1fec6004d59803e181a6abc6570c0708cc3f245ff8c0600842ff4d55899219543f24d5381b201c26a8c6510d512b5656a8a389a9f098c1348233026135364a78d4b852e254a6a4c7170e42290a6a3ca350b0228a26a2c9b718ea2632083c007020e11143884d439a8216fc27d4d4189fe02e427d4d3f846a132c3f24bcb8b422f2a69ec06b051134ee10d81d51a7307243854d3787060eb463e4b59800608d45ac4d35802e026263ec709125e1d62496c0fb125931d608c8afe979f1ad44c14bcb8ac21694497801a96b3014c558c26504c6075c0984947898e110c21d8561077a13ea49ec22505320464124492b847224aa49bc443072524ce2a489318dc6201a497c709039e1c42496c1cb025d24ae11d80089253045c57a49258fda34d2490c6b918e911c63f6847091ff19445e748f78ca22f2a479c7e918f923be2998ab091870cb45ac40139186004a000c8c30001007647b801c90a323dc428486d924221b2429c92110a5213e498884e90cb24c443248d3926e234a43fc93310fd0fde49e83f691db24f447748b7927a22da43dc94710f523164a388ec81ef231407b402f918a00ba45ec8c5117921c647f887091d323fc479488b91fe23a23eec92f0fb9220649687dc90ff24a43ee487b924a1f7243cc92b0fb903de44580f6805f2204017487190fe00ba00ec87b003921b643c801c802721c4009486b90d6004a429c86d00250006429800090a32144000484f909e0002572c65715c9316e3fd8c5a963f1fb458f4d358c6e32ea195c763065530ce3628c3298eb1fbc63a4c938fda324a651c6351945) (q (ReplayFast.packedGroup 6 0x34de25d85d317e5164e1d88d36873f1fa42c9839f09b9366e1448d9b0519403e3658802a01b017c449500b86aa040416b48f989a61f922eec85511f2177255bc4d5156d402602c8266a00f110c2b94a638d9e298a802cc611591400e1c287e4a0030e341f64fff871a0fca7fec09705a93fee38c86649ff312cc6e04ff7870e0f025fbc7ed0d822fda7fac0970af13fce1c383bc86571fec1954ff1852a24827f7c90311c53fb61c38f8e9fd708ac7174fe9807a00ec3f24fe7884a3b842134fe58e720ebc384848907252fae362811917d624f27f1c6eb1fc30a944014fdf8e2a1bca738ca691ce13f764d489d91ba6274a7edc28b1eaa0a227ecc00500b13f5e0da870e9f9f099413080b71f9d3f5611882611fa70bdc17c801a9fa308cc326826504c21a0434180b708ce3f3e0ed801a9f9b036c0124fcb8db22c727e4c2ab001d3f1e2a68fc5801e10825fbc71517ed3f062628fc09f8719343424fc18a7a13ea7dfc4690176006a7decfb90b66249c5b98fbb85fa20527dcc81710260bfc5b94fb794f20c3440b4e458fce39127dacbff137103867d9837501c2006a7d9c21506e53ec62fe8faf867a20b27d6c793067620aa7d5c64b0c9a00227d4c2331f4f08d4004425193da275c12889be9dff131c77f8be68997132c26480089f4b00f46a94f3584461ff43f78f349f47088c149826e9f431f8c143828b01ae01c2778c4271de2108a7cfc03700b53e7605b80569f37264c4d189970d760f3c63c8f998eba26827cbce750ffa09bc0a189649f2b268c7c9c991108a266a73aca1d13921fec73a4f91817602bc169432b852a0caa7c7c46707793e3622e84469f1711642224f89815a02627c3c30b15513e163908af49f07072c0db4f81860a02d440b4f7f81620dda7bec0b501d53dee057809a9bb302e402c4a818c9e1ac253fc26304ce0aac09841c587460e7453f41178c6a045c49481e1038924a657a8929150107166ec8a6b02da071442641e1828207843484117822e2a060888a809ef31ba47b54f778a9636a27bac6eb10113dce327878b1e353dc63c3882a9edf03440384f6d8f5a18b27b5c54b10013da616d822512413d9e036828e9e933d240b04f6583de0de27a4c1fd1e913d8625d8f609ec70cdc0384399873218e43344f618ba614327afc4bb0b8e143275bc6d91d6d3d7625983f69eb715cc24587089eb31e342fb88309eaf07c410e4f5583f605827a9c1fd02c13d4607286289e9f0ce44154f4d896a161c27046d58daa1aaa7a5c1b305ad3d260fa870a9e8f06cc3884f4583fe0d5271bc1b3068a0b5a2ecc1b905a9045608a8e36879717641e5850a9e871b644034f418c7a220279fc6eb055d3cf640288010dca0aba76ec1431db93cee37488089e73057c3584f37898e14021e3c3c714d93cd631a8c289e6709c459c824a9e6309941af82669e5f0d9c3154f2d80c61432631c6c318c53cae5608d889e530bbc1674f278eba3c9631e8c3a9e4707cc10d40a7814e028c60c4f218416080278fc5e310593c760a9833505193c6e0d9870a9e330c84137465d91b20fdc32e84dc9e2f036c06a82d29e2b17b45634f138a822d82788c54110093c3e39686390c762a02537c3cf0c7a29ba786c3a10232324a785c7e104f21ffc3564f098dae0faa783c33310593c1637688069e070e8c1ce8a809e0318f463c4eff890615e277ec0d306993bee07780e90c3603344164bf38ff22fca537c75d14dd39fe29c8e7e98bb046c62e4ef98e761ce400d4ef7802e00543ab4ef58ff2143c63bcc770d253bce37484269de30e2c23d83f29ddf0f441e98a6c9ddb0c2c186801a95f32054409830b061a2be24a2c81510261a0405d89449dd722cc3ee4ee988ce204a773ca8f0b46205c40982fd05fe3b96233801a9dc7129c2124ee187020fca76fc4a70c613b7648786909db702bc16a4ed985a2073416b432b84461ad431a8c471242050c48082eb15f629f4348827304de03141954ed798a60b540fb8d089dab04ac3404ed3847a0022631c7ef0c6e3a0c6314ed1920a228433287d90491251e2638e8f0b3239242ba89470af13a6e2d68813102e076c74d801b08c6189c318836d1d9f033c0744e9b816602dc74d4ecd86860b3a65dc7ed19753b2e74186629d9302dc00d4ec788b6006a53fc11314fd3b161a580709be3193c6f84ec38c76089c1fb4ec1853e0a1a75fc7f105ca161c590c24b1642138275ec0d100dd3aee3288eb98ca6002275bc155054a06326bfcd7f15e52a2631e8a889d6b1dd43554eb3821a2bfa758c529090e2e02757c54716253ab61268b1b1c813aae3da86309bf71c4c3988dfa9d53174c50d4ea7842a0dda752c4b50ab53a8e10a87c29d4303c40df81a09d3f24e446285589d3b21744404e9b8b5a140c318862b08fa117c400841709553a6625989789d2f02cc74ac1db061d3a4e64c84ff0b563a46204838107793a3e263859909f90ace48082b312322b8a43ec6c318c5176e43e85da9d1b0b6464a4e8b85222012744cb3d0b66205a631c11918c536ee2a58dba97b32f642d98bb49d0f151c4024e7d9b3a16cc73e4e858bd6179c0124e83956a21e25a6c74b16993a062d68e7f898a13f273ecd9d167a39ee18389269cf318f41fb4e31844a0b8c7184e778e2a198a73ac1431b1104f6320813d0d2139ce1c18e7188b2) (ReplayFast.packedGroup 6 0x18d45a94db58d5636d43565129801e107a0d8c1b10049428e41490a31055449e0e78814a24b1f8c090830b04cd448e35886ab0d9a0faa6bcc793105513be277830b061a35e2277c7e304ce44842778b4d103144863f1805504cd447e17982f10035447654d8818a237205c40982ff1699446621588689af31f7c00d8b4d1af1445e17e8aa8a22b0cb41435113879e30a2888c09b0036034c17e910f83520b3a886c7e70fd62672885c7790ef600927bdc2d5059e034c7bd5109859e0b440d69107811e006a369c6d30efe44161ef86aea2071cc438651018b4a168400d50ff8976171c5f94ffb8c6e3fea87ec1d7026943ee056809aa1f33bb440a90f783b2099a87ac82b1f0a0a3a879c7df08ce11a42804ed582563b5434190f188ce3f3a877c9b5028628da876c62b0c5e118425550eb8bd2341c41481ff069a41fc066852b081e18ba874c5e91a0e20a41a38ae90a4a14ac268806ea06f076c0ec82689f8b1b5c7e24d1394f21c2a58bc2ff05fa0afc00d8a9f087615da23ac28b0d5a40dc355435b890a13342bd8b170ae60bb60579078838700c403740c581b6344a051c29502861fec35c86350fde0464334890112162bec53e885f114e4074349826f04e607840b68249049a11d406281c306b6028c43982eca1cf1f843568d5121cb07f40af4e679cce143a59ac5411669438e2d585af0035438611d800316020a7c0188ab0a1bf14d45f950dd8b4215e286dc84513854366387870903f206da86bc07301b9434e38490d30e1943563bb8d730e1a20ac869c65721a307dc0db4fb78b4e16a47768b3c9c773edc4094cb98e8232e44a24b99876e38ec33f86831a8211a45cc4f7582861afc3494889855a3dd2426c7e10fbe0364444484b89020e24222407b8876006c2cf80890ae9011e36c86aa805f2134425804700f600ba867c06b051d433608f8d76a197001403850c98f2620c283cc0d120f1431e05880e8a18b1b2435550c38ed22682860c0db213942fe49f88db184542f606b8042a03f1c4c24787bc830b407c0c2800ea17711e472150b9864a08ac13a50b78956189a85ac78f0ef64252859c833134542c62fc8024a15f18740738d0f0f8542b63898470a157150c7f650a98a821492846c3a12119429e1fb8949104942962148adaa147036c19d90a18bda009284fc3cf0ed2328a84ec5e10049426e1518286a1331e4c01250978a9620dc419899113461ba479dc4a71e760ab4007901e884b003c2124cbd8a9620dc419899113461ba479d8cbd055a083c0078d83004920361d08533096618d45f9880d11c5357631b8d5ca12b268c41989a6a127110422183eaa1230e8429987f5096618d41e786b7101a238c4878bf3103e1a3a406c90311b2198c40684dc9de71ba4253854b1e76189c156800f1de610941c08bc0a11f0e841e7908d8d6e328a845c4b30a6611c2844c98f04562632843c45b088d300e1498c02a10b27544e7897313a20cac4d45083939e04644b94d459a8a25c2840c293053225c283fc0d7069941f600a85c2a0f7275439089cea0f300e404c5077905a40dc41450758d6e1ad44ff4c8b8c6a322a7ccc9a31f32267a681cd031412161c5135073862615ec2b980af08ca170a628ce2f18a1054e0a98286a0e302dc18c506f854a41b616b810102c141ae259853118521f741e983d11166316a834c0d91f09419e1a49060a0cb17ec831c78d105141863c7882aa0bf14c425986b5079e0e842488e6717e541760ff8798a0b72d4c49e50598846109422f83c0a0af0cf465a503781ae2ba2663c34b198d404e50d89df144225ec17587211fcb0a644904f8583fa0092793c06d0a4d3afe38c8721143e1ddc510432b8e420caa6afc6bd1e4d34f625a8ebe8867195421946f18de2357a62ec6b51f09303638e8c5c90fb1fbc43e47978fe630323cac23b1a7916f63ca80230f2d16e62dc80170b7924363f7890c9e4f1fec793465d8fda19727efc7ef206d3afe1128ebe886710cc7f24d058fda3412768c7ef1da1164e1c38592820f1f840834d5f8fce357a6c2c4c91b093f5e31b8fde9e331fdc78c4f6985323da21e5c7f507953e163f38f8498bb1fbc62e4ec38fde3b0a26dc7ed09b535c62458d70981b18f46064e458d7239127b0c6bb14dd2fde31b8bf69e9b1fa47a64f1d8fea3d8225cc7f10971380e3f88e029aeb194c6ba493d8fde24f2740c6571fad2a063c38a8085430a8478e45398a723a02766c2371d9936be3258dae9c4707d47114fed8902404a33ac6751fd93e0e07d8f829d7b00e475e4ba3974600927b7c0391edd415617a8816a0a70c946c450518b1e241a827c003024a23ea625c2931895248e49183baa09b08f43f2504b898a1f92289c5131001412611b8343050d411e07c8fdaa08b000c02b43298ece0ca2821c22f11f6325c0018fdaa083001404c503f8dba2c1281ecc610fc940ee1908fa2a073040c0af5037852a04646fe8b1b192940d607d8130a0670bec40c5031808a09a2817c1b50e152c5e2668b169a0b23644818d04a05b053c1434c0b863a302a815c3331055341668284dca053001c1f54b9f8efa2e7a813c50309fa13241de502596c2015a811c00500ad4086589806ea03f3bcc7708424a03b18d4348501b826e042a80cc22f1d81405e2668c84a02b03e4098501387120fb2808c7311025)))) (q (q (ReplayFast.packedGroup 6 0x269a8e1ce27098e17dc8e15215883213f2909c225170d484652989d5148a29644c389bd241f1c647efc2e51fbd48364cf899713423d844c951b78d62040c3f24e27800e389c326867b236e10d4736520b8c7a1a42904ca1109662882903ca0f0c7a2832902d0ef12fd480e2668524a36f389c33d864d0cd200840038003236e39b400b80990aee178440992018dba474a8ffcaf323fb0a6c13051fb939212cc4e351f58832102429251b79c4e19ec32686690042001c00186a3223b026400b8e6c9c4f19a40118021000e000c1e08313077e005c20c80990d462b261ab8b1306a51a8e2fb85768cd308f48db84c7159246dc77f82bf1032131c351800706360e5435986e90da20ef400c845908be3a0488e85730b8a17c42f08bfd23ea04344b6896b1c4e475c482891123da1f9c33451f5898e15cc2f886d117fa122c2f085c51d021bac3748eff057e2064158831b0d6647d41968b8923d647e64b691f71c4f252c41288351c4d47de482891123e647b28fac6eb004608643e151f3a3ae44348e451ed9486286c52089f923b70f3c3cb51c98cd21bc44d0811913092ff68e48bfd144947561b287c2a39b290c3b48a40a36f1a8c00386e90dba0efa88ec5f70f0646da351c23d0d46131c564823d0d46131c8e38eff057e206404782cb223a000c1ca91ed0be2120c2f08e81239a106437683b309fa006c8ea91daa39b1acc8ec91cd23dd47c61558260a3df352452d8a4d14a6291451091df17fa1da43f38ca2a3db1a8c2638eff057e023c1658007000615cc21a83bd0036106437684fd23b6048402b51eb948e293c4c489bf134a028e11180a2a39f296c8e78a58a3d3297451185cd147947168e28a1aa3cf262c5248a51134e0cac4e051e594b628842e68a3aa3b7008c0ee821f1712015a8e3c6530fc91a8e88e91c70dc6476c35151e39442296c5268a5323be1da478051e1879e25628efca4d079e27fa8eec1650215471e88e800707820c4c1df845f08121b5c8e391db8bc2474440991d897fb1fcc5fe51d994b2297441c8a3ca3af32a4521863d1481475607f87e4a3a725ac8e8d1cd14b6473e41a8a3aa39b20cc41f8a3ea397296c41b89eaa0a3289451f9051142947263fc8bfca38f3a042de848c8d47471c33d864d223a08f400383bb0d46116474085770b7a0b2c350810aa38f193411e8ce8a38b173451a511d847a008c00383430bee447432686e30cf61b2c37287e502ca131c08583bb059611642bb511d8bee447426391c38ae646d62428828a23b001c2fb911d06660d0c11e8023072a1acc1e08313077e117c2b98577236e106436b86ed0fbe12c426682cb236a0594085810d12d60e948ded1bd2383210441f89e2a37f1f9c3f48a0aa37b29345228a11147618d42c78c92a37746ec3fe87fb143946ee4d887f9137144768dc8435223946e62bb82bf10311a8e33d864d047a001c1dd845908be15dc24682cb07de1a8c08551b78ae6131c1e083bf08be102424651b5a2da189a8d9c41508be0eea8d8c0d701a20b5a85cc7f7217146be31b8ecaa35b293c2c38a2a91a30f3c25983ff11a2220218bc01700320c5a8d5c119053205c28d4c6df16ed469e11f82d6a00f134c80351a58fbe191c2948527090e40028d1c1410eda1a428d0c45f08ca18c2628c63d18a1230e54f83070b521674461832d012a467e0758376a33b0c2c3a4881497eb1fb45fa519b898e3bfc6538578a3333ea413351978b46131c43388130e6e2d3405680b71dfe15e465385008dc31f0c3de81ed03921b8410c51959846137425a8a16a3271e1c41851919f521f928c7c11f15d5463632386cf0d55020e03e8082a2fb07ec0af40c581aa08dc16b80c5039a06e28bcc5fd0bf6462c0ae917d0fc208e48bc517d82ba0a3c8be85231ae9462e11d802502ba433a8c4c813102e461e1848b4ca30b1e1441551838022061a53ac4ff1a82015a36dc6db07b629d28c0c5ed105144163c891048dab1df436a517f87ce002284cc06d213145f67b390cf21323aec8bcd17900113d9e1a58f66a2f70cfc1a0802494c7191c531517987ce1ac28bbc6310bce12aa8bac32d05a145ce2558630a2e301ac75d516f83e21f0a8b6c48b01b62b628b5c337066a0092532c7c50f7a075410c468b8bfa01b41a5801f17e21a9c3458a650a5945a63be882ea2cf02cc074514b845e0a748a54303860603aa10ec18f031a074410e5165845e0a740a9516380360ee427d51618ca200228afc8fb00b20054098515d83a2086a8adc47b07d545660928264a1331e4484c5157825a3f3c342468b997e133c296407b8bca01ea0a5c1e701e61a2c0a5515589661fd4614515383de086a8a8c46922a20ddc05a801b039e0b4c1678ce7019208fc2ce809aa2a311a40ea801b015e3e4416881ed047a086c39881b899fb0ab41b98375042233f28a7c33d1055453666e882b0f0600928a5c15505152bce1818af29dcb32647e080b71dc92a365468574a293131c5f38a8d8ae6023c5465147915a21fc31f8c5aa28b1f7c388892f1c45450e26a8008a2830a94007513f8a7a3192686c2fd1a193b3e3188ecf0c4d44f67d0814f001144ee5a68677016e140a5c5cbe5171644da89cc54916b544de40a8f87102544d643e8b1b18e944ce0e681baa2631b5c401512f823e1a0a896c8171716204a895c93d0fde) (q (ReplayFast.packedGroup 6 0x3d844f552ab8042329c8e152a9844a0b6c15b511d8cd2447455185750ae6034c653929380460d3288ecbe30cf619c4334834b1a92134c26a901b223a15da6a4c7e50aea15cc01f901a97c735245f186692336025c1649292a5431da4412529f898e1f92949c4c724d9406e1c1800897c7204c6a4924b098e406c5f19292a53708bc1325291a522002294bd10d2541420e841898ea52b1fd44ae529180623f6a813c4c7255615da5f1d29520363524925831b072a1acc94f92a906ae008c0ff81fb03e24a443e192970b8a177c20b845f0c3a30547f9929b0dd6409c0228b61100a25b4148896b23ee44344a58825239a47cc48588a72186330c5f1824b05ca420a861d0c3133d427e38c909ea5374a6c35852aba43a13f2954d29f252a3abc6a452a7949229745128a031ace2944952c3cf19454a7e80d8d4924964a7c1ab802303fe07c494187c2a54700c4004529fa52a406c6a4924b06360e54359929f0b8a2c4c20c84f70a7a181c245847d23aa1bac36887c3042a0d846a7896b23f32ff48fc52a1948e1fbc4d2529f898e1ba47398572a52b406c6a4924b098e4a54949d1d30a8e4a4a94ec05300114a6e204928ca53301ac00452959a92492c80d8353252207c40ff8023098e4a5494b9293a52613f294bc6190f854a563038c99252748748cd52919a92131c011928f994e15ca946c38107d54a2e52a8769149d406e6a4919b01a6406c2fb88270bc64a26941802503e20cec3e1924ea50f268c942c84113214a0e20b845f0951406e6a4919b01a64874263857308b20e0c80d52818266077293fc4b318f13ce636c8f38a4fb14dc50c527b954615e493cc097001149de16487e4a4b320d492c8a089513050c5444d499a9249d61898669154615e404b82c924db00241c387e4a47f295c52d923f144a2944501890115f63d826a4c6691a92204c936526f845e2e92936c313238649b49378d35004a2a8c2b992738bc249c637491d2a4df0c4c552526d862649ae0128d1d8bee3472934c3cf22a9496641a89f7146e28d44068a18a47b0d8c3184d49862619a455185791a92007c69a86d718923e2440c4d49803e0c4c3348aa30af2487469a84190ae607fc91183950d6649646a4923d066a1b5c3769241248e474c31885df06c6039c04c8005007e0f0400c8a7f197a275c5238a55142629644df89891446269411592658966318a65ec833242232f290ec033243948f61898aa30af215cc6a4801f1a6a0e5435986d70dda48f492350e1960243840384d49a45e007c69a8aa30d660d2419d85e30be61b5c6a4925b94b227b44228a3c9a930e546a492631892496c8dd91d70fca08849325263a412498c933c84113b949967658962a4c7482425992619082277a92fc22b24bb12cc6af525b870e002292cc01f0dd234d292bc03900e1495640283670c61494e5248a15140629444068a249cef291c52a8e7714b1490e3f98964a47f358452e4d35877e0f0c0028d34a447105c22f83c29cbf005c00c83149c4f10241c083be8cd319a472f924b004a389c91f9243244548fe326867b247d488e71386691cbe492c012834523360afc40c832f03e207fc0039223239f48c48e78a5ca463472c91852519492269c4e0898b14a227bc6b38223052a0bac4905241a45a27043fd8a50a4471ba43e1845f0779389e3348e5f249600940f881f703fe4904326867b0e16488c653919b1c4e02b405488190dba1ffc2a3837b249f25ac8e0d1c112d1493628b83eaa497036c0698be6a49309fc40252479492297491987e7066a1f4c8de5223898e000c911919aa48b151c303523b9a9248ec5234ffb8fce3fea920d2412487195c91a5241803e397c26380070006466c04c921d002e406e90a83bc9cbf19a40038e5f2036193433d8acb247e009404a80db0aee329c21d81b507761c2c36686df0f3948fe11e81fb247306bc08551b9868e009280dce5f047a19a400383950d660f0418983bf0032117c74084192372036c0128b65035e0cbc1a2833f0dae1bb4374923f206648e480d523fa45e1f4c8de923da396473e52c883b13d9472e41991ca8fa730543e985df239d48ee52a871514b148e63ef8819057e15e28dcd1b90aee025401283450dd2189c8e95237986a374a913ca4d1076279a8dec98b14ba294452b8a5b138235840a1890115f62a2272fc007000646f43ef867107820c4c00b8e5f0ae546f633492270dc646f291ac1ff03ee1c2a8dec669244e105c2048419000e0e541e083132386005c7138019004a07fc38491bd0dda04dc5b088bf069d48ce52e923193de210452d47d38fa648b63f987f713711f4e3ea87d31316294452b8d5f138146f600180990aee00940f881ff198e0cec2f185f30af21f0c6ba84b1102648bc8eb91bb021a1acc1d291bd245948be8df8a470fda284a916c9d7148e296452a871524573b2c914c22b12a5489e00383bf0776193433d801708b2389e71391c381b6034c2bb4e27800600945b2809903ee15e43f1810a8cd319a471391c30832008426380031dfe488e27e921d815602628e1c6692386389c911921ca44b00540dd5223898e00840118357243f193490f52219336269c41c89a2a43f08e43f2521d804219a4713800700060ef400b80991dfd30265fe8a2514a23024501521ba21a35848f99219906a28d290bc99b106a) (ReplayFast.packedGroup 6 0x166423283bd0dd2474c06d8aaca45711945e08ff7000e48f2380c669159248ac2cc85a324e219a43e98ac924560ea420b841908ca3a44380833d06764a7a380c4c725a21bb441481ff069a201406982af0af6355c38092db9a7e002296cc2e505be264296ac04300114b461a58349253f21d468d8024a4570c4c5e0800509a649ca564c46525a20f0a3e9c6690fa61664279922b25aa036c564866924561f4c2d18599253e474a96bcaf304c54a7e96a85f101b619a42328e910fa6131c2798529004a07fc2cc9283245644043748ea31fe64a7c141834ea2df07fc8b752d5a45619a43e985a30b3249c433484650fa64b462638e7325a20ef2969d2d3147a20f44f652d3906e20d44f152d1800a49ca944c02306ad48ae33487d30b46166491580db104e17dc94452cf8fce258a966c7e5259a34fc15752cd801208cc15752cb8c661ac48eb522b8fa6131c334922b000a49d61c19272a4571f4c26392470cd2169423283bd245649d436b8829090a15ec6248098a57330ac9395275a48e0092939cbe30af5491e01080d3194e15ea915c6690fa616942638023003e329c2bd80990dae31223e9c66908ca0c4c7138bc11fee0f0c00284d308322f8c3e9859d0af6036c91592471593181c0118ac8a48f14a43f2828317c148ae2698007000a17dc6638d29902a21867768c728fa719a423283c31fee2f049118e2706260e54694922b01b61f4c93980248fa71714917831b0d661ba437686d7248e475c3e9927514b239dc4308a4ea4eb475c91d922f2462474441983350bbe27545229209137a492e1158eca8fa71f4c3f98335244d48ae1ca866908ca0c4c713922317823fdc1e184191a52492c37486d70b7a48ac24691d924d70094066862ea49719a45e08465078610647138313072a488c7fb8d29245e1acc0ff81fb0d62475c37486ed2456297452c8e77120220ec57d89ed066a4b2a915d23123a239c63178367100934a6917800517c6134c359857b01b6209c2f985f70bc62d940128cc70d6207c419d91bb23ae1f0c91d91c113ae291c5098a23096648aa5f1c0af01a60262334c66917c634a47388671246a49ac1d8924b25a24b3a935ce710dc64b346948be3257a49aa813cfd304cd39c693a924b1a524b347388ff517c619a495c9026a5a33fd400450279ce649aa738d2cd24ea492c2638d2917c619a401181ff065e0d1419f8e71204e39cc20c8409082e13f40e180510a763b3c30351e7a3ce296a967cab700114b363348be31a524aee55b9007001149d693a8d28a4d745b4813c7090e1a1f7c16585789ce307fc53480089a53409c9258be31ce219c491a8669076248f491a8d290011409e5f18e710ce248d4334902724af036c91ecd710049409e5f18e710ce219a480386e3204d34a626a8d2900494856069800909aa15d2813d2bd204e0eea738d23d0cd22f8c935924b098e4aac92b8005004a3bfc245921d242a39c292bc66917c649ac92584c724ae4ae61d48008a4af39cc2bc8099002e00547f990d89ce339c492b83bca557131c2b985751ce6487490a523d8cd22f8c935924b098e008c0ff81f703e235245348e710876002420c8409082e13f490e8053006201445f3853b00364aac30386ed0266077491e8ecea557014c0f881f70676204c95d86ed026549ae18991c31a92009455185731ae2122c7fb92578032434a813c01921b135260ff8d8721a52f8e3348be31a92409c40c82fd05fe006c22c83af24f5409e3348be31a92409c1d892792335409e3348be30cf6352481392ab0dba1b8c95e8e4d24d600242698025223a17848e9511d956e406c2b95027804607dc0f88aa3194e39342bc8009057e023c1d792b89feb00942418e4d89aa3fd26a4c8131c9a4aac5f18669223a35241d884c7076e0ee436e86cb24ae0d5c0118009194e12ac1f69027259a181c2a39254a59b326429e80310a51409e81385472401495e7579200989b08d46264d7f845e0a6c6bf82609a9344747268be30ce219a435992570dba1b2c37286e30636352496692c723a6177c96452cd8b8a2d8429791d30bbe256c4b592b1106648248f152cb94aa26fc5278dd3131135265518d48a5934b2c966883313ae29544df8a131446293c4c492c913494b3652989d5144226f452689871346477c112863d0ed230b614a8c2ca597276452b8a1514b6262c4d38a51144a2704964c22524b94b1e9638a130fe22692963c7eb0fd2265292fc9971346263c4c689a1132a25bc92f899ea58b3af429652c1a57e4b02961c269243a15e2960c9d914ae285450189a714a22894112863d11a13f764e88fdd12e5495e7268335223a4aac5f186690dc64af492b90c12401495e36586e502c20a8c33885772582495c14587e31a914b062668d48895f12bc24652bfa56a2852714ce29134d4af622c8383077544767268be30cd20cec3388aa3223939d64d88e7512f54ade51d8a37147226d4544897ea23b4aac5568d489c9b4aac5f186710cd244741a7835300462a8c65392b7103215e40568e4d01314aee029805106224ae60ee801aa56f44745f186dd239d4ad6501853314494ace38b8a1ea563295c5018a5b144a29441e784b30c7a1d7463c52af845e325c145511d97c619c4334911d0762131c8cd87e5007e002288ecbe3223a178c40986dd249d4ab64ef89db13ce))) (q (ReplayFast.packedGroup 6 0x20fc4b0534f93ce0c744dc527d863a255a8cfc1211e3e49f41e083bf002e006420c86e90dda4c645b0882d10560c5c2fc8f23233d4d3608c84b30a62324a9a5c97913ba26543908f68a6333c7c927527d824219c433d86dd0dc639b45e892bd002e32043f2882d105617e42fb931d26321e626e1cdc313e649f4502531ba636288a9a4ca590b1e28ea9a3c2a911f532063f1857910da32029a2c3c50f2d4d0e1f6852a85bb050c16e4c6b949e288c52c8a3d18d62802993d2d9264e263a9a0c4cd0bbe15ca604c9d914ae29444c589c11c3e08ac0a1863d181221e299fc48707d94cf626685df23e94cee01c80089c3b38744ec4c09957e302299cc9d7139a163c4e3533581b24cd299bc83513994cd606885769c3f387c50a53318bca4cc42bb53338dc21c2a998c0c90c593d6e2208f5aa65f081c0ee429d845e0a74130532d815a3202995c4410bc215ca7a8c5e51ea14ca62ba85790bee329a98fca37171e27da15ccd5f129d0796012931f0011068615c82b703ca0682993c2eb138534660568d18a64b1f944158c810f6602b40548376a64727244d889df063a39d2990c9ad17e626e298fc7e302ae0a3a86fca0d140a282486f89f0a63b1f8c6bb8aa29eff02dc7bf531b9432163c5025319a57a4c5e9888024a62b27ac18e89bca62700946ba8008a6231c240fc870ea16b42d44d2411d823a042a987c01f0f394c3641989bca5fb12cc765427784ee466c97e84fca13b179484e530b84ee466c27e85f924394c264e1832113514c1e9518528a60b195c0d8870a8357195c0d5870ea607006c028c05100112a1629487e500d62a12980c57325fa15e2844ccc321114bfe19289aea5fb035490e52fb87a2142a61acc3510494bb64eb8325137d357697683251ab94bbe20c84170c4d35766ae89cea5db4bb44db4d5d9aba274a976c9bb1afa356a975ce73077a11942b952778232269268dc5a3178133be10787c28cd3339c1bb42bb8b322f0213bc57325560084653421fa30a0092090c66908ca09dc09084d307060e1c6779247057619ec1d886dd190a087c68d801525da00941aa8cf70b86178493b52e9a5d625a2616cc2d0ec61d7c5254c2d949a1da45294aad985a269a15dc277024233bc2699247070e0e0c33492e90b32168c15d821f23a50aee13b812109a60e1c33492e9190a440427c8cef248e0e041c180070dd62ab4977835505e20aec93a813324db0aa413142bb8cd24ba488082770242134c1c38c8519de491c1c18381155a4bbc1aa8215000e001415d926ca5df1bac0f887e524ea0aea556c34525de2ab4414847f00494ba613b812119de134c923838707020e0c33484650786488c37486ed0dae134c10f8d1b002a16f497485c3239e0cbc01292f98bc21232974cc8519ee0bf41aa92f524ea1f9268dca9f0036167c8e9421f89a62ab493b412184ee19a423292f70242346c338867b0d961b9473684c72202087c5a74d1b824219a423292f704ee3a441e083bd0b32168c20b91d3068a0d1c68d8024824319a42328277024219c433d8e6d098e4b22616ca511406296c4e08a2514ae262c31e83cf0eba088c6164e179c2e44fa10fc3450666087c97441218cd2119497b827705620e541e083bd098e166427c85a322021bb436b812123a60d0c19991c123d5048611890270242303a93ac23124e94bde36e86e907794bd60fb81f103b9176619f82370bb14bce2bd80af0b8533be1c3838309a61c3c91a8a69059615ec06d8cee955b0d145565277a4ee15ea978c1ad0e1d4bbe1a28347004a17dc3c1848ca5db07c4974c2bb0fc9491e06d9246a5932a643f24e0b9c16286a93ac23d0265495e3f0865725a9346e2fb878d1a35409e1189026969f48d40d6870b0e1e11043ce470193761c5c4de42bb858e0aec0ee42778cd2119438086710cf609dc91a8b4f24ae1b7473685990b46474a92bc00724ae32d2939c5610e12122c3ce4b4f84ee1c0433892350cf619a42329201196a39b426385a509e61f944958fa71e7a0cf45a752018ac2209c38451b584c209a411a8058969f32045a78024996b134c65a4fa78fca355c7d34cb5800a110c93942778e0219ec334846506361acc8da80db04ee0eac1d88cb50dba1b2c3729275240217842cf859d0c26009400d81f703e2077497492c706220cd496452eb906625aa974c8bf15e60d3a900c0db0c0e008c1a98bb7240149d636e80db0be2177c012920124ea0cd4973d2e725d228ec41d89e2a5d320e441e89eaa5cf28fc52d884513dd4b963f88950a5c7490c4b652cd8b3e006a938c0db0be22d9401281ff0d6132d63808277000e00148da80db0cd2157c33885e30bee1f9466380252506090419d916f15f2493a13bc6690e0249c42cc85a3240219a493884f30e0246d406d855f0ce217dc3728805196a1f9413b92cca4eb2edc1a751b58cd246d400284d324e94b8614f9042a5bf02e405d8266a36b1c0433492710b32168c8da9200a513008494452dd853a4a6a8dac66924e2169438084c70ce2491c3f28c810af646d4653520da41a268a968ca551402288c5278f6114b14a7e0ff8828a4e31c0433d86710cd21194736523d86ce18ba8ffc22f23fd48ae5088d49941221144ee47d38456357a380c6690fa61c0406d85611a9248ac6778a68a4571f4c33487010ac2352406d922b0b46) (q (ReplayFast.packedGroup 6 0x55e09081a71c4e204c0ab8ab70ae6441c22c92f7105a474c1b792ef223a329c739823d238e06a4011867b27290dbe0d3845925ee04848e7800905e233c20abc1a71026389c158869902420e549c48df91c9a15e4436808f02ae3c7c2fb882b1f0a002411e91c7004a4d5c0d78cdd059e493c3f280ff230610643768b1323d625a441f899b12fe26d451b832b1469055e0d38e2710264e246fc886d1c9a1714158869902420e543598009047a471c1df91cf23a616f42f085df004a2ff40d782cf223e491494b923b23ae4ac43778419076646841b7820102ae47ac8de90971066291490489bd04463b2a958c20b270d491635986e3077225a44b5883323bb4afc95843bf834e389c1ca869910264e246fc8e4d001208f48e38579011e21b415881210d661b7437486eb25ee0efc00c845f026e4e6c1678319248a008c24585e123ba1f0c082836b050e25b48f593991722486a9cdc2b1035e04240128c850be217848f5921b12022bec9cc8a51140628941e78c00a73320d451c9205180e28da9cbc547128d4e5633886e523b94e4e5229391949220e451a5183877a1bbc00c831904160ab48c151dd990a4772922c05709fa3264922538f82121f929c4c121034e4e2493d8121034e4e247138c83271b2a5c3f2538b859a1c3a9c4ce810ade2302641c7e10ade320a678c23d19e1230611e88c0a70f05341004cef8f0a33ba883c5730aea1164883537b812a0b5a91cc48709161ac28a1c23d0ca648e40ac80249c4f069c26384d522860c4c9b588131c4d4dce11189bd10fa25c29a4ca491316269c05189c09c4f131c9b99143077e1ba48e9937309aa450c2639349077e1ba400485bd1c4e0c4c91187e3034e04849bb92f9004a06bc16b856d25dd4dce2639143077e1bb437483c100324d2434c8121026e13543f187df26e600228a1c4c709aa069c37192bd26d6204c3ef84c70cf639b422f84cd26921b8c1f792bd0dca1b743f184b1034e1a64090914326f616f48e9933125f24de44b5938714a620cc52b5387a58e42549bf919f270b296c4c589c12703088c6af537f949a20cc528537b8dba19ec3f187df26e52e166358b8525a14dce416882b0bee35dc3cc53498d961b5c1df5277a4ee2622887d349142140ce3f187df26e523060da82d68d33069c09082310d3240cc23284f922023f4c4609026a0671a6426381a704624dec819841909ee1ffc73982650fca393407f8008a0671a6426384fd00a600240d386992066131c9bd937f024213f488792eb1ce64e044b6938301fe2e24969538384621f929c0c4c710da13f402982310bee1f94004903301fe087c5c4924ea21f014c02a910ea6ff1a642a38e8f00a6015409084c7034e4dec8878e73077a4bac436845f0bc200241188025035e0b3c1778ecea21f08c41d98fd30036443c004537b84624d5a34cc69917821b8c5e85373804a053491c4699834e048434c8e4d20664dcc1e083bf2446389c00b86e90dae4dec004937f05de493a9bfc231059e03ec804537d92c2163c507537b9c9a40cc1188f1f26ee002474085bd25f200940d782cf05de473a9bcc02502ae48e29bbc0950bca15da9b9c1a7024219ec36e9373171240cc9274e67879e399a9b9cb8920663c7c8e75239a47200929b5ce81001142d638493110f391a66118845906263f4c33d82cf18a6409c04b8a5f0352406a0d3d36d034e346c40941a78d32069c85a93658da2474a9b1c7f712a54cd699a8070a16b069c9b984c726da1a649b586e925ee39cc00b801908ca0aec29e85730af221b46b18607000631240118779216947e64b58955106a47e499ec325136935660118d58a42320d44b050b5836e1c3215dc4c7260213f20d3d373098e4db415d85471d1e069c36b8cbc9ea348444d141a7a6e6151c747936d0576131c0d386e91979069e9b985471d1e4db415d84c7034e32f67399300834f4dcc2a38e8f26da0aec263869902420e5435984170dda0ecc9b19365267a3abc7a88bfd25de18c42e285e101ce009400d8057040e000c0b18fdf034e16f465e41a7a112069c100875b216a467c5278a47131226fc976863502320a54412890d12913f7e52489d914ba296c4c589a71fbe27029b1d3730a8e3a3c02984c726da0aec98c9362a6e74db434c83bf0dd2474c9b683bf0dae1ba420c831317821a641ca86b326ee2c4c9749372997b32f44b55377a6da0efc3749364a6eb10645b05373a48248bc52489d914ba294452d89c10c6a1c8411593411c3e3b2a9b6d36d232e4db43718bd110254ac69588a14a6e31fac9b7c9a3107e266a9b6c6dd26d71a649b4d2e912d94d9e4b78c3f13194d9634c91cea6c7131c980919b194e008490e535f8fd6254262ad3111eb631529abc6710fc94c666ab8008a33f20cc4b4469982424c648cf86cb0dae39cc1de83bf002e11942638c810fca1a644155319951e204c40a846517822a7c0eb86711cd9467e0908f1f072a1acc8cf935726be4d8c20c86ed2632201415482a312d64d94842d085131d4d964b4883f146a25fc4cd89b51fbf1c847ef5363898e39cc1de92eb002e43742fc85f71ac600948308c48a633048498c53619482260c4f3893d133d4c6698c935f905a4d7641585f90bee2caa9adc22f053e4a6c3f280ff15614d666ab929ca6af048478f86dd26ab25ac9a9c96926a3) (ReplayFast.packedGroup 6 0x3c045104e278b86493c00a80b50176389a5c2c0e108ca055c0d381211e464ab47fb83c307821bb45c252ad81c211940ab81a71e460484338867b0dca2e147364f23a3a62ecc9734b85800e15842ce86130b3e178430b909d239e006c85a85bd1e45069e36e86e90785055e0708465024213cc27c85a30b32069c0ab85f30bea354c8e992f7000a40846c241a78da22e148e9415781c216642d191010b4a13cc2b1846502424ab4402935d249e055c1568d7b0dde0ea40d38fdf223e07241bb52ad81c216642d191010ac211940908d5323a6055c6ac82150dd23fcc1df92830c0e3a8c067879f06ee4a9e0e6870ea4a74b944ad525195820b727efd11f05a53d6e50f8a21143625ec50e89970e2a24827a8c9871422291451d934d13453c065298a4d2412477c7804a97998226543f6899c82af03842b18121076244040d38157152e3b62791c20716260ddc0b181cd0401358e4e2897713f626b416e89da9a6b07e40fa86b0970b17dc2fc8d7900492b3617e8acc82af08f40d482d681c3055c00284d307060e1c10580e10ae509de2a3862a841720642bc886d0fca0b0c7c440e181c2055c1c1838706de134c0028121041609dc78f93290bee17e46b18f89004a00540548d35170a1bb49278e2786ee3c8c4154b85a652358c00b85f31e3e0e5435983c3261614bc3ff8d791c4e47045c24d358bf2134c99480051ac6005c78f83830be6001c1ca86b30cf60eac1d886cb26ae370c5c28d3523820a8c7134d35848234d48e04277841603840ab8383070e0dbc090827723a534d61548af3258509de13b92510706134c1ca86b30bbe494c69a84190dda473c9ba8b131ea134d600f8d349c2f475c70b4f51982a3f7c7a890891eb5494e92880230706134c00283ab075e12ac8e792530af149661548260a4a7358c71380a90ffe18c213bd1d30762134c13b5251a13a474a8fbc5f10bea0092824c48b0f350c5e2f28024841703840ab8383070e0dbc2698121072a1acc2bc886d011e47dc8e9924f105617dc2f9875b1f0a009418b91c91af207cc91d929723ae082c8fc86690dda0ab44ad82d91b8641245c291bb2436198c4808ab515f62504407931b0b1e4c7a90dca35107e2912907d2ad13d147e618b800702661bbc1d3826c84170ea41d686ef223e339c10551f781c2048478f9368a39308c417782a919113d6e4198a55142626245118a4724ca269270bc9051222198c8f64d179a2e356c4d04d179ab637f44c24c89859e07b41b943178cf60ebc136d11f1eb6006a070c8131a2e09b436886eb0dd21b742e2815707060e1c1b7838109a6001c0028121072a1acc9ae8d5301c248bc1e18017062e285452b8a5d140628fc5248a511ac21c642c7880d156a28944a085f10bea203c01280eb05b2083c1bb4317802e00640988c811aa64d1c00b8d530d660c5c70b8b131911385e3ff921a9913354c2e291f90bea47da070d35d1aa60e1c1c0838309a6001c00283ad0dd61b740708c89265217e49924c899c2e1bac36e83950d6632244ec8a5714ba29244c589a7241e270270bc2a32391038657982a91f66038409892c299131b4437586e90dba17141ca86b3191214f48fc4c898da21bac37486dd0b8a0e5435984fd1912083c8fc85f51c2d486e6bd8374a39315e4713cd191ac5345e409826d0da21bac36e8157070e0e0c2698121072a1acc158857910da0dbc68b8e270ffe32143f28231058647ac90d890115f64e649288ce706e9389e0ab84d3070621b468b826d1aa61b74713922f02ae0e0c269886d1a2e1b4437485c50702001435991c9142a29745018a4914a220348fb8a24a3931bac36e8157000e1ba471383c3003204c45c484d3070621b468b826d0da20e040028121072a1acc8fb922f05621714303802302c249648e451f7a04214a28e4d1eb046e426a713c15709a60e0c4368d170af2023c13683ad0036389c29e896d0c0e0efc10a92d29c4f055c1c184d30af2023c4368d1704da001427e90251aa74b4c4b64d178bee3374012426d9026055c1c183870bca1784012931104da0e0c26985e50dd21b7468b8d359a6a15e268bc6dd04ef151c13b4c899efe4092136c15707060e1c2f285e1004a4c442ef81211e3e1b4437586e90dba17142698007000a0e543598579011e345c30d9317245e0f0c00c813104da32249298a5c991348bc8eb8c8914aa28045098a4f25de288a644c83713ca27744ef89e7101a276a136d22f0c3a0ac45fe85c5041e2e243e18d530eb63e149538c89245e475c8f591f7129620949c389632392389c4808afb11c209b49c4c95d264314cc4ac426d92ce4c843ed826ca70f48bc8eb89632392240443d8e27265f12cc4ae4e279c4e283a990c97b143a374c4d8527f93f2282c50d92691481345e1c184d30af2023c15885e50bc200942ef8f1f0da21bac37486dd070e0e5468b922f190a1f944b68231058647ac93f883713ca27744ef89e72122276a136ce0504da4c8298bc00509fa40940744d178da21bac1c380070a8e0eb464286310036058c3dd87b11a2d4bbe3b491bca56304348ff420b84160dda93fc5e1248b0ddc1078024a37b0f3c299927ea307265408c8978a20f3f4c167509fa4ea0b3a84bc2f11eb706949974e27942628144f8909f14191a662598bf2877f11f424587c286df134c4368f5b262d))))) (q (q (q (ReplayFast.packedGroup 6 0x36244d75429a72a0092a13cbe71e6e034c90e510397ce487479b48f5888223d22b0c1f7220615848084ff184560b947f84ac995924aaaa12cd0f23f1508e11583f6a29b0d0c8a65421a84227e244dc56311354df69be8a54a843290450586991435507e25993dca83b27444e489c523f62fcaa0dca0d140a2e144f85419899a17cca019395105a1e14a078024a8274e54a09541784560adaa0ac3491055504e414882d0f0a3662a07c5f301ae034ca07857aa82326044f282dd136d503e46a9222a81b178c2cf80e70c59502e1a28d81001150265ca85f70951435600b801921a90dbe32a844306dd501e38587e105ad234e00a88d2a80b09546aa54038be620a286ad0d5003524de2698936a1ab10ec86a5401809207129ffc5a3098e205c40982fb1dda119c22e93011e6d36466c883d4881f167429f840ea7f318d49fc53fd94f216a49fdca9d102d4fe657a81c50cc5103e2ef840ea7ef39248cd53f5835a3ff29f9ca9f04220dca8dac2a7060a168c54f85a9024e46d27dbcfb71c752d4604b93bd16a24fc619893ef865e009247ac92f2291165e4198a3a8027004c47a8596a27b134c26a913ca7db06d408553eb816202cc131440f899a189c2078524a7d3166c2508626a7cf28444198a12a7cb28844198a229c871f0c721870ca7a332042ba8fed27a14f8e11e82d4a7831ed49e08b72a7c3088c31a8119052a374c6f7890ea7bf07dc16853dd844a21ea688c2f1223e4b3468853db886a4f6c23550af841e1dec8574c218ae630842bb53db8f5612329ecc1a5059d4f5e2d18be52022204c5b98ca1015a466c79b53d5896626ba9e9c749060e206a9e8d0790a59361e687877b1b0d4f3e88f832f06ed37be481889f1bde0fda9e6cc2b279708fc3f253c9898e13ea9e3c2fd035a4bc43f082d4a78b27241128996a2132734112899aa05b08e4816507da23e4422218c4a520f90c9e1938430a063043481853c3874227729cfc08f259a4e7c9e0c0b30c594c5e21d8e80a17b08fc98b90bd00493c6e32a844323f23c6c20c53bf811e15ea9dec4cd012e08fc98b8b5105ae17d49ddc1b30049360632b823d1b014ee67408cf10876447a9dbc23f262d45268809148a76b3bb440c507d8e66038483e49378caa24da0a0c1410ee640729d9c01b01ce4bca83ec733087640d62cd846a8a8b131c2a2907c8397072c81a53b187461cac33153af81924eb605480e8a75704647fd53a980d60f6400451578032455a9d3c9d10ed2274a9d2c0531e6d300e11592a9180603040158abca74700842f28ca4a6bb247c4a65291845e1a14132864b0c9a4a4246ac52d0822149a469c4c700aa4d72201c85511aa100a249c9bf25da2aca228c2e5044a0ad2201c40108061144249432791a60c9a189c67706254e8688f9174a73f2a342bb87e30dfe0b528bac23722e94e768808be6a737111c7265399872600229cac5f7158d4e1e0129375859210f42bd536d85fa2a7a9b2c1431ba6088c5608f189ffb08fc7fe535da2021402994c4d30aea15cc047843700354c5e04b8ab71db20b442bd9101259a02ec22d85c2a5e74b3420ec62d083a18aa78dc77b1e354b362cd92cca4473fb429651f988821de4384507d8b3213ea44dced922010816439889b040941ce3b48c7898a710f4012467b803241f2334c97f1472374c4da415798a60b540fb81b882430aa455840e182ae0484416831301c2119471385990b464d9220cc4d3004a02542bd431382ae048441683130cd2038423281a7262d0c4e07084650cd219ec1e084d302ae04841898f1f20e50c4e8fc866901c2119433d83c30782134c002841924460c4c0ab90730af6167c04c80c90c5d47e633480e108ca19ec1e186ed034e0f0426992231fee0c4c7488157024241cc2bd859f012a006c97885bd091a00948e791c923f119ee0ab8121105a038433d859d0cd211940d38f228cf719ec9b6838309a619a40ab80e108ca04849948f1f25e54d360109347819643b2994c0e108ca055c334867b26da134c1c183ab034e0014090857b015e026400d85c3004203248e790ed0ffe0dd40e983789d4f167c3108ea700354c964bd8a1d143e26c40a1920a8cf7055c090882d0cf54c2e3f185671db119ee36e867b0ce219a40ab80e108ca1b943718e6d257a00142698381190a15ec057801b25e24bbc98593178b3a3c8a92eca0912fe28e492e89b4a61702bc2e190a9258e25a44b5883326fe295c4d38e1f27094bbe7e9823120114a0e4bc8143135d3d6e41b89e89ea3127c97c466982ae048441686689e03049c132466981c21664791815701c2119436e92f7000a1ba473985990b4644042d284c7024215ec78086690132008400f92830f3e3a8c6a946699aa6085488f86689e031b743748e73098e055c2bd80e108ca3fcc97b85990b4644040908a69150e4c443bc87b3039a009406483771aa52e1631a8b8e8abf085488f81dc82af038423281571c4e2e142f9855e9c4f1b2c36b83c28abf03842328157034e157c2be8121072a1acc5c28f1f0bee17e44158f011fee0f0c20c86ed004a389c3c78bb315f220548eb87e5100a0b6411082911eb625849698f509e032e142fb85f902420384415875b1e3e11940ab81a70b8a1acc37286e31b8600943c78e2717663c04972c96125a721144ab52c394724ab642289e89e03) (q (ReplayFast.packedGroup 6 0x2ff48eb884713a229045258a0d13f6293c68283a10e3212cc29982a31d962fd41108225008a0a24143899f17d20482627c4c70b322cbc2a38277243a13f2423cbfd23ae48bc56482a3108e275c52e8a55142628049458c4f096614cc1e7890f1aba369402f88931349211e15191d7108e25dc4fe8a0313e227144fc84b31dea08841128289050e264c64b901506023eca77ac719054621ec73c8901121e3fec6238c07021a264c09c92ae908f0a8c8eb83cf1dea2e3c48789151206222c7ae84b30a660fdc423850e9ebb0a8c5078a0b1ff6043482191829deb0f3c8eb876514d612cc29983a11aba017c449828923e608847414d5d9dea143c09c88e3050e08841fb4ac9a45e2ff48eb82751812480c7f592ed171e243c55f89031aba176c25983a1256221e22edd2ff138d030e05286e916be2ff430586eb0dba1acc2a7831b159248bc7ae802108da4a24852875b208e28944e4897b143a27cc5118a1f140a286c38c83a10de2385c48088b912962bec4128141180e176c09c80c3242643844cb5047814a1acc37486dd0dd62d7c5648f5d25120a8c1ce922f17fa475c96b86b30dd21b7437580a516be2b247ae90a50eb60e74944922f17fa182c2a7904714aa284c5008a47189e12cc29983a1121e4a9446c871b0e3a1374009c01309c5411e3748b5f17fa1b7437586b3208e25648eb94129ebb48bc5fe91d71eba28744f98a23143e281450d94110e320e84331890115f645ac9924b5f8a8213345af94318a4a3fb41764f5d863614148b582751a092b2636e86e90b322cbca1380d3159109d62828bfd23ae48bc60492031fd62e3c13a890f13ae284c7ae89be9fd725dc4fe89f1138a26b42598feb1ba509d65c7890f122e2afc459894d104a09d4259909107ee4ac64db822b139d09d64e389af250608ac13a85078a0e21e2901c50517fa1d9498d93a70ed212cc1e78985226626ea852c0a50dba1ba43599289093e3abc91792b1240628945fe89f31446287c5028a1b0e320e8470b891d143a287c38c9411211a0f14852848ca40715042668b5f240612041765411944a1da450f52b1873a1b7405292891d5e48bc15191d70dd21acc2828bfd25624b5e4e88a41149628344fd8a4f0e3212cc29983a11d962fd41108225008a4b5c4cf52b1814a14145fe839d0dba4a24757922f23ae1ba4359941113ae297452a8a131402291c9458c4f0966243c6d28903134a4ac457b54118a0a2ff41ce92891d5e1b748eb86eb0dd21acca089431208f14145fe82a323ae29244fc8a0b1486273c8f683cf096614cc48789151cf236944458221133a143c8ff805f208e2c02a18c95928273abc5c791cd121e283c4818ffb021a47fc8c15411a5123abc36e86e90eca29ac8e6931aa673430c4d3531b93fa1da450151cda12225b2535d1cd14911d96507876914290e7601080170b3610d461040a58dd61b7437486b3105a50649ca88290eb61e14052839d098e00941a5833d01a646ec2bd8429263629ac4e48a230eca4c9298dca37149e4bf642189e694d7475c5358ebf93ae28044c489ed260a26fa535d1d714d6243c3b2891b13a62b6c4e74a6ba63e2e3c42189da8ecb243c48b891b1166514456d9410873b0294414882d272a506437586dd0dd21acc82b94131b861d6c1ce931b14d50e7668291bb1b8648bc8eb87650fb60e744e989c713ae27144e793390e3211c2052c8290f5603840528829272a5064416905728261b7491787b10f0a1d6c8eb86eb0dd21acc8dd9431069a15f4066862f0a5e29ac682876512aa0e76917839d045626fc4db89ad1afa0e849524d05a37648bc8eb89d114964bf45274a6ba3761d6c4f98a23140a286c9928ebf074234144874765a3761d94259839d23f51d9643c87dd157e22cc5c78d62873b27744f889af260a25e2017c22b0c6a12cc43c87dd1d962afc1d1839d0d1e1a443b283d302922b140178a6aa8b7131c2d18b2c86b720a41ad882c9e6f1d2c2d38812814b20a43d88f368027029400952fd9482283450e89fb13721c641d0822b25f944ce11591279c5e3dd21adc35b20b90bb62b982ed0af5053e11287f118a104760a7811d2266449a2b2ca9f0aca1cfc0d5540180965002799c06100923ccaa2cc74d02461a12a0fc983130a18f44bc897b283e25baa2bc485088d5156526945393d626f416e8986a8a3292c4f489bb05ba261296ec12b25b9513e003864b18e551362ce88292882513426a8c13105a3e24a27905ca89b20a42ce944ca89f12142bb544d8ae6121482e882ca897286c5108fd7143a1d74510529380424a4aa24c021000a10f404c857aa88f204c53c86f90aee02b440b5445933a18d44cf544393d60b6c4d15399891212149cc54418042007c3cc543f913e38e2a1dcef90df2167ca1d543da59a01ec2b9543b811215da1adc48906b550e63f0867304c150de09280089acb18f46b2492f888224ba9dbd3b7105950d6416943383fe3662a04c44118f94ede0ff84cd281e2ba41ad8024854f0a9c96b4f5d84563d72955d209284626f2881d2ab22054cce00b846918414c161e791f985ba2b047ba50d589aa4eda677c64923f106de32487770e5e4354a04870b260a4ccc7518cef036d3cde2cc8b2f1e6e18b490ec0c9243950c63d887850c5a03341a6542f86960d24a14542d88b615eaa15c9c72506) (ReplayFast.packedGroup 6 0x234c96b8659020a2c047628ec0a5af08bc3f294490722331c1768892a57320b441491c1a0ce1e346cc4fa7845e007c19b81611d81030e0618d1f8e9e0384636d1d3073b131c2cc854709f5030e117829f098e355c0618d550dda4bac00493a500a64404093929a854f25ac89482a7062602946368fa706b62d6478f882920ba510423f848525260e74a0682a916c22bcc00d8c21287204b43108d1f0d092d668dd86e50dc6029435988290eb648fc95887e9107e273451c89f70c7a2d627d3cc6d22520a9c37183130c9247045af8f1f10521e3c3c683f1126e33241a6943b1f4e1a1426a9436a4a346ec35989d51442261c8ef89bd21de050c34a925113d5470689480a5209f20a43c7878d19924702636c2a70dca0a7c1179043209e2a8c63652b1907e2822955c4d509a650da91fc9d514a6284431e87e91db944a6894896aa4672f842965129814a443e8cf896c95b30aa4194c233209d0a9e1538329158713340528725905a0d6c414940f20ca2b62391c3a114050ca615380a506523c4c8e74329814a474a153d22f014a1acc2a7910f0c160a9c4eb8a59148e284c51186350ff20ca4414875b00262804376854b13122d8445f89ed137e494461f4329948e029452c860b0d66153c52e8763002628043768ac2802712cc3fc83a10a662e14952890f0e4a1c8c00942a7a21e0294153874f01c244a41948a4523df20cc52451299e3e20a4a20905d15d20e7423f848522520aac40291ef25262bcca06801b18420844310837aa3df08bc89e87e5257215ca894c6ef0a9644a2194c2a7014a1acc19486ed0b9620cc9f389ff074247ba2e5d22f142a280c1d0923e865302944658bfd054e475c887922f0dde4aac19485cb24654aae05286ef18d7152c45f42a792c6443c91780a50d6631ac37682a71e3e20a43ad878f0f1a36648dd8cc912d2499c8e6d1cd249721044ed51cd8e420e849529260854f02948e780a511962ff463586ed221e48bc35982a70c6a47343908833142a387c50189c123ff0e8492551cd9442296c508909113fd0a9e155822f227a355c3f28655001247348ff82a7024e013c00d51cd802e006421d859b287a3082635d10f245e029435986ef0a9631ac78f8b61117e20a48dd875b0f1e0d3405f80cd25e606f48e6921d93aa47ce42089c2a39b18d476e872124ce21044ef802f135531ae8878ac3814a1bbc19491ce91972b0c4ec45cb906644ca194c54b16c1071e51e8a230a6212cc3fc863514b228041d083cf0922417c6358b1f0b96173c46688cb12062bec57b8663170a071c194510f92d602948f980a52436487437680a523a6473491d922f221e493c5d3882923761d6c901883f13ee423c50c510f944228444ff910f2115487605291d3239a1acc92791d7245e2e9c41491bb0eb63b7441f8a19136a08ac92e4edd930e26f49558edca407282441f8a10a3e7275441f89cca39b02948e991c5a1de493a899c987137a4aac4f588ab05b943be416882921c30cec19e8874a14b0294828d1d3174e493a627c10d008a4a6a561c83313a902964b280a5172a25b44b58ac3189e4842818c53d09bd2b0e36e922f24222b0c3748b5f0dd240964ac8ffb92ba42444ad4feb92f6277c4cb8299044a30ca74cc88b110135fe299895a9ac30e845bc822110f6240446b8af72062138a5bcc3a104c60984022810d16f1328e07c800896b325fc50c8a09136a0f3c2599132929b3a644bd45078dd2153458944df899a50c429340c3853e355c117935b0fca3f6c32a92a2814b25944b580a512da259c37480c3014a3fac6a987690d661ba436e86eb014a030c26f8d610e32475c2638ca30fe61f9c99b883512fe286498f92a5121e245c55f83951206246c459894d1ff6311c56d810d242e10a41548b5911a6026487789b5064a08ac85c8507104902666bf85a10aee4cd404c80d31125328e577913f078a328c41a8a38994714f43f987e70e321da465183951a8213fc0188835204a20dc4f144df8186029426f8fb3946e294441a8a4e89bf030c0528d5312d61b7406180a509be358690c8a4889bf029406186e920a21acc36e80a501861ba47d987b50742484426686dd245e029437586e90d6627646b38d61147e242455a858f0a6e21744a084df101e011416c82e5134e0aa46a78263002a19ec9e84fb38f6a3ecc828ca031fd720d44fb4fb39b86475c7d98a49143629ac8e28ff89f672ff491783a11f663fac50f8a3926fa411e2e688ee9fd748bc38c8769254a20d450c4fb3a0a22c8c6b047b594121c6e41a8a148187030c26385990a8e189c27d87b501c1030e06180a50e363d765288a4f1deb20dc4f3471b8dba030c05286e90d66153c5af871a8e3b089416d8c328e3748bc30591d717fa3bd47ae8a2314ba29545008a47096614cc1e7928b0742328c347871b0e3a243c009c8d90026308a7aecf5d140620dc4ed4f5d9eba2b245244f5d9dea48bc8e689df106e289277aca1313ba20dc50a4ac9906e2792378cac90de135761d091f28de349044f98a23143e281450d941107424c945c886f097d315044ae4847800a01ba090c9cf1b4a2672061c0a50dd61b7437486b316be2ff40618c4f245e04845128a1d13e6288c50f8a051436504438c83a10de2385c480891d15f62b6c9928c0708520a8c09c828d050e1f8c1764121a45e))) (q (ReplayFast.packedGroup 6 0x282441e89dca27b1fbc3f68994970f014c82d8b87014a4144973512994a2429641c8a36a0b7167460988131dda11742319331266541468da8894a09f44f45965037a38630825c3c053014a1bbc5ac8b8725cd3cae22380170b4e41e42ba4b878a96304c9f48eec96b32ecc1548e07060a225454f807f83b240dc03f8260814b467454f912c80ff00d402c405392ca25ac0298f2b211201fc1898b59073a029489486e5209e4dbc4b4839d098e071c359882d10520c6c82e84850af601dc4aa91bb170e22e4488883f256d413e052807f22520c4c5ac839d209d3cae03f831316b20e748524b59814a01fc3719129038e1b9402986b316b23c7c18d88290eb6416c8dd905113ae28044c48a23134a26fc1e7829502863cac34a5051814a01fc3719129038e014c3728b5920b646ec8448f1f10521d6c18d92c70d66455c91f854524be423c82891c5a3764c945608e74a0a3256c8288958a2af1b8c0e388290eb61b949288f1f10521e340ff8cc9220721044ab508f852a254a82dd2c720b6275c52c8a131402288c4d292b9044a1fe4828505b974e4b1c4b492b9250a49843fc91f324ce08949309051249515164a6897712f615144c250518d6612cc809c3cf18a2259a5acc053258e029403f86e32252071c35990a5211246ec5ac8a591426280451184b3079e496c877901296b3029403f9129038e42948e28b58a027314452a4c5d8ff225722a2c63d04a338bc5c7407f80fe1514577853d098e014c12891f509fe2cbe0188a748a8b25ac4b180a500a60944376807f0a8a474c2a489690e422cbc84290890c6a1acc402882d10520a4418d875b18ba0b94490894e98bb46ec844896f131a4d9c5608f96965f029403f825120a215162cc8545082e18b459780c922050946128896a8e4b0fbc24642518e4a01fc128935098070c746014725814a25a2128c4c70b320e748818e7310d901fe052912900fe071e266872480ff014c82d908922524a5c05291bb038e1bb403f89d714b2291c5098989144626fc4d284b3052a050c62e90ef13da0944741cb39127931766318a5480ff1bb4844807f148a282c4c089b7143612cc6af8a4321de404a03fc6ed210a46ec84486b3211e1c848ab882d10520c6c3ad8e830e4218d437691bb0d664bfc25992f31d9621fc43d83f70a964fa445c893f1202243c9d98c5d037a4d9c1729213188e203c4b88595005e01fc0e252ff932e25ec7f889b0a5e712cc1fb890f0d2220fc9025157938e26544bc8ff1135d423e31a89d5183e3b720e3d12900a64a5c05286b30a9e423c52c8a471426280451181c70c16307c009508f92c6416c8dd912900a64a5c05286b3211e455c93391cd983e47328abd297183e4bca847d05b237644a40299297014a1acc414875b25e61c848ab89c9138e423c4e251578d6602940299297225220a43ad92f30e4220b419e833b20b646ec84491571992121423f940d184215f49588c8f132e27cc172885990b223ca647c6350966422c43f8c8f13254ac64ca941b05ca243c49d880ea2af4a5c414875b25e618d49589157252320fc50c515789660fdc487883f263d416e8948053252e0294359854f174e4a44927860b1e3e20a462686ed20b6275c5238989134a27b4a1a8f690f1a48ea82dce83148a404e42089e49d07455c82d91f30e4218d480987f9096621049438975044a3a0a82dc63513aa28849048987134627ac3fc822520b531363ad9297189a0d2c1a492ff148a282c4e789f9133a286c1e782250ff212cc628887514854bfe3ad92d725fe4bca98cc9c5261f1fe484752ff8eb647343fc9260a5e718d44ea8a21241227fc4d187f9170a089471752d7a4ce2842948c35b105a419c8328d98a027265c1129012a2af28449a589c6a06320cc5224099919620cc524898b01322702741ce83188d3e9e8f7863510661c8450a8a031c3e0e847654f01899a15d42b98fed25893b165108a11148a422c4ff45cb8b962922700ca59148e280451180131a3f29643b18a5c98db00849874c4d94b2291c5098a010026288a301c4690eb10a9e103820081331c847f84053854e014c18986031e02180c029831301320a9c0529101025a380462682a91d813136153910100a60c4c09685a1073a029468f4603814a014c153831318d9030e326860280a70a9c05280c30dda0aac0298c4d1d8a3c06a13882c9d8b029415380c305563a1c2d09101024e347e927880515e613d41344c4d898e3132029c0c3054e029468f82ab0dda131c0528053189b39cc97580e10ae60eb43ac84f9206d014e37690310556131c4698c4d26324e9411a80531e024402626c93728920fc2061c2a7014a1bbc2a480c3189a1d3c070839d16c2493a760c82d10524a4c82e4c4d898e355c76080e107660ea43ac81db03b231340044ec1898e355c2a484fb09fe014c0048cb51059030e15380a50186347a561cc2d0eba295a061c0a50dde131c06180e107660ea43ac81db03b2313498c40c3814a1bbc2a484c709fe014c6ab80091aaa09544024099854e0a7c11780c306261b94469867322ae440400d8fc1274a026418a8261024a3f6c004843726690266117829f22ae44049d28fc111a6006c56181250d0a117404c4ac3845e0a7c7ed8fa700e119ce339866f2521030e11782a7098e02940618ac30fca4ae43a78c2b01c2) (q (ReplayFast.packedGroup 6 0xd3443a887f01a610a4258857a9283270c4f289e925b2301243ac93f128221fc48f88750966286c56d8a1e90eb282c56d8a0e8b2f28f42cb8a3e830f061c6a946a3845e13542698fa1194623ea0c3c053030e3a0c14882ad054649047d986a3147a28d44e68a3f133625fc4da920518ea0c9459c8d888d47422443a88010a861a8a468c4b30c6a21e455a83a10d6e2e1446886630eb6407a97fc03301560162979c5cd12b94b8631a91e98742317a823c9c1135a26c482389b69f1b28d45048a3f133625fc51c89b50d724f82621c46918853a0e0298802988711843e3471b85ca30ca351c96b0d461c6c41a89d88e3720d438d92171492262c7168a0290eb48bc3518b1f14ba288c9768874963f20d44b64875a112291c4df898923d2269431a829520d51c6e17292168d471c6c50941c78a9a20220c3c0531609047635f898080a7014c5478053030e047436e81c706273cdc433882d10522cb440984d30e6e2d34a2b905d015a1a8a0e3c11d0dc61b740c381c700a6219c20e831310521d6c3598a9f1022075c342863312a225944ae87f912b625544ae829d844a1fc4259825112b104760298187053a04742ce8c131026076c9e0840f061e513405690da823b0a740298187105220b40ff875b10161acc2a78e830dda1bac0e38f8d023a3b041a680d321b615f458f8965198246ec6e18c43245621d47f2c9e51e57211451a48759e5621144ed887513bd310e51d8a2113fe284452283a1170a310c4834b1f9b86267c4d18995133a265c4c9899b10eb12cc1e78491163d047637580531052047440988171226076ca238752823b014c416834b0dd620a40ff85a7153e21d482e9129090a2f8c2bd87df0fc60474551487583fe21d27c6ce830dd6061c37681c7055a3a5a762c99f132a26744cb908b13253a767628a4c9d070a740c388291d3a4edc7c68fe523764b947415267908a258286dc82910261be42bb4e83930e27545268a45134627ac74194529fcb3e340c3805310523a749db829d105a4ae482e8485170e169c8948be30af612c44b492c31f26496c7f290db1399496e51b884513cd3f96112925b108a0b6c51a897f0e2a3f9292dc22513ca277c4ba87f918c544f64ce8715134144a66248ca89f1b3a74377818700a620b44148bb317aa381c710833d20ba121423f8b87153e20440ea8f8d0ffe003c20f90519782134ca244f8d81d60dea74ec29d00a6061c41686e902e62ee45638cc7055e3a5e2a688049953001426a94570af50a760c38053105a20a40528fb720ba12145c385a716be3bb46549051053a3b02654c053030e02947db8829105a41742428b8716be2d649708ec0970f20b44098bef206d2d7e2d38a9f1dda183e0ec8814830f014c0c3860f0b3a304c79b88130e6e2d3440fc0ad016632942bb84790c59183e0298187176e1b7497344df80d63f6a20ec8671e6e3bb20c3c053170e061c2ce8c1310264f040ed840f12260c3c3a980ad016615dc3168441083a12aa207cc130b3a381c5948acf08c64cc46104187881e014c307881f0dda1bac78084df0ffe00449738a9f0b4e2ecc594821103b24fcc0c388d586f64a240668b64903f183c2668053103e1ba446a854305da14941c4848125ce2ecc7108f8c903f183c2078b8700a61bbc7808bb90b522dcc40a82d916be3c34844863522ae207c74e896c903f25fc4fb899b13c6352c619460f881e2e1c84480530d66183c37686eb103e44a4844881f227a4e4240fca4d1422291431a87ed1951183e2079241170e014c30786e9103e496c9c8481f903e2932307c0530dde183c5dc8b5f94a228dc41e89e6881f014c74b86ed054a2d7c74b840f00a6499c2668b2d25821e8497352c1953e16a42d382a5165208449f9837b066e03aa933c40f0f424e4c74b86ed081e2e1c4b287a100a61acc89ed2e70c6a44f45fe87a11016153c71092211586499c4ec8a251406387c1128250a4cf413c41c8f2b93ee004c50c4e97881e1e845c380530dde3cac932859d0a96304c20e8b131d2e204a795c4cd11aa150c03582ed0a4a0e242408009047233a432b8f2aa4cb2ff49c887a124b7496c71092e6a4b7494492d883913b2269c4c58e1f14ae0894631525ba21225fc4cd8a1924ca28e2928ca15209f20e4504440f881e1bac4b44b5f8b3a2d7c8274ca993fe28ec29b8a5b144247948ef9154881f2e1c029840f13a229345068a511482260c4cf82250dd22ee44fd89e705b60a646198ca92022167491fc83d146d103e029881f247e1ba42a1840f16264b9a91fc0530dde2d7c8facbb9210725b44b08e9d907a255a62fce9d09b9207e5c3805317fa183c37489d5142229144d1898724121fb431a822510f6240444e8c47127a1c4c5d989ea8c1f014c377860f182616749e088128c1f014c3778bb917fa2e1c3598f0d2106317c40b8b2d10260b642588713103e183c4ec91b5939a20f44e1460fa2ae44f45fe91f3074246d4960860f147d47ce4bb89931ed2276a8dac63507423fac9528ecb044a430a62fcbb91e1a15f42d4881f16e6317a841cf0d0e62404440a857d05b2207a786ca4914f7279441e8a34903f370c31a913d22ae3c3440f91fb138a420c53d4f0d934e280c4c58e1f1e1929ee1d08c92903f207c4fb883d13b5207e31a83a11fd6308c47783cf11ae207c53d5157942a) (ReplayFast.packedGroup 6 0xa760178bb9014a2e540b9805310060a44414882d03fe0c6c844834d01a60a743ef84b10e3625540e2d1bb12a62a5c4ad895112ae475c16d895d12ca3ccc4b0896327ba41ac46b889d0c1a380c64a81c5120d1c6e79b874112890a769ca8b95165a15ec38d85a70b5244a42238b73000e0e44694402f80a60a745a1802e90b33eac3f2402f80a620047418859054600bc14e8a3f055a0aa414880530a86474c9208fb3211204a497e8a5d137e262452a8a010d7e124c602cac11ba528fe029880117860d6e414835b105a41943c78a3e978720a441693950f0a28fa5d0cba10d7e1aec4c34ba193fe1af44bb4b3988ba19fa212c1251fa10a760298bc3160a2f0c0298b15258e2f0c0178b3912d6257414e8425221d0a7621280531e3e3ebc41488011a660cec2a58ba121c21d6c4aa925f2376256c4b289670c7a0a72212c053084a30144ae44258c921cbc0948cef0cfe152c2538ee1260a1092602c95512ca30144b6895b211246ec4a984b300a60c944b3863d1cf222ac487936f0a9625641e78d331eea253a9b7c80911120a4499bcf97129d2ce64b58b3923a62ce45e1802f00a620b441488031a660c6c87082910eb64224963933726972874510897b0d7a471299bc95b09664c7e704894f12ce25a46af8964a63320d452853059112085c20a87c696732f0c59c92fda42225b282bc1ff0f3d2ce659c882c97872f0c4b54129825247ba5e1c02f10b2415c5e18afca5b304ac1558fd1032206341068166a563259c4a98959129e18f49824bc380a63c7c41491cd03fe2f0c0b2834ca48f39e44b35057a0ae473c82b92c710b200bc0298f1f1052200c40081ff0a962f0c1a582a51742491c4f389c313d627744ef89db1322009425983cf044a1e344f487f918a1491e82b9222a44b18b49d68576a44721044b44bc380a620042a58f1f105207fc760834d0c9250ec33f8681257a2f0a82bc85920ae00ba8f7c6490e5e19fc34092bd1ca9415e82b8afca12b254c83dc18712a1415e0298f1f172a20a44008803272a1e142a58cc7069a0abc069871b0fbe1354269918f0011216642c896aa06f1924397867f0d024af4096812521b104a6324872f0cfe1a0495e8129023e43627d3c12515d532a695e8c8fa6222f0e7c1870e90b3354c42c924e95db4a4c41849438c7a259a465c957063a254a42cc955105a20a43c18cc7105a00bc0298803100214bc41487830f0a2e541a680cd01a6256c0b287e910b105964168053100620a43c18785172a066c0b288cb0fbe1f8c26a84d30012049457692250215232e06992470aea15ec22d84470c961f94129868290b30c4496c82af0e361f7c26a84d31f3e002408f8aed0d021a0c05e8713072a15f4407894310ba12c426e471b8aea15ec22d84471952513a017c02f12d5061626680998a82149c83b90a8805f026401785411c5d02660c2802f245e014c38d80991482216458a8a1b13f20f3c52286bb141612cc3fc89cf136e08ac7d38c5121de290a42cca4520ae47ba04cc02f0e3606149178053013227444e3907b1196272441490570eb64c6204cc9650e36014c58a802f0e36061491780532376026483a885910120aa484489691f4e3c7c414833b247a11fc6644859a0ea46ec305805312d220cc390896d1e3e20a419d875b1992121423f940d206e15f458290891d8a4ac464782e510b22f0a04cd1bb0c6a00bc38d8185245e014c2a5880905220aa4156908920ae421484a87dd0132229c63a8986a0af152c4048f1f1f5e0cec626d23d0936009238dc96312ca415c0c2871b20ea06148e78053239a00bc305854f1e3e313441451cd853e200a38dd0570e36061491791bb12d220cc35a91cd12d9421690488331c3d415e017854b1c5f014c40048d18e4225a238dd2d7030b00bc91780531d060a444ad818505463bcc15482ad1686258c844896512aa18d446889f3132e1c6c4bd48d1a3764c844684185805e014c5a18185005e2bf4a178f1e830b25544b28963245e00bc741905712ba256c8dd8053210a38bc253862f0c4e02d496680e90042007c0c290fd8f8e1f1439a879ea10b3c7c4148785069a033431784a71c5f4c847175057a37648bc017895b00a614bc2a58e2ea04b20242a0854b12ca258c812896ca03f085c0c7819101f243f409a837b03b234027d0c217031e064407c816703fa07ec3e2862506f138be4a9822b11a1301678f8b39a72a415a468c63512b225742598e2f11a12bf64ab8adb906e25b20c3c29312ad00be4b5818715b620a43ad8ba7005e3a0c14882a9055a421490d8afd107e1c8451b899b167226d257eca4d134626f44c386350ff631d435c8afd187d2ce67f8897e95b700bc927494198ba259243ac63512c50b9e1128950805f061c416939520ae25ac0c3882d272a20a43c28053100228fc401829106361d6c5ca91d7245e21d414f82ab23760d3405f802f1412273451b89e3143226d44bf84b304563bac16e402fa5fa46ec8eb922f1282210c4e189e513ba27a44ef89ab12ea163c38c86b9101e0b9c0174941a37624fc49c88ad12224c8ca1584b310f648a44d48973187e1ae44e7487592c2061c416939510521e140298801147e1d6c5ca922f10ea250251fc4cd0a86009406980d7244615ea43ad1d710ea36648dd4941a45e210c4ee858f128121d6663893f2112)))) (q (q (ReplayFast.packedGroup 6 0x1f1442b87bea40318cc38d91d70eee4044398920110554996012896712c6381695c9184838b259401781c5264a4cb47028a25143220e45104e0592aa256c9968d59264a17149b2822509661fc45fe8243074a474c5db8bb30e260fdc43c88e3156a381402f933d06ae2cac9328a45188e261a9b2c95b265a356499285c501b6036499ec22509661fc45fe91d31c4221fc4a5936512d22b0c4b6882510724cf29b2c2a31656366a996d3252659418619d9060a65b17e42fb824326aa381c6bd80251f132ecc7108bb7067620ac0f9837906ee0ab45948307053a04dc22e8fa5189315e46248f88a64b2ee47f0930ea63b289450c883514454c3e4b09305963e25aa7f0c5f70bf23a5e0128c5d867646120e2cc5d0389158652290750ac107160e28a3e8ac329144ff83a10d3223bc2b088e2809b0a4c625824b022601326c9c75d141d2cae1528e970c1b1bb47f041c5838a25522b0c9031b26198a0e2c1c52105087e3068a248427258441e896c838b00bc937895b12d6257438d85f90bee089412184b3042600943c2918506360d242b089ab030e0712109c71b04261bac3748b2b12c5084e25982250486084c38d89630fe24a949ee889c8427200c148871b1fc6084c0e2831b043d4b0632492b98e5e48d27f5c9f305b63faa595d2b90b4e16a454f84a916e620540e98b2b0f854ae65d787f10486204c80892b90e2624048f983a11a2d4ae6121881320221c4c7b4941ea54b24f44a74213a0221cc43bb8a9f04261efa38dc6dd0e362002875c4b921d549c623184aca4df2584928c84312ad0f4625e83d11851103e2078bb28b231fc4025859109c1004e3f6801292531ae449441b78fe206da8d9c59d258145e635b9250813b000c04e480d8d6e2032351c4cd0d45137e00184de8ce719c43394cb9869245e2062c0db018920464088cf68dbf1b7c65c51a38e7e4f1a5c2c6b7170905063f98140a32f0f9c8d9513b8d7a468a867c65522752b0e3d08ac29dcb0a74772423b8476433a5ebd19717ad495e3c394030c9e3dc45b588290bfa495a8ced19d124e44b292fc7871052178c32785ed1056036c92bcb650d6200940fb8711246a117442541178d72045a835c7fd20d5451e3fe914680271b040094c038ff6300a604cc15181143ae3f793f89bdf1fbc6f748619536218229fc53f21d509463fc82509d7f1fe475f41b78ff64f82029c053036d124e3f98492a17b025c85e48a58fe22292928c7f9254949368dd9324a22300549cf409da2220272406c7e710193a6e2a38e9a89bf08ec26f51f98ff647e2339c6470ce5485614e93f2a36f0a649b24c89865e32220abc23102ad3a9e2cd8ea6a2f31e4c8bc51518ca646da062c01f018920464089150a11b1fb484650f9803243e2848c7e921212fae3f78bea9daf08c476b51f58fda4c3a8e4c32f23912e163fc8b84987f1fec61f41418d7205028e5c7e72761363e3f68d8e8abf00642af51b38ca249c28d1c7fb1511456606d9214a2771f7c92b512984724de287fc8112275439e31e91a2971f1fe45c74f758ff63dd2870c00721cd372e5eb8dca9c631fc47184d87802a361a34cc5330d3143763c7940aa1b717bc7d74ac38d122b0a866c7491d453fd67fa8ab6996b32d480342dd8ff60b72772c1db1dc9305e3298c16a157193486650518a6a43fa7e8c4c721b936de3fb8db69f8f0d6483d41858bbe06127dfc64d28b13ece2d193c89f4b1f7c98e429b853649ba7c5c81d23953896243924c99df08cc8ac4be385864cb228fc51f1f491a461c18f8a853b076c7df41898e6e38920a2c1450d21014e3978cee805f00bc14e81891c42014c5f192e71c42167482d8c131026244c53c80ad016620042bb862d0a9611042554ca98c921cdc33f8ca90d013e3616d8c4a9e671f7c2698aea9dc3149c855852c9d831fc46d24d1b88ba1d4a610c5430a4e4ea42924189853a2f8c0178053103e062458a92e6903f167482d8c131026076c2078913103e0c3a0c4c29d17c600bc0c48d1b005e014c59688011006204c40b81db09a613345f18bef0ea62b3c2338463184200841f98ec112260aac7e34ec1855a3f1a0c4c29d17c600bc0c48d1b976e4b9a0c4c02f17c60a740c48b5925cd062614e8be3005e014c68d81891d072e1c6b4cd2912d923569288a1083132a7c5d981d503b2169c59482ad27e623540c44d29907225a268dc29d25ce2f8e14e802f17722f8c808859d21052f8e0178bb9014a2f8c2ce8c131026244c5b980b3015a18b424f8ca48e37219c3a0871b1026192c54f81d703a6333c8d987c697c70a748fa802e970f2a5c9208f8d146d25163e38d21095118364ef883d14310d6e6b4896c8627266c4c8883d134d0a76017805310060a741898fb705520a7c76043138c1a4ae4017882d105218341a58ae900a6200c8a08ba710020a741ad944d20ba153423f8421072a2e1c4338f37062620442be894512d218cc4ae8955100214bc9158f9524b612cc11287f10ff2317a5c3c829090a2e1c2d490508c1b00bc14e8829105a07fc3068e21069a034c86d859d147f255c483d26712d11836017805310020a741ad8803105a20a4a268ec120ba51045db8bb3055a2f541af847f090a4ccc007854d102e10848948be31a36134c2bd429d805e20a441681ff272a2ee4663834d053a03342ce8f6d1025) (q (ReplayFast.packedGroup 6 0xaa43518275004a293c3468d050d66409213ac02f0bca1784378827512b51bc61548b13045e45ac143861b1eca009213ac02f0bc21a8c5ac922f0bc60aa42f282751446286c01289f30d6e1a3437886eb20491a36107877b215e0dec579843119fd09d601785e10d462d6491785e317fa1714259893104ea1a6447188eb11ca22cc4a5880d04560c941fb88250c7e190434687710ee642e4031806114d920364df880d136d09d65ac922f055200bc2f185e10bca26b45008025064a409410786b30dd609d4857843115e60dea498ca49257e280c4e086351735029605289548d471ba435140a5805e178c4a880a5083a3d7401785e3126218f48e7802f0bc6178436e86a3206e2bf452a4931805e178c8e7802f0bc6178436e91cd0d462bf400892d902511a8e2a584a710123f247f345618a9624c2052c951005e178c2b089e714a21a8c52780a50e3720ec52646a3805e178c41b8a508ac3254401785e317fa17144ad8561014a167440988171c762fbc77691d708c625b461686a30e362d7e4ef883b14411a8e2ce88171dda2b3c71d802f0bca0a7c3518c488e3712cc1ad88251296239434c8b5f0fda1c6c4fc4b5f86b620944a5887f045626b438dc54b1d9d158601785e325710646932896a831b04ac2128191031a07bc0b345078c923962181c04d005e158418193250e3628dc5279319264a141c527471b809a15841818b5f0e35330681f896296bf18d45b082a9100638ac4b1471b86064c94017899b0e36269441f89a2860700bc1818a37133e2d6452793190a0f17dc2fc802518ba20fc526430396be2d6418191d312aa141c1818b59263a2d644b5903f12b61fa4259830317fa00bc2e28b050dd2370c4b0858f208e08ac61483cf106a280a283c507162930ae374854c860700bc2fb85f906052ef64878f7486070aa4012833b105607cc1bc830306e52e6e115911296bf00bc4cd871b13462d7c41c89a696bf00bc38d89a3133617dc2fc802516be381c0758f8896bf20fc4d24b2b8442426c844471b977226947f092168ac301342b0899f0e36496c526471b946e279c0528843149d15862b0804d0e363e549278fb7083a475a38dcb2b0e3602946a9471b9aa61c6ca224b2b805e17dc2fc92010c7a2cac31a8a4713ca210c51a4b2b8c66009470289668ac325942b08954892717dc2fc84928ac301344ad8b9b005e15845de48a9869245922b0c5c50ac22544595841d1f6e08bc14f90430d462d7c3f2935b102e30ac45445618a9e3e547db841d0ac230de50c8ad593be21145104561901615844da8ad5147515868dd856119824b4c52287ed226515862b08845186d158652287ed0ac12b561158ad5146a004c3f6925d13ee330615586ed1005326e3f68962986f276c82f89e4977b493c5cdc1c5014a2542564c7e912d5124e0128327869246120e2d26f12d504a675f8a22809b00bc0e2804d0bc617842e2832712ca4c943ec86350c7a25b4249812925d12b0e31a8ac28253090c4b186dd0252259a249cbfd0a964df41bf8ac30dc62c4c4048291233e4bb468f8989104a30dc2494ac3a062291a1bfc2ad1e090c9e193859d1026259431a863d12c61cdc4b343278bc63d742f182430c6a18f419391cf06fe2b2436e812915852b265648a4686ff292452b86dd02510c9e2f185e10bca473c31e8635064e21d41bf872f15873d6c52a437f97360092193c0251492295c3978b9a809b25944aa802f038a178c5fe85e10bca17142a782251ff6167440988170e2601345db8e2117722ca466085bd089a118c4ad8edf158628944f98a2114362ef4a088a1f17ee0e8484689011d960dfc1e68b1912322094193944a958712cc2b0888110f20fdc561888b157e247c4a4869913fa280c01289f918c62b8c4128c9b12ee064c18d81391e413b7e2a58631097f0db4402404d8b3a204c40b81db17fa090c489830f016601344ad84bf095618c4297895d0fe208945fe84b318520f3c8ef89db1076280a25fc95b0e264cbc25f4e178dda200225fc54b12b61fc4112887b07ee240444e8949097e20043718963188e4a944ba44bf8c1a25b41ad831f92d21d8c412404d8b3a205c121881303b60c3c059809f05b21c4c1128bfd0e361cc4660804d097e3b7c51289df13e6286ca08831f07421adc4128e1712953b7e259888107ee222c4a4869913b6280c98d831f104912fe2a58ede809b330411289dd140a285450587651ed20c7c4bc88251fc6252c4d788a110fe12f425f804c9ff7089401781c50bc62ff42f085c504864b1c95c895b1ff6288c52e84b311020fdc44589490d3228042a5937d1a3e209458992eca6fb1ba479d4ffb8bc2178c2e28ffb221d4de6512936f906628829b2c4b318520f3c8ef883314053fee12192b912b64b1c1128bfd26de1b743748ffb26ca286a7fdd379144a3fec4f95379901a25629b7c22517fa3cec9b2895c9e77152c79d536589664c848f08c28a03f0ab480f8888a67b277c41b8a22a5732bf44b55265906e255a5cdc6e9094e2e6a0e2c02f038a259495c932524ca4ae48e9932d97724c3a95cd26525ce499431a8d530e363c32932c5f70bf24ae49325325976e38848eb52b98c7a009419d882b0f1e259a932c5f90bee4994012863d0c6a18cc4b189670e6e1e3c91a882aa4cb493c2fc85f70c7a18d4319926490af) (ReplayFast.packedGroup 6 0x118c567862d26ee03a20a9c16f02a617cc0178f0707c650645e1880087c705bc0a985f3005e493c2f9882918aa20b472c834320ba2ba424292c482a705bc3ca8ccd23a62ee4841816f0f2a33342a1815307c600bc2fa85c5099a2ecc5ac8e07162620141bf88010e2631245c390891af6490414886b3153e0a7446a81d506ee0c6c6698a5114b6262c4d38a57138229246238b912275334e8eb8c2d107220944d18a45130e252408c8dee9773420c0b78795199a2ee23cad083265a0f8c0b78153005e17d484184cd19a6474c5d98b591c0e35ec3ca8c49153e0a740ea837b055a3a0a624c817060e346c62447958bea17c45898b150a321e543774cd3a1062ee65db91d28f2b0a8401243e3a1063884987438d934e42cc4d24335841e0cd46694211802e00543ac415382de054c5dc8ccd23a5054e841838d02de054c8e491f682a7054c1088bb90f2a0f8c0b7908304222ee41c691d30bea17c4266904d0dba40fc400851919da00248fb864b065e083c6eb8dd50f8a0ebc0fc93cf19ce3f7a676c23f012e00940218c01a4024c5a5d5d241131627045248c01052a04641118def121d0e368419215177205bc0a98f010cf61e5410884cd17564f341c6823d0fca03fc5c483e3856247ac58f8b86871b1334004838d0fca0f8c198832f270d0f8e266800920be3df40378ee10a5a15ec1f18be324892eae0b78f01099a1b7440191b306ca0cc41978c43004a170c5d593be96a311a43aa479582de420c5dc87951e362d442fa854302a613347278cec9e37150c26685250a4e0f741ec8e4f099a002495193bd065e42f23cacbb902a6420c0b784cd242a1e547a38b511c9e00225a8c5f50be24fbc9de479582de13345a88e4f0f2a1ccc78d8008a42b2ee48e9479582de13343ca8f009773420c5dc821116b22edc0a98e211d050846841906f0422474a8d9c16f099a413433d90d520be01bc770852d0af60024047838d0702170c234867ea0bf008400f8095001210640dc845b1fbd40b62a18f048f2b170c0478e4b0af508461568bb305ea415454f92150422417a0a9d083065a054c11b82a302de3afc2668c85020a05840f781f505ae339c1bc443d902241520a9c16f21060a8c5aa806d065a1e54266930502a640b40128009087a0f8c2bd8573011e46cc2e1846108ca11a424689370b7a085c37587c6a63327344f189b505ba25fa826c64d20994c5e9ef82d49e8f195422191f70ef63d1a986c7c70f7a07cc10c438d87220e349624669946e25fc35f8668a3d7284c5238a01074247aa676c00900de33b2962c4cd258a15ea727c23d1c9d301e5c88c06a60b0a940a991f6a5db256429b895aa5d351544ea52d993ca26dc16e8980831b1b94155818ca57f2c045b2889297432e8452689830d8e27ea941c64b001149ce05c805c99c30a946704ebd899a149429383dd07b23af4843c57b210e15d28b5c4cd0a4a149c7f6916aa0b3108c1c3905882a708dc19f8152a27b44f44d14bfb85262fea92ec9b713761c544de5201816e01728dcc22312a1082e1058819086e2a6a8b5cebd0af545960eb8136a267150c70b50dd83e6063a85cc1db0631180e0ed8602a15f119c1e14c55a7fa3412461c64918aa40c42bc430383964bfc16a416f91860c0c088816ea1371da44b3416f92c2230c0b78bb9260941be3758b48918705bc18188c317120bbc154906f0666200c8e4837302fe4572837c16f11862d648e948c382de0c0c461903726a9411e41f896aa06f0ccc17a90550b4e23e667e88109187474c47c903702de0c0c5d982f520aa381c54f81d5118635a45c382ad208e485282fc37b06623df2823c37b066203aa47cd03702de0c0c71088f902de38848e94aa588822a9281bc303206e04440b78bb7261d40de4b0816f176e40966b6896a886740942195031811e3be2219caa30865409639c93169ff71d744b34fe19ede0b5a569c1cb0262075c7fe46038eb2180c5694fd5855633827dbc017002a1d527c4c2311fa63f54131812d25fe055a7b2c3cf1ee910ce324873908764c4485a8c5524e610cc2bd809726d53d7637282ab1da93d6e34280e10d013d6666e834728512e6e5cd8acb0bee418a5cdca6d1eb22e6a790ced903713b7e15788029dbb1b746e34ebf846e0a1a283c6dd0a0d39662fc8347105939164bc8299135e4a0c1118f1897372e6c0124e3790ce38ae79b8a9a9c0b2b2c68fc0250bf220b268ec237183905be0b78a3e9a0b204c9b6881491f323e45658b9b004a29b6536823f012e38da5cdc01f0bf2025486a88c100122b0e221841894db1e3c0d990dd0caa24c6221871091f317dc7ac84410f1a2b945518d1d0af619ec30182cb0e1921ce460800882df0c0c0b788639f72169c2d48a9b16e620520b7c16f1aa5203611b828920de0a3a3b8c65511f109d6a008248840b11049df942482df0c0c088ccdd272a42c466e91b91059003601785e50bc21bc42f185c504ea00944b281df16b20aa44b693e5101a0c941158773245e2ff42598111001a2b0c9b288330a6627fa006c35907ea152c1bf88090d660032088ca471a3e18d4853400d896608ac4198a45130e18d40a183f710f63b7444888ab121e24043b890b90d263914031806110e608147778863022200340b7480da61a26fa3b9d3e7142909d65ac922f005e17942f086f10bc6))) (q (ReplayFast.packedGroup 6 0x256c2b48b4fa3ae2d3c56b891d17221bd22afd09f0abd2e468eb8d7d0e32286c520899d09662b6611182508f3f058c0a98fbd040a0d5c3ab87431786427446180250ef2475c242849f056247ac3ad82071a421c4c3cf896715b2247437a8193059e1f8c2b98ea710012b668eb8bfd12222b645d7941b18922d3e8eb891115b22ebc5c88ad695b3286c4fc8a41136e3d944c04ad7996e264a3cfcd1106da200a3abc1531c7a1b740088bb923de1e7c24f85e1040e2dd4690911f19f61d42103c215259a18b41b88802840b058c0a98fbd258e0d5c10387430eae1acc5e1820523ae427486a807319ca009424f84310e261edc77b8ad7169e447c1678373044208f43ff80090c4e314c2be8f511d8a0f144ad8bab23ae2ff465b8cd3143629045358ad899a725944b38769211932de4fd89ad13fa27e40db8976969f00642cd8b4e8863127c75180e1259a4ca431683ef01ce4f6c00d4205886241f43f087e3213a08142fa8024978708dc1518b55050e3dbc836475782a6081c7de8b15213a43545e1807319ca009424f87c50f7a08549668757169f4ca421a8b4e978742742fa8025093e2bcc3de47438dd6004480f420782a638f436e8011177247bc3a184a5223e2f0c3df8207042a24b4097823d059d2f0e252911f0e8a1d443dc92cd01ce023c7bf80bc840f1b7466782070d011d0e3e287bd042a1d0c3a892cd223e039c04780bd0c5a4e8c02d81c31f3e17846764bb9855a3e84444411d823a290249bc2af100918663e283c38c3220020d3c1b308620f0c0d39407012e24da1e1c7331a1e0f0c04791a7126d2e4648289111aba47b25afc61f100124de6c0893700112b5e6848ad7000e00945a7c3ef1ea12bce8888d0e95b312cc1284aad93ba279c4ef89db23ea2792553ca231426293c52391f51401230e01085f50f3d1e560ec81348c2f4b3499445bd89660fdc4558f1912ad15a66b38c488a9f129430f93a2886707c43e24387800e375a1abc16302a63ef495c4329956e06bc0d2932900110c0636e8ede840f0e1c1dd416382a6058c026802f014a17842f289510de2081c0068b59054f27644ea883313ad081e0a9804d014a2544154802f0bca17842e28bb700220ca40c68ba112b6081c4b585bd26de16f425993211066478a103c649040e0a9c18081f1246a0dec0738ef8860319241ba837301ce07cc0f68ef90e150a9e1ab879d1a760dca103c64915e60c0421d873921b1058e0a981630bc217942b482a70c2e166c9668025040e4f3a153c15302c615a42e2860b0a9e41543ca81530ad241540b185e10bca23542e28433213a47242de919f054d10ce2b48433223e230c1188b89055233ac8e4812d22ba098c00d8a9381620dea461c1530ad219240b188c30ad6110c96448c38866447c32485e11c9a230c85a805b0ada3be407380bc91ab2c4c19682a30c360de475f81ef004915a60a985690b3a473a2b4d1cf02c6171446a85bd0ad2204c3898c2d12b6258c2e58b5f23ea489a479cbf712b123562b4815302c61714305854f18aa1e5691787730f2a467c5288a251c3e4ad45018a5b14922fcc7f788f28eab3fe44b245cb93fe20ec4ed45bd94a2280c52d86bb23b915a68e78e2b102d058e0a981630a9e182c0b7922f0ee61e542b4919f0b9515165c38a930cfd058e2b4815311aa05bc69981630b361d5418d832d0a8a0aa41948f888a8b2e841538aad0b7a15123aac15302c64b342cf859b11aa34cc0b7856921aa4c2c6ea8bb9054e42142a245bd9066482224bd3d51361058e0a988d51a6615a40b7816306620cb4197849709622a8c56c8544892f2adc826857318a600220b1cab702a6235469985690b7a05bc24b87551f56058a3aac153156e01cc67284b10fc62a8c3aa92ff0a8a0aa46774545a58e15145288a57270a269a2a2cbfd12a625946168ba112a2088c2a28aa71442294c4ff863d04a12a9e1118d5f12cd0a9e96389bf134a088c5a74163956e41343f285750ae644740b18231012a023c1668aa7003600241538c52954f006422e8aa6969f293c52e8a5914aa4a2c31e8bc2892f2adc11b82a31772125c75f8b5509a6002408091b08ad323540a9816f0ad22e442a7860b245e1dcc3ca857d0b364b3488f93f5196e0cc41978025169e1f7c32b8cd2969f1dcc5a794090e261d6c74e8833189132de96693f519e24c2c6694b918a9e054c305816f0ad248bc3b9879511aa2adc8038009196e0cc4197802508824dac5c88ae4996f2adc8038009036a195c11e854f02a6182c91787730f2a4ee465b8b918e261d6c8cf8c488ad3054c46a85691bde11042198b910fc64fc483e4defa00e2adc9b590310aed15a621986490b3e4b3477c81ad169e4bc42b48fde9bab04b49774d05a59a2a32669c0090caa110c803859b078631f449b939907e131265288a25140647d45244bc39446284c50084b30d7609423aac5771db20b5c95e81af01f600947e184350ea9125e26983ef0fc62adc0a98bc3011e15c45508c4925f2125c00d83bb0352048c16781db1f8531267b781e497871f8c55b82d7154606bc038880c977341349418c849723401c55b904d00112e1e34181d90cfd23560a9887382de473a2e5ca510b9641d45244795949e291c83a8e01149d17d61f1809521aa21ca1f1c01f00422b0a0b7c59d1826341482a82ff1536) (q (ReplayFast.packedGroup 6 0x1d5c55b41c7801a0da43688abb162e001c5ed848100421dfc5cb815317461aa40ad915b06aa1f141b281c69663005c6954b17801a0da43688aa309021dfc10086a90af60f9493c448186d2218c55d800d0da215941988d5286d300341b4802309021f7c32886530c9e002404b8ab70af6116c58b867b0b87170c0dc80bb1ff92c5e1b484810fbe003432986510012025c2bd8ab708b6193c0118a9b1ffa342479145678882159a548c23d238e0032240c48123a5159e3c48ae489032a4411e87e5090241542b385a689032aec548800d047a1f941b4802300420d542408b17057e159c40b4b178b4e15da240c4850902305a2d3c23d0b4e2a7c54d81a983520b52548cabb06d22a8c5ba87e526ea00223abd42d18210da61b491d28acb0d5c5b28ae90d550da60068757157600345ba8369000e08f48e38ce90aca16a458b86d707d62a449894b17957600341b4823d238e15942d486ab16ca2a4619892e68b5307fc3cd4565847a2c5c2b281b510322a4416a436996ea2a845ba8b310fca321416485750af616a41b4800907121d440ff81fb0d610da61b4800896eb13549e54b318012134c3f28303059216a42bd836907122a3255dc00d16ea1b4443190d51576133475d8b9716722cc45c74abb96ea218c86a800d0da23aec55d877f02a61aa41f2847b001233cc6a987c506d6200a55dc86321aa00343688abb166208f45ed8025012a0b4458a880306da435a598c86321aa00343688b310012134c181867b20be0d5c01283db041e1e0442b4abb90c6435400686d1171e08f45ed8745004a1dd404a8ed905a20b5c0808abb002e02ec6524abb863240640398aba971f218c86a800d0da22cc400484d306062e3c1c484190af61e0404786ab0b8607bc23484610f810c0e2b98575012a0c0c1ab4b31a1aa2a9c6878009011e2a8c5984b8f90c619ec00686d10d5a1aa400487811f0a134c0dc8095270634b41694b7f87be3f125bac00d25ce2d668e98b4f969610f259cc23d238d2bce4ce8223136d2b5e9b98966954f17d47b98024951b1ab435481fd0f35230e3cf8d8090b34c4c3cfc78b00491d5e32787570b4e304475d4757801a2adc75d47518f363ce23a2c6ab02b204049bd80248d471ac4989810126f51a364b386259c2225b20c7c8070826063a2cfc73f103115861528d2e86d329e462c43578d5a3e14354432987d62b84004430387120022153c54d161d048e32383eb02462baa100c48509021aa20a9c6ab09121ab2091cca30d5900be2bb8ca508b22ce2006c00d02a6178c0178f1f068e3c1c091854b1596126c313862f0b3e03a2091c153001a178c017811102a600342f1802f02de048c78f8f07030a178c414875b068e2b2c3c6848508fe48ec9128aad154e15f44208e9c8247054c00685e3005e3c7c1008f590245080600681530bc600bc78f8347068a3c1c4148025090a11fc91282a70b36167c96684d51ba9048e0a9800d0bc600bc0b78f1f068e3c1c4148acb0f1a121423f9225259a0a9c3f184d31546159c5e8812303523f0c10082d4854f15ec04b82c910b1058e1e78f34814b4c6c4fd404d8032166c546400d82a600342ef8541005e05bc0268b1322d63c6c75e404d82a600342ef802f02de473c2ef8541199a45ac2ef84cd215233347f6857b0a82405c80093af093e18ba006c15302c60c0c026802f014a25442f082a916b21a8c2b0800d054d0c0e0a9816306ae0c0c3748f3b0bc236ec779430382a60d5c0b1854b06fe0ca41188b8905de0aa42b0830304c50ca60a983571a4e058c2a58b1306fe0ac41948369065e152c2b090c10c470cbc1988c4c8653054c0b183570a962c4c1bf843d06520ac41b4c36912d50d5e0a981630a962d6c1ab44339e8a10cc1aa45698c7a1bd22afd3171ffa3b4a218c2231b2d0da68cf91e686af054c0b193690a96167440b82ff15361284767432982c636ec0a942019f6e42e20d3c23f16fd058e0a98163034e013401780a512a217142f085e5055240fc00689c913a2271c4ec89c5004a273c29986b70c6a1a349d38ff8834f054c0b18357034e08c45c482ef0552098c100832d207e004497f82d503961bac5dc4201a5fe29da0d3c35702c6054c7de82b1258e069c198832d065e0ca43a191eb004a42744ad849f04021de457984310409080608e91d711861e7c100432982a61b74012849f0bc208141038d210e8a1d4496680e71ed9081624f85e10f8a08541b492cd0c59069e0b181531f7a4b1c1ab82050046007c2b4874312d61d5c4ad81a70eb61dec8eb811d0402230a08ecbaf023a27e2100d1d715ae188c4b28d5d12022bec5c7924c834f058c1ab82050ad2054c3a18023003e3ef43ab895b12d60fc410792c70c4a1acc0d391d706521c4c461896716ea157c5a78139032608025bac76912c9157e56b91d70abe188c4b28c071ab9188e50d84b30c45230e5288a251406269c1e78baa8f3f426c4b24623943629044ce8ad9136d157e5258a1f23ea290a194c20f0f86129488f93cf01ce1874311801b0652157a3abc2a311aa2d5486a80708c4b083c67f87c5279e18944004569841e054c36e8b75279e039c3a88d01100108160b181531f7a4b1c1ab82b1040a1d6c3ab8743178647ac84e88c3004a127c24287790f3e1acc3d587b301c240d488f837701ce006c4b3855f0326) (ReplayFast.packedGroup 6 0x2ac22e1c9c723f627144e789d3074246ba2d4c78b0e21159e04b8e590acd169e003802507d61e4c6ba4567812e159c2fb800d004a15be1a28d788acf003404b84330a2f2da40124433868a432218bc461095908263c883e50d5105765b48aca812f003402682090ca2194c3278097012a036c2404097801a159c3688317162a057418b856710c6003436882090c9e194c32887e1009a025c2f88ebb004a0cfc8c540978c0e3564004848708fa122c04b8ff50d5e0c0c33d81550432176414e87c082bb0c5c00685670da20824328804d0bbe17847b5909d07d61e040ae86ae862f00342b386d10412194c3ef804d08660c5c8378b0510023aec28b85f10a3233b228bc6071ab215340af86d2862f10cc2b38863001a1b44104864f0ca619443f087df009a3aec04b856d00461e046ac93170ade145c3578b65062d145e291851700860974403456f966234b49cd455f8c8e0f842a1800f20b110ce00685670da20134219855f213910ce006804d0ace1b441e185e1086615bc01281a703da2efa2b7c00d1d7608222b3c56f0ace003402685a70be200941978b588b4f00342b785670412193c3298651009a356400491d317660bd46848ffc8adf159c00682090c8e194c3f087df009a177c2f088d5169601d475d809715a600940218b891801159e2b392e68adb0d541814567809a178400682090fc23aec04b8025262e473c2ce8a9b0a9f2b3c726431783ea069a104c04d0412218c18b85e5261d120600f8480862f003402682090da2082c18b8bdb00490c5e0b7800d04121b44026820b06ae0c5c30383e70aca153c2d48008862f082c18b855f8f02083c5df8cff0c3a4f3a104c04d0412003406d816f169e17948e94209809a00342b7820909a61354266855f0012159c303455f8ada133426987e3001a17842e18aa284ff072c16a420982de15bc710804d001a09fc2d386cb0abe08242b3802484130034026816f0ade388413f85a70d96157c0128e210d96157c36c82092471169e10583570c0e0f9c964427f801a38842f0827f0d96157c012427f8bc2159446185e104fe0c5a2b7c16f009a00349b48b4f20aa0cb41978563004a41242d384871e72082a0b7c04d001a05bc3688863041615bc5ed85f5004915be006804d02de15bc43185f58bca354a2b7c6d1041615942b78009004a16a60e381a68adf1b441058005004a16a43c082070c31082e243848b0d5105be026800d02de2dd41058007047a471c674856d0b86007c06d88c10f361d1478486a284172dd455091cf02de013410585e525cd082e006804d16ea1f942fa8009004a185c303917f232e34d41058acd05a62a7c3018a9a841700345ba85630ade082c1c984671c4d185e2ce8c1315362f8c301c4370af117d600485a906ae16741c48c1317c615e22e1c025035e0b5c2b281ff0dae16f61f58d748abf3dcc3c581b30e2215bc22186030abd16a6303917f06ad153e3038e1506ad120654c83039e420b5a13fc78b03661c440d38e4a840f07cc0f786aa838f07d40fc86aa82df013400680232472121c24586a90db205bc3f28c85207105be01180210fc62a8c2b6815b2015013600681c702de01343ef86510ca6193c18186d1040e09fc21ac481001109fe004877f040a4352103c6d11006193c32986510fbe081c368816f0042008c004877f093e4354532835504fa09fc68e420789023aea026c1c7001a013418186d10efe127c10087c50f7a0754966862d0aee081c9d74303838e05bc9b44209990a057a0d2d321184501360e3800d009a1b440d282090006001c11e8bdb004a025484384cd100620042a5854f06520fac3568af102020b5416b835f019a0abc316859b1fa5082600681c7009a06943688aa30902002418186170b3610d488f8215041200941988bad19c910d60e3800d009a1b440d28aa30902002430b8303041210641c4843484131b441048b5f177d10d6006804d0da22a8c0e381a50902002430b85f502de4e0c96386a90d5a1e0409c8419194e2e1c3f28221046e200c60a829112d625b499e883713ba27944f489ab0c6e16f20d2c6d10eea37c40998d050c2e13342e14133835a1cd4385404d838e00340268133000e0694266843516961d4436586d707d61d5c0129143239245942d44757847a001c001801f06621e6c3514751951a170e400854b07d516a611e80f901f61ac42d482ce834b2a44099caa3038e05bc026800d0b861b2c3a786d9270612040998009086a185c00c909705e2009404a93a1034917d68bf90a8834b120400486d90d964e0c099816f0e9e15ec2ba8389259a1d440d292f505a5170e02681c702de00345518a8d27061204004830307020e242cd92cd0832007c2b28b870e9e10d484b911f19fa04ca21ac873038d0da67068a48809b00340268003000e170c36b8b39099a0fac42c800d038e01340b7843506d1170e00681c702de01341b48565086b0cc48e74405880a18a21b4c5f511850136551800d06d21b2c0e3816f009a341421a85c3156e4fd4012829d1ee5170e3cf8009088631f221acd05002a4e0c0b7843486d3071c0b7800d154601346829383002a0da421ac01f07c6002402e90bc86d3159486a8aa700121cec22180250f1631f20e3c00d06d2218c0e387df0ca6193c75d8097156e12042bd867b004610d42e14481812e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e401f85670bc6003492f881f245e31ec2cd82bb25ae06149318619108227a44ef89ab13ca1ff4115863710f624047bb8b9a8c3348744eb459b8bf2178c01f800d0ea22dd430c43bb8c6e47fa15dc5f90bc600fc006856724be207c4b5402f961e191c15d802f0a9615ec2cd92cd09a60eec5c34abb8e6a34e43df4aa7868620b23a2d29f1a0d17e601f87450bf200343a88aba8bf317e46584745807e00343a88745007e00343a88c55147e1b445b18c7b0efa2c2c2fc8aa710562d940f88bbf18fb10343574c73a412294c52287ed0c6e21fc48e86f295432a845104c718a5e36a46e14c59a5a625a262ac03f0acd314e36c8c1a8db724ac36d83db1f89313696f90089897222c2874c49812a421a364c6470d921aa2609d319146d09d646c889f04ea1372608c10102bd301e31983f696a319fc5c38b509803194c5584bd1958e36625e5c15523192e6e5cd89e89787194c0a8815294e328245388a349773191c8624bab939a26d418e89e29737276c5fb89e48b9f173c7964b918c6e30a25acc64722452bb6365864706ad2b4e4e193dd13212b0e7f58996955f253c361896294df08ac5374aa18ffa26f2544c2af1cc52a0611587fd1d9529be3fe8c2894db0884111828f1371275616c8c4a918728e451a899b10fa25fa174c81705d2204a429ca05142227c45378a0c8d3328dc50489f70d3228623e0c29d21ed1e7e5238b71149d1b9e373912e806b00d4004467b8d9a191c5c34677868a4f622fbca5913460b944ea42ed85da27422f9c96512a62a244a745a787b60e4a2a2c9c5139e2e144e4443594322e1451a43d18c7e0f42219c011031510665a6801b1032075c34043299496287c4fe8f6513090bb64cf82e5149d0ba65f78e948127024c84342bb8c8e0804653867f1f6e1512141c67701c1090632383b1209a4e32104c6510411014e1748852807f00fc2a48da900a5015e49e8b1b10f900fe02984c7007e17cc577913f07d20f9c02b82411556464c01d8351050601ba120c2ed088e421c00b907880af014c2f9913f07ce0fa42638b3900ae10d201fc0530cf6131c550803f0c9e1e1c02b82bb0bee17e41208025251a34d46d986750e150aee3c3864f23262bb465a83eb15021aa48a881fb1e71090601f805700a6131c55587870c9e17dc2fc8bcb0b4e140498080351c95015e02984c71556393c536823f0f3e00245578ac2807f2a84029867b098e2d6415d86470d961f9402b8241076210645769087251a185c01f86ad003e0ca481c44198bee17e430b4241898e2e1c341910104a603f428080350481015e26380530c8e1f943658b391c6e4e0c11f800907622e1c341867f1bae44040ba85010daa3edc02b42bb9542014c33d8419172210643e08b591542014c2638baf0576230c9758005000e19443f290e10556090215dc7c1175e10647398aa100a619ec2fb85f9251a2e6c15d80250f262c2a20cc05315a62d8c3e08e7300a6131c5d78bab08664bac328820908312eae3e08baf098e014c59c8e730bee17e49468b9b1c9a2eaa5d7c0e11dce1d3a5d5d16106ad2e6e2d085a31fe61d3c070835695a7014c3e08e7316b21ffc27987511cb239349468ebb06ad1f0655080530cf62b4c3e08b918da21df458588008f832b4c1ce87c096171d44414882b0bf20d340fd8b0b0ac92e3e1c48d5096b3014c5ff8b5897130fac3544aed8f222bb25bac79310512d665698e870f812c5e32887e495a72b4c029856f155d2c2e35786511c492b4e02984330ea23812564c6d910052a860298aa10bf217dc55dc025069235e255bc239238d2a860298751286a20a247ac69d0515234e31b8bea91870e04975479f898e17dc3c6844111ea15ec32a92788d47001400382411aa9139e0128f8521b9124e008818c82cb1524273405382ca014c62a8b9a80a7014c2a385e31c5d014e33d80530f3d08362a48936822339cc33a870c80a705949ca91390eee2e542fc85e300a61bac42b820d0049014e0888165172a124c0b28b950bc617e489c80530eee20ac461939527ae19ec55381f703e2390c3898d0f0cea234c4ab896512c61a8c31a81288d4725944b1863512aa2a848f946759ce619d43884573949e069e3518a4c82cb05942fb945b0cf64e542638829090a15cc2cc924e82cb069c0b28799216220a20b2c165118750646ef4165834e05946cc8493105905960d38e05034e19ec2638aa702ca066c68f834d104e034c2bd9087000a001c1c88c7282cb19ec0d38aa711861b7440182af1a3e0d344138164918719ec9eb91391186475c9378128954f20a441585f906992a864218a3512fe27345f5899a834f19ec46181a7227233741938785280646140f888570dd646ec4ab896512ba4ac44aa4a9192ca311c4a741298252293a4e9d36113a1235633a80e09187131c2cc839d0bc64a3a0d3c1a710560d143e048739dce3eca0d3c1ff03f2069c431867b249d218e26385a327fe205c7738f9d0a01069e33d81a70f3d21662a48e168f8319ec3cfca8f249d1d462fb8b688e8b3eb430cc619004919ee3a887450cf64d523abc6e316151d4681b8df68e8b16642a385e31e3e3cbc74346d38762375a351c83f146d19ee30c93951d2d187619c82a31b3518662fc8fae8c2f0fac1ab447582aa0a9423a8c708c072b244ad45f584020e241ab45f1a2be) (q (ReplayFast.packedGroup 6 0x1f7462f88a7072a1a1c08689d5102937ce2a58df29c0312ec6314df38dd23b8a562c2db1c59190e2d684fc897b12f432183f68ecf13fc2328c988d2b018456286950d261d9c6f94dff817617026fbc22f1da912a642b84a914c90d5e29180d906ad37be44a87231bab2fbc65144758db208bc8a5917108e92f363238db30d9f4394356423b94c60f9c0aa86cf0c8e054c5e5823b001208e45f890ab1799360e7f380211b0636de313862f1b6302d40744d858b5a14e47ce881a9a630a94698476b885a1dac3794d67853a02ec32a868508ca0e0c953801a9a7f13241d88501053a1a122cdc5cd0b8e270401789b28187131469f80c30fca4e0c00483b10576166a141c283073935862a38e8e895312a400c821899ff00542df4ccb9aaa4b6a5e4c0f917912e2675d86a884032e3c75c820117112f6e50c8a230b02285a5e4cab1006217c23c0c6510f0129764a588ad1b6d1e061c08bc88eff256c2b6c57f12bd135e2be802f225a33aa18aca0914e2339426e427f84623ee417d881516e64b7c057827e832301343688b05210501368ce804c82df286c4bd89b113e6382c3f686c523fd013636891cd18360134003865117920e240b787750d56057c0e3871082df1b445a191cd183601340038651062a30545e4838b1002151c2a586c9032227049c1816e862b1b443be86ab02be07ec69783c3105d097670f802f178d06463688b050321072e4b3863712c5013636886c9239a306c5828b431002152c18a804d09ae1df4401825304b6072c8ce825d05aa0b3c0698f4489af1aa4357865302be40540f781d90f7d0c561f5915b0046332a026c6d11002151c2a5852f183647345a186c9160a37c40268bc90c661f7c3f0919d245e135c2b38bc71ace305467f875b0efe1e045ed83030ada0c6c06b8009008601144ad83151aba235c58c8d851406262c5248a5d0d8a2d6218acd6106292f6e97f93af04ce2f6c14e8f6d01aa182267fc6af02be07bc0fd81f519fe441a6b3c6d10efa33740af86ae89af1b448e6919d160a09743be882910561abc2f781fb0699097636486d11686306c400854b0a8e37c48e68c15160a37bc0c8816fa45e280c01f898b1c3e295c4ec8a4914ba1b1411591ae809b1b446f88803052220042a38c1b239a2d0c58280030466194c03986a90d5a1df43bf8f85027205bc12e84d70bca01341a78d6704ce0b6472f84471baa01dc6d8835b9c3a0d6c9844db1982a36c46f7c9ab138220dc4df4db19b2e22ac45b94171b6227626eac5e50aee188406e4db1938620dc4eb4d7d9afa26fa6cbcd8912a9359e97f80590162037226bc6d11002151c00182331686135a52ecd6714b9361641285d3267935865148a310e3228b26aecf4d09c6356650083a1148d2f1e639895a862b285c5e38a29140e25f4516831513e934ee1d08bf497b7099c81382f717b5097612e826706163bb45edc4a52619097612e8b9f80b202e440d416f8efa1b44400854716861b24582919d02dd0c5631b83a10d8a2fd20b7c6530466000c77b900903b60c540b784d789ae471a364c6d10c8e2e7c003812510021b242a5854715d51b265ed86c90efa1b445cf81251bfe1d045828d5297b7191c3688b9f024a1a0c1198f5d17b6001c5828801080e2bac6ef915b07d6332e3bf8a64978f31cc6654b9f973e191c36891cd1836200c5e3838107162eec12987e49a7312ec4af4d2d86b636225cfc6470da2002411a8f5d1a5a47344008bc71a7215242a584071b622e7a69cd15b07d634bc0af8152973f1b443238009046a3d748e68bc7100234b4582854d081a34bc0af8b9f1aa534be1038bbe978f191c5e386c89a5b191c00484d118d134ae2f585410a4d2e0668e8b810042070a693ced920e20b42690c9b50b9226ca68fc4fd09fe11941de80050702361403780d90a49340e26285290a4a03646814d059a0a070a688c53d1a02344468e41a9847a06a268ec53d098a347242cc53d098a21646ef88050dca1b6415582a51a02344468eceb115dd344629e84c51a06341601080d9170244fa681c1c300de13f400285b50779340626284ff14ea00c40028aef267e14a267dc8170e7e249a679c547100133b607c8db499d7340c5188a3d0afe284a672d2ed12c1334e40a881305fa249a322c64507ed32de36c8474996b1fb46b04c4f87421fb448188d90cce313c27144478402111a658c0d90c01329e5c88a56892b1f843f1839287af0e9c01283d7092932961ec83d70c0318040178606994711a42dd4c73896a12cc50b4495892a108262aca2f14763d7c5104b75a7ca28925acca491c3e285401f92b517e92c2e40984630c612b4623f848b0c5d1e2e09284ca8ea308640f681f1059d0a5e14b814315a230fa391c3051029186640a88130bf316c477645e38c8e1b2c0a98b588b371f8c71a410782061f8c3f081530d561e2c37c886d004900ee29285290bf617f401d8009004a1e3c08342bb8c923be4342812d024a3b1c86c418582721aba01fca150e462922017c03f0bf2178c0068751105250d42cd803f001a17e43a885e316ea31ec2b3925f103e3c7c77e81850d9600ba0c2c03f0bf2178c0068c7b0b360aec96b818524c63c7c2b38b75069a497c40f861910521d6c917923b16162a8452989eb137a291416f822b0c6e31cc43f8429127e470c2be880e9617) (ReplayFast.packedGroup 6 0xcdc45489d5239a27bc4d38f691fc6262a4eac337019a036c3d6875b0e2620dc6a98f6d0c5e152c8718541155922a65238a4f13ae27b48e689a51ed23f8c4c44887819a036c3d5829d1eda354c1af88028fe3289c41a8a328dbf1f7c38584850e1d18263ef84cf099a17e6385871108ba11122e5c829105633747e645b999ca33341d244e78a16171c4af44b7867e3d2a247ca9b0b6a3ee2131c02100460d4a018ca09139a28dc4da87ed04564b82009c6d90dca0aac0098031024f38ec2fc8e888063151c01889270b660c2c03fc07f1c3d00c68eb85050a8e00345e386b301f6256440987131501004e2a386e5055614bc135822f0b72004c64b81770062172a009c6d90a0a1b942a385b917fa08bc135800d178e182c37586b3055614bc405889305160c6c0bb91f104ca3bb402285b11c76475c0938c2d002620944a588db11ca2444a10941b0b961fb425b412794b6292452b871516b1004e2e98c2d140e28bc00989f48063141436f822f0db200345e3860b0dd61b9435980fb0556202c95790191602049c18d805f01ae249c1a980711c76008c018860904c6139c316848f0fe2221c2e98c2d140e28bc009ca2b002628a2443c50517fa294401f8e668fe314145fe91dd0a1a30b458345cb8dd614144d68a030b961b7e11782ab060a0a6c130817f02ee0dcc76b8b008b731bac15584a30bda17bc4548024894718645d38829105a50cc3c6847f17de3bec316829d0b623b52042c9ff184e2912029c96112b6159c2dc8cfd1e5a3d747b186eb1fc6254c4ab895d0ace16e407d89510ffa159c2dc80fb1f8e0e945e3857d05621fc4111895f107a25b4400854d0946259c04289630c6e220442e888b0972173c02940858dbe1d0431989d480a71fc431b888118be21ec42e88e90746227427085911d4a5004042824900a6221a251c7310eee20543de84a315353d8e0b990829ebb33f451f4f599156238c97d8c5a9ea3240c46c90ea9e9b08f47a3cc61238d3d065f7881499a32dac6684f3b96d62b2c668c82d1af2334279cc78f197d3cb62e28cfd1e5a20a441681ff068e00945638a3e9e5f254c4b2896704461fec7a04f2d92da159c4af85c912c133f64b085670b7233dc23482f519fa0ccc15685bb016a0dec10b8d6891f3447c47c45a58b4a0032779c5471de613f471a80509e4729444f789c113160b744ec4f21845e0a7c7ed801f01ae058480c4f1f884a08bc94d8f1f1fb600c49518c971f560ec43414f1f8c8e2eec87886809e374fac0754f09836a4f8a6edc63f1bb5139e1b19166843b087400f84e69e03032c05e4efd8ca605646bb86aa86af14a41ab85249de7438c8b145af80aa16bc27e4ee7924e189c71d881308c61d4a771cbc10c2a107a770c02502be48e20ecc1d902613b7e5248a350b9228a276bc0311ec53b565f7807f0ea53b4e04485789d7b161c8ca4eb58e6612943de4eb1a23e0cc41bb4ead852a30ca3b7c7ed25c107ae0f5876f10ed3a8e3278eb49d2f18dc31a896724be2592557caaf12d13a564e4822b13613a162f4882e9d07001453a4db19b62189a531c9ef005e278211dcbcb047605545318ae901ae0a2c731c3e71255397e25d82509c5b436c8308d2b804a17b48314c67866610f25afce2d16092b0e08c87ef0b5a190c27d8045072a3ab254bccd3169a16cc17f88169247174c83948618d0219fc0ba84f308ca248a426c243152e097443d889d1cc5149e9528962871f404439885b10b66249c2ce881503a607341c8877b0ef20094426838f16be467472f89a719f6263c73e8991202216744cc85ad132a1cc42d885b3102a249c0e981cd07221dd44cf87790ef615f487e87ff0dba1ba4375899d1326149c56185d311dd149e0128e7d1d0a18bc9d780cb00ba433c2938c66909b16742d684b1178e15042f58d2b16be032c317438f99f60e3c2a2c22512a90e3e39890110b6216cc2ce8815124e074c0e683910ef21dec01287750eb6397c2d6919d19f639f45af90fd0ffe1ba4375884d0dba1c3c54b8445000a001c1c788610fca09ec69583f70fba243c45389d30a8a398e4b192a512ad213639890110b6216cc2ce8815124e074c0e683910ef21dec5af80250b5a467402e86550cae002473e884d0c5e4ebc06590ce96bf1ec45af43918e1a2a543e18391093e111272fd011124e1cc440a81cd0b3a1ddc78a88130e161c342d886550889364e6c98a109cb34a4c415848b1059395e23384fa9c97008c1aa4527899e149a17dc4fb09fa119c52f40fb85f6205c72580fb005e39362d180969c970bec40a881708d2055c1188003189a2cf400d8ed7006643e2626c015017229fa07dc2fb102a205c234815704623dec0e78aa90036313405c80fb14fd055e11882fb102a205c5868b4d0e9a02bc96f812502ad38de15489569c5f36d41c586ac9503258c4ae895b12a625541d087ed150138b61548723060a2d8444a8e2d17b2152c3774e2d9c5a0dd441680b51af538b619e833b1efa0dec0ea821a9c5741848328e279f6200923a2c5e90e89387e18588149c3b27e438a89fc99eb33d45054e158e6e192472b4e1194f2206267dccfb19a51e9e448890f02da1e9c80e4cfb953a33ea654c6e50e6e334c6544baf844a44aa4a3c947175d383608c890c9c0f0a8c146c33905193816343880304b620524eac7f10446))) (q (ReplayFast.packedGroup 6 0x3054198908912da095c0e590a68f0318dc4b345a79612382a11ac8010a5e200c148830f0e922aa454f817d0e622f4c14e857d16e61d1c3898b05053e03ec0cd8cd7103a05cc72c825d0a9a313422487e10fc608cc11a80091ac61e042d34d63a3ae46ec11082570fba2204459885d1116304c991895b232a139c1ca83c50929335e297857d0322475c7a5854319ae2be411092df021a047492091d704ae455c4b18665192624041d08a7d1ac5335e66b915695f349048eb835b04ae22043ee885d11660c547918d631ebe17246908af914553d7e92091d704ae1f744598f2310fe252c1ad882522ae47a45354f4ba482095c5e3896d189a08843ee88b312ae20f46094c4da5be313407f903c9e8f1da4412935d0ad13d064b2847112b13cb64d093390de93aa64f4883d1471333e8eb8257211221fc4a5895312aa25944b3896d18870c9495047c7943a174c51547419d5228a220ac98d136e25c408c87ef04910c3e409881501762004187801b1652074c3e3861f128a15246e4802f21050c3e40180bb0032310c2d885b508c20dac986805303360c3a0bec6dd0e8210544018813102a02ec0e9836b003611942308ccf02fa4c3220ac7410dba1f1c4008813102a187c62180bb128a006c20a81d7199d0d5e2a186d707c229cc24583569e2346847484ef58bd220a434f852a9daf43b400b80b5216d32ae7d68b6b1956334219ac01f06692d5e117828916ae032c78d4ea5864e3a9276acc2d10553a965d390db2141399e66c895a8d9f1b3c3544dd9860a206a651c817194620526c6c30d1e81359e51984a299370fd42a6425784ae326a6a7d06520ce32ba12bc25724a52c1e4cb8d8d0b9a00bc4d3473d8e7a2c1a301c1031e8d095e30182571ccd33f61f3919095f32acc4be466f800e19347d3425784ae193411983af824a33f41868b4d15f21a1212bc6cb0dca1acc07d8d4f0f421f2412b82a9053e055c58692d304b3304c56092b684af359c7888d4f04ae19bc39192e484af359c53387e5046a002411a8257075e09646ec8816875f09a41d7830d169a204a12bc67904ae20521d7c2691dda0a741d786849d1320e44b04b9f84be2e7a6b3cb0d1ace258441c8d4e9acf25746b386cb1ccf2c3458292e51a9d359e58680fb1a9e1e846b3815712da312c7ea8b5f1cb2392e82e882901b618026b3cce11a9e1e846b38b5f12d9359e58683a5045e0a7c00680fb1a9e1e840ab91cd0d661b8c3398d67189631fc67e831b18c20b641868fdb169a017c409857d1c961f3c3e687c9138a27dc4fa89fd0b8e3d7c4728dcc9c971f343e4925b079e143c4738abf1ec24b0a6b3cd8b23b9353e4b48d6719352a4e1828b730e921edc5498d4e9937326c4ad4d678c06359c9294dc99026372440a4e15802a16ea702c64d025d3626560920a9acf1d0436e8af91c0933f640a8817169a19e496f4b0d98d60c2c1868b4d0577249c409415782ae1cdc71d8b0d15f202ec15d4c6b902a205c3a68926809f013c0044a338bda28ca625c82d10565104616c48b0c012e4e14f91cd0c3231ac82186790ddd2db6574852a96b30e045e64b338c921cbc6df4b118162086e1ba837b03e2086a583c6490e6e2c3440980bb0036075c6b38e6c8e7b1cf44098acf08ca3852519c5ef004922ee47488ba916b0fac8ad8b6c9153312c44042418482375a1c3c1530d5a36d49468386910f1ec431880cf0c4d1b361128c508cf71b345dd867b0c8e34cc5db87e5160a1d5c7078c61025d1e560108e4a882749045248a511382262c175c295126908fe39787350e621c4c18d877b0df61de43ba87ab0f5e1be43bb802501a6033444388a924820bac5238a4f137e22d44d28a33069e27b478482d50526059c3ca823f126a00242098988946726944df8a4f148e033418d837b052224d41568988926b088c6238b93156522d61768b11069d0bb611882d485d71cc4687872f0ef61ddc3bc8025110e0334069873505d61f9c8df910d1492015405e90e324310bae3bb87750e621cd4397877b0ef2009444388a9248203343d5875b0e260c6c1768a4914a2270431a880305220bac1a789d9045622d4599898b0d7224d24ebcac1187d22d64ec834f1382294452489a71fe20ab44c542eb8e621cbc3bd86fb0eea1eac3d787770ef2009406986f9110e1cd4454880305222944524871306623c2416a89ef02ce0884118823f0f2a269c00482eb1242262c209c41310010bb63bb87750e621cd439786f90ef61de401288871152490406987af0f561bec17688b5069e3c2416a8167046208fc3ca80091006200420dc2af0827062c00884130836125245ac0cd01b6034c3d7875b06360cc41bd829113ae42244aa8a33127e24e445088ad163222d44128b070c6a21fc258857b055a3514559896f12fa15549094b07852226dc55982ad130128ce3898a33133a0b9440788350afa3db451a4a3385220ab43ad8713160e1ae45194b078e2625bc172880f106a15f47b6897e946718d4519936705ca2482519c90f122e227c4598ab31a89275e3d780cd162127561158eeb1b110bb606680db0f5e290477a833106f627444ea82a90e260bb440788350afa3db451b49d5852224fc45082a9055a267c63a898291531c4c3d58337068222a451989d514a2275c5244a3386820cdc4e1883713b1275e1a087130f56) (q (ReplayFast.packedGroup 6 0x7bc258820f02c6232c0794163931e27244e789d1139a272c4e285c702c5083e8dd898d137226dc4da89b1135a0f3c3f7859b185107be2808f8f1fe62212079d08901e606de4b181978fde2542079c87f13aa22e448e82b7056a259c4af80f30de6065c5f64185830a3db4414418594660f0c66a4109a30a01a6519882c80cf20740b9825d005e39640be85d902821d6c3be91d7237625544ad88cb12c215b484482570fba2584440888b116621fc48e88f112ba254c27382710a121272021c30f0e921cc40be8bd31552019c3d7804302e620ac414814110060d940f886010432014c7f18e588087019c187874902fa1cc45e98043042e420a021c17d061e1cc43a48a9f00d22aa40338b73015e0a743898043021208d40c28bfd23ae2f1c0f781b7134d07be8eb8bc704ae0fdc48781b7133a26844b7899f131a1ae46e941b792c6095c43c8ab51521061611090890ea20b441b2880282130424021c17d061e1cc43a48bd3153e01a45548bc700ce1ebc5b980b9015e2ffc0c88c71030a08640f881ef03da081c3578f910c661f7c3f086511d720f14021805f036e25541128312836f095c6cf88a912b906161488d8b178e0a8c1b28c15087a2574704896d2112095c4aa896312ce0c9431b8b9113aa0f140c24069861e019c3dc87af16e602d4057874915522a7c0be87310e8e1c4c6668803100208d429382a320de083c1b2843d1c1225b462681b711ee01a471286af0d5204140af41b7a11206dc225c9950bb611c20dbc11d036e26744d08999124a264a0dbc11d23ae06dc25a87d112c506de5168a29145606dc4be406991fe112c685802501ba146c0348b888a4f0c3c3a4817d0e622f4c7b14067861e1d240be873117a6019c8379083061e1cc43a48a9f155205f45e9806700a608d440182a5211241bc12b857d0e2620740b9822704ba17640a0875b0efa475c8dd87dd10f221fc45e891f11e2258424e85c5160e20b418d895712ce257c4aa86f30aae4aa224ec95512ce1bd40ce895e828320ac06d882880cf08d4400852f100605f418787310e922f4c033814102e6089c24e85270bb3009430087851051149e3a48aa9103a097439891d716e602d40578a9f053a15f43898527055e2dbc1a5882d105617143ad87ad0bb2215c426c99d139e286c3fc884c90af2554424c00f04ba095c36d87f9109a26844b789990d72368c63c8901078a21246ad484d844a213236dc99712f63da44ef45d9a3ae28ac52589d113a6368c44e4527867a0dda24ec14102e620041878749155205f43988bd30a9911c65068a0b05d625e2113cd23158d0506187873102fa019c11a874915522dcc05a80af153e2f4c14e857d0e8e1c4c0848141044d02968eb8257214e49fc62f83a10149089e4b68803055e0ddc2389289063620042a692410a5e089c76f8d2112c217244cc8a2b05d625f2238d05710ad089e1bb831b279e3ac40128d23044e12c49e6806f0a5a11ec57487c4844f49048eb8a6b04422bcc16a8193044e20940529339044626e423889ae844f252448d895304463cb20a0d2410e6205f48eb880110061d24554825716e602d454f8bd3053a1d1c2a18bc71b1625b400782af199e0ddc9e78eb10636009424e87c50eb61224853842104423fdc8018bc082130c3c398817d23ae08d4400852f0e922aa45b980af153e2f4c14e857d0e262c54084854312a225b44b18bfd178e095c4b2894f1b16311c4808afb11c2231443d8141044e08a44ae850b0a1a3bbc060855b12bd0426971811d0db612c43ed8963161204244a7852713f6264c4ed8f691389042611b82d105aa321408485d8961328e451389f7124a282236dc52f12da1b6c11b82d105aa0c6c0c9896312c22ea42e48b08975328ac4fa8471140d2c267a08a0d1e8e283a535c96d023a475c12b83f712921f445358edf10491f4612b8879156a19946b191828db714bc78686a70626455c1128d628d4f27444e28471138d019e11a8803061e2dcc05787490e620a745848f4b00ce1a962a2895080cf0c3c3988749053a2dcc057880316123d2c58a8235100202e405a8aa9153e05f45e987470fa21534033840d864e1df463d8ba9004a0a0606d882a80cf15345e381371b1617fc7868d9f18fa0a041ed840d080e1f145df8adf0d4a1a9c0dd80dd0db6042c033800885033c2c6538d6f0d5e35443ef8eb90502010a653c7ad15be3f1406e8ff705021ab263ec52f04ae0c6c13e8c7d0eb61eb465383c51f8a3fdc3564ca78b4e329c51245a78b4e429a63ecc7d0f891f463a48aa9153e05f43988bd30afa1c4c3e84f4b846e0b441a082d50bb209f456f81090d551f462a18cd712b2258c293c94f0fa2149c4a847d18fa218dc6b18a0e8a4f1b1412b81190cca2424485885d114e255c29389cb184e271a66bc5430a0a28e44cd897f13ee2f144f18b9791a62732584c235100620041878b73016a1d245548a9f02fa1cc45e9829d0e260abc1bb831b161214142a18173172e1d6c56f8331211238246268f4b1472289c4bf89f7178a335c5044f4b92da313412b8f4b140e282c5078979230627c42e486370d8a2dec4124f4b92c6358e4a7895f12ce256466bc6370d8a32ea626c7f712d92e5e42b802307d22e5c357865302bd2c262a68b090f8a10346b786af0ca645f2584cbc706361d6c3be8adf1b16) (ReplayFast.packedGroup 6 0x1ba4359817d030e0c6c19e802508da1e0c5638f1508fa120c6e190cd034a475c1fb819111c60a5486f80c112f906466e18bc72376088c73a826f04e248140318191285628320d2c73121a5064611187ef23ae0fdc3ee887910f6058c48788a7156a235c1948e031b1e41ac6068869027e260a0c3c17303de2d145e3802b0da246ec3f786e902fa20ac3d587771026475c2be887b11ae25744ad8cd90349028e0be8962807f07bc01586d10dd61acc0be818702e6490401f899d130226dc4f28a411492050c8db83211f46290c45690110e62252c40a883d104a02ec51a875b124e16c40e681d3072100fe0be802b0dd61b440c38173007e279c52880a313a6227441e8a7d182605c62a08936814700ac3688fbd247d00fe0be802b0dd61b44374818702e60d94920880b02e20ff401f89751356050c14a8d2d1386028c0f593c2807f061c0b9817107fa1fbc31a817d00561bac36886e906ca4904840803f12e227041c790891352064416d8baf0a8230cc2588ac3135d0e3e01586eb12e204640f789b30c6a1acc7de8fb903d626d42be8e45096a0e8429b8c92807f00ac37590810da2061c0b992410dd205f4405838f13163c8c16e81eb007e4d221c7c22300561bac359832117f62acc02f84330a823ef44028973071e26143b48c43214e252c2588911268a14a2219c02b0dd620f44bf43fd80561bac4d3896f131a264416e898f1f7a20f44cd41718c6a00ac368818702e6490437586b3115e2afc0b889a713224d9c41e90c30866266a0b8c8ab120618d40be802b0d661bac36886e9030e05cc1b2924102e211c42478971211204640f58af7135d05c63f788af157e216c45589030c6a25d44d581431eea046414a83fd02e1123e455889f120605f401586eb0da21ba40c3817306ca4904840847112e2105462382d91bcd11c6456894b0c6a05cc01586eb0d6610344c58321107a20943b4897f130a10ce2a0838f100910363f788af157e216c45589030c6a050c7ba811923560ff61fe8e4086cb49044fc899312ee276c4d689fb14061fbc1118119052a050c1908f19126a22ac389889f184a2052187c5330c6a444a15aca0b139e286c4fc8a410a664b646178bf2830f07bc0c34235934e29244ec89ef13162ebc5284227943627244cb89df12f62ebc50e421f93f2264c4e2897713b62ebc4fd420f9416271c4bc8a0d132a2ebc4ee41ef80561b449eb800c830f00ac37582af100a00ac37486d10dd605f40f7854d1f7a25644b18953211225444ad8955129e255c4b28187158907be015852f0dd21b4437586b302fa151c0f590831cb217640a0875b0eee257c8eb896321120abc0f7898d1f6a26c44d687ef1cbd07be4ab896303de272425d816283df353418e91c5237612ec4a78951175e25920f5c48f17c906464d589b5107a27020c2c19112be25b44a991b5096a49048eb835b04ae275411592050afe2be20a5cde512bd03064c2897f12ee18dc2bf91e8808725b44aa895d12ce25644b2822b0ed20942015c17d061e1cc45b980431f7244b440b83090056200406081850a863de40f5881d1e1a052c94a881d043e255c40e8f0d12aa095c1899157044a12cc5a992a483d700ac021912d10060c3c5b98817061220040c282af1ef2150c060852f1f721d24398871302fa25b401783270432089c20685d923ae05041a5875b0f5a20b42e281ef03d6255a0f7c84d148107ae8eb81eb138e27344e589d10afe215a0f5d1d703d626644ca899b133e15fc42441eb929e3da44b24185818200ac1878b730086205c184912d1f721cc4389817d12b2258c4ab894f0d8a095c0c28995141e234c4e341858742345c48588a712a24a944aa414b8c6e3aa2078c973044a25ba060c801100600ac1878b730086205c18482d9225a3ee4398871302fa4f5c29e85490a8e03c40158043225a200c1878b73102e0c2440082af0a8e152429e829119421d24398871302fa258c0a5894f225a25449eb881705b23ee43f78119018232540c288a313b62ad43628664818327644e489cd1396271406083270cca0864480822711c212a4828877d13a1061608c87ef102e0b6464a8b1b0309052e31991d70c6e295c193877d029631ea0c2cf6902321fbc3358beb072a280c4fd8501064e1df463d87df0297082c25440f1852203c40a58a7b030a272470589df17d627ca0c2c1190fde1fd40c289e113d2270c25d863715a6227464a4185907a28e45cb89f68297207418940f391421fbc08c8c9501823b42078c97f107a25d2060c9730d8a2712033c98512ee476c4bd402b80860c3c5b988170612019c841802b1002010c7dc830f0e6215042a38bc7103e179400685e107862b7c5ce802480570c3c5b98043102e0c247dc8fe300ce1cc44008803052244b405982d9013e05f40f785411ef2151c60a82570056061444e402b86b6095c60a90890e26258c4aa81cb10fe21e445c8ab5056a25b44ad80f3021a03c40df895310fe22e415a82b70fba22cc0b4871313aa09c44b38139018200ac21987b90c5a171478190a71d9607ac446814a83df0c3c5b98043102e0c240339082830b42240e5887a81e719ac64a8df480cf200429788030522010c8968fb91fc642241878b73102e02cc650830905b21d1c398871302fa00bc0b98e59030a1764033814122721d6c3be91d72376)))) (q (q (ReplayFast.packedGroup 6 0xc44ad403f806200fc021c1eb12b500fe051803100d607bc01586e90da205f4060899f13f626e450687ef1a22010c3e38a51168a00fa060c03112b600ac375894f12a200ac36886e902fa34448dd80a300d625545d78b4512ad00c6035802b0dd21b4437586b302fa136412b803101fe03049208121027e3ef473e9089032222ac4878fdd12da25940b58541100a0a444a983251566253a0b5c96500ce259c6e98952827f028c09080c100621364035802b0dd21b442dc896512a604fc844822320aa33dc4c9857d215904fe01586eb0da21ba40358965014618d407f84d912da03040f7895f248200c412b83f7027e243c2be857f1b3a19a44fb413f80561ba403580ff09b203042dc86d12482095c18780a2824300ac01886eb02fa0aa41828a931029030601882a30056069440a88131cf600ac01882a3034a204c58984d903de1b44375816b066a372456784610182366c28c806d0a3600947be848d0f660de2060c17d00561ba4035816b01fe1bac26c803105461b4426f80c112da07bc0d28cf72486204c2be8b130a5e095c18d8337027e1d6c88591d702423b7c15a830f99b2317a15ad1090b9215144cc412189b2095c412894b1292236c26e8cd9024106963a387b716522d720b5c4d900622c4c615802a827f00c426c81ef102a204c6e48361196503fe018802b0da21bac0b98c5d01fe2e9c7a78ea50c3a1e0c65840ff80561bac0188c6703de317407f80250f0620ac26c8f15027e2b1c24181a5061e11f40b986d1237601ac37486b30a9a20145b091d52112028c38987d081ff05cc01586d123761bac0188c6709b2095c03586e90282436c3d58dc3061e1c8c40990890afa028c7338c5e8063136412b806b03de00ac37486d10dd605f4018817301fe0d940b591bb1cb200fc8ce84d70b720c3c2ec82b502820e843ad84dd11ae317c57d8e95170a25920b5c031064e05ac5e8882c82d700c4193836501fe05cc26c806b00561ba436886eb0d6605f42e28a330a9a0c3c45f829912ba1fe40b5436581fe00c40b984d900561ba436886eb0d6605f47de827f0b721534187895d100a0abc55383430b8a20ac3ad8754864320544898dc8861f07bc01586d102fa18cc8eb90110e621ddc6e787088533267c52089e71306274414c871c807f05cc035802b0da21bac359817d007e42248dd85c510522e543ad91d710f6089c44e825113a50ad646382b4830b0c744ea40ff80561ba44ac403180561ba44ac832109b20c3c01586d10dd605f41b28031053e22fc117904309be17c407f80f9160214543f24031861e46744b68957061e03ec0f784d90b7200ac3689241014601ac37486eb02fa35340c28e3b0afa20f40184365861e028c07d806b03de00ac37486d10d6625b41c7837d233a362c1b2438f89b200ac37488bf233a15321b2c4d91b8620f41b2437d89b2095c4d589e713de277c4e1822b0c6a174c299926886cb28dc50c8635079e23bc491857d1c7628e2187c17d12c607bc01586d112ca257c01586eb129e01ac4b687f312ae25441d084d904ae04645d78e4112aa24247de8fb910ba25842be8c2682d725944b1853317e6239c55f88cf11c6240c1e784d904ae0e8431a830f0cda100457b816b01e10c860f7895e80d707bc035814a853728ac25a8a0c839b25f425a8978827f006400a85bb27a5030614d822f15262e7c47d406b83de01ac09f8b130a7a0292035c13f00561ba436880c10a7a22fc6808d1d00d601b40e685ad0a7236148638eaa83a72f943f289131fe507367b180c0827f00ac37486d102fa1acc37581eb168a07bc69c813f171634420b1c5250a52340c06c81c309fd04fe4ef8a1b13e626c44bd8a1d13920b742068b8b132d04ee4d884bb136503060f780a59a722572021c0c101461fbc01f80a5005607ac3598da70da205f48eb86e90085029601586d10182490411180a30fde00fc37486eb0d6605f40e980a51cfa475c604819110f2243c4a48ab51fba0ca462189fb13062fe450640a5807e088c060802b0da249040e981cd01461fbc0f786e90dd605f40b180a50afa36740c8813a814b05f401586d10dd207bc05187ef0446030401f924103a6058c6e181cd0dd604fc19084131b3a02920b1cdc32482061c0b18a03144a0c3c5284163864a058a0c3c5db142904fe9208223027e25e46dc8a0c827f370c92082230cba04ee6e192410446238c34c8187052a2acc73a826f04e227ec52885cf0796142c09f813b00c20f1a190c17d00561bac36886e90146088c060803f2482074c6e1857d039a1a9c4b6844b064a0c8414a897712f6422c4c14321844600ac37586d1266d0296052844a83a707bc01586e90da21bac0be8fbd20aa33dc40887130e620c6c53541cd81461fbc01f802b0dd21b4437588ab1162240c46c888b039a3ef482a8cf71b86437c2be8713030e137462383a113f5073605187ef005622ac458888b113e236436880c12482088c01f86e90dd605f40c88e7d1b3a34946e190df0d3215f416c941d030e12e42c88d8f09ba369414a837d1c71030611180a30fde00fc0f7802b0da21bac0be8173168a319c8dd8bc7018222ac0c88e7d0e621ddc5ca8d25105605043008483060e434a0c8d1d707ed061e4bb897b17e6260a060c17303de00fc5a28bc700561b448dd86eb18ce317411180a30fde) (q (ReplayFast.packedGroup 6 0x89e4d88e0b13aa2722107c81300560794006802f08ba083c365875303b6205a107c20f171e3ae4223420f890a1e6ca2b801f1d7617d20f2c1a5151d074e0158968835f00bc4b641a5805e39342b388171536153c431415d82ba20b20d1d05519ee0ccc23488f882d7446c554874d1f75048654b8120807308dc1a18aa71056122ca20879921ea07e476682d705fe00e404d40e592de357c4d040858dba2002037c06f12c202144b680e51a51053608c894e81cb01bc0158085261d01be04284c504ae133426884cf14ce1f8c2588541029a2d0c58986b3100a0a4415680e500561b4436e924112da25ac03783ed034617142f5802502d642240d2810d026e00642228d8723ae06443ee88ab121e229c7ee8aff1a8a267c6de896e834b42240129241098a095c53387e309621f7c6bb82350322475c487894910fe1f747ee88b9114e351419289d5104a04e499c810b032611420d1c02b1686150426284cd09a214ac81080cb0c5618bc25287bb1bfe2eb2037c4c5099a134401085e7093e01bc295862f0c4e12241b880e70b8211a43e140e5829a150440282ad16262d0c268826317b21bbc0d280e50bce083a072c0e514ce1f8c3ef802502b2042c69a81a30a3a249c876836d102d069609b91650c1d039601080e50bd643b20b8d37f149d05ae0d7832f05ae43ec167414d9686074c2f385eb004a150453387e30fbe05ac37286eb029a098c4028183021640cc0d881a3124e0ba20b5c1d30bce17ac012851f0a82021426284d1099e05c436886dd12da09fc0f2917b03fe05aa0b8c541010a05c437781a5044d05c60e985e70bd6147c28e84d1099e299c989916d17e205c2113c085239d074e2a0806d126e2d0c113806d0a82134426786eb03a614ac9a6806e84c702149b442279686150403686d9126d083e010820e80db15040428227168601b4131917b07d20c3a036c6d114ce15045f8852100da305c1b2c2b506c32b4423f8db084c71b442a0826306430ad4189c0cd21d90a663f187df196d089e2a084cf100a0a940e9852b00da089c15a802b010a13142a08805054a200426781d30a5601b411382b50dba25b401284cd14ce1f8c3ef8313002a04dc6bb912902d708d48eb82990fe612c40b58954862703a4315862f094a170215ad0ed1dae03a2113c541010a089c313862b093e459c40b91ce844f15044008085098a133411380e90c5e127c23086ef034a1702113c5b3016a18bc24f91ce83a70fb423d80211b6d0216267808503a6089c15a85410bd21d144148313198e122418743138bd243a483f929326850ad604280a305690c3e924852a8573257c4ac8cbb12c50ad604281c48533283414c89fa84ff200479f8804844f089c2fd882c844f20b4113808514ce1f8c3ef85110bfa00944158801100a35dc0c182ae84f726d44bf8a39270228ea11aca6703621822113c4d1099e20b42fe85fb0a3e07920e9c1d319a1087e66383e9182d083e1f4806f0a55074e0428b6b198e074c15788050a2202140e982af100a150440186cb24ae3cec63d820f19ae28d451c87151475083e26681d3098a0abc40186cb0c1625a482381ef85d2375419041d394ce1b642898ae0810b32ac0f681d3098a12c44b080850a2217f42fd8801100a009435982ad20c20cec62e882b0eb6259c12b81ef133e268c4b7898d1abe20fc8448c67134907be12b896512a618f411181ee810b074c4a981d3105a0cf419d802520ca20a43c18f070eb613140f68961099a12c44b2908904ae1fec1078d3323ae21ec48088d712ce02145178a29140e2fdc4fa408584ae256c2bf808511e6258a107c2571742250c0f7c7fb07ee243c61f894e83db134486d8d070a8217a4851902116d9074e5898511174d06960d2874d169a1d2c0e9802b03d735a44b041d38056249c40b80b322ee18aa0d2c7df0fc6299c26283af099e069440988150b62249c0eb8e6c834b131412b84b10d9605cc084802b100a05f41518cf721124c7a0cbc967057225920bec02b25cd05ce0848bd702af055c39e413f8c9a463a090c0532235042669986e51686028e05189608183254c4a88f8d12a9028e0158c5880d710b488c40438c9e3dc43c38c8701b6180472c8d71090e305a01fc02b0a8e3a6c4024031a5ce369c5298839147100ae0158b45014500ae01f8031018200ac45f853d12b500ae01586d112ca010c01f80c102e600c4035802b0dd21b44375817d021214f426288051a02347413d81d2821328543f9820e808700c402140c1807e00c403581ef00561ba436886eb0d6605f40608fbd04fe3ee40f58a091b86265412b8a0b13e2281c4bc8a0d140a171c82881190c6a0f3c63c88e30eb6240c6fd8dc900322b3c23087c3043207b4193870d0ec903064aa803112b607bc4af802b0da2250401586d112ca05f401586eb0da201ac0608b8b044e00fc3598121064e042409f85d9158e17140cb8bf311c6227c4b1894f12ae24f44a841978a5e05aa09fc32702120f3c0a0834b0eb61ddc41691d70b8a04fc63c41099e2a3664084412182fa00ac37586d100d603045c58227007e08d4090854702d7258c4a78883175e2542090c121027f14d44b041219a6e238c53d8635032e369418940ff879e31dc5f940c1806201ac01586e90da21bac0be89fb13e227cc3fc8b8b043d00fe01f8b8b0147) (ReplayFast.packedGroup 6 0x15b62a38b628ad7193c732455f853e08bc1438b0101ae432a2a2c29f045e056c2a2454f845e2adc3f28651253915161438b010a73035c03845338a8e2d842628fc10b5e3b3c22f85108a4f123c3ec8c3e86eb0dd40834521a5323472256c3b724e212b45bb868700323812212cdf725ba109428dc64b2539145683b913e8a2737847c38e3a89df323c7ad424d8f1613ba114c22900920932288c4ab08f6179c632450989961f92273c63501fd018e031869489bf1fec7ac42758fda09d226bc7ed16f11356017895e86bb1fbc1ae4039805e00e201dc02f0075134e35a87a681ff1fe407f40f382d203ca268c02b1895133631e8922862b095c18a44b792562a1211ac7ed046912762658ef287a31fe41e842eb8ff60baa24bc63d0ed5123e3fd8ab289031fb461344718ffa173a233c09109011176533930688972a8c88e444794ce3082219c237096d10763c38c308137132471a408b9c42011a004c08b001101060208008806f00dc00440338066002201ec03d00110016002809a80e7001403940038006026a038c00300e110561b08828882728c451e85c7144502ce2748800815302cc0548f08869f1cbc39b834f26d1103e4f084b513b9103650e86bd12f50d3e1a787370e5e4d52205d10312d110167f480728797257c2e38960878f25945f9895886eb419c1a58d2a869f38b439b872f01c508ce4208a2084030aa410d41c79a9a255a0d8c107068e0d146954107905a20ac3c78a3281c7255c047d22312d502361188b8c811346b4506407b86f60f1c1ba405b805e1cdc39791d30e764b3477c864900b6000c00284d5011a15d49958ef30bbe179400686cb1eee185a02dc73b259a192402d800909a6401c221909d1de6003436581c70b51016e047802f1df21ce403d805b046604947e782a9053e0d3c044800d00aa3582044c125046619243f286cb1dfa33a426381b11e6601cc1e580e301b901ee39d92cd011e3be439c864914be02246b0800d0d96041c3f2857100f61e248a2815280b71cec9668ef90c92016c26384cd001a1b2c0d8857708821be41008c6f1b66102c2a580f9004a2eec0718404836317942f0856b00f700940d885a880b71cec96685790aea4cac03d86f90bbe0094205800d00b63582205c00702b2178a02dcef901621cec966932b0e721cbc02d8e5b0a8e45ca047c08f0acd1006460916d15c9023e77c808f0e76131c880857908860ff654c8b8c879700943c48ba286fb141430585c706fa47921e3c1f122b90ebe2db8b4c87231fec31e8e7917790e3e31586310bda12aa1bec02f145d0de673985931f1e1c221b4c2230c6a0a5435c8e0c86bb088c08c8e1a86af193c3c38f7124be321c0218141068a3b84300848315c90c3e06d856484c70f842af8af114ce062a11ac57f07421b141ae414d829a1992113c5491009083e023802f26d107960178d5283a30e742cc93f68127131c049857b203629d20c5c35716cd061e36c82a5205a2adc0088eb717be074409a409389aa001401080928247011c01791d280ff0c2c3ff807e808f011c2ce802b012f00bc0f5405986f60dcc0668f7c808f048c02c800503ca003440980970d96191c20e8f37169a200c7298447008e0aba04bc02b03ca00340178059000a048c04b82e91f52314c26a8813102e076c68d930118d2300471b8969107625b2091c05909aa00ac0f2800d005e025c5db8bb316961c4c5f78817112a2cb400782d916522b3c23384630af221b4640807720f21f9431981872112048c9a08c4112da253c0c581bba09e28420c5cd29133628d44fb8ead1369048e0c385c51696062c60a8b4b12da2ec40c3908904ae048c2e14187854623d458a41238c662d2c0c38b150245062e5bf8f770c0d048e5d88122830f18cc359869d02460a8c145412384ae048c24b894d064a30e445c88b7120a25244b188250cca0464714412384ae21fc45c8c3912a5016601581e5001a00bc04b820f1d7601645db8bb316962fbc40b8895190245943f284d30012048c36b896d030e1f942698ce9081e42742f08d770b79061e015813f9d1225a2091c02b03ca003475d820f005e025c02c8bb717662fbc64087e509a600242588817165233a41838b4b112a459416c8257162a200c4008efd182a4224148852f0376042c09c8123151a0f144aa818b030e089c09f80770aee17142d38c2912ce18dc1b4418784ae061c1928823136e26c43c091548317295c4d38a5b1492318c4c5413fa1120adc45c88a1115a365c20a41238042082c999405983ca003475d820f005e025c02c86cb02462d34640841910321a043f292ab1225048e01581e5001a01643658ebb005e025c091820b103e4b9a091c02f005607941078059027e001c973800d0d964d047bb8122808f00ac0f2800d005e011c09fcaa30af202b443340478d96001c09f811f1786054457086e7008e102c3cd82070315016601581e5005e025c174802b00b2005c5f793b480b3083c0f2800d005e025c64080590012134c58b405983ca0164006820f005e025c64091c7224a006c3298ce9266a001c12b82350d661b5c131861920b61c4c2e285e10bca0fac95f8025262630541ad896d1f4a1d6c4b1810d104a1e045bd4263805600bc973423580560794006802f012e32043298ce9000e204c23192e71eee416c99885e10c2d))) (q (ReplayFast.packedGroup 6 0x7a423b895f018e21dc2018865001626bc2fb89be80170f3c1158391001505765ca85c5078d03d64b285410a8e095c40e825d005a25548dd863512a608ac1fb852f0a82151c2a5881d04ba25a483a80f5078e17144878959183e2e1207ac6350a8246ec2a382570a9614bc47188e71206233c55f80a7135e26b41d083cf170a0ffc3d28662814f238c0168955103a15042a3825d04ae508a016c027068a0d1c519802510521e0c4b481b102ba03d48eb802d004e0d1c1a28025146620a43c1875b08fe0d0c199881d0a82151c12e82570a9600bc0538963038203ec669871317de3bec316857d1d8a175450689f1135e1aec56c45d592b20b6e8fa89648383095c5098a4f140248ec6ac917881eb00b454b896a814f15048dd854b0a8e182c4f98a17140a287c50e89b114461aec07d8cd3152e265c3898bc504462492016c027068e0d140128a3310521e0c3ad81b106860ccc0ae881d0a82151c12e854b0a5e00bc16d85d5121e2454445896924c224ec4b4866f123623648dd825712ce1c5c73c8d650ad2492c07a89690e2e46ec12b83cf0a1e00b44af8551085e10ac407884f25ae029c0e0886a8cdf21044f345d5804e0d1c1a28025146620a43c189690a8217544ae466d941a283c4f886bb10a517560ae81b10baa259c7b0896485b714bc16d891511160f1c119895685b7488c9074027903a15042a3825d0a9614bc017810717d2009c0ae882b00d220b43ad94410b8a28cc2f681f9037e0f1c4ad88e7157e0b6c07d8231239225ac16b82cf241e02b4002800300821f9431986591faa2e8433491bd10822932334c84113fd0b6e40e825d105a171416d465d903a097416dc3c71116095c4b28f2f05b506fe11b8fe121e9009e5f48107103a15042a3825d0a96255401381bf0c1219744ac866912ca1fe41e7866d04ae283c36689948cdb25440a789668cd31e845d086c10d763384520465d903a09748dd908912b2197435d89648cbb25644b2864584ae404a315d08f12a1189e4aa852f05221ffc313894f1696440a313c02f02d2259c3138159870e0e6c011801f02b2185c57683811bad189e4ac86c704ae257c3138a0b226a2652313c5870c3702fc4b1439b9b8a0e1a0dfc39b037d184e80789628bef161c05f45d58a9625621cdc02712aa2fa4083881d0a82151c12e854b0ff20e6c4b385d5121e3d844ac45d584ae48a473c439b97d21fe4344839b004e1e84083881d0a82151c12e854b0a5e40648e6829f045e224c02f8c9702ee03e47908161004607f441785c50de214344738abf1082483a1cdc0270f4225545f48107103a15042a3825d04ae152c2978609037e1fe41cd92d114aa280448789151cf20f3c44582250456143c4d2900d137d0e6e5f481bf0ff218240138107103a15042a3825d04ae152c297882b105a1d6c2e28a330bda184c30d81f303fa204c389839b078e256c47185d5161a258c8fa89588bab4224923439b905a17143d0882b28821d6c3fc8955103a097412b852f005e406462b82e919c22e8416d839b044a43d402f851f0a1a1f9460388e28737095c110896712be256431e8e5e85b7268431e8f9a837f18244b2414798a619bc3674027804e25a2060ca2f0b0e202c4ff8a530aea29141d080bf232a2ec446d8c53127e17dc40740bf87421c648ca8b231ab5009e0838967004e2d1c4b24065948215d41d090bf101d009e4aa8be9103a15042a3825d04ae152c297802f0ff218f405f826b0182051c148829f0546255c4a8822527ba0b6c44e824b12be009c35f8958804f095c4ac863d0ff221e455f90e71102222c23b83cf17e622a42ea802700c9051e3448be90a82151c2a58107017e03040b4802b12aa207412e802f10061acc36e8147037e406411788931792410a0dfc96b133226544c9899d029315d42c3908a828f18f43fc825727ba25ac48093ab12c503067f1894e817f18f43fc8689103a097412b852f005e189c322887b11021f7431588d7113a222c45988bd05221ffc1e385c5105e1e143c18025017e254c4a787f90056255412b906f1836256c4ab8185063a302c0a4814712d625444af80c100c211447018587160606fc1cd464592aa4224115819b12e118ae3fc86891102222c1e385c5105e1d6c40186b30dd609444bb46278c7a1fe43448955103a097412b862712a6050c115888110f2222c55f83c70b8a20bc3ad88030d66482a313c63d0ff21a244aa881d04ba095c14886270552422444088790fba222c55f88b3078e1714417875b1c121fe40a18b7d0d2d189e4ab863d0ff2095c4a9860f82860612034ccdd00d118266bc80688adf3a546af89b082bb05742b78a328c0f152c70b45fb8a822c4a2fac9531d5e2c548378b130a7a17d419ac6d105460cd430e8ba71e9e122c65845f592a63abc97e45f192064eaa2f3c5eb1e4d178e2328ff283d31a4c0f4868e8bbf337466d8cac894b005c25284651d9d173e29e829f1a01170e29e8b608b831ae411181190492228c44e8abf14fa30fc410848e8b7b317466d8e268b73057423e85ca8b5f025453b45a9997232fa2d3cc1725320a1432886b08b3b0fc4011878308f629922cdc5ab193108b611686448aeb259c38c896288eb1df481540d188ea03440014475a6760344002418788ea061a11dc2a50475010e92b8f710672010a2b8c2a31011) (q (ReplayFast.packedGroup 6 0x25ac30c803f0e26256c74b82b8846700bc5e3803f144612ec51841c18016057403188bf02922d844b18801100a0aac0178291025225940269222830b2104517412992aa1a2431a86ef12ae00ac094894f0fce1fec31a80a50c1d0526415800b00c622fc4a9800b00c6200436b896312ca3de44b4815d00162d8445f8801100a0aac7bc86d702920a44053831b030a049c4b541bf8c2a105c28184fb04aa1f7c085c10b099506164a7895504563e5c4578abf2276259a0a4c15d0a7d029e01787e712aa029c18d934f262a041c420897513c226ac4ef89e909761f4a053d1bb0fce029c4ba89e113ce26ac4ef8143097618d44ea40a7a3761f9c1198841145e26f44c38a4d097618d43074063814e25940df800b100a0a4440086b301ea0524053815d12aa258c0178185055a1bbc0158063252e041c74291bb12a207044d689b3137e26ec6be85f5124a256a0e0d1bb038225ec51185751fe1070631a8d3910f221ec55f889d038225dc63a8a0083830f3c7ba894e830b25444b181bf0016200407a8149014e057401781c10dd6071c2e285e9014a46ec4aa896912a6255c4ac87ef0c6a002c402829105b60f341e4887f07ee061445c88ab18050b6e31a895d0fde30a46bf884103d300fc4b541c7905e4a4c19041c18016201407a82ae837f002c402860701ea20ac0a09181004a0cec1574089a52e181c00588010dd2201414886b312aa258c01780e5011214148dd923b23ae4a5c25d814d90f624040a640e5933e26644c689a3097603920c8d23b23ae4a5c063819109760226044897c832325a40c88a4b149e44d44c141918ff221ec4808665188e49dc420897482eb287450f8a230e321b6a0a4c15d029242220aec82b10520d145194149805a1a92053c0a701eb46040a094150049031e94389a4814f254c053800b10021b644a740c18bd220a2053c16904d6002c414880514663eb41574089946228bc89a8a2c80c70cec19e80251466002c24f8e70805b0d0c553882b1a0e17bc51985ed03f206fa013c0fb00162d8445f8e590c3200ac519882906423b9c7bb873f0f31002e053802d00c6002c044804d004e151c1a4829f1acd029e005808900c60134063402d8a8e256c005802701ea022419c806324be01342a5802d0a82151c12b852f005e25ac05380c081eb00bc29785410a8e152c016800b24be0224026806301e9051e949834d16ca1e4c35840f584ae255c4ad896b10820302031c00b0112013492f802d004e152c2a38541201e1b2c3238b0d053e0aa40a392930aca0c3c031928d019a2d4431640898016009c0448349069628cc28b4089805a422404489631d2e20742a0854704ba095c2a5852f005e254c4ae895f12b6258c73380a70ffa317c4b48587005625aa063c969014f002c92f802d103a15042a3825d0a9625644b18e9712ce1b0438a8a808113002c92f802d004e15042a3854b201e191c04480a725260abc063896b0c4e25a2063c6470d961df436a8db302ea4a345dd40a78c8e1b2c19d8b4b0735022600586470d96403c01680270a9600ac5ec9293055e159418780cd00c618b4493874d10c1018e5ee84aa801715044ae802d12aa009c40e85410a8e097412b854b005e002c19c8375069228cc031802b10521d6c0448ce1054a200c25186b305d201942be8959014e44f476240a7a3ae08941288a4b149a290438a82da8113009c00583491466018c414875b00560dd40168955103a15042a3825d04ae152c5c98ba112ca25644a182e704a1019612b8a0d13e2281c9038995044a397a031c02700160d241a5802506ea0ce401685410a8e152c297802f0c160194071849f0f06299436e806312c901962368955103a097467082a51fc60224471890f00ca4b449078841149a2fcc4ff4089a476475c4aa8257120602243fc8191044a200c35980c7014e284c6ac8e76818f28444ff8a45189e268a053c90310822e6c4ee4089949e19bc526406584ae00bc471890f241e4b4416f80a713f628340448064814f2074334825d0ff2475c1e7850f018e029c5c286b71b2607a40a485dc814f290c7b08a4480c7095c4af895912b6258c4b589670b0e1adc05f400b805a2554013831b103a15042a3825d04ae152c297802f2376002c03188ab11c60f1c2e280a712a608ac07a8fd51a6641ec4b5896512b625644af85d10b0e316c31f839718bd03d64a78955045646ec40e825d1f2e0a440e3862b100643bc81f896512d225643598644814f00b4013854b0a8e00ac4148bd91cb2029c82e406380c6254a053cca902ad018e4b2802d12aa20742a0854704ba095c2a580a700c62562053c22b2376491a031c3cf005a2554115800b0a8246ec013831b103a151c12e82570a5e00bc1a786491c5a48d45198b95014e25a428786bb12be255c6ed8b0300c6245c45982dd18b6253c7ea9094814f009c0058649069e48d45198b950a8e00b471689550a9623ac459896912ae0b744a78ca9108225aa005c9630a8246ec0168955103a151c12e82570a9614bc017860b01ea00ac4b28635001623640e080a7135e26cc4df83a11d79029e305852f0a82151c2a5802d12aa03d44b2800b0c6a46ec40e825d04ae08ac053815d03210706a1189ac801700ac3d0881d04ba00bc46688e3121e0f1c2e28b9512ce25648dd83c70c6a095c1e786b70a1e) (ReplayFast.packedGroup 6 0x2c40086e5129e257400e800b10021b8c4ac801d001602140138955152e023a013c3cf004e259c00e800b10021acc042802f23f201a4119806312a22c344b5406392ce0f3c8fc802f001600740428b0f10021acc371806900c61d743fc8243029e07a4032406380160074042802f145e29644de8b0d00c608944d14069879e01a442089a3117e26f2034c2250fd606143fc84bb18a225a2031c00b10021acc01f80f504ae1d6c72f4061801600745878964804f002c00e8b0f1286259200ec00b00c600740138b6100c201343c9879114660c844164061804e002c40282ab0522200445f8b61003a02640318963005e1bbc3c287830f6228cc012862f019a01a44a9812912c9009e00e80630016009c3be87930f221824519802500420c4a013c06300162004013882d03fe01843c187b124d5018600588051002007403186ef055a0c840108360804f002c4028801003a026403185ef1466209c3c7878503fa07e437782a5055a01d403c808912a2002c4028801003a1bbc15291d70d660264031875b12c6030401389551cce018405340c180162014400801d0dde060c15291d70d660264031875b12c600fc91d80a7072a13ec3ef87e30215029e3f791bb0cc63b2c4808afb014d022601784b1178e13f427d90c723420e3a03cc01d00c628cc3c280990bde002c40288010dde0a9403a91bb03060ab43c791d703f207cc0fe882705221acc3ad89630afa01e491d874f252e25ac04490e303ba0b64407893f120a22844888663241a0e54053887f1cd6092a053c22314da26b45c289b081133a744208aac80f3018c3c781f90f0a007404c8963005e202c01f85b3124e08cc013895505fa2b341678041800a2a62013c95b04ae46ec8eb82b1211225a443c8ab512b22fdc4b3401d803a254403c89550016201414888010d66181c0208063004e28cc3c7879323ae1e142f685ef01321d6c4b1802f117e3f248dd80a70466057401f86191b1a095c38980e90112205c49385b1089203047ec87c10fc21f8c11083f71d9622ac1ca92e928a20e4c4b283c518a10226776829d161501e600588050082018c0138a3303f21e4c41385ed0bde0264017808900f23f2411882cf05ae3f4c17c9167000a128431880c187e63b8a044c01d0082018c0138a3303f207f44138951001620144008231059e0bdc12d82f921c606fc767401d8016201414888010d66181c031802714661e3c3c991d701321d6c4b1802f003a046404484b10fb62f1c486890f018200b409d924c818300bc04c8089178e090c00588050522200435986070082018c0138a330f1e1e4c3c2896312aa05242d682e8811300740208063004e28cc3c2878f0132258c04489df143e2884060805712a902264b1801d0232002c40086b30082018c0138a330f1e1e4c8eb87850eb600bc0448a2b145e27843fc8baf0406255414b802d1365022600e808911e2090c00588050522200435986070082018c0138a330f1e1e4c3c281df0b8a258c01780c112aa08944b480c705d215f4493855b0ab206f403e808101ca1fe40358a4a81cb318c4b340c1848601e600588050c0e010401682ae80c31c4c669923a803b022448e88f112c61fbc121800b10021acc303804100c6009c519878f0f26475c3c281df0b8a02643ad802f130625d44bd897d130a261c3fc84bb10823f5c5718715131210b4217842b01820ac4016803f12e2088c43c88811c32088c25d82430226046c0cf9183113221bc428801d009601e4030887081832554174857d033902264b187ef0486002c402829110021acc3038063004e28cc3c7879323ae1e1404c802f018204644c1897b12fa1fe425d808910fe00b407840c1914224143f786650e2648ec66988151d1a2552044c90515ae21fa020c00b06fe2d84031802714661e3c3c991d703fa1e1441380990eb6258c017880116261acc8dd80411016068c01f82331656095c43c8abf249a03940a68713102a0c1c15d40418132018c0138a330f26002c58991bb100a0a4440086b306fe2d843c781f903e607f43c288270bde1d6c4b1802f103a48ec3a780411656022406089968083003c8eb80410fc6088454c927502ea005c07393ce82eb4a5c002902304da0b4c25083a705b20db4318841f09fe15f41e2825d10f221ec55f8939101e1e7a020c2cf05ae0bcc00280030082303a09dc13b097630fc51540c19362287c5108a1d144625ec89a832a804f018c005802721de20147bc8da9105a48f424d905c804f018c41681ff001620147bc8da90c0e0304013817506ea0aba0bac00b20ba510420a40c1801620b40ba8acb068e03020bac00b100a0a4440086b30c0e36a47bc8063105a02643ad8963005e25540ba8375014e05764f689bf149e262431a815c82eb255482e8149117e4a4a0aec9d705b905260ba80c78322089406340c1893636da04cc00b0bd20264060802107ba126c29281ed1b6d030604c85e91686030459a882d03da2b2c663853e818302645a186d70016018c06081490e8a00920a4d44101ae041a04cc00b00c62d0c06085e901321e4c3c88ef5268e009204cc00b00c62d0c06088050bd21bbc155806f013103062f487850f061ec4012862f019a341a031c0c100c6002c45f895300c6002c5b0895712ba018c0e0815d12aa002c0a48963100200bc11586b30ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff41118eeb1f4505763ad8057025a046e346882910560d2406d8803004a09f424386ae81bf04b45a58057025a041c70980df023625b4323875b0d5636cc154814d251a121c5ea414d8d0603e46eb4147890e20a208dc0571005037e08d89691c26015c4b68961160a2c5406f904682372ec40838e1300ae280c0178b05162a046a06fc10712d2037c4ae40279c26009a098c4c50a7a32642f184fe820f04b470980570eb625b44008829105605045b58cc481ff2c147c540579c2604b436b89590eb625b441480ff197e3eb44ab814d0eb625b4415882901fe32fc7d6806d00ae05040838131028e1f846ba8a6703f61b2c96580470db21b5c005895f02ba011455887ff02c625a44b189670e2a253c4b0823512b505760a6875b12da20ac41480ff197e3eb403680570282041c09881470ca21f840fd86cb259635d436c86d7008e1acc0ae8c01253a25a40a5895b001633944b189670e2a34ea0aec14d0eb625b4415882901fe32fc02b8107026235d453381fb0d964b2c36b86b30ffe058c005875b105232fc7d6922b096a25a40058ce5108a1e8c4b18a7117e904c61f3851d0d364642083c14d0eb625b441480ff197e3eb403686d90d96015c083853d126d041e005804703dd03fe36b86cb0db2015c0a6875b12da20ac0a088290016011c359860101fe046c0838968823727fc4fa89fd12ee27e44f98e1d135a264c25d811a8253289c4bf8a39146a26d44cd84bb0e2a046e31b87fd06b9041e0a6896d0eb620ac0a0882900ae1b64365800b0c02257407f896101bf259c4b1894f00161d6c0a088290c02011c06f902b25a5037e3158761092214d4236875b105217144aa8e5921120d644a887ef023221f448089091216229c46288fd04920b6417188170afa18444af80df097602042ad407f95520a7403f40ff8046002c07d8d8d07f239646bd8817102a0804154807f83aa016202bc96d0eb605340a09415105232fc2e280470d66015c670860d0db20a948eb88050a5e01fc08381390252046c4b2875d145a03fc50f412993fe293451780ff1441041e1178c1d0abe147c038865918fd01fe03f875b10560d0c4149415197e25542e280471f3208943f7812914a629345178a2123be12ec3fc8b9080af1d6c41583390016015c09686890d9637a47958a4480ff2904521875d1489015e0a6875b10560d0c4aa8829282a32fc19c81410016196c08386d700ae0a7c45f8d8d0a9201fc8218131202a01c458040579f32015c9618a5280af25a43ae898300ae279a083c65b10520504a0a8025090e20ac1a18955197e0ce418d85c5008e1bbc60b815d0996041c174857d12ce05d44ff897713b6015c4c9417592ce253c32d81750e2a44f451789eb1442510c49e8225097622846e641758c6e05d44f58beb134505d64ab805712a1057600580470a9a22fc0f7407b845e2d5c03d83371e3505360a68966829f20fc4198a390016295a0a6c96b0c4a052600593528277151c5b0412d92d204a67fd8964823727ec3ae89fc81ff12ec07f41138112042e33884fe820f153c9ad40f5846e1dc42638c851ca24aec93c84330af23bfc0129159190503ce241871081e3150426790a90a5217ac42340e98d9636b2073c23b030d03963af8fd680f70c1403d8260818f3924693409984ca026413440c18b8e173453140a7876e1b8c2a48427084611ec25640998fc234fc7d4407995520c2c03c40898c9a146a03cc5b715522d34096807904ce1f847d483b10d0901e6554812d0b6e2d3427c86851f7e146a036c82910560d1465f40699582123a030c4c525910106262854100c242a429485eb00d201040e1859a80d3131403090a90bd6002c2fd80690a823f0473f90c70c62468428840618a82377c262800b00ca01842fd85e7218e01a47888fc080d316b48e74065898a150474940619bbe0184262806907023a445c080170d360192034c5411bbe01842628d011a821a6c1f38065a08a00d43f2406381e63232030c4c50a82377c4028533117e0aac2d586ef00821a6c67e4041898a150485485290bd600b60e18847077a13fa013c00b12d9007605b82d28017009c0058805005e436c0328a3300c60d1481581f9003a039c1b682cf00820b4a00ec02700ca28cc031902b03e61d6c1a2800b003a2c4c58785e923762d8404288010dca25a45ec8e2d12d61acc017837705b201844b3871700d200b43e7880f127e24442f940698016009c0328a3300c640ac0f993cf23420d141bb82f305e200745ec8e2d161e17a458988010dc602142e2896b16c200bc2be806912b6161c50b89f51afe1972034c00b004e2d8400e849d208a140a032ce2d001600744028b0f010a20a4416905d06ce2b42031c00b003a009c5898b611c5a2f6440288010dca1b8c3598b0f010a17a4519896b12d20cec415875b12ca42244aa8359052200bc4b3895105ca1fac0168063142e25ec926858b0b1215bc48784c1098650fa031c63d1a7209444bb8d5f1ba100b68dd863d0e2e25443f5880f127e244443f8d392499009e00e800b10021b8c04280270362041c1ba834f0c924a4c91a8a330641009e00e800b10021b8c5878085004e17a40168063038e51041b240638bd2007400588010dc62014042829f00da179c85482b508f636da016c00b005a43a2013c00b003a2c3c4b28957003a) (q (ReplayFast.packedGroup 6 0x6bc0058029052e019444f890305ca1fac4058225048615f40218d6b03262f6c6a386370292102c16d8581097628ec1fb88c30ff22d2c51b414980ca0a5c0d7800b1a8e00a444f81490bea41bc135821715fe31d40e6858112f905260a481ae832714f464c826d1009010e2be81af001600a403288b70576010c2059139172a1ddc687882b0636036c22881930cea3f0430084830e221f7c32a865700a21402021c2bb035e15f4005802900ca22dc44f82e50fd6089412182b121de38ac02191390eee41bc4158f4f229e0c6c35182170c0211447c7824b0906064c0228e6f0e21010e40581af00160a5c7158bdb00ca227c3f5822524360b6c2c084bb0086043e0d38635021d010e00582b11696010c4bf821718e90aee2be81af001600a414b8065116e1fac40582250576486c2058e2b17b60ad43c381a70c6a1fe41fb84bb05b7289c41f8a2e856b0ad441442bb801644e45ca877710560c6c06d845103261c3408884831f821762014c02912da0a5c03288b712760b943f5880b001633ac40787130aea0aec5ca877710560c6c06d845103261c2c386865509060094222845722dd0aee468921a856b20ac18d80db08a218040c984830e190a5e01781af805225b2032c029035e01944af420b84160c3a032c02912da002c032858112c1019644f893b05ca1fac407871305b6019480786cb0569019644f82e5005225b449d87eb101e1c4c16d82bb052e019215dc6dd10060ad634082911d650a5e3eb893b05ca1fac407800b11da102c0d3863d0c8218fc4b487290e4e053c87780830b8a156a0d0d2911441019616d829712760b943f5880f0e2600a4032896d0016068444f82250486085c15a8aff021a1a0436e82bb1c5646ec1fb896909764a4216dc29712760b943f5880f005201944b6800b0342089412186330c8e192415a82bb0b7a46ec1fb84bb193a097215dc701034e1fec1fb84b50976480c29e92b314410ad6180840a852f00a44b6800b03cf34cc93741a1805225b40f381a084f70ec42748e6483cf002c9a841e3905618743c68cb08343052471e89688293002c937410f8ff20fda085c7df02150196014896d10021b740a44029a33e068490888370052019405089e480cb48440d0856d106e00a44f387f30a8e227c17287eb044a18d41fb806512ea31d414a8883135501962a382430dd63f8c6ef909513be092c25d80451d1e2782014d211034215b42a388b7113e0b943f5822504863abc444922d042e2bfc125810d008a3a3c4a78c75014228a40328d4518720c9401484508143151c04240659bb637745208b33149500a644f87eb1d5e151c4448217049600a4050810f008a04342b6922d12760454427844d0b12225c40787130e3e3a840f181e704de22b44a588250aaa0fdc3198dbf0a8e3a3c757874116863334032802c842f090c315894e839b043408c821712fd0686908895b24ca0684006889f11b2240c3f5822504860ad480781cd106609ec404852f0a961504733896912b225743a184b30fea308c4a7839f09c60fdc2ca86c51bfa0124787427b8da225a20e6d2650342003444f82b50c25068693281cd103a24ec46c82e50fd6202c14b8ceb0fe2203c41a87b523a212d4368827b0cb606842ba87f51be228641f0831484f728d4323827a852f073444f8297056b0a4415682a315fe043415a89630d96191c5dd8f7715d6001c5ac42b598ea253a14bc1cd106609f65ff8968839b257c0e6895b106e12d4419824f1d8218cc4b4827b896a161c4b1893b05ca1fac4078713113e236436e867f0d020e5408684dd192a14bc1488808849f20743f989692482290471e89e6839b07344b241a18e321cac39688b7113e0b941128ec11d8618e432f8083034238c473441cd906e207417287eb044a20cc3f9863507ee2f1c2078de5140e28bc12781cd111215043f8424f913e240c08c86b909b6093a136c29119f1085e44486eb055a085c2a48ce284cf1154229880e84cb0ea412dd02309fd0956551844b1bf215e2128c3d508de11cc2ac423b8466445c6f04233a7f6204a104caa3017602dc769844325a9080e2cc80950bca2f9a100c0070cae06420fdd2210fd647620f7c1d71d9107b65ba85d3106628c20f4c6e3069e1924340867f125a0ed41d5819083bf1dfc4b041dd9b7607aa0e3c6e31675062632481890e6e323c33f8691076a0eac0118f830321062e36b84c50315070e1d883fc838314f45b185c31a0100b6262853d227e14a406c802c837f0da448741b181a6000a0cfc231199606d454a8f0883231c2c3878485088906160c289691076255a0c3c8730019061625386e90a96003c6f98427070212940c283c10ada377c6c141858a9602120bdc27b146d05d6206924c825b003c053411b85520c141b9837b019a3e0407540a581f60aba013c0270149041e1a38466814b25844b4883f00af04b402b875b02361d6c02b812d020e02944b581750d1a20a4400882b0a92036c40186010046121c1059105041211f4329815f169605ec72c84211eba3ba41e04175814a04b470980570eb6191c6d983df01be25b20aece6111c6236461140df90520c3c41540a58eb6015c096810701be1a340ae924f005e20a4415831b01b61804243820b1cb21abc6d9863301f604e40528174830712ec4ae4175836e25744ab895312a2) (ReplayFast.packedGroup 6 0x8221c7c5ad0a8e33cc63590ff102506f678b8604825b21640158dbb0259015602a8080828b06f41d885ce8103002c4b04055810600ac12b8bd70eae020400580551dca009c07c896512b205144ae407d801613440158e4a80ab03e44b280f90102095c3ab808310262aa40eb805500fa14f41c78d1d234a1a121c7c25702d62cfc29e875701f210a42918daf1e7a06f626285cf243e14820b5c51515dd01f603e808100562b5203ec0f908520e3c005808104ae1d5c5eb816b12aa020c16c857d12ce2aa40de802b004e01543e787cd0a0a134418d814513ea264c4ed85c71b9a244403e855b11764aa20a2c50501321f343e583cf0a6a31e40ad88450181020e12b8815075e205a040c25704122d342db8bb480fb10ac21780990f961f24040808300fa01ac3b68144876b006467f43ab8f9a1f2c6e0439380b613ba129c0b7204503e607c86cb036e03e412b82530d96151c1c9837d074f44dc1cfc11b112a0754554439381f21b2c368839306f90e5e94e84fc84a7201407c86d10552094c1c9c257007e28fa129c0f90d960df207cc25301f20df6967896a84a70df412b8647100209543f28fa907621a0c129900e84ab095c2748254825704ac12b40238046007c30b437d81f20c3a13cca590fd6268a10ec9a30fde0cf20b2c9810fde25ba0adc37d1441054e01187e52072054a08fca350fde266a07cc0f9023e2c140db41558fde279207cc25701f20554279880082ab095c07c83b90c8e10645da811f84ae33cc05140f98852015432382570cfe2e1c341874b15523f040aa80f90a0207bc40b40f98c8e1f8c26584c9023e03e46da89330cf60aba0aac05504ae33cc015815502b60a640964155962a095c3238b87155201540158e5b1cca487c0088daf1bae05941f282a502aa0872103c2570d0219fc09283b125b5015602a825682cb095c2658bcb0da6399204cc1650132095c13c805580f20154103438f84ae131c2d1804710da15e45c68be30b1909e604c816504f20dd412b86b319e600ac483437b8c02009494f882c86eb34cc4ab427984ae0264359802b02ca09e43ab8ddf10022e843238387029a0ee42798b29102d09e612b80990d6633cc0158165001e029c5d0900f0056191c12b8cf3001e029c157815b100214f41c382790fc905960db816501310dce1b986c3179d0dce4c386b91499059612b802b12c605942a4825f92b21b044b441658d6600ac58e8aae813325ac04c92ce82b7132c262815b0495026612b825f061e02641558165021e124a12fc96b0fd61acc12f830d960a254212fc257061a151c2a4896b0fd6102c1b98843133625fc364825e86e7276c4c889750d7e1b244f3425f84be27da1b6c9f30d7e2872186c6b31001097e35f8a3681131fac044895082571524044409982563f2c15588df09ee0262044c257076e095427f80891731095612b87df09960494341405584ae01e45a6830d00a9082612b8095902620542da8b2880ab2d3412b824d00aa0252103c257276a0ee412b824d00f21404044868504be206a04ac0950cfa1402101d27904a902568908055040d024e04a8047005e024c1ba40958412131c1f184430caa21b488081ad25e2076c78b40938412001c1018095005e0cc42d7837b06da2f9c9ce85a30b420bc47ef81cf0392024c1b985490ffe25148e9436d86f60cc42d78209000e0254263838f04aa14041b6801520450e3e0678331012a44042d08fdf03923ac21bdc33104120254263844310da3f4488081ad1fbd082604a820917ce168c9ce802f15323b6419883758406354a104c3751532131c06d80d91136082443643759532025401084c71892036c16b938f08cd082604a82d11db210ec460820900350db6003801f098e44040dc886d0a023c5c21b8a9b016e447c18c4369898e0ec41fe919a86cb0d944b443678056202c526863506790d963b190a486c3372c3728156869b16d45548b290e9a2052032c06514390d2e57d8a7d0a4d0d2646b88e1078d0cf6522802b148d0c8669c83cf129e250c8934315986a40720f6cb750ba607b45174313930e20cc4c440c193c603044ef430fa6be25aa185ce8108b6080210cc7c322de0862180c28b0a720a1a17bc0d518590ba64d989b7136a25c411a89ac85cf200c40285430ddd0b8e38884830bf10b7e0178dee85bb034429442db860a086c70f82bb86f6075410d42b5905620a491a8cbe852f0bbc1188f07191232fa0c3c00d0a8e061a0bdc17b1335051e36c80df8c9e1e1c354814701bd09b60058f07105a20a420583470f061762125c7df1c5d081e03c850107720ec47769198839b08dc88a41af845e0c148fe41a1875213ea0c9c30524b1052668c80d0821f1b9421240658c6a286a021c7bd0f7e1aac354849f094e081c814815e805322dc49d82e50fd6019414b81af0016010c40787130aea052441f8843032600a408782da8327002c52289e50eee38ac15a410f80ca24ec17287eb0086203c2ba8713035e002c45b82250052102c71581a1056a12ec3c3810e8053010c49d8149108606bc03282e50fd6203c2ba8713001600a445b8777056a38ac29e92571bbe353c26289ab13ce1bac1b48974829306bc032893b05ca1fac021880f0aea1c4c0058029116e28d43908a3b0eee0ad429e92571bbe353c2628a370dd626d41b4897e8087))) (q (ReplayFast.packedGroup 6 0x88c648416d80563ddc2a581870016200437186ed100a0a44920812716c239f414d80270d6607844c289bb148626841a5814302320bac44787a902d907862a588010dda049c0f0894e81cb246443d855301c907860158f770a96061c00588010dc61bb4402829124822d8473e829b03c22bcc03489b683c300ac7bb854b030e002c40086e30dda2014148924116c239f414d802723ae1acc4af83f512da1c5418a898d10fa0464480890b16322bec48c88c510be20945b881e101ca125c2e985d710aa154c2a8842f1192094218ac02b1eee152c0c3800b10021b8c3768805052249045b08e7d0536009c359896d00d2050c8448315087a1714311429b937229044c18a4d133e292c11181190fde21f4631890b09620a6c4538ab90c85049e0058f770a96201414888010dda1acc4b6802b055e03ec093895506b60d8438d835b06c2490441d8a5328a6261c60289bc86c327a44f589ab13ce25d4115806886a718d461d433b8c6a050c745822307ee134a0e0c53d0382041c400431d9a1e06b493c870d0866110401243118a923c120dfc635037e30fa141c28319e50c3e5ad81dc860300bc32787870d561aa41ef83db0bf20bde0fa8c1082fb0bdc0be90ee85ef0ce40058c4a856f2cfc6ef82ad0ddd0a5e3c98ddf197e1a7c89f427b803e0d1c18142419672191c365824084f30e84592866682b7056c51d4255815a034211cca370426287210ec97f042625ea10aca39143e084e2e685c709aa25b2105c96104164bcc4b6420b92ba00bc1e5420993ee10d451b41a990960fb42448708813b16d455485a3153602740d442078fbe13f20fdc81517de328a0f9c2a900162cdc783829705ee40aa0f1cc7516364eaa038c29f009a01c482141ab8c6a1f9c14a85c0833b006410a81ad04024a020a4c2a316aa0cb40a49174831b00ac154830505b638ec05a8ca280ab3f0402a8c9882ff0d0c193914d01b20354406417d9c564184005833903c50516365864704161b2c58a8b05161e191c6998fad19a205141cd815f2072053427491c682ef002c0158339174e2c4c4158c4b197e14640fe8e06828b191c36583870d5a32fc5ea412597ae0d8208dc4951531044e1188f28821f31846ab4101a4b600ac52640f98c8e33b43404099a46e310a047c0cb051101ee015829f035e046c0bf807a811314d44ac4083864a01a202acd051a39004602a896b00224b3a038c547117d0046008895300aa03e42148257011e193490f8239098a02241a78e8103561c24988870f191e04045998685077213c4276801b0132042c151831101060a3c7b78f0100e1020e8e08082821708e41804099853e33ba044c257011e487c262808900aa03e404c896b02160494087829f19de13ac402410f84ae09e40898eaf26e1042e12b82a5021e042a092c6dd011e0154187829f024a3c7a089c7eb2509023e0478055053e0c3a047c25701f202240a280550132023c3728d31021e042c324834f04f619fa085c2571a62151c0858fe303f5042e12b8d310a8e14bc0178fe3004e4d7c5278a011446104c1d5408f84ae03e4044814509960154214810b0a8e023c3258daf076231fc1f88dd70912121c36e882903f5023e12b84cb1cca023c33991cc8217095c265880702ee24ac73293571fb6044c597810a82ef095c32583b118fe3a0a0a2c4cb0a7a051469881770c960ec463f8d0082ef24ac94c8fda811301544b587e70112258a0aad29d1e42432a044c2570a921b8c044412b876e108c213847b1ffe3bc45cc40118022023e9af8154802305dc00886e3025500460bb808f04d603e4008410788ca3a440164011802206344a7408f80aa023c083896b0fce1fac4ab8cc112a1055602a896a820f01544b5808f04ae1fac4ab895102764d4a047c055011e01541be82570dba377c07c805506b20c3c36e812b04ae02840aa809902fa192c326908306b205a40ce8cdd03e61e0c08385d883e720a4254847d14c906761358d4b06b205a43e787cb12aa396418e85d91f2e007c45784a9157e1d6c61f896482fb03e402a816906b20c3c36e812b04ae02842148213010a167412a8daf232105560b4842902aa05dc324834f0dba2ccc3878207125905de02a837c82d708c45728fd314fd05561ac805501c5030611881b50a11015612b80550a2605f2041cc6d06a501a6034913a80ab05ac07c808302aa01f402a838f09a20c6c023802b004e026412b81b701f6255494988bf239a14bc2a486ef033a25a412b85490a5e009c07c8c9d03e6030410481771456171c51b420993ea171c4fb4177845e1f3c3e687c9079e2e144878915116e222c287805f164e05dc8f882d9056e155c4228a2683e7259404c83ab12b106765208a1b118e0eac4fc416b80aa0e3c12b8209073e06da0aac08300aa0e3c015825702d632fc0aa820906763b945f7882b1af607cc1bb415580aa0e3c0ce811f101600ac10e8f93108a055212cd11710250676041825702d603e442c802b0b8a14f41c78047004e02643e480fb16c244dc45f89550e263b9412c88170afa067442287cb0f9229344de898713ae514a0cec2570f9a1f2c4f089ab1bc6279c4ba8c3f121e23b448d819d0ad1020e041838f807e095a0bec055036d020e4b6802b00aa202c12b817d04120e7c10e8839023d0156041805504ae0e3c01592e7230e) (q (ReplayFast.packedGroup 6 0x396414085d8809713640258edd09b2012c6e1821f028e46ec10592fd0092066c017895f12c2047407b804f23ae15d4174810f01b62552087c575096a163c3f4816f045630a41e8887b11020f3c48088d7111623a44fc89772396306471f85831251036e02492fd03e649ba027c04b25fa01240cd821f005e258426c8b950eee20ac06d85d90906045439a8d0f0e66013c0878d7103e64942027c7e10cae19540ec804f1e6205ac9494115972a11f424187771056066c384870d077e195c0e490d103e6086207bc14725fa13640258dc3041600bc4af84b512c2163c50e8a4113f60d24240404ba5fa01240cd8147005e177c4aa804b172a1ddc8328cbf10564b040f881f7023a390c389819512ca08ac26c81148097012497e85df12aa066c0a3821f005e257c4b084d9009604748eb857505d208ac07b81158ff606ba07bca41130608d44fd404b809240fc937404992a24d4c08a92fd24de34cc10f80f7042e071c4b084d925da38ac08b81e1005e257c25a858f0fd206642ef895505ca34f44a7895912ce254c02580490c7a4f741c88c5f127222741e482671c71079e14a897483c3051c4b287fb032b087c4a94115822a4d4a08bc14712c9045608a80f7028e087c97e802f12be12d44b0858f0fd206540cc8117199a0784715906f0aea25943fd82e883c34bf407b8147022a1fa44b0858f005e257c25a8195043e066408b884304a21fec4f341998bbe330a0cac02f12be18cc8eb8e2b172a1ddc2e28cbf00da0ad441581f7264e1c4c388880f08523a7a08bd2fd005e257c25a89610b1e1fa443f893f1086177c4aa82e5101e09e42ba411581ee051c10f92fd005e257c25a89610b1e26344cf899d0ff620fc4d185df199a42244c985370edd03de10f814723764bf4017895f12c213644a9896512a2088c07b811502961bb44218b4912ad04560f380f792a225740a38965043e254c26c83a52376082c97e802f12be12d44b0858f0fd2253c10b811712c6000431e896703c21534035c0851ad90006017895f096a254c4b28951129e085c08b89630286088c1e883f70fba21fc43d8c2918be238c47888d7079e47842388559097216440f0844f000204544b380f703320654035411784460f4431a8f3502320fdc43c87dd10f6317c1e9889111c6243c55a88a711ae0e8c23882290b22045a0a3c96124a20b6c15c81e905420a6410f92fd005e257c25a87e90602051c9a8896917fe11d414889552112259c4a7895312ba258c4a887fd0c6e38ca180c2db053213646e342db92c21b446b642b9853213649378b0516c20ace36b854c83d31b2c0f48b050d92102a0f4c6470d960a8414c92fd12c2136458782a7107e25a43be8d6f03d22ee2150c9611696494214cd35125fa337c4b4425f8c0645f210fc25f25fa0a642d492fd04be0a64150821f10610a863c887932132331c0128bf10d16299c7b38e630a59087e663821f07d2299c2d3852c8533136412f926f05462c4c898854c84bf0a6497e825f09b215340be926e853721d44b2417d8546200c30686e902f90a66589926e84bf258412f8b1324a1097e97e825f064e336c657425f84be4bf42058543162a2e9c3778cbf0a320a8213cce2b12ad097e9a989611c7a49420bfc17f154d039e14c80e680b70034323856700b5094642189aa83d3101c0a641e1805e07a20a3c1470601016e02d8393257a03a20e6d02b05462a9c0e68b55091641a20e9cfd9002a2c420a5cce512b2256c4b1814b12c215fc3b741af92b606964b186350571061e05880ee82db074c4b5401392d6004c005896d005620ec4b4401392d605b4009818712ae064e0d282f50291061e07d8953237206944af803f1bca03ec54b803f19f6061c005896d0fee06944af8cd30e2606bc4ac802b03261acc5d886c110060ab44f541af952e258a0c9c92512cd061e50589dd04a22652009c96b02da255c0098bd912c5020e4cb8a1f144226c44bd8a1d042e020a072cd330d9633cc0ac40138116257c73e89550056196c072813b16c22c1478982a9060a095c29786b3178e004c0c382210456064c5d289af135a4974086804504f1004e09d808b1e262f1c58286b316c214bc18282a90cb639f4015822f035e078400986ef05b6151431081d91bb1078632d89f31c16135c50241878d6614bc32d800b182a061c4f98e0b196a28120c3c00b182a1acc12b802b004e25b44aa85d312ce18dc733818681cb00fc07241878cb63b2c853832524b9039632d800b0116257c0158e7d004e25b44aa8257030e28444ca8a0f13e233d436082250c6e07841288bc70a8217ec40285db055a460c332890116320394412425183c239f450786370056284412b8c6307ee25e448782ad169620142a0866c83c3002c4b687f71b4217ec4d7418784ae002c045895f1cfa25b401584b512a2259c4b48e6704be089431b87151d961fd43fb895d030b17ec4a9416d92d6152c0938b1310021bb4005818512d904f638a887d18c6240425d84c109862bec48c8b71027a125c6c841278a96201414888010dda1b8c0058f77030e25b40159241024e2d8473e8027053605b418d843d12aa422419289bd137649744c689b712e2311c159892082db00ac7bb854b030e002c40086e30dda20141489241024e2d8473e829b0d6625b40b68a53130e26f44d18dd30286) (ReplayFast.packedGroup 6 0x8dc10f829d03f6328c37e8eda843f087c114cf3b03d1085e0a4880b0026014c10b821f83d208661198038842f0a945644205808607f60f4896a81cf1b5c073826283d3202c00981932105012e02582ce83c3408c2804039805600e20ecc6590a11074e39786490e1646a438490bb0dc1072e32b902e8393446c0578ca283833eb45b48cc883530d348c441a581920dda0d0ca67036a1b7a04ec5b70139035667888c101aa02b40014195891631b4302418581aa09ea07bc339051a036407b41158996068408a416b859e0b5c17f80d082bb08dc0fc81fd08660b3c12a828e82b308f49f6414992b60476021896a822b132c27d84fd07664c0a086c4cb072d03fe049836f153249e416b8eff2775029e0e0805480f3202c009802b014e15241db8079049a13ea07bced5174d016e02d801281db033c07640db885616142ac40bf846e024c2638e4f221603d46aa85a5063a440201dc3b907620edc262802f069e19243f281a90075026e0da8cf116620802038ca6107f9016e0058ada809b151c2cc839d098e0da404d904d24f101264ad80438092002c4b6883712ae016c024800b12da20cc08a8043032a05aa021c0db00b60124005896d1066045430584d901fe043402184b3241227cc5e28997009a01c2021c10d009203fc29780db0086016c2ba800b12da20cc08a87e9023a257c2c380bf05522c1435980f70c36256207bc05b00860124005896d1066294c5ff80f6817f1fa44c9899d134225bc36280be823b1364006811d054609f208ec4d90ace2554006800b182a254402689ff148a2ec452983bb1379043602480db0086016c2ba800b12da045426c87e9265e25743fa810d0b0e257c2b3811d12a9043626c80db009203fc02d8115265e2574005896d106625a429780430aea202c3f48159127e203c17289550ace257c2e9810d0446091412389531aba0a8c58a88d711ba2ffc35988e1156a259457a9420821b1364024800b0fd2010c02d8575022a036c07f932f02b224fc40782e512aa159c4af896d12ba1fd441989690a5e04341518b1517fe1acc0d28964821b25742ba89630ba61fd43f48781021a317c8aa83fb12b104764b1822509b21e0443d8901129e0464733866a81ff036c021805b0aea0124005811509b22d840a4895f0b0e03fc8eb8bfd023a3b14589815c81ff0124005896d106603fa0acc15912c50526024800b12da20cc4b484d916c6003206dc049001625b441984d90a82036c00680ff96c625a206dc0491e2625444af8587096a012408a85410086016c2ba800b12da20cc3f480db01fe25a4368857126c606144b18953044621ec48088d70291061602d8043039505764b1810d896a254c111835d197625da07fc2ad1e85036e789816b001625b408e89650fe60694111818480b70124005896d1066016c2a0808512d1016e024800b12da20dc4ab865b00860124005896d106e20cc08a84d90fd234cc06d800d049e257c639805b010a40fc71e852f01fe265c50e897b143e26c4a08863d06da30f207fcc730fd2174c1e388e311ce2afc4ac896712ca0f3c3cb8e790d7e46e44b8405b89b200346398049001604549bc938900b5036e08a80490d96036c072405b8092002c4b688330086294c08a84d9001a4dfc5d091df099a257a021c049001625b44198043021a016c81f896880b7045402481c92712010c32d800b12da20cc41b80ff049e136402d895f0b0e1fa44058f8b13b64cf44f385070ba60f3c1ca815c839304340218049001625b42a08f13035f02147c5410d80860124005896d106637ac021834f09b204543248049001625b441b867f0d024af41ba8e5481ff04540218049001625b441b86cb01b603944ab40db8092002c4b6804d01fd010e024800b12da20cc06d804301ee01344b440f792c606bc58281150dde2564038c4d9001a257c2c380491e2631cc0058bfd16c214bc08a896d0fd20e848ca88d711ba238455a80f7212201c44bd40f7801625b450e87c7078d01c61d08049160a1acc5b0852f1e260aa4005896d0fd2424431a876f1c8232d408682ef00e23a52021c9510092002c4b6811501b61fa44198969008625943f9883712c6256431a84d9001a257c25a83a112ae253c08c8e41120221ec11082250446255407b895280872ffc024800b12da20cc4b481af0546193c06d81150092136440587750da23a8c75a86a905ee010c4258adc80871dd432782a30ace010a0d7c0490333002c57e40db8092002c4b680db1696499206dc049001625b441b80db055a255a06dc1950092002c4b68837022a202c06d87430dd6276c4f289e7101242442a0933c832b0124005896d1066045440582ab0336314c40289ff148a4dfc2a0909127c905be134826103a63ea20b5c74312d1056648288db0293253c08c87e909b2256473386c51bfa139457b83990e5a1cac31d8a8280871b445b1854102922ffc35486ab00863bdc0ac80070712057c00f8d2f20820f0c30f857682b3150471283eb22b622d4102836b06e23a9c31641498c9e1dd47518df11576388c8498adc828f039454441178c8e1b2c0ac40e58c8e1b2c5a18b1501c90456024800b12da3de48cf410f80160e3207bc2a3065a0524144828705e60344460843302c1036e405804900164da2025c1b105a901269a9804900961ba4582926e809f)))) (q (q (ReplayFast.packedGroup 6 0xb8c3ca8b950476061201bc31b003e254c01c8037011a393c32b81b51e12131406b815d04023a040e592350dbe006422c84570eb645b401293f115960334598896d182a02fc0158d8b12d23d5c3ce882501d2252c456896102a204dc09c8159044640ec0f3826e82b321144c841519c9e13140038ae102a21b641f5818f02b215240c0415d8072023478480d7036a195c54e896b02ba0ccc179911f06c625b454a8d0f08c645b43168193906a165a0aec08d1e122a740da8657000e00dc01c90b902ba354c565878d05c62e540c2c34f042105760468f09153a00dc85c80a9166200e406b81b50cae001c00f800b0f2a11142fc8401013a08fc05f8c6d1b5612aa06bc1b5053a0c2a046c23b01ae35541638655011a0574388870f047e038a0aec0d7011a132c01b8383087e2b2c74185471aa5035e04684cb006e00e454c92c901ae1c1c16a815d047625ac0c28b31088a120c136415d847614f454c84cb2592035c38382d5011a00dc01c818516620d1465f884b0a49035e06b823b068e0d14012815d09964b2454c808d006e007c036882908fa065416a81ad0dfa06840c984f5033d0686265807525aa014400d846b09ee067e13f80e2832b035c11d834702ba2a6404684cb006e007c15e870d217201440c9c07525a9035e0ae84cb25922a64046801f0f2a06148d18aa90326009406b90cf00a229e470882bd0e19064e0fb9317153a1c320c2c08d257105860cc896a82bb132c964864f011a00dc00f809d068e31b40158d5301eb151c13f408d9b4e0ccc4b5896d01ea02341af88050263151c90840f5866625b46d3896b27e2355432a843f058e1c448b6877908fe20d42cb85471ce1023600f83330072369c19893f109962a641fe92c905aa193c0d686fd0e0e1c0c04692d500ea04c4068d13926d1031e2658075018b14f43b3408d80a24a8c00d803d08fa121c04690e309ea030622e85fe811b11ac27b845d24aa17fa01ecaef26d244e424c8724806f08c46aa803d05de49b4784803726b100f601c80fb003e00f43ef84cb01823c247e982f9033e45b404e80cd068e02341858e8108ae354c05fc5470c51023668780e2807b08c46aa801f1c9e4e0c046935925aa035c01e809d017e06b415e8a7e817f0bb438690f31fa502765458f44807b1c1c1768fd308b611642804039803e00bc26380931c9e00f41aa803903ee0bb47e9843b1fa100f626393f1154a11042d091010af6447c0d6916d05aa1f844974039898e08ec4b5802f003e1e5401e8be70af2110c964864f0332024c00f860100aa14f401c403d805e08ec06240399c2e083200fc237003e00e401784c7007a355407a856b0b4602fc9b4403d8072011c11b801f007a0a8c14f809d018e35840f2409d807a0a7c01c80470546007c0178093067e00940688e4901390346023802f1dfe03162cc8d52813b35846a9403d803e089c00f8039046e131c3f2803d0a8e0e7446a8806807b00e4023896b005e007c1358d530bea474201cc03d02ba0d0c04e8561003e08ec01c409d82ba0d0c00f8237018a0274068882b154e2aa411d848b030a0bf433b802481a3007c04e84cb018a05741a181cd001608dc1da81930176062c80c889301a20b5c0fa816115560c0a0c9c343046e3b345b780af01a20a3c0fa8161155606e204ec0c5003e08dc04e803c831702ec18c409ba172026a062c15d018a00f60ae803d039a038a062c3430016007c4158aa7043208ec14b8791185a32c45f880c482bb05740fe413782b245942cf813682b3195c0ac417392d600ac1b9833d14821af44c040cb819603aa0aec173003e09ac2fa815d23a105fe5ff91d082e7202c0ae8d5282d715b40c5804082bb007c757819880bb15b4071403d86862d1c0bf401f829200ac4058013032648ac01e8235007a007c4058013046e0174102834310562a9c0c28c2c80bb159c7a6403d807a05cc0ca403d803e017440580131b8e159c01e833f02b900f610b801f0ace05ac0d0816102e608dc01e828e82d73184728403d8ace057410b805d001e068400f802b046e3dbc0b588c105a21c0c54d87e5007a147c1eb8aa718d9068602e80df03d1017602e81731ee207a2073cd15194501760b982331016004c2b3821700ba1f7c32b865501f649cc073823702d61c0c0cac82b03d1039e119823725aa02bc53c8b3d0b760afc1628acf051e1c340ae816080bb085c2b3801f046e1f94630805d0466039c0b9c34303d1039e11b828f1e92058453c81b31f2101762b3801f18c200ac02e82170dde202c009803d07160e1407381730ffe4504865841f0466008418b4173842e159c11b816b1d7e06cc0b040e78ace007c630803d0682432a02ec80b0026159c092401f803e05cc114401f80ba039c11a805d0a86039c405801301f600ac10b8567032a06846428e4f0caa111c94c84b707ba08f400f83410122203211ec80b002600948338604834300ac0d08a67036a072c8bd830b02ba08643ce41958e7e2a7409b823d0fbe299c26781b502b233c48bd8ecd050a0f74295819505c508f654e8a79046e3214727821f8caa1bf400482d480bb08a410f805c845308a411ac03903d1017607d806f190a085c40580130ace08dc5558e4f0caa4a6440a8dc905fe2b3c02e92d5057e0b141478f530e19087e07d806f190a202c009802b0ace) (q (ReplayFast.packedGroup 6 0x2408d8d410912151c2a483f1004a1e1c060402d806e0074054802d07061c147c88500805b00dc00e80a91aaa1954004870f058200b42a4803d083a2a2c3c683f1092a13cc05e80cf105900f6004801f006e00740548655005a10142a38e4f0e1e024c6aa82c1262217fc01e8819017500f627980b502360374573402d9c9e00dc00e80a90caa1c3c04980150012350427e807107522aa487180b512d600b401980398bfe037488591d0806710743bb880510021bbc15680e2805b002400f80728013007401b801f098a393c019802d001202a2016c4c50a7a350400b802c806700f42628e4f003a00dc01c801b018a00cc04e80a995323114964409d898a00e400d80c5011b355403ac231204500ce0198d550caa10e49c54039807a1314727853d006e06b401c84fb19320274028c7e115320e0c9784039806e131429e803d00a20bf40d68019003e00e476c87e115324bc4543838901e216fa01cc037098a14f401e805105e20bf40d680191c9e0b0c01c808c80a306b416782d30fc22a649788a8707120b7201ec4c50a7a007401b86f701521bec772938325920b4c01e801b14f2343c77c8e5d00a2392427f40518a7a13141d48381008214942b183b4807b00547c882fa803b00dc00f8d81099600740d6803d0fc22a64028853d00ea02a400d8d41005b0ea41d88381005902a62348e5680eb1c2453484391a82006a028c01d007a0b3454c87e1006e360404981b3035a132c00f80510e1229a421c843f003600946a08547080a20ac2ff80dd016a02c42804051807a2a6405f8381003a06cc03a802500a20b343f080371b02024c265801f018e140427d8547080a061c05440c7807a00740d98075004a0b343f080371b02024c0d6801f21c611a400d80b5080a02a605480dc817f007437f8051007a0b341608a9904621f8401b81ad003e36bc24a83a9075a006c11d8379017e13cc13f40bf817e09fa060c5ff01b902fe2a384f7017a03b4418908280eb01d4028803d153200740d680371b02132c05f8381090e14044188aa9257102fe00e86ff00a200f454c82310fc200dc6c08093003e36bc24a83a9075a02fc405837901ea20ac84140bf92d6004c015882b0bfe12ba03ac23b003a1bfc028803d153208c401b801f01c61f846b980b9016201d424a84f704fd01d6243847b106202fc8414051806e3604265801d035a024c01e87e115320b04118805100ea40ac6d380bb817625aa03acda701820eb42c98a6900ea006c27e80b510021edc1bb40c189f6350c234845b0e1101d66d383ad0b2629a400d8f7f0f6e2002028cda70a8e438c67984fb09fa408c2c98a690f6e3dfa01ec0371b02007404981b3035a132c00f8d550a122e343278707019a0b4401e8075021a13ec27e81151fe6117c951805507de0144598902b097e03048d085fe80a300dc6c085090c9e007c01e8d55003a06b403a811500aa0fbc26584fd254601445c684fb1fe6117c0668707012606cc01f882b1b4e17fc07780c1891a03740124075847625ac01b8d811aaa0334265807525aa4d64693902b017704c44b640758a8e14f401b8d81003a024c284864f003e14bc06682d105b218cc2658b8d00be01d406c80c6807b00dc06682d105b23604284864f0c66132c5c68d55003a024c0d680bb1552438c00d8465007a030496a80c509fe017c658852f018f20c4841896d12d6082c00f91bb12be00dc4a98a77252e064c83792170446031c50e8a1b035625ea063c4bb1d321432060c01d036600f401280371b02024c0d68aa9019a0b4405d801b08ca438c284864f099635549ac92a309ea349c81584bf01ba17fc0688d00807b00dc6c0801d012606b455480cd05a202ec00d90e30a121c1c32784cb1aaa007c01080c726b24a8c27a8d27205600f424380c0818f132c06392d4819b007401b8d810a12193c38384cb1aaa024c0d981ad001200cc048801b004a031406990e308ca118427f85490199034e01b8d810a12193c2658d55006600740d68009003603140d98091004a1c1c04982070a02151c2a4845f019b0fbc24680a9905617fa049c1b3035a024c8a49101004a120c77f927b059a1dc200ec0371b02007401c87e112622a6201ccd5524f20b5a00ec0371b0200e400e809d9aaa00cc16b401d807200dc1188a992046392400e4039813a00e4234845b0e1900e601b809d1f22360426580391b4e447c2df82cf1706151c54c8d0f0b2613fa04ec0371b02132c27e85010a92070c0884039806e3604265801b00724b2468981330b26140427f85470b7d00e601b801b1b02132c3f086491a1a00e4046c1610b7d00de11d80368073081c2808549022100de046801f006e0b2c1648d550072132c93c80330012034c04e80e31a1e1c3405484450d22116c28040a98f2a120c414408d806e0b2401c85090c9e18cc6aa927909962e34004933b00660b2c15f801f12a6369c9f8833324da49040469369227241bc6878111033a1c347638500811b369c4b6929712be0c6c3ad916d0ef22bbc0f68b75071a209425d8430807300dc1648d550596393c32b84c70362005c0c880391b4e023411f8184811b393c01c8333098e369c4b6896b006e06c416493f1015e02a432b8d5505962b941718479017e484201cc0370596393c26382c91aaa195c0d880170322034c00f809d0bf2) (ReplayFast.packedGroup 6 0x20cc508401b8036002c0098541035e25b200dc01b038e005400e80238056177c987401d8ace257c12b80090006007c4a980271742052407d895112ca088c3fd801d1422294c4c384b51e4900764a8822304ae352425a81968037005400bc1090291005629e8015098a0ec427f8d410c964e0c8114015898a41342628015254614f427f8a9926ae377a00ac53d098a00245778529090e1d5c1f64009802e007400487130036191c00a86cb003e36ac07483b100c2191c07c83870046057a00dc01b00121c4c0018575102a25aa00dc0090e260054001801b0aea09644b5401b80121c4c00e8017002a191c6d586cb01d21a041dc83b103de075c097911f153603e40c58c988013002436580151b56191c00e80170482131412580b302990026012801b005625ac97e84750011006e0128017002a000c00f8dab0246006c262853d1e764b9c8e9843d02c60fa49f8401b802e00546d58bb10006009400e801f12a6257c016896d0072319c4b58033107e006a019c033134500e64af8f95006600e400d403394a628845508a450066261a01cc223108a4b0c7f2897513be1ff4700402d802e00546d58bb1003a000c00f89691072006a012c01d002e0054001801f12a6002c009803f0ada25b4012895f0072191c016856d1c1e010201cc01f002a151c00e8017007236ac0a34039804a257c00180150ada002c4b6803f0026007400b801f12a605ac016c02d0d6600de3fb883326f20c4c52989a3148a00ce25d863706b900b66798014804b00542b6803f0016000c2638599073a013459c844b04061d3c2f0865107020384546401d803a005409d80fb00b9007607d896b003a07cc154817e803b03ec6a980fb0039005e5a58016804314f42628d1e803b00240714017802a005c36c88010a8e00740048d52803b038c00bc015007e028a00ac95b008625ac00980151e7631c400b805302422b2440b881305220b643898961008625ac07d856704ae000c00f895312be15fc25a895d0ffa259c00e895112c6088c31b87dd18be229c3308248803b257c2bf84b50ffa259c4a88963044618dc452887918be2ad4a008664802f00544ad804312d6004c79d81a301f6007c00b401b8252286200bc2af10060acc402401592b6010c4b580fb0056004c2b38003003e005400b8b4f05ea4fc40fd86470d960774153806f02a5005e4ad804312d600ac00992e6802b256c021896b0056004c5a592e680131b443be8c7b19ba172c2dc8a6517fe1f1424381790d5d001602480128007001400980430006256a002c00500060522002c00519ee0024841806d193e3ce441640098006159c0ef80030ace2f1c0028cf701f600ac12b801f12a648ac9738f95024a08cc40a805305b20d5c8dd810112d23f94111926713be278c4ba853102860a5408c8b2104ea134a002c00501f600ac40580030ace007c4a98713153a29e439b809f001208cc2be8053015e00543f280e705aa12c4533831b0df625a40f5902b10522b2c1ab85c508da05cc7c9925b1fca088c175897f05d625e44bd89750a620a4c7a884de802b29e411980af0e6e2a74015801f0fc6005c37d82d303fe327c00d80150042122c2449232802b1bec37c8a990006159c3ce81bd0029006e001801714f208cc0578a9d0df60b4c64f81ff0636088405a80530e7e1cdc00d878927e2420a00dc5671b162f1c4b6875b0056095c00f89532376420c3ce821b08da429c412829100ca252c8a38964802f29e4119800300a6001454e8009002e420c4158829058e03cc5654017953210f416393f1087e1c4200ac7e307ce29cc857849480131f8410f4005800a2a7453c8f09015e08ca002c0030ace06d41858812800708ec00b8037000a132c46084c719e202b4001802100ee035c06a895f0962002400e896b00360054877802d1d024114012402d9a1e474a012c96d04161d6c21486910aba140c47885491222474441a87750a0e082200dc017000a131c01b84cb01aa06d4089882d1aa5005e01b8005099623042638cf1015a000c06480d701aa09da00ac8c119e202b404d40059c9e001400b801d01222a2c885823b26d1001600b80371aaa195416680050e1e0e0c00a8f911c8d005600b8d55059a1954002870f070610e47278025046200540f0823b0b7d005600b8d55059a1954002870f070608c42a3825a800b005c6aa82c3059a00dc00a8f9108d229e4687801b12d6075401680e3000a16fc01791d0800b35840d28004805b00dc00b8d55059a00547c88074802b35541188017002a14040559022802b355411883ad0762005453c8d0f00360754016902309f900b66aa8017058600dc2a38ce706ee038a00ac01d002e0054043910b04761d6200bce4f003a00dc00f80a91aaa08c400b86fb0df20b4c0ed829d153a00b41d683b100363f7c3ac8135016e2b743bd87af0f5613f40b3841b100500b61298500802f00dc00e80a91aaa393c00b802d007213fc280823b0a8e00ca01cc3ad00a2006a019c549004a25ac0048d55003a13cc2df8439023612241f887870eea4742016c037003a02a400b808c804b024c5434017806e007405486551c9e002400f8017005a02dc05c80b105a603fc40c840503661c1401e83a9076213dc0198039004a45cc4438cf28073122c23f8628806700cc01c896a807b00dc00e80a91aaa))) (q (q (ReplayFast.packedGroup 6 0x25ac0218772801f003c4ac801b006a012c01f854916c100fe707896d0a9200fc4b5830f106a011a01fc04b2272383c4b6854900062554405808b10b204b4589801302e6257c0238953245a17244b28031107202644c340359b56006c4b68549009644e45ba8b6100064f1402589551b4e2c4c0118082803725742a4804b10021acc6d5875706fe2d84589895322721314715802712ca006c4c38a45037e268a00dc54900962c4c4a99139005e257c5b0800321120dfc3ab8dab100a0a4471589650ff6475c01384c510021acc4aa803502ca26044c2871500360e542048c8b1d9614a448084c30982017c57d891914fa09c4905849706462af200dc54900962d843ab8dab1c5613146a084ff04ca006a01ac54900962c4c4a9913916c2000c84487571b5620141488e2b12ca1fec8eb8027098a20043598c3f0286245c459827300be14ec1ec84091a8213fc00dd045006a0762007c03f12b236ac2a4804b0a0a2014156800f00360204023c04b2272152440282a300060aa48448953055a0a444aa896d008e004c093810f26fe0c4c41982e503562912023c00312aa25b4192804b147628dc4bf859700d2369c51c403f807e25640258549162500fe305804b007e003c4ac91390a92011c405808b1b4e01e45b080571b5605cc4af89530ffa000c4aa822b12d225444b3894f12c604f44b24047a272409201fc04b055a0c444ac403d8012287201dc08912b900e63fd896306a6253a01bc95f12ca1fec0a5401f900a353c2a6401580061b8c0c44011845e2ac40aa8fda801300244ae80110a7a002c00a8805056e0ab40d4897f208e261a00ac0110016005442c897512fe21144c3401581c6004629e88010dd6253a004c169001609ac0048011002a30dc00184c50a7a007c324834f0076412c6a084ff0d0a03f406186a30069007e26280150dde2d0401082af280a4d6200ac00b00062e543bb804f20ca074c41584c50a7a32fc0fb81f10222390c6a08d0e80230024715895c801305a4005826b000600244b5802b004e0044268807d06364a4c9a58b5f0c5500460b4802b1742009c0a187fb04d6000c4aa8ddf0dde06a400894531b12294a008c02b02d2377c37781a90a7a3a2c005800312aa08ac00892ad005605a46ef86ef035214f4745800312aa08ac93e8068802309ac51c8bab00d10026005896112ba14f40b4826b108601ac00480a712ad00263778800800700544ae800912ca00444b5804312b600dc01f803d002225ac3f58039003e254c1118009002a46ec001913912b20c840178b1e806f00dc4b0403f806e00444b5804b007e4742008c04b007200dc00f8953007a088c00480152376000c015804720aa068c21e802712be15f44b68d8b063625a4412894b129224444768175097615640088196807300e44ab8037009a014c4ad90550239013601b8039009a255c837803f23a5013601b803912ae0ab482a807f19ed00de0098199008600dc4ad82ad1d0d00de01e8243000600142a3803703a23a3a01bc009002600f40028cf30d66007c00a91bb0006254c4af8037143a260c25d804d23ae15d41ae8a40809b002c004803700260014679880b0dba05c201bc95f002600f40028cf30d66151c00580150006007c4a98037096212ec4bd9411037e286c36e9378806f0024009803d000a33cc35987eb001625b400f89530446090c00a91bb000601348eb8879157e00dc89c83291ba6019a01bc57512be202c01b404d80260014679880b00161b749b4403d807a012c4a88013008604ec4ad403d8072255c01e802b12d625440f992fc809700e44ab403f802a0024001804a807b00540048003007a00fc8e9804b8666312a01fc03d01f6068c910403d8072264407d80e280730d6402d80390056071201cc05b120d0096471905080371524371812a802f00ac0a44015803600ac4b58043002e00540048025141a25e450586b9003600ac4b585df12da20dc02180170012000c00f8953004a283c506897913ba1ed46e98f13121e17c44ca4025803600ac4b585df12da20dc4ab801b199a0054004801f014d006e00b801f0036009407180a5167d009600d8025001648c400940258036005c00a8009003e48ac021896b01f60abc173401b802a006c29e8541004a00b64b58043240500962b3800305ea07ea00dc017002a0024001801b1016011c07d82f520aa10f467b801303f62aa41a88bef098a0adc0e7802504ca012c0ec401b802e0054004801f12a60ac44b58043003628443b98a0d12f2282c0f9832b1329006e00a800312d6009c00b8009003e254c262801b001633cc09d896d021e1acc0b88313106606fc522401b8036474a012c4c50012007c1188a9917c214a41ec83811a01006e26280150012007c78382b70bfa006c54c8be1194a14a200dd02b1e0e32fc0fc833303e6131416b82cf1c92031488f4017802e21644b5801b20de177c57e401b802e14f400d8023855a201200dc01710b2038a00bc95b00122594021896b002603ec2b38015003e254c89989510ff6257c111814a802b005400b80250046009400d80150ace257c12b80090006007c013802d096a010c4b580fb05ea319c21e8cf702f607240e3896d24820c6c197806f0b9241344128d0912920b54110924712c900b600a895a804b005400580130a8225b40218085003b) (ReplayFast.packedGroup 6 0x47446798547128e0e7200ac00f036e00340258b4b001e0054015856d0da22ffc4b582910036037c2ba895112c2000c4aa82e512be00041fa8581129e018c4b1401b801a00ac4b5856d25f9005600a800b221e004a00ac01b12d20054006896100960a8c41c801912d9006e025895f26aa369c0019089001e00345a58015012a1c4c00d895112be060c01f89528037003c00083f51762005401989528033012c58a8339038220ac35080f6802b012c29e801512d62c4c4a9800d195625b43fb800312aa0c9400083f5001e00840228805052242245b188591762369c013808b12be0104262894f003200c441c85c9104a29144a486371c1a268a00cc99b147628d408f81191bda230a00ac00f00020fd4025800d0a7a2d8c020800312aa00547158b4b100a2ec4148894f2436006441f814f226a266a00cc9a303c6294a00ac00d001e00041fa853d16c601048e8400f809600343658b0f162a254c00787fd1939003e4a8800f00020fd4006804b01ca1b2c6ef900f05222c544a980031a66191c1c3813912aa414c6cb896d063606a40a2896b22d24d4a007c04b000625544558029035225aa006c04b001e00bc045800d12da25ac00a80190142484200cc04b001e022c017800d12d625b400d80190b32484200dc04b001e0034045802f01750066007800d098e00041fa800309fa32f427d4015802a0064007800d00020fd414193968033025c0074015841e003e007895b002a257c00083f50096000c00c801f12da00ec00d802b1b4e06a40bb802723ae254c844896912ca002435d82130756397a00dc96500320054305801f12da25ac00d802512a6257c00083f500062554004802320a1006e00a883f0c16257c00d81a6804b012c58a8fe30669008e471802912a1007e00a801f005634a200fc01f0029006e000800312aa268c510802900490066025853d16260054305801912da48b44a9895f0b9214f400083f51a02347402f801b003f20d44b5401b80062554192804b0056369c40280270522297441240198a7a141400083f500962c4c6ef8d0112a601540838009035202142b94015802a2584007804b001625b400d8a0d1d5e48b400c401b801625b43f98019001e256a00cc013001625b42a0804b00020fd40018955167e377c7578055052234044a990890b56041c1d88d1d064a4bdc02f8271106622ac01489a2802b25844a8896512be002c4b6895d00062554009802911c6000469b8d7f0002002c4b6800312aa004c01488e312be257469b852f115608940258eaf100a254c14882ad064a4cda007c04300262584021896b005625a4021896b001e0004025801309b20fd400a80190faa006c7158177006e254a00dc04312d6012c00984d900020fd48dd82a3003e05da00cc015001e012c00c801b1c56136402580430046004c64d80008037003c000853712be15fc025804312d6004c26c8257096a0fd4001817723ae422462f83a10296290200cc0150096010c4b5802b0026136400083f500061bbc58a8953211200da00ac04312d61364025800f1a66055c12b895f096a000c0bb9089032e254a007c96d1072010c0b64007808620e419e400192b2001c000895300960a8c4018b130dae150c0be4001802a012c003800f00321bb436b86e900022d7c0a44001801e001c01a801500321ba436b86ed001600b400583a504ae207412e801b12b609ac8dd802f12be25844ae857f0001006e00189550456012c2e290ef003500d60078007002a0064374804b1c56009c36b854316c21bb4359800312aa08ac017895f04ae25943fd8035096a00e201aca0b12f22654508813d141d006659d804b00062554115881d04ae0974024801912d6171440190ef055a006a00cc019103a0974025800312aa08ac024896b0056200c156803512d200fe4b3895d0ffa258c631894e806b012c0058b05009225ac40182ad074a09ac12b80df1b3a46ec4ad857d12c22574000c26b0536000200cc30d009500560258007005e20740078257000634cc37181c7162a2c1412e8953211201244b58015003600644a8401b8056002c02585c502b6087410a81c11abe08e200cc95d0016012c582881d04ba2c544a9804912d646242be88030522000c84483a504ae256c0158d33005e257c3fe8969129e259c0cb86470032238c28583c5179a1ab4081900480331ff4001895511b2227c47684bd045a138417080db1505001e00780070dc63dac0ee802b007d001e00780470c1a012c58a8035009a2ff4006896d00961ba400d880b1626004c2088d8b00a2013c00c83070612454c0298f55000e31840828e6480a7012c15182890196315a00cc80b0026012c15180191b3a206c15d8bef01d60cdc047401980b2454c00c8e1480a3202c009804b05461f843f1892b1b2a2ca46e48ca3102e02d415d404f874a00344af804b05460a1c145831b00be013c78e8c5510722862027c8e512960c7c4b2404d80960a8c8984047801e011c026896b001e0122026c96d00563ddc09f4047806a25b4023801b024e01347448366809b00346c58bc712da000c4aa8953064a08ac60a825706ca429a01ac035008f00ac7bc803f92d6010c3da4035809600d4707800d12be25b491689530a86095c00d802316c2049c0dd84b512d220e44cd897f146a046419d8a36806b150c589804a8037)) (q (ReplayFast.packedGroup 4 0x1409d802b12d6170c10582a917fe00040cd903f0006254c008810b0272139c90c400380020f3c02580050016170c1548bff17fa25b45b0852f027600ac4b5820b207e000c4aa822b06fa30a441a86351469001e4af804b001640fc00484bb000e258a004c04b000a00041fa800b0b8604ec582819b066a254c1548bff0079001e025800b05522ffc4b2802b12d61f9c025800500020fd400585c302762c140cd833512a62d84297820b05522ffc0018955001218d41e78a6e800b012c00582a912b6010c4b5802b160a0c140028d3302de19e43914005800a00041fa804b0016256c021896b16c2153401580071c560b7a003c00512b625b400680071469003600580050096256c021896b160a01ec4a9896d0fee022c4af84b500020fd4359830519ca0aa465a86350c6e003c41c804b011600ac002800b149a0034529400f8096022c002800b146e28e4006cb4b0319002e0068013001e010c005896d002a0072006c01503d6000c00b908912a600340258b4b005e0054007800107ea32ac5e3811712d2006401f89508033012c00681c11956005c5a5802f001e193c3c38f710282097c91c837a802f012c00682a31956006200ac017001f00340258015005e022c4b6896b106a003c2b68960801f012c00a808b12d600bc007800107ea) (ReplayFast.packedGroup 2 0x60004812800b000a012c09d83a680070014005804b02762582000c001005e00144b6802b12d6012c005813b24210006025800b16c200144af800109763272000c04b00160aa45ff8965009600140058b61193a001c4b6804b00162d842978b050d66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835067 : (runProg 6 (evenMask 217) (s1835067,get4 s1835067 0) p1835067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  intro h12 h60 h61 h64 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835067 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1158,Z4111,Z1158,Z1158⟩,Z1823,Z2430⟩,⟨⟨Z596,Z3410,Z596,Z596⟩,Z1356,(R u71 Z1997 71),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3775,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R Z2168 u122 122),Z2738⟩,⟨⟨Z991,Z4041,Z991,Z991⟩,(R u65 Z1670 65),Z2332,Z2839⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u64 Z3220 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1216,Z4128,Z1216,Z1216⟩,Z1848,Z2474⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2048,Z2627⟩,⟨⟨Z876,Z3823,Z876,Z876⟩,Z1541,Z2211,Z2764⟩,⟨⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2360,Z2859⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u64 Z3279 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1263,Z4147,Z1263,Z1263⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3610,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R u57 Z2081 57),Z2659⟩,⟨⟨Z905,Z3877,Z905,Z905⟩,Z1572,(R u124 Z2255 124),Z2790⟩,⟨⟨(R u6 Z1065 6),Z4076,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1744 u66 66),Z2380,Z2908⟩⟩,⟨⟨⟨Z490,Z3341,Z490,Z490⟩,(R Z1317 u122 122),(R u70 Z1946 70),Z2557⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,Z1486,Z2140,Z2686⟩,⟨⟨(R Z947 u67 67),(R (R Z4024 u12 12) u76 76),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1615,Z2304,Z2810⟩,⟨⟨(R u7 Z1120 7),Z4093,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2410,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1193,Z4115,Z1193,Z1193⟩,Z1828,Z2434⟩,⟨⟨Z610,Z3472,Z610,Z610⟩,(R Z1371 u123 123),(R u71 Z2003 71),Z2594⟩,⟨⟨(R u65 Z837 65),Z3782,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,Z2188,(R Z2747 u125 125)⟩,⟨⟨Z999,Z4046,Z999,Z999⟩,(R u65 Z1679 65),Z2337,Z2844⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2483⟩,⟨⟨(R u70 Z661 70),Z3572,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1414 124),(R Z2059 u72 72),(R Z2641 u123 123)⟩,⟨⟨Z884,Z3837,Z884,Z884⟩,Z1550,(R Z2220 u123 123),Z2768⟩,⟨⟨Z1035,Z4063,Z1035,Z1035⟩,Z1721,Z2365,(R u64 Z2874 64)⟩⟩,⟨⟨⟨Z431,Z3318,Z431,Z431⟩,⟨Z1291,Z4152,Z1291,Z1291⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R u121 Z2098 121),Z2674⟩,⟨⟨Z916,Z3882,Z916,Z916⟩,Z1578,(R u124 Z2263 124),Z2794⟩,⟨⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,Z2385,(R u57 Z2914 57)⟩⟩,⟨⟨⟨Z513,Z3373,Z513,Z513⟩,(R Z1321 u122 122),(R u70 Z1951 70),Z2565⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3722,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1492,Z2145,(R u124 Z2690 124)⟩,⟨⟨Z951,(R (R Z4028 u12 12) u76 76),Z951,Z951⟩,Z1621,Z2311,Z2817⟩,⟨⟨(R u7 Z1129 7),Z4097,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2414,(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3204,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,Z1833,Z2457⟩,⟨⟨Z618,Z3509,Z618,Z618⟩,Z1375,Z2028,Z2616⟩,⟨⟨Z849,Z3787,Z849,Z849⟩,Z1529,Z2197,(R Z2752 u125 125)⟩,⟨⟨Z1003,Z4050,Z1003,Z1003⟩,(R u65 Z1685 65),Z2342,Z2849⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3263 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1249 121),Z4138,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1874 u5 5),(R Z2487 u128 128)⟩,⟨⟨(R u70 Z670 70),Z3578,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2064,(R Z2646 u123 123)⟩,⟨⟨(R Z894 u66 66),Z3854,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1563,Z2224,Z2781⟩,⟨⟨Z1043,Z4067,Z1043,Z1043⟩,Z1727,Z2369,Z2891⟩⟩,⟨⟨⟨Z454,Z3325,Z454,Z454⟩,⟨Z1296,Z4157,Z1296,Z1296⟩,(R u6 Z1918 6),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z723 71),Z3658,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R u121 Z2106 121),(R u124 Z2678 124)⟩,⟨⟨Z928,(R (R Z4016 u12 12) u76 76),Z928,Z928⟩,Z1583,Z2278,Z2801⟩,⟨⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2393,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z3380,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1345,(R u7 Z1974 7),Z2570⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,Z2152,Z2700⟩,⟨⟨Z975,Z4033,Z975,Z975⟩,Z1630,Z2320,Z2823⟩,⟨⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1797 u67 67),Z2419,(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z3209 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1210 u72 72),Z4124,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1839,Z2466⟩,⟨⟨(R Z627 u69 69),Z3524,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,Z2040,Z2621⟩,⟨⟨Z860,Z3801,Z860,Z860⟩,Z1533,Z2203,Z2758⟩,⟨⟨Z1017,Z4054,Z1017,Z1017⟩,Z1696,Z2356,Z2855⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u64 Z3272 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1257 121),Z4142,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3593,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R u57 Z2074 57),Z2651⟩,⟨⟨Z898,Z3873,Z898,Z898⟩,Z1567,Z2250,Z2785⟩,⟨⟨(R Z1053 u69 69),Z4071,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2376,Z2901⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3333,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1301,Z4163,Z1301,Z1301⟩,(R u70 Z1938 70),Z2537⟩,⟨⟨(R u71 Z730 71),Z3708,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2117,(R u124 Z2682 124)⟩,⟨⟨Z937,(R (R Z4020 u12 12) u76 76),Z937,Z937⟩,Z1587,(R Z2297 u61 61),Z2805⟩,⟨⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,Z2399,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z584,Z3386,Z584,Z584⟩,Z1350,(R u71 Z1988 71),Z2580⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2161,Z2729⟩,⟨⟨Z982,Z4037,Z982,Z982⟩,(R Z1638 u128 128),(R Z2327 u125 125),Z2835⟩,⟨⟨(R u71 Z1152 71),Z4106,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1801,Z2424,(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,Z4112,Z1181,Z1181⟩,Z1824,Z2431⟩,⟨⟨Z599,Z3412,Z599,Z599⟩,Z1360,(R u71 Z1999 71),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3776,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,(R Z2169 u122 122),Z2739⟩,⟨⟨Z992,Z4042,Z992,Z992⟩,(R u65 Z1673 65),Z2333,Z2840⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u64 Z3221 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 Z1220 57),Z4130,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1849,Z2476⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 Z1408 124),Z2049,Z2630⟩,⟨⟨Z878,Z3830,Z878,Z878⟩,Z1546,Z2214,Z2765⟩,⟨⟨Z1031,Z4059,Z1031,Z1031⟩,Z1710,Z2361,(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z417,(R u64 Z3280 64),Z417,Z417⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u57 Z2083 57),Z2660⟩,⟨⟨Z907,Z3878,Z907,Z907⟩,Z1573,(R u124 Z2257 124),Z2791⟩,⟨⟨(R u6 Z1071 6),Z4077,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u66 66),Z2381,(R Z2909 u128 128)⟩⟩,⟨⟨⟨Z493,Z3351,Z493,Z493⟩,(R Z1318 u122 122),(R u70 Z1947 70),Z2562⟩,⟨⟨Z769,Z3718,Z769,Z769⟩,Z1487,Z2141,(R u124 Z2687 124)⟩,⟨⟨(R Z948 u67 67),(R (R Z4025 u12 12) u76 76),(R Z948 u67 67),(R Z948 u67 67)⟩,Z1616,Z2306,Z2811⟩,⟨⟨(R u7 Z1122 7),Z4094,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,Z2411,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3158,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,Z1829,Z2435⟩,⟨⟨Z612,Z3486,Z612,Z612⟩,(R Z1372 u123 123),(R u71 Z2004 71),Z2601⟩,⟨⟨Z840,Z3783,Z840,Z840⟩,Z1525,Z2191,(R Z2748 u125 125)⟩,⟨⟨Z1000,Z4047,Z1000,Z1000⟩,(R u65 Z1681 65),Z2339,Z2845⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1229 57),Z4134,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R Z2484 u128 128)⟩,⟨⟨(R u70 Z664 70),Z3574,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1416 124),(R Z2060 u72 72),(R Z2642 u123 123)⟩,⟨⟨Z886,Z3839,Z886,Z886⟩,Z1558,(R Z2221 u123 123),Z2770⟩,⟨⟨Z1037,Z4064,Z1037,Z1037⟩,Z1722,Z2366,Z2886⟩⟩,⟨⟨⟨Z440,Z3319,Z440,Z440⟩,⟨Z1292,Z4153,Z1292,Z1292⟩,(R Z1903 u69 69),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z717 71),Z3652,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R u121 Z2100 121),(R u124 Z2675 124)⟩,⟨⟨(R Z921 u3 3),Z3883,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1579,(R u124 Z2266 124),Z2796⟩,⟨⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2387,(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z516,Z3375,Z516,Z516⟩,Z1322,Z1952,Z2566⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3724,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1494,Z2147,(R u124 Z2691 124)⟩,⟨⟨Z954,(R (R Z4030 u12 12) u76 76),Z954,Z954⟩,Z1624,Z2313,Z2818⟩,⟨⟨(R u7 Z1130 7),Z4098,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1794 u67 67),Z2415,(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1202,Z4121,Z1202,Z1202⟩,Z1834,Z2462⟩,⟨⟨Z619,Z3512,Z619,Z619⟩,Z1376,(R Z2035 u8 8),Z2618⟩,⟨⟨Z854,Z3789,Z854,Z854⟩,Z1530,Z2198,Z2753⟩,⟨⟨Z1004,Z4051,Z1004,Z1004⟩,Z1687,Z2346,Z2850⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u64 Z3266 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1251 121),Z4139,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1879,Z2488⟩,⟨⟨(R u70 Z673 70),Z3579,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u57 Z2067 57),Z2647⟩,⟨⟨(R Z895 u66 66),Z3861,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1564,Z2225,Z2782⟩,⟨⟨Z1045,Z4068,Z1045,Z1045⟩,Z1730,Z2371,Z2892⟩⟩,⟨⟨⟨Z457,Z3327,Z457,Z457⟩,⟨Z1297,Z4158,Z1297,Z1297⟩,(R u6 Z1923 6),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R u121 Z2107 121),Z2679⟩,⟨⟨Z929,(R (R Z4017 u12 12) u76 76),Z929,Z929⟩,Z1584,Z2287,Z2802⟩,⟨⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2394,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z3382,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,Z1346,(R u7 Z1976 7),Z2571⟩,⟨⟨(R u1 Z804 1),Z3739,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2154,(R Z2721 u61 61)⟩,⟨⟨Z976,Z4034,Z976,Z976⟩,(R Z1635 u128 128),(R Z2323 u125 125),Z2824⟩,⟨⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u67 67),Z2420,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3210 u122 122) u128 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1212 u72 72),Z4125,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1840,Z2468⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,Z2042,Z2623⟩,⟨⟨Z863,Z3803,Z863,Z863⟩,Z1534,Z2205,Z2759⟩,⟨⟨Z1019,Z4055,Z1019,Z1019⟩,Z1698,Z2357,Z2856⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u64 Z3273 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1258 121),Z4143,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3595,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1455,(R u57 Z2076 57),Z2653⟩,⟨⟨Z900,Z3874,Z900,Z900⟩,Z1569,Z2251,Z2786⟩,⟨⟨(R Z1054 u69 69),Z4072,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1741 u66 66),Z2377,Z2904⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3335,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨Z1306,Z4164,Z1306,Z1306⟩,(R u70 Z1940 70),Z2541⟩,⟨⟨(R u71 Z732 71),Z3710,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,Z2126,Z2683⟩,⟨⟨Z939,(R (R Z4021 u12 12) u76 76),Z939,Z939⟩,Z1589,(R Z2299 u61 61),Z2806⟩,⟨⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,Z2404,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z586,Z3388,Z586,Z586⟩,Z1351,(R u71 Z1991 71),Z2583⟩,⟨⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R Z2164 u122 122),Z2730⟩,⟨⟨Z985,Z4038,Z985,Z985⟩,(R Z1639 u128 128),(R Z2328 u125 125),Z2836⟩,⟨⟨(R u71 Z1153 71),Z4107,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1802,Z2425,(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1187 u8 8),Z4113,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1826,Z2432⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u71 Z2000 71),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3778,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,Z2170,Z2742⟩,⟨⟨Z994,Z4043,Z994,Z994⟩,(R u65 Z1675 65),Z2334,Z2841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3237 u61 61),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1850,Z2479⟩,⟨⟨(R u6 Z651 6),Z3569,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1410 124),Z2051,Z2632⟩,⟨⟨Z880,Z3833,Z880,Z880⟩,Z1547,(R Z2217 u123 123),Z2766⟩,⟨⟨Z1032,Z4061,Z1032,Z1032⟩,(R Z1716 u2 2),Z2362,Z2862⟩⟩,⟨⟨⟨Z421,(R u64 Z3284 64),Z421,Z421⟩,⟨Z1274,Z4149,Z1274,Z1274⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3620,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u121 Z2093 121),Z2663⟩,⟨⟨Z911,Z3880,Z911,Z911⟩,Z1575,Z2260,Z2792⟩,⟨⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2382,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3353,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R Z1319 u122 122),(R u70 Z1949 70),Z2563⟩,⟨⟨Z775,Z3719,Z775,Z775⟩,Z1488,Z2142,(R u124 Z2688 124)⟩,⟨⟨(R Z949 u67 67),(R (R Z4026 u12 12) u76 76),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1618,Z2307,Z2812⟩,⟨⟨(R u7 Z1124 7),Z4095,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2412,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R u64 Z3172 64),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1196,Z4117,Z1196,Z1196⟩,Z1830,(R u64 Z2438 64)⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,(R Z1373 u123 123),Z2005,Z2607⟩,⟨⟨Z845,Z3784,Z845,Z845⟩,Z1526,Z2193,(R Z2750 u125 125)⟩,⟨⟨Z1001,Z4048,Z1001,Z1001⟩,(R u65 Z1682 65),Z2340,Z2846⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1231 57),Z4135,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3575,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1419 124),(R Z2061 u72 72),(R Z2644 u123 123)⟩,⟨⟨Z889,Z3840,Z889,Z889⟩,Z1561,(R Z2222 u123 123),Z2771⟩,⟨⟨Z1039,Z4065,Z1039,Z1039⟩,Z1724,Z2367,Z2888⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3320,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨Z1293,Z4154,Z1293,Z1293⟩,Z1905,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,(R u121 Z2102 121),Z2676⟩,⟨⟨Z925,Z3884,Z925,Z925⟩,Z1581,(R Z2271 u76 76),Z2797⟩,⟨⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2388,(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z519,Z3376,Z519,Z519⟩,Z1334,Z1958,Z2567⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3733,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1505,Z2148,(R u124 Z2693 124)⟩,⟨⟨Z973,(R (R Z4031 u12 12) u76 76),Z973,Z973⟩,Z1625,Z2315,Z2819⟩,⟨⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1795 u67 67),Z2416,(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1204,Z4122,Z1204,Z1204⟩,Z1836,Z2463⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,Z1377,Z2038,Z2619⟩,⟨⟨Z856,Z3791,Z856,Z856⟩,Z1531,Z2200,Z2754⟩,⟨⟨Z1011,Z4052,Z1011,Z1011⟩,Z1693,Z2348,Z2853⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u64 Z3267 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1252 121),Z4140,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1880,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3589,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u61 61),(R u57 Z2070 57),Z2648⟩,⟨⟨(R Z896 u66 66),Z3866,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1565,Z2228,Z2783⟩,⟨⟨Z1048,Z4069,Z1048,Z1048⟩,Z1731,Z2372,Z2897⟩⟩,⟨⟨⟨Z466,Z3328,Z466,Z466⟩,⟨Z1298,Z4160,Z1298,Z1298⟩,(R u6 Z1924 6),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R u121 Z2109 121),Z2680⟩,⟨⟨Z933,(R (R Z4018 u12 12) u76 76),Z933,Z933⟩,Z1585,Z2289,Z2803⟩,⟨⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1768 u3 3),Z2395,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z3384,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1348,(R u7 Z1977 7),Z2573⟩,⟨⟨(R u1 Z809 1),Z3749,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1511,Z2156,(R Z2722 u61 61)⟩,⟨⟨Z979,Z4035,Z979,Z979⟩,(R Z1636 u128 128),(R Z2325 u125 125),Z2833⟩,⟨⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2421,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3211,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1213 u72 72),Z4126,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1842,Z2470⟩,⟨⟨(R Z631 u69 69),Z3563,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,Z2043,Z2624⟩,⟨⟨Z872,Z3805,Z872,Z872⟩,Z1535,Z2207,Z2760⟩,⟨⟨Z1022,Z4056,Z1022,Z1022⟩,Z1701,Z2358,Z2857⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u64 Z3274 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1260 121),Z4145,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3596,Z682,Z682⟩,Z1456,(R u57 Z2078 57),Z2654⟩,⟨⟨Z902,Z3875,Z902,Z902⟩,Z1570,(R u124 Z2252 124),Z2787⟩,⟨⟨Z1057,Z4073,Z1057,Z1057⟩,(R Z1742 u66 66),Z2378,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3337,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨Z1307,Z4167,Z1307,Z1307⟩,(R u70 Z1941 70),Z2547⟩,⟨⟨Z735,Z3712,Z735,Z735⟩,Z1483,Z2138,(R u124 Z2684 124)⟩,⟨⟨Z942,(R (R Z4022 u12 12) u76 76),Z942,Z942⟩,(R u64 Z1607 64),(R Z2302 u61 61),Z2807⟩,⟨⟨Z1105,Z4091,Z1105,Z1105⟩,Z1777,Z2406,(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨⟨Z590,Z3390,Z590,Z590⟩,Z1353,(R u71 Z1993 71),Z2586⟩,⟨⟨(R u65 Z826 65),Z3762,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R Z2166 u122 122),Z2733⟩,⟨⟨Z988,Z4039,Z988,Z988⟩,(R u1 Z1650 1),Z2329,Z2837⟩,⟨⟨(R u71 Z1155 71),Z4108,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1803,Z2427,(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,Z4114,Z1191,Z1191⟩,Z1827,Z2433⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,(R Z1370 u123 123),(R u71 Z2002 71),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3780,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,Z2183,Z2745⟩,⟨⟨Z998,Z4044,Z998,Z998⟩,(R u65 Z1676 65),Z2335,Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1851,(R Z2482 u128 128)⟩,⟨⟨(R u6 Z653 6),Z3570,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,Z2054,Z2639⟩,⟨⟨Z882,Z3835,Z882,Z882⟩,Z1549,(R Z2219 u123 123),Z2767⟩,⟨⟨Z1034,Z4062,Z1034,Z1034⟩,Z1720,Z2363,(R u64 Z2868 64)⟩⟩,⟨⟨⟨Z428,Z3317,Z428,Z428⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,(R Z1901 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R u121 Z2096 121),Z2666⟩,⟨⟨Z913,Z3881,Z913,Z913⟩,Z1576,(R u124 Z2261 124),Z2793⟩,⟨⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2383,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z512,Z3372,Z512,Z512⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2564⟩,⟨⟨Z781,Z3721,Z781,Z781⟩,Z1490,Z2143,Z2689⟩,⟨⟨(R Z950 u67 67),(R (R Z4027 u12 12) u76 76),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1619,Z2309,Z2813⟩,⟨⟨(R u7 Z1126 7),Z4096,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,Z2413,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z3183 u61 61),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1198,Z4118,Z1198,Z1198⟩,Z1831,(R u64 Z2449 64)⟩,⟨⟨Z616,Z3508,Z616,Z616⟩,(R Z1374 u123 123),Z2011,Z2615⟩,⟨⟨Z847,Z3786,Z847,Z847⟩,Z1528,Z2194,(R Z2751 u125 125)⟩,⟨⟨Z1002,Z4049,Z1002,Z1002⟩,(R u65 Z1684 65),Z2341,Z2847⟩⟩,⟨⟨⟨Z391,(R (R Z3262 u123 123) u128 128),Z391,Z391⟩,⟨(R u121 Z1246 121),Z4136,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1869,(R Z2486 u128 128)⟩,⟨⟨(R u70 Z668 70),Z3577,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u76 76),(R Z2063 u72 72),(R Z2645 u123 123)⟩,⟨⟨(R Z892 u66 66),Z3841,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1562,Z2223,Z2780⟩,⟨⟨Z1041,Z4066,Z1041,Z1041⟩,Z1725,Z2368,Z2889⟩⟩,⟨⟨⟨Z453,Z3321,Z453,Z453⟩,⟨Z1294,Z4156,Z1294,Z1294⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z721 71),Z3656,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R u121 Z2104 121),Z2677⟩,⟨⟨Z926,(R (R Z4015 u12 12) u76 76),Z926,Z926⟩,Z1582,Z2276,Z2800⟩,⟨⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2389,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3378,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1344,(R u7 Z1971 7),Z2568⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3735,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1508,Z2150,Z2696⟩,⟨⟨Z974,Z4032,Z974,Z974⟩,Z1627,Z2317,Z2820⟩,⟨⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1796 u67 67),Z2418,(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1207,Z4123,Z1207,Z1207⟩,Z1837,Z2465⟩,⟨⟨Z625,Z3521,Z625,Z625⟩,Z1380,Z2039,Z2620⟩,⟨⟨Z858,Z3792,Z858,Z858⟩,Z1532,Z2201,Z2755⟩,⟨⟨Z1013,Z4053,Z1013,Z1013⟩,Z1695,Z2353,Z2854⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u64 Z3268 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1255 121),Z4141,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z676 70),Z3591,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R u57 Z2072 57),Z2650⟩,⟨⟨(R Z897 u66 66),Z3868,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1566,Z2234,Z2784⟩,⟨⟨(R Z1051 u69 69),Z4070,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2374,Z2898⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3331,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1300,Z4161,Z1300,Z1300⟩,(R u70 Z1935 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3707,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2112,(R u124 Z2681 124)⟩,⟨⟨Z935,(R (R Z4019 u12 12) u76 76),Z935,Z935⟩,Z1586,Z2291,Z2804⟩,⟨⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,Z2398,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z580,Z3385,Z580,Z580⟩,Z1349,(R u7 Z1978 7),Z2579⟩,⟨⟨Z814,Z3756,Z814,Z814⟩,Z1512,Z2158,Z2727⟩,⟨⟨Z981,Z4036,Z981,Z981⟩,(R Z1637 u128 128),(R Z2326 u125 125),Z2834⟩,⟨⟨(R u71 Z1150 71),Z4105,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2422,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),(R u64 Z3219 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1214 u72 72),Z4127,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1847,Z2472⟩,⟨⟨Z633,Z3564,Z633,Z633⟩,(R u124 Z1405 124),Z2045,Z2626⟩,⟨⟨Z875,Z3806,Z875,Z875⟩,Z1538,Z2209,Z2761⟩,⟨⟨(R Z1025 u5 5),Z4057,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2359,Z2858⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u64 Z3278 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1261 121),Z4146,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,Z1457,(R u57 Z2080 57),Z2657⟩,⟨⟨Z903,Z3876,Z903,Z903⟩,Z1571,Z2254,Z2788⟩,⟨⟨(R u6 Z1063 6),Z4075,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u66 66),Z2379,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z474,Z3339,Z474,Z474⟩,Z1312,(R u70 Z1944 70),Z2548⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3713,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1485,Z2139,Z2685⟩,⟨⟨(R Z945 u67 67),(R (R Z4023 u12 12) u76 76),(R Z945 u67 67),(R Z945 u67 67)⟩,Z1614,Z2303,Z2808⟩,⟨⟨Z1110,Z4092,Z1110,Z1110⟩,Z1778,Z2409,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z592,Z3408,Z592,Z592⟩,Z1354,(R u71 Z1994 71),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3763,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R Z2167 u122 122),Z2736⟩,⟨⟨Z990,Z4040,Z990,Z990⟩,(R u1 Z1655 1),Z2330,Z2838⟩,⟨⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1820,Z2429,(R u124 Z3098 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835067 ok1835067)
