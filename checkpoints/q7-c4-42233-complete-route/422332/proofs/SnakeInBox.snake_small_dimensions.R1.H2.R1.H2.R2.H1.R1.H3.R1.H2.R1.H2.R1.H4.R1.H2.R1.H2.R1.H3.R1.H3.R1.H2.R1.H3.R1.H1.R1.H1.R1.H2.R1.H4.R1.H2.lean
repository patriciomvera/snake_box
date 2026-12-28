import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1543322 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (lf 1384489) (lf 14027399367) (lf 132506789388457)) (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 12550840499) (lf 14832787653) (lf 204517216649268)) (node (node (lf 7896026205551489900678) (lf 123155503644696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279021593) (lf 15101304989) (lf 17249018081)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833775) (lf 130307497681093) (lf 3506485))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 15906513101) (lf 132507057823917)) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (lf 103915996995733) (lf 14967038151) (lf 17249034461)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123710025195735) (lf 3383707)) (node (node (lf 12013838499) (lf 139653412798566) (lf 12013838499) (lf 12013838499)) (lf 11806492702015303843872) (lf 1612345848116068390) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 1089553) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 16040845519) (lf 1974385)) (node (node (lf 10182836931263069331460) (lf 11275477032) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11437260579666835849238) (lf 1646745) (lf 210015311880254)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124085) (lf 9371954918371161194654) (lf 3277077)) (node (lf 125905692598437) (lf 15369576645) (lf 62129454243941) (lf 3211601))) (node (node (node (lf 1286277) (lf 14630469637) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 47830836387863) (lf 15302008932) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 1126021967399051418) (lf 70927023808609)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 4228341807) (lf 15101321377) (lf 3227941)) (node (lf 56628540203047) (lf 127007486173379) (lf 66528037642313) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 89462576903014139050622984) (lf 15638012101) (lf 136905372803273)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 1810581) (lf 17249018089)) (node (node (lf 31338296188951) (lf 136349643374616) (lf 31338296188951) (lf 31338296188951)) (lf 101717107875993) (lf 53332690034775) (lf 3162371)) (node (node (lf 6509830175) (lf 139652607492186) (lf 6509830175) (lf 6509830175)) (lf 1144019321196298398) (lf 130307766132901) (lf 3473719))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 1062970472298815684) (lf 15906676909)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 1761481) (lf 16846135485)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 4228341787) (lf 140202833862871) (lf 3195149)) (node (lf 1351717) (lf 581699) (lf 128108608643239) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 11274616837) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 62128917192783) (lf 1657386792259289136)) (node (node (lf 10537312403) (lf 12215001142) (lf 10537312403) (lf 10537312403)) (lf 101717107859607) (lf 16711950489) (lf 210015244501054)) (node (node (lf 2214830107) (lf 131953610063926) (lf 2214830107) (lf 2214830107)) (lf 4094074909) (lf 1843297) (lf 3375385)) (node (lf 8412490009117514285188) (lf 47833655337027) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 1679517) (lf 15301640197) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 1761491) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 16107315312) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 53332555817037) (lf 8658083937)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 9445746397716005126304) (lf 3309863)) (node (lf 100616656707747) (lf 8486430125394151096454) (lf 132506789404901) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582280) (lf 745551) (lf 9150666052579048063176)) (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 6863008549520194945170) (lf 1761367) (lf 140754200363192)) (node (node (lf 10330428896601853558792) (lf 102265856147496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 53332690001951) (lf 3227907)) (node (node (lf 6509830169) (lf 136354475212896) (lf 6509830169) (lf 6509830169)) (lf 8657559585) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (lf 483375) (lf 647239) (lf 132507192058031)) (node (node (lf 14161207443) (lf 16107233392) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 16711950551) (lf 15906611389)) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (lf 103916399648923) (lf 140202699612375) (lf 3162383)) (node (lf 55528894308389) (lf 1017928977795809475) (lf 131407143526567) (lf 3342663))) (node (node (node (lf 630801) (lf 12214255621) (lf 630801) (lf 630801)) (lf 4228259887) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 12147957909) (lf 13422960712) (lf 12147957909) (lf 12147957909)) (lf 855785096552530070) (lf 6241869851) (lf 140203773386943)) (node (node (lf 6241361941) (lf 117660227125306) (lf 6241361941) (lf 6241361941)) (lf 12685107381) (lf 12986944728738600452128) (lf 3490073)) (node (lf 30239321546787) (lf 56630687883331) (lf 66527500754985) (lf 3391835))) (node (node (node (lf 385041) (lf 16107044869) (lf 385041) (lf 385041)) (lf 7583703085) (lf 14698602707) (lf 2056371)) (node (node (lf 118209782161559) (lf 17046839422) (lf 118209782161559) (lf 118209782161559)) (lf 3825639449) (lf 15101305051) (lf 8657969249)) (node (node (lf 12819112095) (lf 119861129461846) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 15504007363) (lf 3457321)) (node (lf 127005875314855) (lf 44535120453641) (lf 136905372803303) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 101716705222821) (lf 761933) (lf 9150666052579047833768)) (node (node (lf 1319057) (lf 13422878792) (lf 1319057) (lf 1319057)) (lf 103916265447603) (lf 188022327394326) (lf 17114816731)) (node (node (lf 10268876937) (lf 123156577386536) (lf 10268876937) (lf 10268876937)) (lf 1116994424628740264) (lf 52232909938719) (lf 3449251)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (lf 8657444897) (lf 1892455) (lf 3522875))) (node (node (node (lf 1122439) (lf 1089543) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 14966989007) (lf 140203773452463)) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 1843401) (lf 137454792966332)) (node (node (lf 102815008776339) (lf 139650057355316) (lf 102815008776339) (lf 102815008776339)) (lf 1126004373065261210) (lf 140202699579599) (lf 3293455)) (node (lf 99517413499043) (lf 13758931139) (lf 1044962122311188646) (lf 3457353))) (node (node (node (lf 9887797121271134814212) (lf 13422362629) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 123709085556937) (lf 141303419347153)) (node (node (lf 17044108140563) (lf 14630920282) (lf 17044108140563) (lf 17044108140563)) (lf 1515577) (lf 122610379350171) (lf 1153061708313116862)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 12685058205) (lf 12987084341976316379168) (lf 3277083)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 62129454227497) (lf 3342685))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 14698569875) (lf 137454121795762)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 14832853197) (lf 141304358969585)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 6778560549) (lf 3211569)) (node (lf 127005875364007) (lf 12101532530700077023240) (lf 136904835915945) (lf 3506535))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 57727649128487) (lf 128107132035271) (lf 136904835899593)) (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 12148170915) (lf 14832787605) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 1810637) (lf 17248952545)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 130307497681061) (lf 3359031))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 14832738501) (lf 16175177933)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 99517816152213) (lf 14967038103) (lf 17249034429)) (node (node (lf 50029859676187) (lf 139649252048936) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 123710025195727) (lf 3178761)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (lf 11806492702015035408416) (lf 196819494158374) (lf 3440961))) (node (node (node (lf 79791760533807327459983364) (lf 1187973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 1071978771065200838) (lf 62129454063665)) (node (node (lf 99516071190675) (lf 12080021521) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091763) (lf 2039961) (lf 1720445434923302974)) (node (node (lf 981886983952629915) (lf 123157516910646) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124077) (lf 9371954918371161129118) (lf 3162391)) (node (lf 125906229469349) (lf 15369609413) (lf 66527500755045) (lf 3359063))) (node (node (node (lf 1417349) (lf 14630821978) (lf 1417349) (lf 1417349)) (lf 1071961176731410598) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 47832447000599) (lf 15435874321) (lf 47832447000599) (lf 47832447000599)) (lf 3825655849) (lf 1126020867820241050) (lf 8658083961)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 4228341791) (lf 141302345490641) (lf 3162407)) (node (lf 88858040197222780681601030) (lf 127008023044291) (lf 66528037642281) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582308) (lf 15638077641) (lf 136905372803241)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 1613973) (lf 141303956185273)) (node (node (lf 31337759301641) (lf 139648178307096) (lf 31337759301641) (lf 31337759301641)) (lf 136901614297257) (lf 69825498701915) (lf 3187075)) (node (node (lf 2214830105) (lf 125359358771296) (lf 2214830105) (lf 2214830105)) (lf 1144019321196232862) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 1695823) (lf 1080994217999302828)) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (lf 846777897163571364) (lf 2040023) (lf 17248919773)) (node (node (lf 10404224882845128286226) (lf 117659824472116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371881811994) (lf 140202833862863) (lf 3244301)) (node (lf 29139809902627) (lf 13356277955) (lf 131407277777095) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062952877965025444) (lf 53331750395977) (lf 1657395039200477232)) (node (node (lf 12147925139) (lf 12482723857) (lf 12147925139) (lf 12147925139)) (lf 105015642841255) (lf 1117015867253129368) (lf 141304358887647)) (node (node (lf 6241361947) (lf 136351656640566) (lf 6241361947) (lf 6241361947)) (lf 11658617006051033448476) (lf 70925010329633) (lf 3408153)) (node (lf 8412526037914533249156) (lf 47834058006599) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 1679533) (lf 15301910628) (lf 1679533) (lf 1679533)) (lf 7583703087) (lf 1794259) (lf 9445818463007429755056)) (node (node (lf 84022336846697872777953286) (lf 16643981329) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 53332555816989) (lf 70926621089889)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 8523341879) (lf 15504023779) (lf 3375401)) (node (lf 127004935774371) (lf 8486466157489772093574) (lf 136904835916005) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 89464347826477860678565896) (lf 745539) (lf 9150666052579048063144)) (node (node (lf 401425) (lf 12482723847) (lf 401425) (lf 401425)) (lf 1482805) (lf 188022797295686) (lf 2089211)) (node (node (lf 10330428900450345598984) (lf 109962437656616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 69825498701903) (lf 3252619)) (node (node (lf 725166411895472272) (lf 139653010145376) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094107697) (lf 1044961022799544484) (lf 3440955))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (lf 483363) (lf 778319) (lf 140203907735759)) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 16711868617) (lf 140754267504860)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 122610245099679) (lf 3211535)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 127008828350631) (lf 3375433))) (node (node (node (lf 237573) (lf 12214902838) (lf 237573) (lf 237573)) (lf 385063) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 12147990677) (lf 14362001425) (lf 12147990677) (lf 12147990677)) (lf 828762948696850582) (lf 6376087579) (lf 1153061709118554334)) (node (node (lf 6241624093) (lf 119859250413626) (lf 6241624093) (lf 6241624093)) (lf 12685107373) (lf 12987084341976450695200) (lf 3522841)) (node (lf 56627600613411) (lf 56630687948871) (lf 57731273269289) (lf 3440987))) (node (node (node (lf 647185) (lf 16107217008) (lf 647185) (lf 647185)) (lf 7583703081) (lf 14430134467) (lf 1859795)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 8120639541) (lf 14832853197) (lf 17249067257)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 15504007331) (lf 3506473)) (node (lf 100617059360931) (lf 12101532530700077023300) (lf 132506789404873) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3473785) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 6241787981) (lf 9150666052578913616040)) (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 101716973740197) (lf 1540282755446259734) (lf 17114816699)) (node (node (lf 12416393365) (lf 125355600674856) (lf 12416393365) (lf 12416393365)) (lf 1116994424628740248) (lf 69825364451359) (lf 3482023)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (lf 11806195463340117327904) (lf 196819561537606) (lf 3277117))) (node (node (node (lf 1237127) (lf 1106053) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 16040730831) (lf 1080995317645164718)) (node (node (lf 29139004465171) (lf 10200743953) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973103861798) (lf 2040033) (lf 140753327849660)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 1126003273486450842) (lf 140202699579551) (lf 3424531)) (node (lf 125905692565667) (lf 15369543875) (lf 1071984270166769830) (lf 3490121))) (node (node (node (lf 1286289) (lf 13422862408) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 132505178579145) (lf 141303419347121)) (node (node (lf 30238247673875) (lf 15033171985) (lf 30238247673875) (lf 30238247673875)) (lf 3825655861) (lf 1126021967399051474) (lf 1148555359906676926)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 851282596235411612) (lf 15101321437) (lf 3522845)) (node (lf 30239724199971) (lf 127007083520195) (lf 66527500738633) (lf 3318163))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 797232803100295312) (lf 1810643) (lf 991333)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825541145) (lf 14832853149) (lf 141304358969569)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 1603338648727093284) (lf 3375413)) (node (lf 6715398561535624495238) (lf 12101532530700077006856) (lf 128108608430249) (lf 3539303))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (lf 57727112241161) (lf 15638012103) (lf 136904835899561)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 14161584277) (lf 8121032761)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 1810589) (lf 141303956250849)) (node (node (lf 2214846489) (lf 131956025983066) (lf 2214846489) (lf 2214846489)) (lf 860289795624386718) (lf 125909316706469) (lf 3408183))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 15906480325) (lf 16175177901)) (node (node (lf 1234000593027235859) (lf 15033491552) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103916265447589) (lf 999917328870719638) (lf 16846266589)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 140202833862875) (lf 3227913)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 11806492700915523780640) (lf 131407277777123) (lf 3473729))) (node (node (node (lf 79791760605864921497911300) (lf 10200743941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 1712209) (lf 1657395039200673872)) (node (node (lf 10268876947) (lf 12080783412) (lf 10268876947) (lf 10268876947)) (lf 101717107957927) (lf 16711950537) (lf 1720445434923302974)) (node (node (lf 981886983818403986) (lf 125356540198966) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124061) (lf 9371954918370892693662) (lf 3211543)) (node (lf 125906229502117) (lf 8412634141899923931268) (lf 57731273498697) (lf 3408215))) (node (node (node (lf 1679493) (lf 15033171973) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 47830836371475) (lf 15436226662) (lf 47830836371475) (lf 47830836371475)) (lf 3825655833) (lf 1126021967331868826) (lf 70927023743073)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341883) (lf 15101305041) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 127008023109831) (lf 62129453998121) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 14832672917) (lf 17249018041)) (node (node (lf 10330320810210796666888) (lf 98967321215016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297241) (lf 53332690034719) (lf 3195139)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 1144019320927797406) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 3959791651) (lf 663631) (lf 140203907735783)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 1761433) (lf 17248919741)) (node (node (lf 10404368998033204142098) (lf 119858847760436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 140202833862815) (lf 3260685)) (node (lf 29140078370853) (lf 15235326147) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 237585) (lf 12080021509) (lf 237585) (lf 237585)) (lf 1433647) (lf 62127843418185) (lf 13577380161131920359472)) (node (node (lf 99516339658901) (lf 12483436602) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 1794139) (lf 141304358887615)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 53332555735073) (lf 3424537)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 918828892453732484) (lf 15435874309) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703017) (lf 1728707) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 16644186232) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136281) (lf 1567303803656044572) (lf 8658034801)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (lf 8523341871) (lf 15369789635) (lf 3408169)) (node (lf 100617059377319) (lf 1646665) (lf 128108608659657) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 1679437) (lf 8855486620552901755048)) (node (node (lf 663569) (lf 12483354682) (lf 663569) (lf 663569)) (lf 4094074917) (lf 1540282755446259734) (lf 2056411)) (node (node (lf 10330428900450345582600) (lf 117659019165736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614182553) (lf 52232909938767) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 126459138850916) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094042145) (lf 1062975421309026468) (lf 3473723))) (node (node (node (lf 319495) (lf 57349) (lf 319495) (lf 319495)) (lf 1342104577880981538) (lf 6375989319) (lf 140203907735727)) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 14430052505) (lf 140754267504828)) (node (node (lf 120407060603027) (lf 131953475846196) (lf 120407060603027) (lf 120407060603027)) (lf 1126004373065261234) (lf 140202699612367) (lf 3244303)) (node (lf 99517145063587) (lf 55530236715075) (lf 1071984270166999238) (lf 3408201))) (node (node (node (lf 368645) (lf 12482723845) (lf 368645) (lf 368645)) (lf 4228243495) (lf 101553901350691461298487312) (lf 141303419363561)) (node (node (lf 6641530511650192507012) (lf 14362484822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552431766) (lf 1558297154291458074) (lf 1153061709118554302)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107357) (lf 106390194929471084095471648) (lf 3195163)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 66528037642341) (lf 3490139))) (node (node (node (lf 385055) (lf 16643981317) (lf 385055) (lf 385055)) (lf 91882494582086001678942224) (lf 14430134419) (lf 1859763)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 31339638497305) (lf 1810651) (lf 17249067249)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 1035953273856082082) (lf 3522857)) (node (lf 127005338427555) (lf 12101424440460528091144) (lf 132506789404841) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 14027432133) (lf 16175177957)) (node (node (lf 1712273) (lf 14362402902) (lf 1712273) (lf 1712273)) (lf 101716973740181) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 12416393353) (lf 126455112319016) (lf 12416393353) (lf 12416393353)) (lf 1116994424628641944) (lf 69825364418639) (lf 3514795)) (node (node (lf 319523) (lf 131956831289446) (lf 319523) (lf 319523)) (lf 11806492702015303909424) (lf 196819561537574) (lf 3350935))) (node (node (node (lf 1368199) (lf 139269) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 14966972615) (lf 1144046262788145326)) (node (node (lf 29139004497941) (lf 10201735192) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103861782) (lf 1843353) (lf 2089087)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078618) (lf 9371954918371161194702) (lf 3490067)) (node (lf 125906229436579) (lf 13758963909) (lf 1071983720075411622) (lf 3539273))) (node (node (node (lf 1417361) (lf 14362001413) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 47830433718291) (lf 15033573472) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813353) (lf 999920078253867162) (lf 2105473)) (node (node (lf 12684894365) (lf 136351925076026) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 15101321425) (lf 3408159)) (node (lf 56628003266595) (lf 127007486189767) (lf 66527500738601) (lf 3375457))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 1080961229026328720) (lf 1728709) (lf 991285)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120639529) (lf 1843421) (lf 141304358904033)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 130307766132963) (lf 3391797)) (node (lf 8486285992611741450374) (lf 13490512069) (lf 136905372803301) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 14027399365) (lf 128108474212521)) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 1810629) (lf 1693423836756508728)) (node (node (lf 18143619768329) (lf 131951596797976) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297269) (lf 1826911) (lf 1157564758855909600)) (node (node (lf 53328528793625) (lf 136354072559706) (lf 53328528793625) (lf 53328528793625)) (lf 1144019321196298414) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 15906611405) (lf 15906676941)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 1843415) (lf 16846266557)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 4094124059) (lf 123710025195679) (lf 3178765)) (node (node (lf 1017911383462019235) (lf 139654620758136) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1597507) (lf 128108608643271) (lf 3506497))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 53331750412361) (lf 1657395039200673840)) (node (node (lf 99516339626131) (lf 12214255633) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 15101141145) (lf 1720445434923302974)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 9371950412022486253726) (lf 3227927)) (node (lf 6641602578041397330052) (lf 1630279) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 3288719401) (lf 8855446076609906933904) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 16107044881) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 1810525) (lf 8658083953)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 17248821457) (lf 3227943)) (node (lf 96218610196643) (lf 7896134315035445444742) (lf 66527500509225) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 745549) (lf 136904835670185)) (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 12550824083) (lf 120960373522580) (lf 16712016057)) (node (node (lf 10330428900450345598996) (lf 100066832859176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973658265) (lf 69825498701911) (lf 3219847)) (node (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (lf 4228259873) (lf 1062977070778040516) (lf 3359035))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 483373) (lf 5436465223) (lf 132507192058063)) (node (node (lf 12013723795) (lf 16107044871) (lf 12013723795) (lf 12013723795)) (lf 828761849185206420) (lf 15101255881) (lf 17248788669)) (node (node (lf 87421711769747) (lf 123157382692916) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559963) (lf 122610245099727) (lf 3326221)) (node (lf 55528357437477) (lf 14161600707) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 368657) (lf 12080685108) (lf 368657) (lf 368657)) (lf 3288719399) (lf 62128917192781) (lf 13577380161131920359472)) (node (node (lf 10537345173) (lf 13422362641) (lf 10537345173) (lf 10537345173)) (lf 855785096552530086) (lf 6376104027) (lf 141304358756543)) (node (node (lf 6241394717) (lf 109963645616186) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 12987084341976450695248) (lf 3473689)) (node (lf 1368103) (lf 56630687899719) (lf 66527500755017) (lf 3359067))) (node (node (node (lf 253969) (lf 15436128358) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 1728659) (lf 2056403)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 3825639465) (lf 15101305051) (lf 8658034785)) (node (node (lf 86441664369572614550798358) (lf 139651399532616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 15369789603) (lf 3424553)) (node (lf 127005338443943) (lf 57729796874311) (lf 128108608659625) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 663629) (lf 9150634525732254580904)) (node (node (lf 1187977) (lf 13422362631) (lf 1187977) (lf 1187977)) (lf 11363464596172608667668) (lf 188022797295638) (lf 2056379)) (node (node (lf 12416393367) (lf 119858042454056) (lf 12416393367) (lf 12416393367)) (lf 833265998702641304) (lf 69825364451415) (lf 3416479)) (node (node (lf 1008894837687255184) (lf 131956697071716) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 3825606689) (lf 1062977070777794724) (lf 3506491))) (node (node (node (lf 581639) (lf 1105925) (lf 581639) (lf 581639)) (lf 1417261) (lf 14027448519) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 16711868569) (lf 140754267373756)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 140202699612319) (lf 3260687)) (node (lf 125905424130211) (lf 13490495683) (lf 1071984270166999206) (lf 3424585))) (node (node (node (lf 630789) (lf 12483338298) (lf 630789) (lf 630789)) (lf 11879702695) (lf 114912858317001) (lf 141303419347177)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 138003676373211) (lf 1153061709118423230)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (lf 12685058221) (lf 12987084341976450596896) (lf 3244315)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 62129454227529) (lf 3539291))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 14698569923) (lf 1728691)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 14832853149) (lf 17249067233)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 1876069) (lf 3260715)) (node (lf 127005875298467) (lf 12101532526851584983048) (lf 136904835915977) (lf 3457383)))) (node (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (lf 128105521225897) (lf 14832771277) (lf 132507057823949)) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (lf 103915996995749) (lf 14430134471) (lf 17249034477)) (node (node (lf 6789122479188201341064) (lf 131952670539816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424494424216) (lf 69825364418591) (lf 3547567)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (lf 11806492702015303909408) (lf 1612345848116068390) (lf 3375425))) (node (node (node (lf 1630343) (lf 1187845) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 16040714439) (lf 1144045712428351662)) (node (node (lf 10182836931262867980292) (lf 11274616849) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396146674501730326) (lf 2040009) (lf 210015311880286)) (node (node (lf 837756402579759250) (lf 117659958689846) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 8265145767599913156766) (lf 3227925)) (node (lf 99517413531813) (lf 125907840344261) (lf 1908841) (lf 3178833))) (node (node (node (lf 1679505) (lf 14362386518) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 30238650343447) (lf 15301640209) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813337) (lf 9224371956933029675162) (lf 70927023808625)) (node (node (lf 12684861589) (lf 139650460008506) (lf 12684861589) (lf 12684861589)) (lf 4228341815) (lf 17248821471) (lf 3522847)) (node (lf 56628540137507) (lf 127008023060679) (lf 57731139051561) (lf 3408225))) (node (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 1728661) (lf 827445)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639513) (lf 15101305037) (lf 17249018097)) (node (node (lf 14966841503) (lf 123159932829786) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 128108474425541) (lf 3424565)) (node (lf 8486322024707295297670) (lf 128106595147973) (lf 132506789388489) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p1543322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218431a88710de228c62688552945b282c511c87913e71b7437986f510ea21c434385e113e527ee2b6846d07760ec21ccc721104e1b0a084c351066d000e0c8886513f6038c42880030212035c511819110ca20fc00e867b0cfa21a4426839909fa28b443887030c3a1acc35d866d0cde0d5c1ac806d0786123c517c2a90b2928b65108a2b8f6a2122514c20f1091289e4ea859e944b0fdc42483cf03e221b2511c4bb10e92886011801f04e6178c104845588aa1a1a50fc697066d287613f830705a1286e38d8770943320fc00e867b0cfa21a442684fd0d261bdc002c6b70d660d5c1ac8004942f140c2828a158c5201b2509c6dd0d7d208e0b58053000220d41b2836b025603b43aa88230e89284631686d4941f15ac2f585b4941b1ccc43a477b8f761dea505c6dd0d81280e34a84de9383142c361483d8fe216723dac83f106e007433d867d10d2213413f8303140a070c0f482ab055e0d5c1ac80cb00da006c1e186270ada165222ac4550ee11d9e2f389f28ecb1b8c43c47138782070c30e8596885f1b8c36040058c4e01b2001c0d7000a27ec071800310a221240e7835d05aa0c2c50588748007035c0b58109000a27ec071842f0b7e214442481cf004600843898875061627dc16a82d3109a19d4143869110aa1b741a0829700061dec43687210b6e209c3668a028e2700144fd80e310a221240e780d7141510be4288849039e008c0108a0d10ea0c2c4fb82d3109a0a1c42a8341052e1df438b87b5085e000c436442f885e009400f85f913820f1c1ed83f710b1000e029883d004600840018001106a0a5c3bd87210f86094c0f187650ece1c3c38987550e6a04b428a8076941b214442481cf141719f4502884c941318d40454a078c3a19aa502c27f06060b4a500c4ab10e927fe3dd87b293871b8c4e149fd8e42209c36049fb90ba27e60c884a710c927d636f89c38d0e1b043dfc8130f7720a441347af8e42270a3c7c8170edb2064401474790361a1a2a5c7b908ab201c40d442f906e00741ecc28b0512006a0f2c83d000620d403b81e50e6a20443b343278e421e3a101c3f700ab1c743dd4005839e094c101800503b201542e985d110b212fc43a405590a205ac02a83270212035c0118021003e084c3b687710e2e1c6c3be881b052e21344fb88750d0e19ec43483998dba064437186ed10ca21e443884fd0d2618743594005840605ac12980550652014c41e8003000220d400281e50eca1d9c38787130eaa1cd44fe812c846b1b2402bc7c7103220b2002c86d039e042402b883d004a007c41a80e310ba00142df823510ea12cc42c85df0bca21a4438856b0b6e16e431683c710f20f6441387210f660fd41cc80770e621c2c3df819108a90f6636086c90a9627d21ccc44713e908d62df85dd0bce21a442c856b07be16e2002c85d107a0094011801f000a20d410987730e3a1eec2548859085e0fdc03b83d90e6a20443d7420382d6094c02a8327039e042406b8053004a008c010801f0002080c11a812d13f621443a3885d13fe27e439087c30a2a0e6443a89f7109a0a5c3be87170f6a12fc42c83cf07ed0e6641e883500ee1cc438587bf0cfa213413f83990d0e206c38d87b90cf621a450082d294071b0443c4a0180ae20f4012801f032209cc432887108aa13f430e870307f61aec3598859054a19b41e085948a2b14541e9849293f3008c010877b10260a5c4fc884c93ff094c41e8003106a07944ff87668e8f094c41e8001106a1244076874713ff1c4c39a89fd882201da4fdc05302d600041298055064e08d40968203021220f4012801f000a20d407181d910ba1ccc43a841100ee1cd438983990f5e1a1c1ec881b0e361ee41fb89f3895221623bbc62d0cd11cce255885c885f009400f842e846b080c12981cf0212035c41e88350eaa1c3c39987450eca01dc4f9884d0eee214411a87f10e42204c4fcc9f710ea0e6434349f784fe0c1c169477784060424012801f01c621743bb885913ee21d41cc868710361c6c3dc842e93ef06444fac4b110c927ce08480250046008400f82970ef61df439087170fe21ed411a80e310ba19f443a84b310b210be1fb842f07f51dde0c884af10c908d60018001106a03b40f283d30b35015602a80530006000409582350eb21ff43bb49f190521fc2310c5930b221094310806c93d710fc4f549ef8c7210fc04549ed83d617e42dc49eb84c2022a4f4c6f90da5279e2b9801a93cb082c4f1c7f110521daa4f0c6770662137a4efc56f0cf1277631986f50da5077e07480e703bd276e15d89d98b3a275e3c489d5900e1fda0efc1df03c21c36386800693a706a42ca49d1827a137a4e7c0e30579273627c806c93971ccc394c0590e1e1ca2384c709000d272600380590e12208439349c790521e0a4e2c721079e270e3f8859a938319d44dc49bf86e21b02386c0770e1a208c39949bd8e6601da4ddc1eb0b7126e60f885b8936f1654355848e935726dc4a4899d05ce1a1c2df89ab0b9e163c1e0896a936f26dc16c82e705fa0bfc1798925121e23dc33d89450386034415749b78d0e16fc4d585c90bc2163c1e08968936b24cc2e4893493670bf448749b181a6034403688bd05ca23224d7c2e705e624924d6c9ab1332267c2e089a2935726ac4ca85c9132d26ae2e185d5133926a609f800900d9) (ReplayFast.packedGroup 6 0x282631785b493f3091403649f3839e0b4a4f1c9e30b390e561ca887490ab143c424c36b0d851ed628782b90e67015c249471790321f1a1cac00109862112104c8290f85080e52c854e80a709cc109400180a621d417f800083cb073c2d04005838618042c840018406038c42880e100a621d400080d70042007c33d867d0f6a21a44268849000a21e450c88650dde064408a874d0e9e1d4438c871b0e3a1f843b8881d0d0e178c50f86f510e1001641f801d13e6219427e8733000a1b8c0118021003e1a5434b886110aa145c1b286c3104e20ac39087170e921dac4098791022a1a1c19585d104620e5420881e504111cce38187330bc621c24f9c6e30042007c0c8850f022a1d243908a0890bb18941ab86b48ecf0d641ab89f28ecb1724512420380a621d433e820310a22174029887501ae008400f82ff0f6a21243b38765103a1c743a889f902291d963438a0d0ec91cce17f80230042007c36e86871036207438d871d0ee21d44109811504e60644438870310c9080e426805310ea1ccc10149f5891a0ac24f9c62300d9080e176885d0042007c10188790d26286443286ef032204543a687190f4627cc1ae835f10aa208e140874b86a20cd2101c9f90dc60bb4101473380a621d4176885d0e6606444328a190e0612bc43c887110b20dac2f089f48e671b74029887505da008400f81150ea21c7440e8a230407007c01081150e921c844138a3880a7035c39980e310a2014c10188230e9527fe2288556904728744fb82fb109207c443688230e022192411c35d0dba1bfc379887110f227fc505474b85e221321efc7f110521eca029c0d70e66038c428800100a61d2c0c883de8e97008400f81150e921d3c390871b0f9e1dc43dc8823109a1d2c19f834110aa1a5c35b84e7097613d443288610a121352029c3df10a21a340c8801f004204543a48721104e014c50e82d1109a0a1c3a5834110a9014e36e835d0572014a516c50f0d7d28ae09e84e493ff009400f84510b9627fc1fd4a09904e1afa3bac13d06791dbe40f820f0c1f1c7c3ba40ed90321dba001c9e30b3d000600180d70002038c42880ed10ea282417f801f004204543a7871b0ee20d74307884d04fe1ed44248a2b039e0b5a515c023003e083c2df85d10bce178c2ee886d10b221c4434856b0c3a28a61e0858e9443188c5294a098042007c17f81150e921d343a787510e421c6438d871d104e1f843b8881d141210bc43c8a0d1456287e2df883f106e008c00f85d10bce178c2ee886d10b221c4434862d0ad616dc2da81cf03f20f74104808b04ca0e0c33486d9088a117c28388650dde155a506ca3d0d0d282636e86870d8221e437a88710f6a178c42440ed80060004071885101ae03b41ae8a1d109a183e1ae812105e21d2c19f832510aa0a1c50f40ed8002038c428800301ae03b450488790de6080e16c8025003e0bc417d884d109227dc0f8869110da16fc307885914420f3c10187f89413035c001800101c621440768a09141928961e7859a944316fc0e781f10c1e21b442c83cf0b3d283616c8025003e0bc417d884d109227dc0f8869110da16fc307860b10b221c41e786e707ee27fe4ff86c0941712fc42c4a0981da0bc417d884d109227dc50581f110da12ec41687190f8e219428784bf0e1e21623aac5c10b391c3e1e7849281db008400f81150e921d3c390871b104e1dc43dc80ed104621343a5870f0eaa21e241ac1f10b6d208e0128023003e27dc18381cf0d2216fc514820f144a21623aac121067e1d1442a8341109a1a4c13f83070d6e12241564745850e0dec519470f803e008408a87490e42209c36086e907bf12ec43242b98a1e1b0a076c6dd0d82014e37988788003000c06b82b9141a03b41ef835d00a60d7442e80011412208c43c43df94c2008400f81150e921d343908719104e1e8c2178a3f10f10be629c812b8c6e1b4a076ca0d0572217400180d70dba28b41ae800100a70b6417c82d104fe2132000c00100a605ac41a82b501da1d14387875502560c941ae885d0006035c010801f022a1d2c3a8884d0e3a09fc40e82d105ae1a1c18181cf104616fc42488790ba217742f38a2110da21a442c88710c5a15ac1ef85b4945b28b4530c301145528b6010801f022a1d243a887210e3a209c40e8a2c94bf1afc3bec7bb0fb91d2e0118021003e045414b877d0e95297612e808a94b7156452cc7190fc1285e1e3859a9413285c41f88370dd621c434986d70daa14ec29c8a0894af006c06580b69453008c00f85bf0c1e28a23bec8250ef9295634e84e294a718940364a51938e1daa527c115103a29363f3875085730ae442e4a4b93e21f72524c6c1148f20b438c8787057529163c18a4390521e7a520c719102d28de40b88190f4528063cf850707310ae642882e50006008400f811505720d743a8871d103a1d243908827145a28dc3a687190f46280451fc69313e628f63778a17943221924f9c83f003a0e7c19f867b0d6a1adc50b886885731d4438e881d0e9a1c643f087490e42209c3c182b913e528ce34d833693e727cc519887914770dac15d49f38dba27cc43c8a3986d61b0215cc2b90ea21c7440e874d0e321f843a48721104e28b45198a3790f210bc43a84b110ca28d637486c0946720fc41b86930daa1b5c28385290a7614e429888650116)) (q (ReplayFast.packedGroup 6 0x296434347778b7e173c2f08776907f070c576408d91aa142406b887d011a20fc24b8b0d8f8a2c2e41287d114f52c16349858316162c1436b410982122c0a585c0d700f222041ae837b11922c2c46a81010a12130c24b88ed0f960b9c3f3878b05792c2e1bd8079110212b425580fb14e623b40568b030d260d4419d4b098fce1f92583c33309c92c1637986af0d360cd44768281160719f44624ac981ae2b243ee4b01850e0dec34d833495ff12fc4684afd898612ec45e88dd15f706445668af90aa5080e22882030f8d2be610487dc8b07160c03e807909ea13f429f4af788a22bce35f8a578c8a20f6413874b90521ffa176c2ed15f1160e2c1807d00f213d427e85428e431bac57045838b062bc238ec71d0fc91c6641e87210ffe191a2c1c67b0cfa238446285310e961c64349846900fa01ec03c88811086295c35586b10b0619d4140828505060e1400d86d5077618ec1f183b08b072204421867913be15b42c1801b01960ac252bc4a30d2614c4234807900b62bdc52b814306a22bcc36786b495ef11a444088430cea0a14141801b077612841d84a579102210c33c89df0ada295a579c28106691d2e349846900f2220402d884304fe19e44ef856d0036032c07b80b702860dec3a54a8785fe2be238cc5290d262374273809d01361bd45798af7150a19ac19f85bf095623b433d867d11c2231430083511182233417e8687102e1c643d187e1150e064457cc4ad11792bde30e88e109562a9257ac31901a20c72579c52911ba1bbc578c4ab11d92bbe2ba86788e37167c3fb871b0f120aea576c67b11c12b2e56585fd0cfe2382575c4b711792ba604e809b0cd21aac3324ae78be219a2572c1910aa52b8e0ec859c95c311442a74a478dce0dac523884895bf20b43c3c8190f0d2b764168adb90321fd256cca0711c11c76555871d10112b5e3e587e70f1515d600a80170ae9279e44088430ae2279a56ac6690cd618b430e88e50b86238252cca59102d2b4e139821095a308244094acf80f2016c05a8140959b038c24b40b180f2220405880fc959719f44764ac98e421f0c24b4ac784e6191a562c09b012e2b061858a70957b1ba442a4ab989ea136a3b8c771156f22f42618aa494270c4434847718ee2284c349867b11da1bcc55c4a138ee2041403c888111e2284c55b88dd157a236428584890d6e19b4337848b0cf619fc47688c5097e12ac06588d111aa03f456087c70e3220b437486be958716fc2f88a2511c92b0644088430926125c1e383cf01c60ec447288c9003607dc4fb4abf83ee16f255ec77114261a5455cc4890d6d2ade25d8aa4942723c455b869511b2284c46e87011549284e2858ab911d2284c41387210fba2a9436e84bf11a22aee0c889fe95731bfc5524ab78ee215dc02f805d0cf623b437f862b09121ae255ac6970d2a233446c89c186ca2702542c6930dea1ad23b8c771154926c634986f50d651ea634986b28ee32a5c3b884bb11b91dc6082833f092202e403d80791102017c02e805b108619fc46282a9054e0a840658351091204fc07e88cd03221dc434988f107161ba41b282d1057226c4419839f0e3f1c7c3d44771832212fc468867f118a15e454288c10ee2141c2848a7711b12a162bb809b012e017c02e822b150a1a24559c62b0d651dc62ef804105f604543a4874f0e421c6c3e18771092e083c07181cf13ee2322558c69b0da92abe183827f05552ab6228864495571bc4554c4510c9d2a9e04d809703e208822bcc579154b19ec4764a95952a0fda1dac3b507920fda551c0e315430d7c15e4a9f8132025c03c888101a20abc08f828504fe040a54ec4e7152b0ecc2474a87873e154c1ae83650a0e1b5c47847b985060a1400d4579950e23040d888c5035215e454a8a97097e12ec26188d111ba22f42ef8041153202e417d8191022a1d3c38d87b907ee0fec1e7845111ca23a454dc5f10dfe1a4254cc2b3055e0d4413f88cd11920bec0c8835f01c60af408987838f0620a43a44a95952a2a5e25588d4952b0c4c45e830711921a3c16c80e3097e12ec46888dd0bbe01040c881130e921d3c390871b0f861ee424b849907f6143c1e7845111e21dde472877711d12a4e37986b295230d441c5476d8eda1d32543c1a90136025c54388e50cf623b42fc822b06222a3e33f88c4951b1a5426d40bd831602f408749cb939601da545c0e309312a1e54388e90b8206a404d80970cf619fc2bc88ed118a0c4425f84ab0976088446888d511ba073c1e784510b3a2a261ef83f28f5f19143d787fe950f06a4542c09b012e19ec33f88ed118a182c188822a95070d041cf4a818fee038c38d8789057d29fe0e7859c8eef027404d86f50eed1c9e393805894fb141c2b4470b86022302384c70b0e1129ee117823309aa04940948413081e272253cc3650d8929de23584de94eb1adc35a8505144129ce05780fa94e307c41144a6f884210742c74a6d83ea16e2504c3e5141129ae280806c947f28fc53589130bb2259a535c5e50bae246a534c6310cd128fe51f899694cf23a437288f094cb16fc015802d10b6174c2ef8a6390de21ac530c56b0b25294e255897c947f25ac2ef891e947b28cc4b485df123928ce2e285c71225288e3498695134e142c4c349cd89f6273250fc6e514331a4c4d34a0d83d20b4a505c8070f71) (ReplayFast.packedGroup 6 0x27724f6c57313d9010e00f8042818300840604453812a114a022c01f0089278633889e096ab02745aa4ac58bf22b1250fc6eb143d119e04e846687cf00fc1f343eb807e0faa1f4c03f07d1012e01c804a88c302742304465813a1192231c09d08c5035601480d484f7026c13d41938132064a023c039008d065e04c8196809300e402449eb807e27aa07ec03b01f9040601d810081ff00ec07f41fb807a07ea081c03b020509f604d827c832b02640ca41ff807a07fa0fec03d03f90f1601683c4839b00ac0e641c9805607220e5c02b0395071e01581c6970f0644178839e970b110421c86688877198c21d866a970727f43ff4b8185be273a5bfc62d15612df63be85568eff20643bf43bf877e165a398c73100ed2dee2228556900f145c2494805900a201c3f14b7994ae28b25bbc807100a19125bac0e305be0afc56b849a84a3094412782ba96e720f43234b7189ce154a5b7c05715992db60e7822896d71d240894b698c0a1a423f8c6450e971d2c3f84b13962616725b3c3bf0b1d2bbe05a8aee96cb07c41674b638bb22b1a5b0c37106552d7e0fb82d6948701a4033862a8e6b11ac55c438981c61cd45454387871202141c347c385ca0644566839f14861f0a5aeca57137d29ce53986c08feb1fd440c882d0d8129ae282850300d913fe27f8a6a96b701a4035835a96b311442e5864496af00b42c94b55884211825a9c2e316a30d7c15d4b4f8c16284a38dc1d90e35297601e8a5c969b18d45a5c37d0da92d2613b86350cd12d1e0bb84e4968b17f42cb4b438d6619ac0b1824106b52d0645a808a967f05642714b3d8822103c11889ca8e6320843984b3b930e12fc4b1476790d61d9c4984b39805200b42474b3786f60b5a59ac6f315d12cce31f8664966309cc3274b2f850e19e2596c2150b711fb640c87ec8e9b20643a64a7394e620ba595c2bd13ae166a3dbc8190f6d2ca606582ac8f1b1eac3c64b2783861652592c0b3027d0f66421888107b12c8e2b58b2184fe19e23dcc84311021ee433c4b1f89ea023258ec6f50c5a2ba258dc9d50f912c663df86be962f2b643d24b0b961620aa58ac59b16272b7435f4b1194821a1a582cad10d0d2bf61e3849295d31a4c3694ad9900e201256ac5cb14492b0e1e7845107e5287603d807d0ad618ea503c61d013a026c37f85fd0cd520fe2b581c30bde164a413c3650d81205e1e787f78e661afa3f2c0e305ca2b341b5873595ae0af2058c0b11439023627e808c8d4b199c2e488e88b071cd403b4329879e1262166c5e90b1d023646c85830132025c27388dd09120234166811f095a130426182d911aa23444768509065223c43bb86a50f8f1bbc34346a58d26205c40c87e10e4223a437a883f0da50ca626188ed095a235426088d10dc2139c28486bf105a209c40c88290f8e205c3ee84930d0e0fbc2a742cd91ba023423d8583013a026c27388bd059a23b425f84ab11a2235428487e511e2281c37f87f70be219ac35283288fef23941e784930f92201c3fb8ad515862ba256ac07b00fa18fa194c6ff0a12027404d84e70be21a44335861d0d62238456a88c9159a1f143e588250fce1f4441884d50d920484194835d0672233256ac307151d281e478850911d2299c4f3c45114be153a3f2c4ab11aa12fc46886930de61b4c36b883f11d2279c3f28a0711ca2a661e78a8389261f24539c8070fee166a503c6f30d221a4c02e805f0bd617e42d288e10c56230433c86b5008219fc462829f15311f9616c84bf11a211441ae84ab11aa0644378855115fa1f9446487e706f60c1c3d388cd150623124f3c4ab11aa12fc46885bf0bca1a44460830b11921bc457e483f813a026c31688e5079e124c3e488070fee166c2df85c515b10b3646e86ef0599199e04e809b0b7e2b52166c66711e222f424388dd09ce279c4748a07107e12a446a8509059a20643f08ae4940f205c503881911aa1f8425488d114b711440c8855893cf199c4788693117a11ec46e858309ce1bd44f3881b100e1fdc50388d50952234425286d30eee0f1c316859b11c9281e40b88190fc2142457249e78dea027404d883f0cf623842ff8a06907f1a0c46884cb0eee1d4654386868ccf22f446e84e70a161b8452f8ae485db179c34342cd813a025c3e3881709260f1c20685bf0d0e19ec18088e10c0e230207dc50b0d7d023606b808d11e203ec28584ad0986235447686e1092e04263e587e710621afa07dc08d11e2142c06b84e7117a03ec46a84970f8620a43ee86e915c903ee45e848708f6139c25484ab11a223b407d86ab16062a1c587867b0b7e179c47085970386230207dc8f111da22f403c888109ce03ec33e88c5021229cc33c86a9055a0ac441f831c82131b8413f867903222ad43be855281f723c4370809d013601ec03e80fb01ee279c31f86bf104e20a43ee867b0e422384474861d0ccd03ee47886e101ae01e444088c901f60bb405682cd021223341b886c315be0af2084c6750cda0422166c07b00f20e32046c47b0b06139c3498b05119a023425484ad0956234445e88ed150e296c36b82cd0cf21d44472856b15d90b3603c8881059a29ca52dc7770dba1bd434388e9102e11440c88a5a8ea31ddc45e80d703221bbc343881b102e207440388190fce1fdc3f087510b3615641f88112961f0644377855310fb))) (q (q (ReplayFast.packedGroup 6 0xd54535806d084a1aca631cbdb09ea1adc359835306aa10940364c61826e138a62fc1c30b21317613985e30c99316e15e8c5306d21cc262cc30713ee0b3c053837901f9315e46e8011001e206262ac307059d314e15e8255057d31460f8830b044d313e2c4858b08513136008801300750b361e182cc9897025404783fb119d312628b8974988f029c06a4c458c3a2602621c7030d6d1fde1e587f69883175448d4c3f944a216a61ecadb144930ee04a80930c9930e604c809d163e15a21b9c3730d8128563138a14986f0d045e34c3585f606441d14c3383a61672618cc0f091d30be1b28c08980b17b46024c2d8e4a1caa1e4c3c9092530ae0c781510aa530a605c848e962b15ac30c43cd879a2c52137c26f0c8d112604a8448977b0d045de41878aae2f2c0c389ca984f2e542714c139826136a612c47918470a2c33c4c218bd215ac30e8590983313ac60c4c1f86ca30761a08b86829f1144570814f0aad306e22686449833049426a4c1780820fda60acc0f09c5304e0bc84e28837155c20d8552982307e42de4c0f82ae02a406a4c0d86561d7c3d04bb3806e00c45d98896888f111c1e583f8981716fc2ee85d10bce24c44998c05125130260c8839e980f2314007801300221ff2602c56b1451300e00887d0980300444084bff8142125a5fec4470aad008625584c311f90006010801f000204425fdc6750b6d2fe61e085968147028c24b4bf78b9e24725fac5d30b412fce34a86b70d6a18a44e64bf186be25325f7c47117de07dc252852f17c52fbe0fb83e517c52fb6047809304252fae520879297d322f425b88d497cf17f43484be5868206241cf4be38026003c01e4be180820fea5efc56b0bd216423ecc3e30995113e227864489db01643ec84ec97bb2f5c1954bdb8d2a13d435b86b308d61cd45ed815f09c602a45ca4bdb849211ac27a8b390d2a123c2128b3f00d92f6612281c697af1d6c4194bd58bd629825e9c8e31156272a5e8c5e712cd2f3e0c88112979b075c0e9870c979713a4225854e9793164c2c78247038d29be5378460978f09cc1ce4bc581e20b425e1c27310c52f063e98a7a8407080c2494bbf8e3e20ca5dec27305de0e725ddc37105792ee621f83e6976f09a43264bb58cea0b424e4c5f10d2104a609489c8976711441fc4bb1812a02442ab4baf931625d4284898091b32364009800f00221f2a3aec75d14f51ec61d8842508461aca003c03708620f5c00387b0975b24b4284892a97570bf4179890c85c30b8417582f712490b8648682e1121d2ea65d48bab12fe145c4b94bab8a16143c4b84ba9932625f428489889447288c4c84ba78a7214ec0094449889e11244e54ba582f205025d1c3c30b292e8612f81a6973f07d42de4b9d80fe020c29f4b9b82fa04025ccc43908cd2e5e0c88554972329e45c84b9582f204fa5c9c77111c12e46424893a96af00ac5ab4b8f86e21b0a5c6c45100820fe25c5c0850a892ad60158029055d150614186788a7b1504043853c917305f407e48b595ae0afa458c17d020522b62b885b4915317642f18998914b0a0c33c81a30555012e04b804a9143228448782e511e5228617d82e311ed2276004800b0521226647f80e312812256142846f0cf1221600a8285110910162db85bd080a186a448c02b00520aca446c03f007a16f2444c945061a240a442c0cb11030abc1568245039121fe1af82e30739218e0c882fb074920ee522839c906f1ba455a48298b82166a00dc8730035209642f88249043214c410481990ce2062408c8771021203e43d880e901b216c40647fd909e1ff23f3c8470fcd1f6e43787da8fab21ac3ea47d190961f423e7c8570f9d1f2e43187ca8117210c04547ab90861eaa3cec8410f3900e60138038805f20e40174799803a1e62025c0270095011e01380468093009c0244043811e010a022c08f0089010e0188042808b00c4022408b9076022a009c01301150046008808a801f003c045401b9162006a412c89d00352086448801a9033229400d4811916a006a407c8b90035203644c801a8ffb223400d47e7910a006a3edc8ad00351f56454801a8fa3222400d47cf912a006a3e5c8a100351eae440801a8f3b21fc00d40818102006a03fc07f003500fe01f801a807b00f400d40398072006a017c02f00351e6641b801a8107020c00d403b8076006a02cc79d00b1001e3ce800680ef1f6c03b472d8ffa1cb238ac7fd0e291c4640887108ec320443b0473f90221cfa392c8110e491d8e41087628e8720843a140a5903202923c8c8250fa11d7e41287908ebb20a43e7416f8f5605ba0aac7ab02a91d6e3d587988ea71eac3a9472f8fce1cba39ec7e70fa91cee3f387ca8d0320343404739901e1a020b7c75f02dd1cde3ae816e82ab1d6c0aa40a58e760292397c73d014901de39c80768e5b1cdc03b40598e5e0162395c72b00b11c563968058800f1c5400347118e22001a5c4c5c911d221cc2df85d1123e070c2e7896b0782164c339856d116215bc00d80cb091e19d415881630b2e0924213806c83bf00cc0ef4aef81662bba515c47914551d9e30e8766817b0bc405e4a398dc628e25afc28916bd199e37a866694db15cc53649ef807e27ba13ac09304e902fe01080be8367008c0d940eb806603aa0f1c03503c50f5601b83d487af00dc1eb49dd8d26) (ReplayFast.packedGroup 6 0x1f2c28487e5092e21ec3e686f30d261e3415e835d06be1b5c3e78ba506792dd61e78b749073271c3ee4375805a00ac2df85d11071037e1ba80df05792b465688498987f00b401586010b2d2f96016802916af13d4586c46b091d0cde28586c309aa0d7409083368f371c543cd4b0798f22042531c85706e2143c2b049db8f1a0afa4dbc0e9092d22462df802d005617542e48a6290732984437432d83b2276c00e82d905ba019655a884e803b0034005800900ca20445ab801b003a1bac63b424d86c62f9200ec00d001600240328811003a31ea0a6c50915c1007600e8c7680c70e8c0a6839c804f1bdc574401d987e00340058009065a2c3440989c7136e0af415d8b57003620e400e8b0708a220340138063089203a406f8825096a211a031c9b7001a002c004832d161a207c38f818f073e0d141a48890804f073c0318027005609340ea81e104fa212c43785fb04492c1e1968b0d103a2c245834c3f936e00340058009065a2c3440f871f16ae006c1388c8307392c1e33b802d005200340058009091e13d427387cb0ab2153c0c88509187d26de63a887b160e19c41ae89b70dad31d6006800b00120dc43e782810ffa0034005800900ca2ce633e8810960f0cb4006800b00122c3440e8b0910362b642838b0716ae006c323864518ea219c59c800d001600245868813138e09445ab801b04e2320259cc18f1671320e006800b00120d0c1a38890990300340058009161a2074584850716ae006c41c801d0892062459ccb390aa531fe1358646967319dc59c47f78a3a1fda63ec50918dd31ee410827f18f319f43fe4c7790ce31d633b802d005213f42474c738cf62042583c00d001600245ab801b00ca204433a85bf0baa2c1a61fc847095a20924dbc00d0016002403288110cee19d40168029005619ec4db886a96ef20841b282870f9d0cb6006800b0012019440882f305ce0cb259cc4e716712d5e006800b001201944088675005a00ac33d886b168f18742ca4b0d801a002c0048065102219d4343867b0b7e2c1e5ab886a94cb14ac4ee49a98c6a18cc04548b18cea16d444ec5b90c6207ea43fc063004e00ac113822b04ae09f2420c2730415019625584bb00c912de139887e80cb12dc032887b10be219c004800b001a2c1c45884e7097e216c42087db079e1c3c38b882d0d7e227436e8690913b16fc5414841960e00340058009108217c400d86e513cd2106583800d0016002434886dd0dfe279c00d44b790be019443d88670012002c0068b070cea130c34787e716ae12dc435871b8cfe1ff225bc27f0fca214a196c82104fe213a165c54f03cb2ddc3f1406583ca0b6442f8065050e214c45880090016003419686f310ce2c1c3388675097e130c347885b0fce2d5c0718acd10d61f343c682bf057a073c1ae86d508820f9c2dc87db079e171454141e590be0024005800d0de6219c58386910b7e07943ed84bf1532216a0f2c00900160034379869100ca0a043fe85eb032b19fc435406590be22c4004800b001a0cb4379867105961b5422081e50c7218b4045817d097e130c1f387e700ca065434885ad05a9065633a82c50d1e16e2032c6f30ce219d40318065032a12dc35a868f16ae18aa0f2c0090016003437982cb10be22c41968867160e1f6c38d817d097e130c42d87e70e1e1f343c681e510a6227425b80e305b20c4415f81d90fa1079642d870f0f9227541e788410d220b542df81e49083216c1e7800d0016002418587d114ca2a0a38dc85f11620cb4379867105961b5422088408597217c4588009001600341968867160e1b440bf82cb0fb61c6c420c4f50a7d1c6e42b84e7108220e4006800b003a002429a871a859705fc33a89a9011210f41c282cb0b7926a633a800d011609742db85bd0bee0f9a196c6f30ce219d4031802d00ca00ac59a86d704c20cb44d486370c5a022c1c181950d6a18ac2f5859293530cb442b8867160e139c4208839001a002c00e80090fb626a438dc7cb097e216c586870e865b19c437986d7166a09841ae867500c600b4006800b00ca00240158281050e0dfc19687fd10a6022c35a82db0c6e18cc3ed862b0b26180c30285bf10b61f441e7871a960f19c433b800d00160024283850f0a1221ec3e586f30dae2d1c58389a98ce21bcc36b86771086018c0308065187e0e0c4d484e4987f19c437986d7166a098461f8385010e18ea61fc6f9187d2d1e33886770a0e143c43d86d30dae18dc31c8b46987f19c433b89e90dae18d43198b47968e022a458c67716710656030800d0016002444e8299032a12dc3f34891909e0a043e744b790ae214c006800b00120d7c17284b70a0e15842d5c4ab1049158607182bd0f161cec56644b790a62274448885706be0cfc37986910cee1a4c006800b00122cd436b826109760e14433808702f612dc41284b3094a16ac1f444b783220b942df800d0016002407182bd0f121e1c4ea87a3073e1bc44398b1d0c1230fc3ed4171832e064c2b081710dad065637986930052009c00484c918e612dc458811f02e705cc0ca4c73966a1b5c130838502f605c408f4c718dd2143c5c84c6f8de22b82636c0d1055931ae24c8b1b0b3d31a60ec80e3079e174c0208a8b0f921f3450d87530f1a0844089838f0581319e1ab835900d927e635a86b30b22058c4fc4c6586a6)) (q (ReplayFast.packedGroup 6 0xdac5bb402f80121eac338802f14ea1c6c37f87d51022278c63c402f8012020c27a87cb0f5629ac2738891103219dc03f803b007e00bc3ce879906a61f3c161880f0a861ba42858365094a209458582b88587002433880830a0613d43d58a6b18ce0d4c14887fd0d5e139c44888190cee00ec01f82c30956129425684a91022141c3f3846105e62c3c2df8b42858700245ce808b058619f433f881117ce1f5238dc71b00121eac535867106ae29d437f8c7293c7002433886750c3a26a4535850506ae07143108a750cbe092a4d4c0090ce219dc35c8c6705420f0c24748918ce221fe27e887b8e061aca43bc0090cee00ec01f84a5095a12a428387e715762032439c6870cfa1ff413f82e7104121be2dc87da90d719c4156486782b6050242fc0d302c9216e33d87d490af0ab415883110391214e28f884f86de1b1a3d4c50f0a9d1c6637b87a8886b126421a84968ca7075c2ce410f81c6043a1f4c6f50da906be0ba80fc832b145c35f416f8ca615a2030c509092500a61f484a4801b0384006401d824e0d8c0b7400d8a32125a005c26d035e082a004c009001a002c00e802910d601840ca884f060e31ca196c0d713e5096628b8496832b00a40ca417d8a2e1b0a045c6930dea1b5a032c509092d0076014886b00160024006871b003a2ad2016c5f918a100ae12c827c80530034005800900ca2044014802d00561bb4439832d0c3a16545ef86ed10e61b7403086ef0dc6219c43d8a6502fa0e041c1808a80cb0034005800900ca006c01486f116fd15860fe808501f90196016802b0ac100a6016802b00ca21dc01488730ac318745a24029801a0024005806510ee1c643ed86410ac2214c43f802890a70034004800b00ca21dc38c87db00c20c2c014c7d10b9a00a22b0c06510ee0034004800b0b7e18143e8802984e6191c0058009001a019443b80290ffa0bbc38c856106ba01843ff880b0f761c7c61b87cf06f61b0443d484784ba07f238cc02d00562f522b0c64100ca21dc030800d001600243ed88470ac21c64185887e8e33073c006800900161f6c3e882730b9a1c622b0c00b00120034030801d059e0b5c16c830d0616035c3f387d104e6173432388030e9a003400580090ac20104425c4bf101915862b08112908f0034004800b0fb6019443b8061003a181430187d1108e07f434782ce908f002442d85bf00c200740428847059e0b5c18684ab01f9211e0058009001a00a43fe82ef04e601840e78847061a1f9c02089e30421211e030801d108e0b423a5c59d0e961932423c0d70956217c1e78c6a8053018400e802900560c1c15748438d0e207c38f8bc68b57206c1bacad9158d0196016802b0b5621bc53085e9001a002c00488430fa201941ba868710362b64006800b0012211a2d5c00d0016002442187d106ea0194343881b15b216ac423cac7003516ae016802b168e1664006800b0012210c3e8806506ea018400e802900561a1c409881f0f761c7c33e884f055e0ac418287e7108e21ec41385aa908f003400580090fa2019442386f502f9211e19f806106ba0e041c1839f01160644532886682fb19b4030801d00161b5436b89a90c6a05f40fe82d680cb007416c82f700c9210e006800b001231e4030801d005200ac18182ae865b187461f425584aa093c1ce4061803a210c014802b00c2213c4238873112221ac158832d10961d9c61f432d801a002c004832d102222444358375108e21cc42b8853005618745ef8c7a912300340058009065a31ca423cc77001a002c004832d10221bb44488687108e219c4298061109e215c40989c7057a0074014802b055e0ac419f881f0e3e0e74139884b061e1f9c07184a71049211e006800b00120cb440886ed10ae31dc030884f003a00a40158891055e0ac4343833f103e1c7c1ce839f04e60644425830f108d215e006800b0012214c0308857109d0cb6030884f10a600340058009065a215e1af85ab99061f3a196c00d001600242d5800d00160024030884f003a00a401582af06221f44196801b04e60c4c3f382b1067e31dc42980e3057a1e1c3d1839b0ac306445bf432d801a00240058061109e0074014802b055e0c4c3f382b118ee214c196887b06a2158442f8a6316fd1586030884f003a00a401582b10012002c006835110ae214c1b582af06261f9c19f8c770962219c3748c2f13fa1e7a196c01d005200ac030884f055e1a34429800d00160024196835d06be1f3c34d8ab10dae2f944d4432d801a002400585ab001a002400585610fb60184427801d005200ac15783130fce0c443e88c7710a60cb443384c518d2216a196c00d0012002c2b087db10a60184427801d005200ac15783110fa2076463b83130fce038c16087870f461e2c52682b1067e06441cd8113040e0cb25bfc4bb10cd15864298c77003a00a40158061109e0abc255885f001a002400583130fce1a345bf856116392dfe429800d001600241ae835f16fe1f3a641c01d005200ac640c35105611586283856098f70cb43ed4c7780c2213c00e82d9156931d61398aa897cb05e419e4b3986fa0cd211cc239073901860308847001a002c00484c316710da616d836901d20af25d2ca37073d147628e83cb09250186006800b00122ce4006800b001216ac25d886710a60b6c00e8061001a002c00480e317ca) (q (ReplayFast.packedGroup 6 0x2314065867505b231a415788bd03861c2a61cc09d012e0f042064b3398ba09cc2a683a4895f235457588ed0ad615bc2b687ab098a19cc03e8b330dee23c435f8a390a0e232425780f700512cce61c8c3f1665199604e809b00f601f430e86650cd61bd431f4b338a0e313447846678ad6239457588ed013a026c03d807d0b9223a4333861d1665321609e833a98d3026404b82d9023e03bc17388c898cb03142654aeb95fe01f458f86730cda01ec03c8c6511ba2bac28384db11b2142454b4aeb990a23a463288dd08a231a4470856b11ca172c26286451006202456d8b09144a155c46a819115d5320e56d8a25152d319663488e10ad6239464288e90b9601f458f86730cda01ec03c84b111aa320c1e78a830abe1bec26d8c6511e132166348a0711c1320e58f809d013212c42b488d518f7141c54c4c779726123a634c577163e017c5c98c6898e70cfc14b4c698ce612fc1d6848e989b131435f4a1d827a138a1d6c3ad0789131636e866d189a23b458f86b3013a026402e805f18d223a4315856b11ca287453388dd096213142b488d511a2141c4374a1d98d223a402e805f0dba19b462688ed163e1acc315856b11ca287436985070de223742628c3f10de2342634c6dd0cda31344768b1f0d6619cc5038b93097e123c633c3ad13c1319628b88d898c719fc6034c4d989a1bb44744c518cfa301a626c6dd0cda2bb430e8b1f0d6530fe46a852918711da6104870e80ef01dc3b481e2986f182c1858690984f20cc38f839c908f0b4c42382d097cb0abc155815f17c92fce14082ab17df0d341a7806c97cf0a0c2b782af055616442c9815f084a2f96124806c97c70a34147882097ab109c0b1806c978f0a04636450196fe1a5c28084ff0c422e761a986b496ff1a5c35b86b306aa18825bbc6b70d7619bc338848f0b1a0ac25a3c5f503de16da012c8c90022003c009882080470094011857a9687032c0698140961711ac2714ab5917a0044009800f0fcd2ac616d82ba94eb05ec07e4a6b82be0352531c929126a21bc4954a598c0a182c02e805f0c55292e13889ca944301ec03c807d08d6124c28488d8801300246314a1580123192501c00918cd28060048c4c93f3002450a49f3801227e24f1c00917e527360048be2935300245f740818012020203fc00900fd00ee004803a81070024041403d801200f201fc009007d2236004888c90ef002453544ff801213fa362c00914e918860048a20866300244e6429980121882036c00900d900be36287d5005e12fc639402f801200f401f8675066216e43ed86c50faa0a64338880d005e1adc36e8877102212ac26184bb0dfe1bcc41287e71032006c40783cf08a2064428788291496155a017c677053200bc36289e1091e1f540af82a101aa130c63943318d8a0a6401786710cee26a425f84c30d12278435b848f02be0cc24f0c425078926a640888778d8a216a437c5cb15311b1600482990cee1b1440884bf101a12ac412802f0c3a006c3d58a150c5219d401e803f010200e425d881908a221bc24783b30b0e16e43ed85cb10e70f3c544859a90df19c433a848b01a6057c35b868d0d1209f41148bc88d8b002401787ab142a0a6433886770d8a21bc25483c10972123c5ce815709c521be004880d053200bc30e801b0dda21bc33b8675007a00fc439881b15b2275443b848f0b0e16e43ed8765104a19142538451103121de0048299005e187400d86ed10de21cc40e8b090d8a1a0c3d58a150ce2033c0af86b70abe206443b84ca8d8b002414c802f0c3a006c376886f0f56285433b8675007a00ec01f84a5104a26a44068873103627543b287db0b72161c36249a98cee0f0424780d318f11b16247800910de00ec33b803f094a209443988130f761a0c14c867102be033c0ab86b70996280c37b87cb032a203a358c4c101a90cc615080d48533002401787ab14d618a43ea8c731096002401787ab14d618a43ea86ab0ce21ac453a801b09fa206427a87cb09ce175c14c88250a121bc4165c45105950a660048677007600fc25284ab0a0e2044375872114b221ca017c0090cee00ec01f802f00360a6427384fd10320cc440886eb10de21cc40e8b090d8a209425284a90a0e1c8440646c586622044017801b10de0a6427e88190dd621cc40e8b0909ea1f2c27385090e42154c40684c103221f9a198c29909fa2064017801b09561bc4412884b00120a6427a87cb09fa206428484e7005e006c33a803d007e114457087e10fc61c5c56c870f0fb616e4161c5bf0c890a66004802f0ce219dc01d803f0d661b7419887cb13521bcc380880f0532206416184a50a161b14412882d0e2e12fc4068493001219d401e803f079e1f6c34485b8935320443d5867b0faa26a463c48b1848209f2437c0090cea00f401f85bf0b9221ba198c0090ce21acc35c807f1162157c004807f0ce21ae445886b3005e19dc14c86f306622c1c1ac8c26866319c433b833109c5224613282248533002403f80830e0e12ac2a2402f801219c403f80831122206401786b30d7226c436e86ff067e203c40882c3053222c42a284ad0fce0bfc0c88a01073d22c6338867709be278438dc159027d0a6600487ab101e0b0c40c803d007e00e43e5850b0d8620b4520867d10e61ff42df827f13c60a7c14c822711621f542e187da8587) (ReplayFast.packedGroup 6 0xf3c03d807d0c762cd43d7c50715051da61e7809911ba114437287ae811b16fc02f88e1011a17bc2f4876911d1271602f88e1037a0344247846f08da1eaa3b4c8c10217026446e86eb0216200c52082fd0d0d042e04c8aad11b9023604e88d50d0616fc1f688e5011a23a430c8769138a026446e86eb08a223541e7809b012e204c3d9868707f20b6433e8221118a073c54f8c6b021622f23b4c08d0d060fb430c805f11c201ec03c807d03863142161c28706f60b3a046c09d11aa23941e7809911ba16fc02f88e10c02230404688c905d61f1c0ec8a271035023603d807900fa31442df809d11aa239402f88e10c0228cc161876911e212bc2ca81bd154a02344d84aa5895e1a6461f8b208ed3026446e86e10a1e1a1c3b4881285870bf4460409d80be238425782c311d217f430085e911da2304519809d05b20bdc18082eb118a22f4464827f01e22adc2ca819f108d027616188e900be23842fe8601118216fc55288c51566017c47084af146616540de809d163e2b2e068848e956f09fc078830505a52ace02f88e1095e28cc2ca81bd013a22f402088ed0132237458f86ef03221d4440e8a4d18520452552c2c3159623a254ac01501a928ce02f861d11c10b0e57885bf05862886520809911ba1bac3a8429f895e01ec03c807d0cf20a7c62842c39006026446e86eb08a20b0a4edc5e5155926ee1dd848e8fdf034418782ae8fd7017c47085ef095e01f423784690f560f9c4dd44c7851e131a3d2c05f11c201f458f87a5091e0eec3d583e713d91e9602f88e100b6130c245883f01a91e6e34d86788ee3026446e850f152d15e60d281fa896716844ed87fa86970d4435c40b18f360d2a02fcab700be23942bc87eb0fde082402a80b10cf619fc47688c5163e12cc47484ab097e2d3c46a88d1118228cc1e780410ee2288454a40b1816223c43798aa48af315e402f88e50f4a23442e28577163e026446e807b00f201f42bd867b076623b463b84ab08d6235446c8a598a122a623d2c4bf154912ce04c88dd0de2064405888f10d262c7c37986b30d6e2acc19f805f11ca17043208351119a2964464835f073e1e8c3d2878715b2273c32288d508a212cc4684a5980be15dc183869114b22b1625f861495671bcc16c869105f62964460409d88ea11cc3d5405f8cf623b404e8577163e02c4478805d00be1bcc3498ab2813b02c4478809d15491d0638a8741017d027637c809c9443026446e846914422352107c2bf14a2083a51ac5df032209cc228871d0aad144e2898bfc81632a9461c80b1146a2b1446085df15fd28d605888e50b8a2bfa058c0b106ca23341ae8c39050e12bc51a8acf8d2e19e251ac2870cde11ac567833c8163026446e86e90162239433d88ed146a235428786c7105a2b6c5128afe946b19ec47680b111ca30e42488be9146a20b44198adb0e3e16740e78469191212bc6434c898132237437486bd00f601e4466838b183e231462ac27f18a9321e34b8b2e816330e405888c1158a2a925c9c2cf151f067c0e440b18aee30e4100867b11da1af4644807b00f202c434b838b151e0c1c16781f717262202058c09911ba1ba461c8a350cf623b4644882f15b22c7c257807b00f201f433c80b1119a321c1a88c62990f1adc37f8c86816330e403c807b0d7a0c841c58a8f0cf623b426184690161322603d807900fa09fc6314a35813228d446e4c3998722a92643cb6311d131a617185c7189b07642ce87fb0f1a28ea61cc8c918722304171836b0132237437484c30d8222f44168787139e2a5a5c1cb8316c530fe23c84770f5530f6374850b109130e65528c3911d201ec03c807d18c61bfc5a74c39954a232404c88dd097e234422884ab11aa30e426188bc9873143c1b586e903220e643ee855695db12fc4764aeb987a20b2573c9c7139d29fe28b870e9497178c46042c185ce0b024dcc5ef11811dde1358a4a813b027404d862d15cd1c2e2f586908a3f038428f849689bf11e409e869d09bd199e2f2805380820bec02944c7851a1eaa04ccc3901321c0447686dd0dee1c0c26388f100f601e403e851715d623622a3c36b139d026625d88ed01320bfc25e88bc813312ec4768aed097623b433388f10a8e027404c8a7f0ad2141c30e88e90dbe1afc4168a410e15199e25d88ed15da199c2a38c3f14fe12ec476809d013215a4283861d11d212f425c88bd11a20bfc3bb84af0dda1a1c40d881315b2082456684930c8e23241e3827311821a962f789b88ccf30fc53f84bb11da027404c85690a0e23943528a990ccd151e2a38a7f0e31151e53f809d013215a403c807d0d661a54253854695d71a5453f84c70a0e2a9e23584da94ff13c404644c791e219ec47088e90136025c57588bd0d7e20b456d8a41098e0b6417382fd05e6232446088c5038608ac55382210b7e29fc47244c7898e1a1c2f088d09873129c46a4aeb96320bfc385c6870bc2199e25c88d08ccb1bdc35b44af95d623b42578aec898b073c11244af95d623b4339856d0ade1eac33e88c5019612bc2bf8b1f091d12be3858aeb11da15bc2b687ab0cfa2314065856b11ca1314339809b012e199c33288e90d0e206c4098a0b13aa1eec2cd859d078e073c61c88d10eca235458f84af091e23741d98585095a114411288bd17c22302385caeb11da15bc2b687ab0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x16c29a8537168114e602d8b030a7614e40074b0f8a0e1b5a581c05b0a7614e40088ba7102121de02d887695ff19cc2128427091d2bc602d81c318be164c2128be495db0dac4d24ab386d60af254bc05b17dd2a4e124824705652a262b885730fa105be328816e950f016c0098c0290db016c16985b910da16da533c2ff0d0d297633a85b9115a292e12f81fa9467123c25c83c489ff016c27f4a2d89e6138a513c2710c8d288602d8011001e004c3e74a078dc62572500c7f90e76143c38749cd83b22fd24e2c3cf15aa2c6c24d49b98bf216da478c0f705ad23b60db8ba091d30a3c14687fc91cb021404483e711c3005c07e48dd8c721b6a460c175118123562f485b68efb1df415c48d18c661b4a07ac0f500fd23360c48448919307e42db48c58cfe255a460c0ad027d22f62e285c112d5225602d800f140122360f682ce90e7098431d486d82f627aa41bc25f00f3016c03c454785ca151a411c6e514591fae02d815700d91f1e01a8bcc8f73173c54c47ab850e31623b8c6e9185d1d964368bd28c3f0bfc58742cd8c3e0b32257c6ed18b90f663748c1e800f0ea400343978c622d1a14fc573173d085634d8b4c835f1a5c411410b8b02319a04dc05b0022003c00987da812f02b40d7408d80b6003c0098011111901f649081f1133d01ee02d8a5c80f300444e6405d838e165202dc05b11a22bb403e807b00f20174628405f8782123a02ec05d11da016c468805f1182023418084c11179017e04682d900b6234402f88e10136025c0e186070455026658c8686811b016c4688aed011a20b4520810b00be238402d88d10132237437786870782017c47084af0b1e164c51981c3149623a2085c05b11a2017c470809911ba16fc30187c711d9023602e805f11c2016c46884af02160f040468b1f0b2619dc151848e8217026446e805d11da1bbc02f88e100b623442df86070bfe1a1c46085ab11d1023602f88e100b623441e0809911ba23b437784af163e02342c785950b7e181c2ff89c50d0e230447488bd103e09cc0c8871f074a0cfc35c86bb0d261c1a046c05f11c2016c46883c10952235404c88dd0dde12bc51988e9145a23c43498679112a11b43d581bd0b2616fc30386870b56230202ecaff00b7016c519805d11e22c7c4d8405d8216026446e805f11c2016c50388ed0dde28cc046805d10261eec10a8b1f0d720d4441388cc842b017c470805b140e0852046c05f11c2016c50388ed146612bc03d807900fa0232085c09911ba017c470805b140e23b43778a33095e01ec03c807d0d261a5434b88f111b223342858a79105a290402e808d8b7e179c4608c5f18a1017604c88dd0dde016c519805f11c212bc343867d05fa231400288c080b7026446e88e9021623c402d808d11da017447285cb106e320c416408d80b6042c478809911ba23a422885e101322374378807b00f201f434a883711b220b441788310a16290456c8b090d0e19341cb855680bb017c470808d0776042c1f6807b00fa18f414f405b80be238404683bb02160f641f68099095e017402d8b1f0d721acc38387650bd616443b886790f7206841ad828f0f551dc62348a268ecb23a408588e50b96023404c83d9163e1acc38388dd08a20ecc4398a968ea30a3433c429f80be238403e8a0f09560f9a085c8e907b20a7c47685e10215131e2f08764853f1a4c58f8a928217026446e88e90de2114408588e50c8a200c56d8a41144a1d4446a410b91d21a4c1ec8b1f0d72026446e84510216017c470809911ba1bc4257875108d2206c14f8ad90b222cc44dc43d991d20f6447685e10ee21a4c263810b811a178404c88dd08a20ecc46a867d118a042c47287658eca0f3c544410b80be238404683bb0bc20fb4257810b0f721fac460477191d20f6447685e1013223742288a6711aa131e5438a2087b3023423e84c70de623c434f88e900be238404683bb0b0e163404c88dd0de212bc04d809700f601e403e86790f720f6460388c90ee20b6c4248a47105e073c56c822513b62302263cb1f00ba017c470808d095e016c55986930d6e0eec23e86790f72131c1ad4ab380f601f431e805f11c2023404c88dd11d211441f683bb095623541f38a67141e172c4724aa58d2619e254fc4690cf1288604c88dd146623a422886eb0c8a1e963c78686842b2c0c476408d895e017c470808d0b1e28cc47487a511da178404c88dd0dd6114410a88d50c8a288440147a5842a2a5a3b4c04105f6084a10ac08d07da017c470809911ba12bc248876911ca163c51988e908a22a7c10a883f118217945528a66842b0fb404684910ed22394257805f11c2164c54f8ab30b1e28cc03e8bc9042a0f9c00b83af0f49085602f88e1095e01ec03e85b9141e085431e86f316d12ace257807d0032067c1f385b8954b12bc02f88e10d262c7c37986b70b26289c24784c30cf202ac1518a6a94cf23a404c88dd11e2299c5bc4a9f81322374257805f11c202342c78a3311d211443b488e509220fb447686eb0bc22a7c5bc88f0953f12bc02f88e1163e23b42c9807b00f201f43498a27091e19e41518c50944f12bc03e846f08da0f9c3d5819f0b711da6046805f11c2026446e84af0b1e28cc474809d88a2172c5128adb10061bc4322408d811a23b42df809d11aa017c47085fd11d217ac472876911e2) (ReplayFast.packedGroup 6 0x10244604d35977e1dc267ec17919f9230627a8a8d0a0e1a5469a825d0b7e0f1427180690d7204845ca88c10d660cfc5ad80a901661b7469d8d3d0bea2bba69ec88505b233c45c8882d105629043af868712ba2d844a54d3b9a76185c1818d29042e0b5269dc6790b520b5a69cc36512ad34de1e2842309b534d627a89b09a67003c09f4d31850e0cea199c281066534be0bd88949a5b0a0433c4b7592aa24ec488895f124e253c4ac895111f207642878b749a5734ac37486e7131d34ae4c986f1134934a61818d229a4f254407188f899ef33dc49a4cfb84c21b4a611c9910de2268a26ec3051a450976243825c86672a5c158425d84ba137434e857f08d62c2c199867898131a7426d4a1d8d3a138623c8a1c89bb137412e857f09c230241c3838b19f61a5435c84e302b2308c09f4d258656257266dc9a712da25ec4cf8aeb0d81000600088449813097434c846b18121b3c59f4c098d32136a276c34106550e16044838484bb336c26e846b06ba16fc34a86b916161acc19f81590dba04fc46084090d12005c05983c509b62d6c28386cf0abe0e2c1c3808904ba15142568a0505a60b6427686c3105a20cc520871f0d0e2644604890889db257c27689a69a4709fc1574d2195be1b2268fc4090c210ffe1ff8d1d87560f9a68dc9570cf6257268cc30f0559345e34c8aa69a2b003c00d4d1385e60b6c4a54d118dc2263a687c9a513261bac4d34d078a6a136c23b84790105340638d86b899fb02a46804cfb88ee11e404044e199b633ec26e801100f633f42b7858b1a0e2c2c27081590d7134364d1899f12da252c4bd890901c6271267ec40919f9341e3368d0699fb021467e4d0b8cf619f449844a189420f9a684c37d06fe0042197c69d0ce61ae419784e29a0b246c4ca89450d822b7457144e19a0a13760bf817709ba19bc2704d0580f63414683c671034d341600a807b027e138c33b81a69a070e0c1c080109a03055c09f4cfb810e336c0448cfb071533fe499892b125e24e449a8929140233da67ec019002a0f14034813f0d2a2c2a67dc46b0d3214d426d4cf98cfe265a263c451098d33de499892b15aa24a267ac975132a28944b34cf397561a1a678c741134d33be33e893899db0c441554ceb931a143c4bb4ce9934a25e4287898e99cf25e4672c99d150626741e7896a99c7266c670c67f127116b62d681a699bf25ec287899099bb268c33e893499b71a74585832f0d7133662b9867899af1c1c3594cd58ae61d42669c69d154d334633d8930999f0a04607410382ea02b40814ccd8bfe28a2665c28f0679274623c89d0995700446554c8185023202664cc8f05612cfe27a846b13c61acc59f89f8998f19d41574cc5876620fa65fc5e105fa09cc65f4cc3850a0a0c6564cc1837e0aca466c8cd074532fe37687a5155532f62b585ef0b6d04a60928128997715cc2b8882099731a4c37a8c88996f14a458e4cb581de0c7a3c7c28b051200ba257c6870f1e12ba659c67f0fa932c6144807e87d31a4c31a83e8995f0e041c18012804f14ac01343dd8c6e0f72656c3e3007d08e611c8cac8d4b15ac3524c598ae616f4317863100211d0633d899a8a872c242ab415192161a1c40e8b09149a23bc43c89930322187c08a841b02a21d02276c9230b7e141c477887912161a0c4b7861b00823164343881d045e293458484a71326150c0c8861f099a045420d815109d9316636e86ef1326156c621c6b318b2310a656c17f08820984655c00f0026203a11cc44102fe09840084213847209b41094ca98dda2692653c6690cc2090c13d47618ec21caa652c27f06062d920c9c15d0325328e009800f00222092650c27f0606323264fc345089132763918044993708a4113823f04f9326618080410ede1a1a64bc43707cd32563498b2296f32de423984a4946f28dc3434c9394be1552648c1a503420892647c2850506203a646c1f105a5322e28587e48ccb13f434986648f8725ec4848987134625744a5899106be142437887c299131b1462c8c878d6a1acc2818a0299070e040fc88dd0ce20b3a633c6f118cd31de0db859298cf09cc61a4c5d8d6e1acc62cc62314052ee62db8bb90b7130fe5568960987313f438c4c2f8cee06e41ab82b0985318e436a4c1f88d211bc23688250cf619f44ba892b037a2e8e60f835706b22e8a60fc6770cde0ac4600848313f21ae2601c33b02ee0502600c67701a60ac25fec6b917eb0d545f9c35300d92fbe35b86b317d30d544fc4be7881e272a5d1c67300da27e45d14be597b61b141a9887697b71bd45bf4af585562bd415845018e06140211ec517153108e611e823897ab0b8c0e88a3a97a72f4c48d85d113292f4e2e185dd1239016e02d8bd4979b016c5f9450180b614025bfc05b16fd2e9e02d8be68013016c0044a1580b62852501c05b140527e602d89f893e7016c4f949e380b6278a5cfc05b17b526a602d89a88023016c008400f80b6003a009c05b00252de602d8ba68ecf016c3b346c580b61b12310c05b0c4127be02d89ee8533016c14c404780b6011a024c05b009127ae02d89ea80db016c036486786760cd40bb886687bb0f742dd4b4d80b601e40078013002200fc2dd433180b60cc25a3c5090e1d2d06349869513112cd62b6856f10212c7e02d8a030d6a2c6e12382b09633016c0098c009607)) (q (ReplayFast.packedGroup 6 0x141c58684a3095a02e4484819107b2155c49b83f1140a045408682b71295366627a846b0d2a2dfc32b80770d720d2c5868355095a03542bac575051e19e26cbc32f036218342df86170a0e19ec35f882d15b6290467a868705fe12b4481461789ea185a69aca79124d337e04a808f11a60f3c1fc41b1865e34d44cc81b10cae1a543128623066219fc49b8a8d94061ada30bc46b151906c669a8921065e185c34a81b112ba337c35f88330e3e13d435c84b9067e13044c8890905f61dc266fc4b9095235620d8cd350d2a01dc490832f1332185c27a834b097212a449b8cdf03620bbc639c6bf0ef631ca6cac09101260e8a543c00f150d364e22d84289b1f280c35c4d8b806e00d42cf4d359b160cbc30b867b0d2a13c427a8c891236262c32b82fd0d720d2c260833f12ae240c69a88269887063c2ac44f18d2a13c43818c429b170cbc6854c738d2a13d458686b9017231ca6c4c7030d75321658684c1181d0cbe34a832e98f3035c0894c4f904e09cc5b94c4d894e264259ac2fd05fe23ca575c0cb1619274606989f88cab303c58544fb88d6203a197c655065e27e427d81371615195632a846b09ea203a43dc61d09e221ea077c0ef0075149e29383311861234623580d31b11203e67e848e8cab161c03b461985020cea2b1c655134d149e1988a7689b3136419e45238a6a2342197cd93065e158c2b6856f101e13d43598c4f19ad0cbe6c985bf0ac619d42b6856f065e267c59a85230c0e25b42938cd706620d4c642452789e21acc4e886dd0a0e14845754523933e149c278834b0a45149e66b833106a61c1c4f14523926e248427886b313a21b7428385230a4e0bbc589800f189a073c4a5837719690cbe6c986190ac613c41a5832f0cea1dd42b7856d18f1186627a8cd68ac7364c03b85951b1618640db81c106621acc66b86b906aa01b42b18c4f1021362e03b85951b16364c30c81b703820cc43598cd70d720d54036856318f2313e2af89d08ac711dc26d8563189d186603b85951b2618646c781bb066212e466b4d9380ee13d435986b90cba36461aa83531b212bae4bd8aeb0d7d3646214806c9b1f16546c581c7048a363627a86b8990b0a3c6424d8b869607141984d898662123a6c3c47709b51ac623583310d62123a58cc00f16312f8e1438be28053004c44a80289b0b123c06884ca9b0712241584d8189de136a6bfc59b133d35f623b8013027613926bdc36517e10c6602583189af3021c042863a9adb35b44d04d7392ea19fc4954a6394c624ca6b6c92312be27644a64077890e01da688c94f122625a45a9893c9a0314d429b8c290025336e36f8d1086730d4c19c4cd3888218f254bc281152d197e3388303055901de03b8477002e197c34a84e318263402654c35f12ad2fce5f989a70dce268a5f9c6e319512c1e58389a70dd22642583c6e30dde264a32fc077077201dc34e847709c604dc5f986b88cab0dac4a5421b925e19fc4c5407780ee086c34e8d6c8aff2804512425d8df208520f3c28d066901de10d869d00ee1b7435940779afe35e46be8b07033215fc235821b0d3a35cc12e85bf19a6141c6098d7b0402183435c8a150caa197c0f38011085614bc6788d0b116623ac4cf8cdb06da0dbc1b580771625079e0f382629af7086c34e846b09c604dc6bc857f0c2e35ec35c4d7f84361a7435c821b0d3a11ac6bc857f09c604dc6bd86109afb26c46be4cd399a6086a6bec21b08d6354409b8b07051a15fc6bc869d04ba184419a8d7b86a60ef4036457f84361a74235857f0ea22c1e10d8d73143a2c1a6bcc46b04361a746b98a1d19aa2c1a6bbcb730d7d1ff665987fc95db2bb44a44d7384361a7412e82811ae6086c34e834a9a0b25141b58d049aeb06d40f581a69ae7108c54bca97066935c609d833c9adf25dc48a8c69127d086e10d869509ea35b634486b2971702245c54d6b83f20b3a6b4c46b19f9231646289269acf26546b2c67f12651ea613f83071a4619e40d188808437121c10d477d932225ec3be87a893b307644ec8b529ac726444b689a712f6356415c80570e1d35864098d4d8f76209a677cb531a9a1e225a9c1d916a50fce22883f30f6627c456a474794161d1a2c5cbbf104d086e2c586950d661ae419f86dd043625744d38b0b0242358210dc58b04361a5435986b9067e1b741e18b0b14060484677867d124e35861b28bdd104d357e3c786789abb01e444a82d496232c4441640ad815a00ea6adc05510112fc65f8895e9ab3337c4d34d5782ca01b26aaca2114f232aa6a9c27f06060aaa2c5c21b0afe097434c86b9136211ac2c58d5102b22c9433c4d518d32138a6a7c98d144a25922d6c049063608822c5c537010a021c34c858b0afe136c33b84790db601fc2d6863a9a9b27544e643198632047a5d8cbb111b5352e1af89489a3f09cc48d421b88d613d434a8c130435029e053803a843713d4546821b0d2a157c35948c1863a220210dc8c11a3e13d434a88c119ae13d454686951182097429a853109c633f435c86b302b2102426586cb164a34cc1e2861b154a07bc5ad830f04c6086c6634d4983ce069a658c28b1961351e31c81ef0b7935160df82aa843b0ab410e82b09a870a0c66c4d41933234fe33f89369a7b0dac49d4cb585ae0b3c65a803a9a772b744134cfd89b633f427148c188d6) (ReplayFast.packedGroup 6 0x90c2cb42d588d6149a145c28913bd07b629a85370d9e35740f682d5059e0a2c45c4a0d8a6a14dc00949c5875634da425cdab144120de70c883714191dd63ba85350c2d1dd634c8775094618ec3698d7f0a0e14dc6518b9f0986380404d8013001e004400d8ab501c627144254e079c0e2a1a72ac10b00ed1dd634c87750daa0df45cf477589861dd2729c3bb0d1e2f223bac69904c21dd4728c46b09ea365c35b800914d6123a3bac775173d35462358d509c9f1a6429a812a971b17345c64e4787762f224e6c3cf13992a062f88e46939b27340ec82e9150139361f38e309c9700fc01e80810c7a16ea724c2bb129104fe27284db02b604fa723c62d16990a7e00c801107ce18e414f4d718ae60a340088d090c7235c2722c37d185123761be88dc9c8738dc720819711ba004a720c63707c216d271fc7871c21332e665807e9c7b10f422085b49c77096c12b85b69c7325d44a28b811205215642a898a832f38c403d89eb0b6d0606130863c81ff03fc0cb81809c6f00f401f85b89c6b25844b2882312d5389600980111c4938ce1ed8a5c9ae31a742db81f51ae22d3242ac97513362514399c50f0e662152718c5b9106e16d24f6c5f907ce27b47184be98b6e10fc2dc41e783ce2fa42c74e3187ce00f42dc488d861622323bac69d0ee938be1a886b6869b0d3419d4dcd8ada15bc0404775851e1dd20f3c1e7179128f651e89671b9a2652631cc631b3d38b612381cc9c5700645e44e298b26091c2c74e2790d2229c46f89ca9c4b00fc01d84a49c470e2c6ae427784ee07b411447518ade1d42710c66b0cc2096c13d4e1f81f222526b6cd6d134938763b888f49c37253c63a89109c3301e464d4de19bc2267448e85e512d1385e1858b6898f331e42524e159316265c481896703221144706488d850e0ddc44642db85b60b8c4864e138cfe24926c8cd910d71384616d82bc9c1f07042cb4e0d94be155a705cad90f11283612d822881e303c45064e09807600f41694dfd8d3a37f214cc067038a0a62703c5d315313816302831115e1380e2ca80770b212aa62e58aa88a9b0e8c2a6864a9c0301e40098895004a2f8c59b4dff88a21ddc3264b8d879e2e3264ecc9d022537f629b860d86fe1b5a1b7c5cd158d0d1e37882f10322155c32183a507460d1c1a4836f0c1936fe3238b170749278e37984f993c613e45fa418d831a154a3f8c45115aa172c3f84c6b806e00cc01a8c6a8f070df4684837f002636fa1bac3750f91043e0c882e515461e0c0874dfb8b3a038406e87c69bf3240c4a28df7959a2b5c5514b5595ae2e02334c66916aa198a6fac00f002600444064de59bca25f26f9c9010dd2242a6ecc6ff0c1637625b8cb0916e1370e00b8019052136ce21084649b6336cc6d84c998bce32626d2c5c51449361e34e8d8691e30a2c478485d8e06217427f8c5c99af11ac6d2483b85b620ea642c69719ad28d63788a348b8313d4642432f8b820cba6d8c6951b6136ee37289da963f01ac58f4db39b66370a26cc2611b75135e26b84d89be3171c3294d7d8d3a35f254bc06b152d340634c8d009ad312346b44a5d80322972004c695001131c61908c70935307e44d445238d32148a19cc6970671341e34c8d06957f15cc55f48ed8ade23b2516c46b1459285634b8a149af70c846bd4db58ade36d227cc69509f121ee34a887a894310f42504b3f8d2a2cfa1a5c69706950b362b582cc84731b4411c48e9850223a202dc24900b537be3948727137a07743844ded8122024c1d241dd83ba16720f0c1e10b39366e1c18d9a9bd7259449483d911f537a61b2882717ae13b26b6c9a11ada173449143bf8d5a0efc5014de78cd610ec2304de58dd225ca6f1c92f0dd224e26e3cdc7126937866f085d30b96247a6f0c96b0b9a244a6efc1c31aa537762e68ae2974f06f45d34ddb85b60b9447a4dd9862a1a426ebc3850db537561af88f69ba70c1c3484aa385ca2a8a6e8c35d0655373e213841f0cd537362e9891a9b972d6c124862a9b931bc44c64dc78de224ba6e2c67f124d370e34a89e309f2280a6e0cbbf07b120ee41d8ab09ab7356c1fc4dbf801e1f522a0c56f0a8134560088d149b7b029c4404dbb870620dc44a89f69b3f003c6cf47b5879e1ed26dcc6ed0dde263a27cc62709f21aca16ec2dd126d275e4eb8ae29b6f1e4c2764db58c5206ec2ca4db386621aac0e285949b632c3446889f9145e1ae26d7c1c31a511cd634c87349b5b290c35c4385810e0e1209fc087002e04fc2724dab86be00926d4c1bf1aa5369e2cf87f90e761c3a6d1cda3133d28ae34c8a2b00fd36960e283311b09368e5a9894a9b43238c66f88ce9b0314946c04d9f8022004c3ea4d9d961a220415781b90661366e69984e49b330e0436a48d180ce23426bfc6990a621b4a197c9d515b21674127864683630cbc0d88d99133235fc6854d99836219ec33f89371aff35fc3838d9789ea11ac34a86b70d660d445018425101d35fe19781b10972184262bc82d0f0e151a306c36d089106c619781b119e1148635b86570d7106c60d886dd09471a5427a86c50d6618840ac8b0a856f004c62b41b1865e16fc0d8860d0d2a365c4cf896d09ea185c28386bf162620b441888330e9a2b6c584871f1afe28944bd85331b32257415b80771616195c577871b0d890ade2908991039e))) (q (q (ReplayFast.packedGroup 6 0xeec50e801b1032209440881ef901a131c3ed411989ea046429b804b0d32046c58541738d661adc6cb8dca82372bbc38d8dad1729046627a80ff00960a7c34c81730cea046419a85310a4a06bc50a86dd03f1046602580ff053e149429885370a6a11ac34c8b0d0996046c08c8d850c2207bc36a883706610a466dc8c2283df1b740f78d851a1505ce07f829f0d320a44365817307d7285435b429f8a6a0df43c1867b16050a4634c86d50dba03fc02585310a4a11ac552828103f3342c0f7c96d12f626444d187f1133d05ce02585310a6a0fac2358699154a15d41d883fe809713d4025846b0d3214c426d411f8bc2259a046c5d71331012e27a8d17009601de37a84a28097023403b84f50095040e26c85ba80ef14d429b829f0ad6137c1dd85228097023402585370a6a185c5a6404b81fe149403b84cb0a6a0a442b883e7011a14dc14f86990c7202042dd80c5039e01ec0f781f916ae354436a804b147e040c4f081350dba1ae40b9833f023e0b6468d868f12da26444d18921129611445988b17096d1a3e68d8a3f0d0e206c409881f138e1c7c2ee868f1a963922347cad90d161144327867b1a3d1a2e49e84b7122517765a889428523023429b853500ee11ac34c85230bba38c2046c4f500ee11ac34c82910c2e023472a880e8c2f03fc58185350a6e1b2c33d8b3f1b3d0a4629a8537053e149407f82910ae239540408c6516190a4631c85350a6e0a7c292807701fe11ac34c8aa50c2e351c608861b052200bc0598d508523005c1dd8d850521185e23584a10bbb0eac407408d8a6a14dc04645798cf62c6203bc4f517b613d434c8077154d0ffe146802e80ef11ac34c85350a6e0a7c03b856b0cf20a3c1ff8a0d005d0ffe34c80770ad611ac33c828f01fe149429b8535053e2e6404084f50776097658684cb019e27e46c840778a6a097407f861b0af20ffc03b8e5513c2351c506457981fe149423584f51b0a13de6858d4084bb11ac34c825d069a15e427b434d8ad60eec3a8834d0cf113de34c84f68af3097434c85350a6e35c468e8e310ae2042c27a8a1d01022d3436586b2869b0a3c71b425d8c2e1a6429a85371ae2137c1a6862d0dea0972293c5db0bba244a26fc5250a6e14d407f856b1c52164c2918e3119ae071c50689ef03de32f21a6c0ff0a4a132c23584f51b0a13d429a85371ae2149407f846b0d32123c06284df04ba1b441a644df8d962d3404085710b6e07bc198ccdd066219ec69f433193320c364b3898b197e246a09fc67b1b3d03fe25f84ab027e1dd4235869901fe0c342b585eb0cf2278c19883bb0a46137c2728d1d1c9a02cc2dc808513da15e2291c5350a6e3932198c46b1c52164c198829b0342123c055829089ef237469b85711c8235f2186c30d01fe1a34004430d861a03fc3468b9e89af009465182b7156a043c510430d8eea1a6418686f90a4617c43168dfd04b90c3630b830d01fd0d3668087fc861b14dc29a869908d61dd466a84bb09861a34347825d0c721b444f7800f1c6219d418684d7067a0c44618425d96962d320f6c281069903fe3ba846b0d3203fc0f6856b0bd60eec33c8487161602cc71b81a517d234742dc41ed84ba11ac07f86990eea12242438c130986012425d8cd51812341c0f68d1d0d3211ac3ba8cd5090e2874186863906fa02046808689115913ce198880e89bf18dc6eb44d98ae20f9a244c6f9139103fe07f825d8de62e7a07fc77508d61a6466a80ff0ad617ac6968e290d22130c5e4833105aa1be43658049197a341c29b81ef1c3103fe3ba80ff0a6a14dc244825d1501122626180ff0eea012429a853703da12ec29b85350d321224147813d001e0df419e44898d3211ac3ba8cd5061a0df43798c28861b14dc29a8507141a367c55a82b7150e36ac6fa41ed8bf21a4437c86cb1c3207bc4dc85bb0ae2128207fc7750d3203fc31689e881ff04fc261804901fe1a64235877519aa12ec51f81ed1a5a22141408571151232ec6ce88190036203441287e704e60b8c05c86f108a20104071864f0eda04420f6c6f30eea1a6446e8e4f1bfa318a07fc7750d32237425d846b0bf21a4437c8c9b03d607b407f84f7181107b62358017051e04f4515810109be122405b40ff8d3200f42b88e4306fe04ec07f413f8d3211ac3ba8cd903da0c2c183813f0ad617ac6128e531c6d04fe0f6877508d61a6418684d9027e14d429b8d1d09e601a45168d330d1a320a279c3c5075a283431c8c10827f1a644e28d370ae204fc65786790dae0b1434585b889b31a64235877519b20ad45978571075a34dc27985350a6e28740408e00861b0c1c185830d0d3211ac3ba8cd9097613643468e4f1906149c2838537141a003c55a82b7150e37d46cf8a811b55149e34c87751906393c23582d50dae019c6cd44d9856a1dd434c868d1c9e37f46418e0083db1a64235877519b2130c02484d90ad617ac5918c251c6e1a441dd8bc903da149a26cc69908d61dd426184bb19b2136429a85371cae1a4436786cb1aba07e45fd8d6a9caf14dc29a85070d3217e42f886891906283455a82b7150e37d46cf800f1b5728d400d4c83870230a226cc77519061364379869099b30a2466c4d7f83e2326a26cc7750d321a2472786d70da632bc681838309b2003c3fe47758de61dd24efc2ef11e5149e16a81c10456) (ReplayFast.packedGroup 6 0x1ac31388dd180a16542df86070c06026c0d88a87038e2c6446c834b0dd614243e782fd16461a1c41688131aaa271c3498b530d72208415288468603020c03f8081078212a4651801b056e00fc3ce80390f32119420684bf098216fc2f6860716322ad404d81b1150e1bac18088d90d0e206c40989d504120184032851507a237ea592c08300fe02041e088771c5218a43018595163207146284b2394821c5c03f808301022d1c3438df50b9226e43cd4b1b8a021f3a586c67d163128061e78a011051292e3cf87bb0d8633c2334c27f15e111863348461194d23c652585b891db1a941f181f10bde15ac5f4861311e238dc1448b5f11da387a581c8d7009623ba577c50f0a12253402589408a6314c434347b38f662e32575c27308a206442ac87e315b22aa240bc517102d1186230806b04f52a9e4f2890289f70d1427d4a69928624045518954883b315c55e439989ce107214cc989128223fc14c82e50731107600485f115361bfc25f8c5d0cde29a41ab82a70d4e280c710841d091d29a637f8c5d0ce219bc35d86250c42188c069848f10ae00641e24399967626244b888ff122e226402086e9073206445b54a0f928637dc4aa489d97e235ec69e4651913225c214cc36b1281002600481bd1841002644e87050df21b74534856b0be20a6416683bb08da01b42c780d311a2002432884ab0d1a130c2478ba9141e139c02d83c710320ab413f8aa717212276534856b0be2374c509889d075618742c74aa7905a20c438b8b0909262a2e47e8ae512e529a62b585f11c6e0a1470284ab0dfe374c44e84bf192e0f9c53481fb17d129a671d8a68913b15ac44e86d0951312fc1f34a7790920dac71f882c94df1a7453b4a6d9286142c4a04a218d7e20b441987870e3e28ec510894294c7209c69e86c0945728545598a21924a23dc1ec893a942b24bc4a1836b1c21283647a867f120527b65df8c1c93cb038c03249e38e2e0a7a3d9c7b304122d1a4e4cdf7129927163368019033e2ee24dcc61d199926de0d48296831b13ac0c640638a22039c388858306ce0754133800b00c61caa4d9c5f90d2126be1fe84a707cd237603689f916cd235633a8677076114fe29f804b0a8913de27b89a3143e2642466c59d133d06c602581b0917319c43368b6503e221b2431c26706c230d2004c86301a601a4004894d060e280c1564009919a002445c48cd81a6019c03486dd140621dc5bb400990c6234406980690012280c44848b98976264c52984ab10c6130c48580d300d22ea457d84e714062ddc448c68d0559218e06980670cee323c1dd8877091d198621d858f0112096c43186608877163c21d866b10c7101c537482585c607644f28ae290330a041568bcd01a6091c03648118d8a194435c480d8a2e142c4a884a712a91ff6332871902be27e23f3c6951ad11f6e2b5867889ef336c68744ef955a268a046c4a901190fae260890282e705cc02584ef167d05ce1f5804b02e613be2af870682e713d434a817287d713dc277869d08d6157c6cb83eb16ae12f460a44f780961c1c6cb84f68f37004c68a44d9912a01e426c47838bde317a3bac6390da51db631a8d988e6b2c6437782b68e371d7c27646d18ad617a42da46b1839e22441d14699801e389221ac72b0e4e1c4421a80e718a51a3e2b988808c2f018c466461383e232f221ac7310e12039c21a45db995225122e0c5e3122515d62b981eb17d115064548c411241047e04689a3132e176c4b5408d823e02344b645378ad6235229ac95506be250a08fc5d5023d144628889b68a630b9c4d94525983637fa291cd950eee1ca41a1839c89f70d0c39444df8bd615ac71844d9980e281454344c791e637dc48743f1868220ea1e5ce13128907be22883cb155607bc2ab40778bba2552025c07700950f760f883dc83e70e040f9828905ad0df64cb898b1206246c68f886286730fc449841199a2626bc49b40ff8c0e31da025c46b0d32360439a84f501fe012c08c413f8ad61e6a025c531009613041e08aeb1172234458680b90a6e14d459f8db113f21b3c33a856f0ada37341a5803d05ae135a08cc0ff00960f04586846b09821a6460a40ff89ea0df402583bd076e0ce407f813f0a6e1a6458581191ad2363c521862b164a0ffa1bec4f5067204fc2358699161a33f407f8b0306fa06ba19cc0ff027e350208cc5350d3228744088bf5023104fe27a85370a6a04fc02586991a160ce41428aeb01960ef4585813500da0ffe6c78a0316350ce619c853700961a641ff83b7161610241fe808114da046a1ffc46b06721a6440743f387b60ec21f8c945195238e2023c613008e103219cc5370a6a04fc19c834b1a150ce61be8a43035e0df429a804b0d320ce41f88bf5143a046404043f188d60ef42e084e28673005c1db86b10b820ce2198c94f12ae36944a8429f879e2a2a025c4f5009509761e383f118f1012e0258d16837715bc0dd859083f327e403686b9048a16420f7c1890eed012e03b804a82330a346848334809713d40fc80ff0a621494025869909f60ecc08c896d12f626444d1899f079e172c1f941198d3214c4292811903f213ec58583c307760ecc025846b04ba15046c781ef026a27e212ec5310a0e012c33e8a6283df006c40c81ef104907e608c8525173214c402580ff08d61a643a8825d0766)) (q (ReplayFast.packedGroup 6 0x1874593432987020e0c1ee800e856f184c47681f10d4a27ac0bd82d307c632c213cc033006a0afc44742218a2e2a0a0b0c42313e5056e1c1800e813719fc4c0407992ea37e44ab4029870a1b5422086d6804b21dc2418c2e8027004c012828106a200a201ec025007313d450e402981962242012c0290696004c1a880250c4e00e2012c01300521bfc37987010dba009414083510d2e06bc19d835d02ee1a341568b4308d6136c25585071716151434484bf071a334c21e88a51c121eac45681cf007a264c4d289a112fa1fc44b7403d8d8e27f441687dd15b600fc01e8e14807f24144ce898d157625a201ec8bd0b3900e6346881880530a041a8869709ea219a009c3510d2e1adc00984f50051004e1a886970d6a1adc21380130502005401c806d0c3202a458f403980ce058442b402986a21a5c35b828110cd00961a8802480370a041a88697003500961898bc68037300c0d7401386a21a5c35a86b713f2056c30c401197720ebc2dc400f801e004400982791632009454380390052006c26f86ed0b5600f2014c07919560044009800f007e00a404d8279163218b4368885a80f309e458c86e3001e01e40088013112a09e458c8025150e0bf401e88130f76088201ec025150e09e458c80130022003c33d82ed1b3e00f46fa4221904e1b043e7835d06d617544104029804a2a1c13c8b190026004400785d1005232ac17e86e30d0e206c56c8221065211c415b857f06de006a194c2791632009454382fd0ba200a465586e30131088613c8b19004a2a1c17e85d10052270c655402984f22c640098011001e00a442d4039804a2a1c13c82fd163100a601c8025150e09e458c85d100260044007869305fa1a1c40d881313aa271c0148b530f9e08846ee8be50f350886009800f002200e40128a8704f22c642e882fd0d0e00a440d89d50dea377400d40298072009454382791632174417e8687102608240098011001e00f46fa802f0d26012c46c8599112a01e441082d704421bdc36782b7168e328c60f80288443009454382791632174417e868710362b64110879b19123142110c5d1158d00e613c8b190026004400786ed0e6a1e6c27e8220804b0d3c603803900490a7e2e78b05065100e62178cab0d261462012c0790022004c007803f0af2367c26b809b09b2009460381c30c7e10bc655827916321a4c017803d17461fbc6fa8aa5156a173c3438813103a00e41048b090c0215f400d8c87053e1bdc65182b7005206443014039903e1c7c40984d9004a15e46cf8c07038618fc0088013001e0cf401c8079044e08941878265156a0e8c0c882b7094e2b9c65144d78bde135a26cc20109b118fe10082791632004c008800f05ce0bcc26c88208af309e42bc46038a0e145228cc27916321cd4376885d0f350cf61ae842f1956012c1008693069e0cf426c884a869f09e4586433d8026003c60388e9067a05041a78334885f2254009801100f2003c28c8821085e0d741b287cf0bab2f8c16b457f86ca2c6a28cc36b085f146440987bb04f210bc58c451984f22c6437186bd0a320b9c2bf867b0cfa367c60381c30c7e308431e457f8022004c0078279163200fc03c86870cf616fc6cf85bb007a026c2e78df48a3309e458c86bd0026004400788210a32388c33d8d9f0cfa301c1a88dde8a3309e458c830318a111c60098011001e141c287850b19461f2c23886988a2b1bac4ff44df84f22c640088013001e00fc03c85bf0baa17246cf809b09af15ac2dc42798022004c00784d704f2006c3788514830b049c0c283630a32038438d8736800717340018ad28213096428b810889af145430184ab19460044007801304f2006c26b809b0b96137c2bf8caa89bf0044007801304f2006c26b809b0956328c02588d9168e1f244ea8ad489af0044007801304f2006c22884ab194600fc01c84df0faa175c26b87d10bf2392c02588d90c8a3864401830b062a1c5c01289e51569135e008800f002609e400d803f09be1f542558ca309ae1e74655804b11b2142451a479d8022004c007803f09be12ac65182790036208c008800f002609e400d87d50bae114452b427984f2180a26bc4c3156909e62558ca309862ad413c8cab09ae009420e851484f30fb426b80130022003c37c86931912301c65986f90d2632242fe861d0d221acc25d84c310ee140c18b82791bcd1e662848afa8c0712fc6fa451589760ada26bc4bb0956328c15b84d700962a0437c84bf11b2026c61b8df50a12381a26bc4c3156a0adc0c8800f0022004c2558ca3112a01e465586e90dfe143c01782d706ba0e2c15c8b7f16e220c2206c7870f460e8a180c66509fa092438c422180fe020c04086e31956035630e89b0807b12e41e0803f00fe020c0408039056e00f42ff89b90c3a10342cb866d0ce615ac25f84a90982116c04d8b1919462ad411080d5091d088627384f510ee23640e08509150e174430f403d8106020403f82b7078200fc01c84a9194600f427384f50a0623642328509081a12fc26085bf1632187c55a403d860215ac339866d078212a4017803f010600e424784c1007a1194206857d01ab1ae46c78a6a807b02e401d807f0106020401c803d00d2189c06a86b9069622c415482a709ae08844234301810601fc04083c10952328c00d82b7005e00ec592830100d2) (q (ReplayFast.packedGroup 6 0x130c1cc83071912221425d8693031625945d4896f039e1ba4589433989860a6403185f10dfe0ce42238947120a322434989a1095625dc21187e4888f0ce4009829900c618242f8860b0b7e1bfc64486930ac224f425d894d14da2a6425584468ac30ce403185f10026182430585bf0ac234444eb89128ac31bfc19c8c890d26004c44e80630be2182c2df84ab088e22841e7838911e633bc47c43398cd6018c2f88d650cd6384c031866b0c16158403186090cd60ce425586c711ea1d5e4e6892a8d8f19fc335c0630c1217c430582191236259c4ca8945120612ac4e689748acb2c4c4bb44c781c21f1a223c93f122a25dc4ec89508877244c48a870f1239026e04d892c8733259c19cc67f12510a6637f84a282c71bfc34b86c70d89018e10c86ff02c61a4c34a86970d220b6425584bb09862ea40318c37169e01e42238e131752227403c82990cfe222214cc82d10661e1c38f8a2b0672349a079c89d12a225cc47e8de5125624fc4f6884880c7058c34a86930dfe12ac25d8ba9098612fc34882d90d2e0864341843b060e01e414c806312fa379449f8d6f10920e644188b0901e5018e0318a0f1201018e2308063098d11864af89c91215018e44e806311ee24f449d81910dd231c43da8831128e2c241cc855280c7018c64588f880c722544228883117623ec2ef8df3187a20b4418883301da1e1c38b8b090e3e0af45ea851d07922f2c031429997520a644bf44478d26338a21dc6ff02c6130c25d84bf09561a4434b86950d260864223843b1335111e18b82b5088e24c469c8757177e216a223cba90cfe2434461888b109a24b4495892f124e378c47a89291a6a271c02085df105a20ac418826704da1edc38b87911612111c28f8c191796272a21dc69319c105be1b889ce82c71bfc348816f08761adc19f8c5d16fe086425184ab0976130c0b1866b1a720d946e2427b86ca254a0b1c16f0dfe10ec62e869102c6130c18b84bb097e12ac2518625043223145d789751336259c3b6827b0aca11843168a3d15322652462c4a3118a245c48c892312262454284876d04f61594230862d147a2a6448e48c58946317433f8939125624bc5d689290eda177c13d856508c218b454c89328cd719ac444867f10b7262c42d897491131af4496892b1bc605f242dc6e9057119ae18b82b505b220cc38f866b0cfe1d5e4c5895707b22222335c92f1c3a249a05bc0b700fd05be25d86ff08762dfc61b816f1bb2317410c84a30956198c5d4867f00f105be37f8dd9087631745bf8c3702c6188435b815d0432012c255816f079623142ae867f0ead1576495892f175a37dc47a4339867219fc4958aa311e905be2ae816f13d11576295855d16910fa61f4852b0115198626984ec8c6b1b540bf8ae88bfb003c29f863513d115965c289dc81e73794545403b81e600ea21dc1630c4a21da211c9770a2e260a20fcc491301097e486867f1235058e37f86b30d6a058c281806d048219ac2b284bf1bcd086637f85fd0c3a097c21d866d0d221acc35a8163048201b4211841f168a0864710416182c21aca21dc4bb04be17f430e85910dfe1a4410c866084bf18742fe86ff04be12ec21d4663927223d4496892712562494203c5171bed097e30e85fd0dfe19ac33686b30d6a15946e781631bce01b420382451689095e12f82570cc5198621d86610b211d863738b8280370a041a8869719020cec05481570035158633f890c889b1a4c42e41b38ac2211a0c5cc5514ea27da029c00118962694485896f124601045f08053089a04540d9818b0ec1081e0c889c71382081c42d49f389fa36224f5c36106c60d0c64f432384e606441b78dbf10161c7c1918c6691e323c42da49c786ca27045df8c348e3b1c742d549c3961216aa474c5091121237663e880513b52366580894a914b0d14092832a8eaf2ebc03c460386b2180a116c32b014604b43ab87590e2208b438a489992562eb4287804b1271225607182e9159a2b5c5dd48918de22bea263c911122e142426348678dce209a42dc82d10af1d3408a484b81c622d44f248398ade071a330c661047e09ea41bc283050a01fa412c1a9104914b6296835706b227e438c452d8d261bdc296471989fe1c62410c9f50d7114b635a86b70c5213fa063c0c700fd14ae295852c8fab208c3e8c83d1b75110634986f30dae1b546bc84410a7d1f3e2d58191099e155a3e5cc570d811eae2848df68a5b14b4007479d944a2b740ca428f851e01fa3cdc0190ae62ee22c2c585091d02fe0898115014202fa23acbe90b722ee468e8e2a88e711d4239807e8e6f124c24c850911311cd613985d904151b1e5fa86ff0a062dfa1c5c6410a9234ac63a4087810e02241c546998bca2cc231fc82d187918be378896a8c07290c35a45d58b5620e415e45ab8de2296a064c0c900fd15fe64d8085106d15f6237846d00fe19cc2bcc3c101fd07d62b981f5174216da2a2c5910b1e07141e1806c8a33091c0e444df9c7a38c226cc8050c95120e4b2850b12dd11e64cd898b0a162602011c02310d111de4d3897b0212261a041c5b717d218f2040c47908ee01fe03f80830102003a238c9a71212261c4a5895d12f6145c5b78b8e885f18c4317800e884f33f466784e287bb0c145e243af8d262c1a1c6c0d300d9001630e8004869f05f402b8258867b) (ReplayFast.packedGroup 6 0x117e1b686c082ff1a4c58e85f50c5a284401486350a5214ac0bf807b169215c42dd845f192d20fe50386e7101f018c4ad47fd8bb209cc30b8b308eeb15c42b980a6820f041c50c43e98952047a15ac4a912d906062608908820f1af42df89a30ce219b415a896d023e172c2f2899f1242041c1f4883500fa1dd445c843f0612020e041818111ca0b5a1f4c94b07d20f1c3d783710d7a25ec3fe86c1126e20b43c387171702242425e8d5909250fa63d783710ce219b42dc81cf149226fc16c882d15e21e1c5588936820f268c15a896d0bca24842e5899f023e1af42df880f0f5e252c1b889a312da1af4338866f0cda129c2568991121211443fe893714461afc16f882d106229243c387b71612073c5dd8ae10aae135c04184e7020e0f1c1f183e907ea0ecc2c7848f019227e2407c9a312da179449085cb133e047c2df866d106a1dd4476843f03011ff6338866d038620fc62f848b0d4e0ac201dc03b025f04bc05b42b5895225ec35e85bf0cda0ad44a587fd1452130448484910f5e21d445988eb0d2a27e44c38477028e03841178b3c8ffb16fc4d18999135a150445c83031a7d0ad63d782b50fcf1a544c342b5856a124435e8321099a130423847af8d2e25723bac99f0cda16fc2f2807d0b711db62858af68e670f8c4fd41f583ea020a37fc5a903ee1b5606586788d8f362c6f745258de21492345c6f11bfd19ae1158a208a9b1bc42a642078dd2081a30bc6f10c2d03ce35e80f28cab08ac515460b8dd21cca304c6f11c3517f63c78cb483171bc40c5459f8dd2271a220c0630881162637888dc8acb1bc457544f388d613ca298c6ef0a61158641b8dbc85131ba44e040f1851203c209cc139199511be37889da87bb13f43fe414584fe0f72065c46d028901fe065807e826704cc03f412f825e01fa09cc13900fd03de07b807e818b031403f40c3818601fa09ec13d00fd02ce059807e815702ac03f40b5816a01fa057c0af00fd0516237807e815302a403f409f813e01fa00bc0170289050600b8140802b00540a244e1802a050207ec01501f9137e17d884089bb241c4798bbd11f1131e4c2898312fe2d644b144a18986241a113c2271249112e4aa8943120237dc4b9443d92d625944b088fb112224f2213c68b129d0dce5f4857e84d30dcc1348b72826b04d403f4423974e031c15643e9836e3522147c589034d0a36146828e876b1ae42cb833f136d0e6e24885490a120e6c67443ad8a0a27e21cdc04b13090dfe06884dc82ff05fc0cb4339897e259a08dc6751652046a17ac5710cda136c60984a1020710bc2dd408984fa022412d81031c75058e2fc830b02c508ae6ed88f705e22492113c36b127107364a18aef127d058e0168a71047e073209dc28302c5046e2b8857300fd00e61f188ac805f1a5423584f5007200bc407403d82be0914154835a805f00e45cf87010dba13d434a806300962c2c255812109861a2434684bf012e012408d83c3007a00bc3568a0302b233fc1ad81f9048a09040dd86750456211c09d402f809613d434a8b0b007a0eec02481210fce11ac35c810b13f2163433c8135056600bc67f828b034a089c09dcd6d1bd22dd208dc03909ea1a54585846b00c6304c26d811b09ea1a5423580390fce12fc26d8b9f0e0212ac609853f0096021c2838b0b0986025c346868902420ecc36e80631c7a19d408583ad05a21ae419f8b5b198e06a4025889d02761184529413b8d7e20ac3af80790276256c5b08948827720ac3af882d0fda15ec2eb832b129d00f627a846b0d2a0eec1e1856b177207e433c81a5026a00ba01cc063027600f449a8cf9098600f403189350d2a0bd4380846b0096241c01c89a50dba12ac4bc8ce90ea201fc2b68b2f1292038c53b413b8d2a00f427a84c3027619545ab413b8d2a0bd425f8689098612ac19c87010dba13d401e846b00c6012c5858137027a04ec1bf84db0a0e2e2c29f8cd3087a0e6c66a88ad00fd0e6e67f867f1c290ce6025869505ea13d423584c30d1212fc529896f0736268466a83388737012c34a82f50e02264c36e87f086ff0f0c4fc8bfc8673138403f85710cf20ce41d58d871826137a19cc46b084e2d5a17ac4f5098628747284299862a26ca095c6d702561dd41bf800e850b155c57c8acc8433061443b8629173906ce0d989df11e906ce17882fb1219062e60e8bbd11e5061634b8bee82c709fc1428cad11e1022e2088be680c712ac0b182190846022c4ab8dc50dfe018c2f8895912a20a642df8c8909761a4c5d48a988117108c14c82190316026c211818b00c617c410c8d670432018c30585f10846062c6b986ff0672130c30485bf079e06cc349876d0d8a0cfc1f4808b0bfa10ac31989dd0daa141c1ae870f0f8a1f243e68791141627543a9871f1b4228341da89311236262c02082f5030a064460c83f90736112c133826d1c4d0ed61e7859f0cfe2434426892f00820bec0c883b5022a044c05084c681170f3c1c187af01150fa6532815b07d106ce10c80630846062c6b985bf047a338a0c5c6ff0672130c14c80630be2182c2df8219060e09fc644888509761a4c0c58ba9039e06cc0cf8aaf1a460cfc05c8561088e25f46f285648ac32474482898d1342010417d87710322215c3d14447879e369a211c3390532018c30485f10c1616fc10c86ff12d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3244ac66d0dad2246064848e911312ec46d48798096227a429c5e707ed213e09e833a8103020452a41b18bd206c2363c18d01ba1b1a420c52905b62b2a41fc3c31406208635d89d116ed1fd629483c105b6194e24782f901a627e451786ba89c31a546c64461848a057c03641358d2a04d4585436d9be20db43fa426f920e25245518978825f1734416882f15b62b64329826f139503d607a812e87a309fc71988368717171c38b8adb00c201941e8865301c10de60318d2a86ef064417d811284b705dc270418780c6061a0d5c33506f20ddc00741878976061c4d089a5005e12fc255896f12fa2ea443740e181c203743864187932626940d585f712de11442f5899b0bf2248c2df802f131223bc43c88b71a560e2c33f880912722c2400984c3062a242c1178231082212ac0c3897c835700bc6958993134a06ac25f84ab098625bc024897d1752242c2288191050a253418581ad805629c412d8d7e8357264c4d28923035612ac0d6867308da032c0fb8435897e2ee20d6c4c3121606b425f896e835b17941c5802d101106ae4d284ab129a26244c9897d1752118449c867f133612fc2b5893912fa248c171827311de21e445b896f08ea17941c58589039e200c27584e901da1e1c38b820b06d20f240d581ad0869118600984c308c1207e19f8bc286530ca46524817967623fc3788aba805b0bec02085e5032211445268055161204545f085ab01722a72015c02d102e07c41858a710cea0b3c11f802a8f53164c0cf8bc88d1f19d42b9857100fe1a3a3abc73d0f151aae06b8121016d147e6e0828880af214c02b851e8c6f2944569460d8ae215cc03f4609894226144c7897912922d544f245bd81c200720c5c4511b9224140c581910a87150c3d341878a12053c0c345858c121ea229dc69b067504fe146813e891b16f416b863702b50b6e43b835705b50fc64fc80d306b2123c2c683bb0b750be62b7889085b7141443b89f9038a0b6c1588675106e0eec2ca42db90ee071428289f9091a0b6a113c69704320a0411388770d56071441082b105b716546da8890844f0a0434b82190a520d2c30e89f90c4e1c1c06983330b0a2a92095c67d1242252c4d1895d04e60d7c1f8405d80d6189c02e407b921a122449b807b126617444928d0b025624e43498ae30ff627543c6881b16a6249c10c86dd19e504ae2448937124a0b6c41f890c80f7207c4208489126e23d4492807b1256038c5518927025624e411386e3069d04ae34b82f9125e1bdc09545378a56183400742f99256038c48686ef1132019457d873b09ce20745ed8cf30bc624d203dc489126e243403d89350bc61bb4679881b15b21bb42f18ac680f7122449b892505b624343ab8693163a18b437a82f9142214ec03d853719a1207e4208489126e23d4492884f1256207c37686ef126a24bc65b86e31271207e24489370f1a207c486867b1262216e67988578bc6302c30e8934909f1e3440f878b0e76243456685070a2e24e458e89350bc61bb46794841891224dc486892505b624b40258757907e24e2244c3170eae210449288f5097e24a4427804b09761224496892f126a371c284819108a20a12427c8f5124a24e420e84bb125d1d5e49984bf09561d5a420c4ab125520fe47a86bd044e249437186c1105a1e1c52089cf125612a4176892884c309846974757924a24a447a8757121920e63498027804e18d46cc800e906b0eac5e4412b8256391429548178bf220d2407cac7107a06523dac4d106551c161828c6c8db31bf434d82150a561b4a299c69d165d14be299852f001d05d61838a9a828314ac36c40ad815a05d427040ad815a05d40a046fb90da0b3a28dc51b109d1be6139871c8d330c1c13f82cf13ee05ec4704605860e09fc0fb86048c1309fc66c86790ae201fa302c2cf13ee11960bd80fc862b12ec407831508ca257a18ac9550096254c37984ab12a2142425f894f098623e42288315108206442ab82850fc624ec56c869912220c2c4d9446590ae130c4aa84510dca23e40c884ab12a20cc628785570fba1eec41143158976018c255895b097e253c4aa8315122225644a883310c12257a198c04b12a61ecc26188f8865b0f046d984651452165c0358838862b216c1968331062a23e449d806312b620fc420841d0322257c02589530a120a14228885686630cb44ac84bf129e0cc436e84ab12a2181437c870512be22743da89548c0b12ac4a883310dba12fc4a78959065a24ec30289550df613244af88f914c6278c4164605866212fc379849112b6205c4ac433196d20cc2196c3310c0a256418584bf1c2e130c25d84ab129e1b74024895512a20f3c444895f0a1e0cb433a878f0776163c35f87f1105a256c56d865b16da168a196c4bb12aa12ac4a8895f0a1e25644a783cf0d7e20b438b8adb09360cb42d146698cd236bc5d388918ada01fa444c3310de6385a442caf9168d0cc64ac8957066212fc4a785c5097625540258953095629644a8485b89562542420c6f1101d0cc60318841066220fa42bc4bf129d0cc64af850b12b2256c37286bf105a2b6c25584bf0661205e4af86e5129e254440b8841805e254a304c02f0c1220fe25d89548c13254c4ac895b1222173441f80fb105e2b6425f860887a70f4c541446388c629f22ddc837056114a65d181bd0195) (ReplayFast.packedGroup 6 0x22ec29481c301a20cf21dfc2f7119e051406688bf011e0244469867d0cf6307c46188df038612b445d833d01720be40698115000a27e43a788e70b2a282c2f08904867b0b6c24783c30776280c2dd4331841a231c0a2836b1b2a1e7c3dd8a38842b1a6c37e86d9042a18cc29b42f7819a22fc33e867b1186237c30381c3078215f416d859305f2123a179c8db0a122ec2106c2eb041a033445f867b06fe070c46f420d819a22fc33d88df05e6051445d8091011e033445f867b11be36bc05c8115149a20743a78a0b05ee236c181807300e201bc028804d012a013c467820d056e1d942e7868707f61bac1d982f9067a239a189c5090a1e2c0a17bc0cd117e01cc038806f00a2013402784a7041a2474179c3030c0e19a2106c8bb019a22fc039807100de0144026804f041a3294650817b11c203f40538daf123908364678145019a22fc047807300e201bc0288091009a013c3b285cf1b421ef43a981150cf602e46d788de828b051447382f311860b9c46382d9019a22fc33d88df0c0219a20a2c2f311860b9c46382ff1176083446d86ef019a22fc039807100de0144026804f06260cc44698145156e0d740f887650b920bda198c313041a236c3778091012a0cc2189c2e7118e0bcc46182ff1176083446d86ef019a22fc039807100de0144048804d012a013c581831311a614242ab87e10f6e1c5c03280d719421d942e484c11b410c4e17f84ad1175083625e82ff1175072e3f781b5019503360e588eb05fa0834189806f00e2013c039804d00a203343b281cb11d6174447386df0f4a30ea106c313039623ac10688db0a02232c37188270f7e01bc038804f00e6013402880cd0eca072c47585d10d0d0836189806f00e2013c039804d00a203343b281cb11d6174437084550626072c47586e1041a230c1df893b06a21e7c6a688ca877f01bc038804f00e6013402880cd0eca024c04781cb11d6174410881d9118e09fc5f681a906261b8404882ab05620c1405c88bb149e1a1a189c1cb11d60bac47783131972239a189c1cb11d6013c028806f00e201cc02688ef077e0c4c296891c877f072c17588ea8627236c0e588eb05fa1bac0378071009e01cc0268051019a1d942e88095095d083648381cb9112072c01788d68397130c25f88cf00de01c40278073009a0144066876500c6239c45d87b311c9033618988eb00c60c4c47588e7129a0c4c47588e7041a230c0e580cd0ce219dc33a82010cfe0efc46f880b0bd61c7c6f6834111963354597883505190c4e10682eb8cfa230a106c2eb041a0bac06688370cf6237c1dd884085ef1b0441e8c3a85d7033414088cb04fe231c45d82eb062623ac17b86dd0396024c048835f146e0e8a189c093005e1bcc38088d711de167c46d42eb8626239c17588eb11760bdc066827f118e20dc0e586710cee19d41fc881d0dda1a1a1fccb09149a023c04880950226035c07188d307c61ec42528a8d0a0e139c2ad855111b50c4e066867119110bde06682010b7e179c17b42eb928e03341008093012a0bac32485bf0bca0bde1e888ce85d7033414088cb04fe231c1af88bb1006202c3c3871f1546319c46984b111b5072e06682ef118609fc46381cb05d222ea0e5c0cd0396083626188ea83970bdc17588c304fe231a066c04f00a201bc0388073009a0c4c71380cd0cf623aa066c04f00a201bc0388073009a0c4c71380cd0352072c10685d9128d0836049809517da03b440180630c92239a0e5c0cd0352024c04a81cb0b7e17c42fb88e7119e192440180ed09861da445d41cb85b21a4436e84c911b6072c3b98b09176200bc37988d70a1623ba0e5c2d9009e0144037807100e601341898e270396176454d88e683970b6418980cd03520804049808f041a073c1fc85730ae2072c4408561018627dc45d82e9118d0fe616c86910dba023c04a85b9078e256c1fc84bf119d256e04980950f6e200c3268946862703340d48093011e02542b58313119e256c47585eb1312239c2f289b317da083416c81cf0e1616e436e83c71ab630ea4d9c093012a03b440186489313256c03188ea92b7256c37188ef0ad619f446185291549256e18988cf0bce03340d482fd08aa2fb2189c95b0626239c06681a9012602542f1898901da200c376864e93130bf45f6495b897e23aa189c56b1371033606688c30626241e33e88ea8627222403188e70de2018c47380cd11860efc40187b70cfe237c2f58a6107820ecc03188e7119e179462540cd819a23ac48382af0626256c45d4907819a23ac4ac890692b70334475895900c6004c47388cb077e0bec405871f1b2a24ec1af8aaf118d256603188e7129b1bc44444907819a23ac48383bf128f018c473490781a222ec05c808f0122200c3a682fb02290efe04980950c95033648382fd077e013c039805100e2013403780cd123924ee19f8dec819b15ac05c808f012224ec40d881d1416293408a88bb019a27e42ca8591076616fc2f68c4a92771a1c17685e3119e26e447343bf85fa241c158833f1bda1e8c520867b0d0e0bb446f85bf119e0efc3fa491d8cf6389a483c6ef0dc61bb446d88ef089a239a482c3b3189523b646d88ef1762143c472c4ab11a5132617d84c91175152e2a583f8906b20d452e48dd913e065444d48c5930a201c4bc48ad81de02da386c8b310ea)) (q (ReplayFast.packedGroup 6 0xdc00488b300de223c1738003115600d401880330f12286c33d88a70ad601544578c21137206a444b85e7041d015601b8009116601bc44782e7006a00c42f18ad2806f221c01b8883001222cc037888f05ce00d401880330cfa19ec15f888b114e1e2c29481c3149a044405c833c806f015445b804b113e0024459806f111e0b9c01a8033006e12f425688a3113622d4030405580de223c00488b3006a00cc1b582c10f161cec25e88a3095a015444d406f80de0024459867b114e19f4294888a80df01bc45b80091166000c455867d0cf6222c64a88a680df00244598071113601cc44386e300de220c33d88a7012a12a444b406f801222cc038889b00e6221c17e86e3000622ac01a8031006e01bc25a856b112e179c1768093011d01c600488b300e6221c3718031006601c445180550a1e1f3438b8753105a0ddc53c867d1106224c445828706a21c12038c009116601cc4438071001222cc37180911106025425c8896812b000c455856b001222cc17e8035006200dc2f382ed1932024e40d81a91436282c5698853115e0ecc2f485928123002445982fd006600dc260889715a20bb2047c009116600d401885e70ede0bb2039c003115601bc2f7807311060c24334888b00120502039c06f001222cc17f8073001222cc3a4867d041a222a039c009116601bc0398491000622ac2b586e30f76209c46e889308d614ca039c0091166000c455889b056e0c0c047406f801201c44594055806600dc24d80650a1e0152004c17f001222dc255889b00de143c048406f812200dc255889b001222dc019849b0e2e20b4411806e801301bc1f684ab113600c40198037009612ec44f88a3012a12543e487cd14161d4c5d985d7114e0024261888b11060bc45e7406f80c622ba02ac879116d002600188ab006200dc00488af0bca11444438cc507e9000e039800300de00c401b88b30cfa19ec60f888b114e0b6c3fa88970b9e362c3fc805507ee0ecc3294003828a222c03988b30cf6229c00185bf0b92173c2e888af112e1c4c443400380e622cc001888f05ce00d401980370965000e03988b300de226c01a803104ae030c44385d100061bd404988ae8007000c03981451116085445387070c3a03c444982db069503c603988b71166030c44385d10dba00dc1b28a728007030c443806f113601cc12b8703000622ba061c215114e0514445807311661b740e18d5306a2224c06188a30dee1c0c45b88af1a7607fa061c06f113605144458215114e070c6a986a30186220c1a88893067e36bc05c807304ae22cc36e8031006604443a68a4d0f4620743b88687116e1bd45c440c39b5e0c0c0788473018615b4590425791660bfc2568882842b01cc33d88b2841b09fc0188033038636bc3f780b90222220a0ffc035006e17242d0414580e6050633e88b2800700d401880370005024e569876b13e2362a039c06f0956226a037c06f116e0504379814118d601cc45385c502fd01ce049889f006600dc0a08095093a1f343c68c6b00e6051444385d302ff12fc44b41458d220b6470b8278828322cc63585c3114e174444385cf112e1724457806f116e01cc37a86930c3a1acc066cbf9038221da037c093113e00d4019803700dd0256284809080df145c037849c8127024c04a88b318d617242e188af10f6229a04ac4bb012700d401b809300df01bc3e44093809622dc451850f006600dc24e40918976228a047c67d111501ce2df8c6a80e319ec453406f93aa168a028c27f03e232941818ca110da1dd4156404f930a018c4c3401f809a007c6168044809b023c47584bb009a2c0c0a088d30126024404a88db06263832026c14111a6024c0378071009e01cc0268051019a1d9404788eb0976236c25f88cf110a0bca066c145019a023c47580630dce239a0a2c0cd0d7a023c475814111a6051446d88ed0626297a0a2c08f097623aa0a0c08f095623aa066c0cd117e023c47585f90122025447784bb11b6024c37982990d2222ec18588c70956234c18982848127023c4ac88ea811f013c028806f00e201cc026891d0282239c0378071009e01cc0268051028a1d942e486ed011e073c04980950e9505160a280cd117e15ac3c182ea828b0bac0a088e70dda023c0e7820d118e0514049809102fe232c1af840d16a105fe31380cd117e070c4e88332828318740bf82f7019a22fc300808f039e08344638145012602440ff88ef02820d741d187a30f0e2d4410a88ca83ff05fc19841418dfa095c0a0852b0c5a225414f81fe82ff1b7417b80cd117e1804047820d0dc623bc30e850104ae1c640bf81bb03fd0bde46d86ef066223bc33e88c30c3a0b6c4d8429f833e1642047c08f053e1b8c477429f811e0a7c37788db0cfa14b4461429f80e601c40378051009a013c48e408f811e234c1df84a711b5023e17b88cf028a01cc038806f00a201340278491011e1d942e7874719bd023e14f82f7119e12440a2808f012a0fe400885bf0a961a1a008c67300210fe617b88cf00e601c40378051009a013c1fc891c853f01cc038806f00a20134027891d05ee233c1df829f11b50fe606688bf078e0f3c26b88e2853f08344638145019a22fc33e88c3097a070c45d833d01c60be4069829f13f21e0c47143bf841a231c06688bf012202541df83130cfa19ec14288c311be) (ReplayFast.packedGroup 6 0x262c23c89b1132e0a9e08f887d0b5509ee33d89571a161a0c61c885d1336047c69c827a83fb107c5d78c3919e1005633d8d0b0d720d5c35986dd1b1e0d2c09b8683002a0d742ed8d3904fe33c437b89b11316265c22a8975054e07f423287e108ee259c28a81911206072c1bf8305172511de1de8429088a155c239c19107d5119634187171482019434380d7071f26b46508540854f19ec4ba898b06ba342c590838f09820ef4481848f0852064415384450aae2b245da438f8d06342c33d8975132e262c1ae8967023e361422883b308ca1f844018557071e2aaa232c7b714822b0c343899505b232943474455932e262c34184ad1206064417f84a912ce047c43e8514802b04dc33d8d0b0d720cfc35986dd0696255c4348015133629e4224844d9056134400bc79101e1005609b84cd002a19ec68586b9067e1acc36e8d8f0696255c37b89b11316265c00b8677019611a40fe844d039601e418181e900a91136341891b0a82210a0fec67705fe0bf448181cb1235005e33d89971a161a0c00b83b9077a20dc4b3811f016a240c06881fd0d0e0b6417e82e7055e246c4a281b5115907f609b8815103a1d7c584832b09a21c8205ac19105fe2e9434340179a1619ec247842901a21114481819105fe150c1cf40158cf6342c35c8359067e1acc36e8d8f0696255c34181210286005400b80ad016a02140bc8177016601fc24783bd089233c44d8811f03fa25142ed82e704f70cac5f5868683fb2c845da86db05ae0c0c2d881fc826f19f433d813704f6012c235869509ea138426d86b309c60cfc28386dd024210e4685899b069611264ab8d3906562f5c53c443988d613d434a84e30242136c2838c130d660be422483c308522d5c2af8439181e12b429f4449809624e427a86950d661b74270833f17ea34d4493840386ca2f7217ccd8f07860aa213dc1370cfa19ec496898105b60aa41e1827b14061b7435d42a98a520b6c24780d305f215142ca81c5037a0aa4036807f0d7610a44fd865d0806159c21b846684f719f449681370cf6260416d834b07860eec5018d8f106e19b45a0844900da15140e285bf05560b6434388130f7609ec36044498cf6260433e892d05b60f0c50181371b1e2d041e089630696254c06981b110d6070c16c8917081b358417641378cfa19ec2068137125a26041f8c2db0a520fc2106c1b10b1a123a09bc68308d61a5427a84db026e18740b9413788d613d434a84e309b6141c609804b0cf6342c434899b1b2e1ab422486250c46188438188110cb61fac46881371316255c53c882d0f0e1c5c5208231046611344a2838705ce28ec55981cf04c614bc007897510aa10ac28880e707520832226c27f05620ab416c83030d0e14640388bd307fa2afa224cd0b1b2e012c34187071b2e11ac27a86950abe136a206c6dd081a2cfc6cb8d0a881b19ec36e840d0cfa24b44c2898105b61b7c3138b41151910362518c44880f121c2cb42d588f2129c4ba41b19802034c19e413d8c0e033402fc57d00bd020627c835101021ab449b82d5036213e435686af17ea06a436e804b134e0f0c5ab858f0ada068c09e80c514de242428382f118e5020627c86af0d5a380c2b6856f027a020216ac69d0096138427a84f9190a2fd41a983c30abe12f416a40f58ce219bc07a43fb932225ec6ac85090096261a1fcc111046207fa1fbc4c105c325ec43a890901c211da16ec2e112420b744a543f5926e1b043bd829687cf10744c5420d847e0832048c09112c10efe15b854c871b1c3c494438b842a04421c1c063132d0136026870c825f013436340038006013409740e1800601340704347800601341c5408b809a000c045433180061ff2189c04d09f50c2600189ea845b000c026822c85ef000c29142f38006185a0f7c04d000607ba175c003009a1492167c003009a1a2a160c003068d0ade001804d0eed04a6001804d025102c602680b0853f000c026875c853301340018c5a84f3000c2244257809a000c5e0423f80061c4210ac0030e11083e001804d13790836001804d0b0507fe02680030e61077e001804d0e5905fe026871480b3013402c4145809a1caa0a0c04d0e510446026872681fb01343e340f18006013453d40c3809a077a04ac23f1bcd024e20e88f48123107447d408f8ba62892038c52717a2246a01ac1a3033e006416982cf02f6021c0cb8c590be60f9a018c03500621b740dc819f037a06d414184ff00e22fcc3328c3906a2280c1ac82a5084212e430d84bd0d2605c402a85690f36141c686867b00f101561698055059d01c636e8d97006206e427f8035033e06f41418019089a140442e866f097a018431186bb054a01c41698465059d01c6038898712f6252c4ae8909080e269a038c6e30e81018627f838d146500d625d8031806200d403180611b922672030c03500c60de414181a30d2619e403085f700de06d400981a9153e130c3028037062a0de4025807100e62612038c6f1123225cc0388a5114d101ce25089790f56263a038c6f10cce2402037c62f12c901860d1819f003216e45f4849f151100c601a83790d2600d42cc86dd037206f40da803080ab0e0c07e403792861bc40318948806b1b741d78c89052100ce68182ce8063018c43b86b7054a2b1434840098bc22ab2001c009116601bc44782e704f2))) (q (q (ReplayFast.packedGroup 6 0x153c222882d00f218a435f8939150a028e49a8c6f098224a203cc87700f227e403683c3085101e60678164804f0b6c294884101a20f0c19e8a03038a355a00ac137099a19ec00a84e709fa262c0d18baf00f2009c4cb80a30fc20302051c67b004e265c03c801509fa262c0d18137099a2ebc27380a30f221f7c06040a383fa1a4c33d81a312ea005427e8137099a2ebc38b849709260ea421887871a1601e4082898b10ee08dc27384d50242028c0f689571832103c0b588690252389c088874301d60b9c0ed8b5083fb19ec0d18137099a005427e8baf004e265c03c898b09ce266c0fe88311612030663784c112cd01e633d801509fa262c37781a3026e13345d789751a16140c50184e71206030417f87990fc21f7c3ee89450f221eec13f8221197201e44cd83370512255a110c465132d068e33d8027132e005427e84e70d060fa433d898b0dd612b448182ff0d0e207458485ab03450816375887d0e4107f633d898b132e1bac35f40278cf6005427e8d0b10ee139c09b84cd1972266c23c8079004d0306060898a804f19ec4c586e1026e009c35f8d0b10561e4426a812103d903065728902804f04dc33d8869004d01e633d801509fa262c6858cb913361b8409b84cd08f2139c4348697004f255c53c8017802e20aa00ac02700f2030433d8205128a01e46858027095a240c17f801510d204dc33e86830c42129c65c814713162c1c4cd840f032207f41b5832114960e7c1d180b1847602c2102c0790cf6342c01384ad120611a400a82051336030431084a701a6262c24781fd09521a5c0858b2e840b342c65c80c0834712a44b340c18cf6265c37684a708a901e633d8027002a04dc266867d099e03040d18767132e1bb403c41a38d2619ec256890305fe1a0c33286b713161b7437a899709520a9c4b340c189220b5203cc67b132e12b448182ff0d0612a44b3811f094e1a1c4c589c31039009e00a8d0b026e133433d8683004e141c20f8baf19e21a4c33286f714060d6425e842102e215a2013c0270d2e342c1a886b70dba19ec4ba8015026e13343418079132e030467886651316091c0d1890302262c044a2411383220b9c07189e5050a1f3439d84510ea61e3440e811305320afc5338723040a01120d1c69706a20a0403880cb035e1864521825a818301e434b8d0b06a21adc36e86830d7a1c1c25e867b132e25d4685868312061f944a286bf021220b406b8a41071e299a03cc6971a160d4435b86dd050219ec4ba84cd0c4a188c31086f51022217432b86591032034c4cd853d066601e448183e7128a0c0c28c8a8f034606ac2218be9078e26545e9822080f3342c33d8d1900e21c1454786730b6e2f4c68240279a1619ec34180c119e21a4c01386dd0dda32244cb40278cf6342c34180c119e21a4c00a813707d61adc6448a8d0c060cfc4cb8415084a1084208802701a2123c33b81cb098212f418640278cf6265c3418cf112ae25d4434890300f20bfc013898b08e611da013c02702e212e42b48967047214ac4378c29132911de3e987a3032230641cf83a506c60ada1f5c67b0d0603046788015026e1ab437b86f513160fac239c67b132e25d468587171482019406b84730982240c03c82ff08c911ce4cb868312ce047c3878cbf0d0e265448d82e7194225121f5c67b12ea265c123895710d204dc34187a30fa61f844018c1908ee105c228896708e6204c10483eb092b003417f8191056e0e8c18483a488ef265c434854f0aae13a40c8818912060adc32784c1023d11ce33d8957026e1f4c60c88030fc21e4c4ba8997048e21a468586830012259c23984170726191c2df89ad0a82014426080788727190c15b868706c6049c1c9832a88e7153c2ab864b09d211260c482b6848f19ec218842d09261f2438b8ad90fc200242ab847312cd030612386bd0cf6255c4ba801510d2342c09b86830826104420780c10c4221740a38b071a7212541a180e5069d030609b840f0822104c33d895712ea21a433e89970dbe1afc416882b0f2208bc07882310466134423b8105089204440a280e5042a1cfc06080a48893054c224447792ea21a448180e10211091e33d895712ea00544348d0b026e19bc33886a7082610440388903048e034c31089970dbe042411883d784660382123c67b1a16005433786710d4e01c4481866d091e12741588425048e18ac1eb84b903fa262a1ebc96713c21ee400c83ab132a14642fa8b2c80e30344260848f056234644f082470032072200acd0b026e133433d834b002a1a4c4cd849b083e0f5c4c584770dc20344260849d061e0c140388b910f7e14c224ec67b0d26266c685886b067e1252072c111046208cc0ff80e504290f5e09b84cd0cf60054349899b0936107c4ba840f0822104c685834b12ae21a425e849512061b8c53c833f062620b44f987ad0e2e29044cb880714ce17842e483d6893712b42538476892b19ec4ab86e314f220ac3c88869026e09ec22444778cf6240c09b80150d26266c685834b099a262c23c81fc88a70cac13dc4d101e107f63708137081e104433d895710d234e417f8191051220b4418883314822c2438f86870aae0e7c1d183430626190c3bc87c1046209d42f38452802b342c1a58137099a19ec34186b30d721b7419f8015099e134c0fe84ad0952240c4b382ff04f6) (ReplayFast.packedGroup 6 0x24d45f982ff0bc21a1c40a88130ebe1eec02e8bf5124e009c69a405d8786159c214402789a6009a01dc67d001212f44974027867e0d941954017843e092a004c015026e19f4013803b125612a400486dd0cfa009c09b8015007624ac426892900ba10cc267850b0a1a24e437a89350bc201ec36e80170d0d01ee228881b103a2b645848c4305d5017633e8137002a009c01d892900ba00244958c1f0a9201ec33e893912521b7400a86830e0e028c04c89330ad602d42f4858f121a0bb440987bb1a6a030634b834c816b00541668bdf0ad61804504858f038206dc0368397077621dc064800f01d603d435c40998b9e0262051c67d002d01ee33e8137002a009c01d892900121b7449586f5126a005c2f0840f08221a1c1028a4109d6030202ec0090dba19f40138137002a00ec495884d13f218740a389350822103c2f0807b00b9005e17f801680f7178442684cf0a1a0adc38e8017895a23d2004c67d004e04dc00a803b12561044207801713f218742828935030a1bac49384a9125201ec28384d30a1624e434986d70d6e0d7419f800906560c9c3ff407b8cfa24d42f086eb028e24ac426805d895a031c47a8a4114cd005e09b8015004e00ec33e805d0d761ad427386970d2624e428586e10cfa249c42680171a69017633e8027026e005401d892b183e01741e186ef090e1acc34989390a1603aa02ec33f0a9219f402e8bf5124e1bbc03d84e710ee1aa412285970b7e12b447a80b50c3e0d741b285070dae24e203dc6b3091e19b401e859480bb01a428184a908521acc247866d095a163c54a8c4700ba18042338b99086e129201dc03b00f6028616d882080770b6c60f8549099a028c15482f907660f041dd803b05b612b435186930cda028c1a586dd0a921a0c3838005166a030c40d8813103a282c3dd8a4d020a0284241896f14f2253a050c5490cfa179c07d895f121606440208c1717c20ddc08a825d0142141c1178150820b248c1448910818719c433686830d0e16fc2a2859101a6108c0de831d01ea030c08282ed17ed04164b485d11225030e504842f1192003a01dc2db01460be4349866d05520f041a586dd0d0625f45d4895112c21c1c53c8005105a245452082fd05d9009e2a48015026e1a0c2488509004e1e1c38b8a4109260f1c4fd803b05b620dc06180a305520be41e0868301861a8c349866d05b6028c1a586dd0e0e001408282d918da2cd2082c66d0d061a1c2df8591099606f438288f11a220bb421d40a385b61ab405140c38a520b6c3fa883f1b0900ee00a81370a12009c38b8493078e27ec1d48431092e290456d867d020a044c49c86e1007624d40618c05125211442f086e115e5030e33e884d01ae24cc4da86870b3a0b640e780c3124a1e3c169403b8cfa005409b8509004e1c5c5208105022624e43708493078e05ac0e28877007624cc38789290bfe033442d890c807719f45ef803b0382302c48641c58cfa1ae43368697199a249c49483650f7224cc2f4803b0b721a1460581cf121a2924352892482d719f449c86e1026e142400a816b01d60f0c21482cd08b60e3449940eb867e19f449c884d026e2fd449380eb06ca068e415875f0f22114a0b5c84d09ce140c5fa8927002e03aa089c67d022624d454289b110ee09145ef89330e1e24a42ff8bf882271bac24983c70cfa044c602803b0bc224a2089c67d0dd6190449989b50e1e299c0898928820b19f400a861d126a1bac4fc81370a12009c38b8493078e27ec5208adb020905962078119845e0392082c67d126a124408289b519ee299c089c4c111e90416282856b007616fc42b85e10b72243449481eb0192017a01dc68319e61a1c3528118804f005401d802700f7280c1e186270551009e01d8137004e13ac20c84e70dde20b4284867d00f604144d886bf1271041601384e7083204dc275803b00f61bbc4168509002a19f449a81051252065449c86930cfa0f0419f84e70dde1f84089805f0c0e2fe4260803d11ea36440c88b7a82271bbc40187a3121a2eac5994105826e142433e841101832134063407b8cfa2134377882d100604dc2848491002a27e430e815f06aa24d4075841100f6031c494403b826e009c275841909ce1bbc41688030fc214242488549002a19f401d89f90c3a028c42689350822065449c80c7125201ec06788f5032203042ab40c790061f842f0851508922aaa01dc67d0d061aec35c866d0cde19c434b86930e0e03ac154800507761afc666896f12460bf417688130412124c38783c713421b445ef85e90c6210bc0de85450b72031c01d81fa81d734d449c40c18dde20b440187a30f261424248867d13f21874051884d126a11440ca8929127201ec0ab80cf11ea0bfc08989250e8a249c23b849506121cec1d1881d072501ee1e0867d0d06123c02f867701962434260836f063e01ec49981f700a9028e4fc852901a60832013c6ef105a1f843e981370a12152400a867d0d0613542a9854f0242060c0c88445004e23d416d80791406089c47c8a7912161a4c35c885f13f101e61e186270851009e37787e10a12153c222855303061f4c26a81210cfa009c42680790182028c4fc835501e2249a051c877105a1f8405189391a6a1a5c5fa83c31b21028e43b89b101450306426835304ae249a03cc67d0fc21bbc2a98183004e)) (q (ReplayFast.packedGroup 6 0x9ac3c281df0ebe1d6419584d30259003e29f800f19f61b5a0c0c6b302d721dc2438e0e81eb1bc40ad834101ea05ac42888f7128224f40c88411081e114415b80c082d71bc41a0835f02d62e1c1ce8255108a23fc138808a82d700143d187a10f3e1e9c3a6875f16120004195881709a20a7a0adc55d1249054e49a8d4b0c1103d637880a310a223dc49f8941032210442078477056e1c5c060893d07de124a060c4d90aad028e378800516a215741af878b10762934584827104d60004045881680f716fc25d806300ae130c25f8de1014601ec2b5802f01ea1c2c25586dd0de611d40c38ba90f521afc23e88330e3e030418a836507b2137207ac56b097612fc18b80e9095611d43d481f7058a0b241dd848b159e2a9405b8315030e0de4075c1211bd1015e00280571a82018c07585bf097603d44c58383095635cc25f89670b9611444ca84c300ba240c0248163128a047e4c583e70de206440c3828500962eba07ac0630cfe24d42eb808d897e24a202bc5bf000a03d44cc808d00ae269c0258cb9130e268c08f89ad115215042eb83291296130425c80b1800a25ec48480e305ca26441fd82910322279414287cd085a1d4c3c682991939015e07a8005011a25ec4cc86bd016224842ef896d00ae139c27a887709fa264458383fb02a6257453c883116122b940c04153800a261c34b81ed024213543c8882b05720d7454b4057800a03d405885411346266449085df12da054450185c7133e1af4046897b10ea16fc0a9815b09c227cc1a5898713222c1c1fd895d0512130441588331212015c3c8822f0e3e3064431808a82b70f44312862101a60ac40e48a8f0ae60ff42dc41538b7e03d44cc89210bbe25b42e3899f07a215044d181530c4a188406982b1091e2a3c339866f102216da0a9c4e113e61ae41a58987132219bc4ae84c1091e242405c82fb040d05462818623077a364a058c00501ea02344cc80b1067e0d44501895d082a05440a581530972047a0a9c0051212140c4bd85bf0c4613c442e84b908ba261c336896d0852145c2e283b90fca267c4a581f11771052e002890906ca1af44bd887513222c1c1fd81910572015c416882b10621c5c3af8b0909260cac2a983a909a2052c116415182a219dc0e5415181a20d9428186bd12f612f42478991160e0fec1dc82b9106e20b441587ef0e2e1d7c0da8497026f1aac19540b1800a03d4046897b133216fc058813701a20c3c2608d1910d60acc4b686750cee20dc42e81bf0b8a21dc4cf8d8510220eac2da4137800a25ec2df890901f225b42e2899f00a2252c20e87e51322145c278898681f3001425c8991083a252c13f83031a8a0ab443b80d3091618846c9806c816303d435e85bf023e26b45f980511296158c26087cb1211023600280f5133216fc04689a3197233c4254896d0bbe1714490899f0162365c4c38411081e32243368a09072e003c0b3869712ba365c4c384ad0092242465c8cf110ea03e44a58c4d02270b941b281910dd20a2441688330f0e1c7c1d1839f04a20c4c10740b1895a0124002890912da32e42348875052616fc36e8703132204140c880f91296158c1728849105a20c4419878716121c7c06f82bb0aa6144c20d83a3073e093c0a9820f062602c207ccca51942014407c830304ee2a42082c9910a0e142c5118ab9130d023604680f5895616fc25d806301ea12fc26188bd147e01241888a130de6061c08281130bae263c4bc899d083a06b44a4411392ca25844b4841d035a24f2082c8fb0bae128207ac9750b7e12ec4c583830de2004c18a8063097e130c4b38a3f1206114450981910de6266c2878b7d14f103ae25f8a3e81d3032c23481f70021031e3f087df0e2e1e4424b86ab09a9030e15d82bd03a2075407380e9009902d602e80ca8147259448c85e5131d026661e8adf147501ee48689290bca24d202ec1eb0f35014e39f814480770e040ad402787be305a00ac595162a165a004c3c3077601b404f81470715001633e8015001200141e08017097224ba00bc3f10551001600a802707e20aa41e18a0301421b74013801507e20aa41e18a0305b60be434986710cda0eec1d98009000a25bc4c984bd13e6242c4d282ff0bc21a1c40d881d1436282c526803b0386317c0d882ab002e01b201dc96f134a178448582ff140619f433d89230082199c56981a9033606c4664806d017208dc0294005804e00541f882a90786280c16d82f90cda0d2c0048137007627cc002895512ca246417e840c80770fc415483c31406028416d82f90d2619c433686830e0e12f401d882d148201ec59a805d0d0e17044b5407b83861e0c6a989aa80bb2cd434382ed0bc2247a01dc3f10d7e209c16d834b1019009e004867d125224bc27e803b11ea009c332893900ba1ae435d89f30d2e1b7449a89270bc2209c17f8b1080bb19f400a8009125e009c3328939007623d4494884d13f218740a389350bc21b7c09b82ff0d0e206c4098ad90f76289c22f851b0115009e33e803b11ea00244978929109a005409b802713f218740a38935094e104420785e10dda0bfc49586871036204c56c8209001a0adc32340278cfa00244978137187224e4013869700ba1b8c33e8009125e30e45ad80ea80bb145c253892a804f19f4004892f187224e447a84fd002a04dc341887f0d66) (q (ReplayFast.packedGroup 6 0x1a7c36e862912ba13cc4c38413082208c41fb40f5800a005c0508057033e068401e861d134627e4282807b01d6267c02a869f0d5a051c43a85bf0096261c2db85b90d9a27bc19a816712ba03ce11880f481d7172c2e6896d0af22482050c03d00aa1ab402b89f90a0a01ec00280170c3a268c03b85bf019603cc02586f7130e02844ae80eb0a761d14146894b13f60eec5e4848f0402033c09a899f0b9625b425480b0826b0fcc3ec41078196184c7238d5e8143001400b80f300ae00f4025898713f2051c43a80a106c60d8407ac22f01150286002801700ae00f4079804b130e103c4fc80c700ee24dc43a822f046602840948db681e7001400b8057007a27e406380cb00aa1a7c36e850500ee24dc43a89a701e625746f4812109c6261c117840f046604a2079c005002e015c01e861d1346015438384b912da179449085cb133e01dc49b85bf097a24241788049134e1a7c36e89f90a0a01ec597894b0ac60c6c52481cf06e632f2075c0cb02ae26ec09940c78a0a0e9c2098135130d028602b803d13f2051c002801710ea051411982310642032c02a869f0a0a18a4004823f09e6123c4c380b9019e022c09480a5012b0364484405580ae00f44fc850500f6001400b861d134618a403b88750b7e2cfc0c2898712ba104c207805507820eec2c6896d0b9617944cf8921001206144ae8b3f130e24dc0cc81eb012a1adc050805d197a11a431c8d5f116202a625685ac814321d44d38bf31bd208bc09440958ce21a4c0fa4055800a005c02b803d13f2141430e805502be02a435b405580ae00f44fc850500f616fc2c98005002e2cfc4c3840f030a257430e89a300ee123c3378677019611a435b81b7033e0cfc49085e512da12e4260814b0f860c7c02a89a680f719cc2b6856f0b02224201ec01700ae16fc002803d014201ec33686c50d6621fc2818877048a09045fc8de680f7001402b8017007a02842df8a290b22163c1e1807b10ee13f404a407b802e00142df8057007a163c0b08693134e1a5c4ae83bb145225b42c88b3f130e01dc35d833f048a01ec1b28991097a129c484897b0a2e1f944a580c7133e08d438740c7938a2ee40f881c6814316fc4d180a10b1e0584054c69317e6041a050c5bf0cda15ac35986b5133e21dc2e5824517f225b201ec01700ae16fc002803d018e15ac4cf80a11346172c2e6896d019a2482050c005002e02844ae803d09fa264427a89870d5e01dc0548936818f001400b80a112ba00f427e899109ea261c357887700ee24dc02b85bf145216444b681c1124217944d180a9950a269c1a0807a814316fc02b803d10ee06ec0658005002e1a8435786dd029a13f42df8877037613d44c384e7080e15ac4cf856d0cea032c4c881c112420cec2e980a912da12a4260897b07f62424042c0c715c900f636e8005002e01dc49b80570b7e00f434b86b9067e2fd404083c300f2261c2c78597088a19cc2b6856f0352123c05c80c50ace24244c882f103220a5c3c08b090aae133c2ac403d800a005c4ae86dd00ee24dc04280a10ce600f44c3804b09c603ac4d3403d80ae028433980850d7216fc079848f007a165a079c005002e015c050856b133e021435c833f078225b42e589a313621c0c4d3807b132102860028017010a1ae419f895d0dba01dc49b887500ae16fc51485910b1e25b41e181f9048a056458589870142264461c84a7134e25ec28b8195089a37a2050c40f0826001400b805712ba21d403d89a70dea268c2f28921036e00261178233001101ee002801712ba21d41b282890a1601ea042c005002e257436e8077126e21d434a86930d46041c4c389a713e62644511836506820a2403dc82b0ebe1e4413d8d2480ef001400b887500ae15dc2df829305b60fc4340843905f20d2c4c3866d12ba15140a3840f045e05fa00bc0570b7e01dc16d83f1002e0be41e183bb0cda19c4501854501421a342114077897e16fc25d8077030e03cc18a805700f6130c1bc8063104e20cc38f8deb10622c24415875f105a1c5c3c384ab005e2ea4024808501ea0c2c01f856b158238ec6bf40f58b961c3c4bc40f381e616fc25d805700f601dc1bc81870986012425580630d2e00bc5d480f50d7e22341858287105a20c46bf8c9b0efe1c5c56d8b0919ee07a401f80cb0daa15b40cd816b0d722fd41e1848f01720ed4178890111f600845a388fe83371a5c4fc86ad026634c207ac02f01e905362c7867907760a3207ac4bb00ee0de40c384c309562ea435f882d01ea1e1c0c040f580ee061c25d837909562ea435f88330e3e20c4584882d098608ac07a8093924a024c49540f5897612ac5d48379030e018c07a814c830324044b9894301c628520a6caed0c1103d635f882f15b2130c3a680010e2e001440b82c10822103c47d802111ee053c570851106d60efa079c4bb00ae01ec03b8379030e130c2558063167e385c5d486bf105a20ac41888330f0e1d7c584871f010a1a5c10c408597520de40c38315113a03cc331844b0caa054c6f584ed0ca213440a6407780ae01ec26184ab0b7e12ec031804b0d261bcc3488e1704320b6418a802902a6056c0c089f9001e051c04281670c6a18ec2b580b500ba19e46e18bb9013e073c07a80770a6a25fc225812d8f0a134c38d40f582b60d0437880f5086607341af883b0576) (ReplayFast.packedGroup 6 0x132c1a086dd05e20f744d3836507e902ce0338005001635042b580090b2619dc06580e9036e07dc260831f0df5019e002800b1a8215ac004858f0c3a268c2c980171296019c065846d08d611a40db819f130e25ec4908bb9098212e4484899105220dd44f240a995b21f22033c00b000a35042b580091c5221dc2c7861d13f219e42478039019e0fcc3998909099625ec1ee8076801300140058d410ad60f041dd800900a303a46af400988fa00144a58487001635041e0896d077615ac49b80170cf20d344ae835f001206940d08be90b722ee461089af095a268c4c8829112122ab458b8c1c801300140058d41069a25742b58679078607e403383bb10ea02cc2718987018e103c00440398b1e38a42c989f910ee0684448400b8072001400585730ae201fc33a8673007a2664034806d00a2021649080850a062bfc054834b12b90216484897b00fe280c15881c90a322c7c1ff84e10dba139c27e898713220fec04240a98ce6140c57f848f190e0ef4265885d0dee268c4d383650ec1014601e800b00da001401c897b0ae615c403f86731a5201446528ca1037e280c1ae80d7012e21dc57f8a2d091e321c4c383bd0dba132c1a786f7134d01b62b885730cea0c140778c8d0d1d01a6002897b0ae615c403f8675007a252c03484bd07f601b44ae8351178e320468c82d91242072428c8a970676213c35c835d024202da036c005097a0fec4a5897b0ae615c403f8675007a0d7c03681210152046c1588d1905b2248428c86b909c202de27389870826104426a8757018502a6002894b06be12f41fd899112f621d400b833f14060cac20a8aff0f261e543cb875f0982321c38b8ad90e7a2c24415849312da1b7463889a7009632e44c389a3183207ba036c35f000a19cc25e83fb12f615cc2b8807f0cea21d405b80d700da0cfc5018a2d130e125c3e287170ebe1ed412b406d822e046a034c005129625ec2b9857100fe19d43398875121201b405b8101173605ec2728139130e257455180690f0e134c268825680db00142b9857100fe19cc090806912ba0d440998c8102360c740df887700da2bfc35c4069800a24244a5897b06be2a8c3c2878b0ebe1cec195833f021e0fec5664039801615cc2b8807f0cea19cc01e8005094e2644054848f095a12a448483c5021606440348c870d720d2c36e833f12ba00e44a5835f05ca0e7c3d187a10f0e1d7c09b8aa0807315c42b986750ce603dc05b80390286012c4d482f50e0d02a62b9857100fe129c33a86730a0613d4282887714062c7c08d82b1037e12b418e80f7016e00e40a181af03562c0416383e502061c1a01cc5730ae203dc33a867302ee05e416b85b30949002e002800b0cee20dc050803905360a8c08e897b027606fc43b80a8823b1244002800b0cee09fc0508a03021e0fec01c82a30536252c41b83a7050225741af80a909ea21dc4c381bf1242297417183c70822124c56b80c28153280c01e848f1b1e0eac54980a90b69043e002811c814309fc41b8677000a140c1dc848f11aa0fcc06882a107c62424265897b10ba199403b4039801609fc41b8677000a280c01c85b9078e0eac1ed83e312f60474002897b12da09fc4a5867713220fec6c284e709261c5c3f0860b18de269c65c89a28073280c002800b04fe252c140895d106e005c0e780a105660b64087897b00720f8c25388d513220edc4b68b51090e1e24546881115b21b74277410f801609fc33b8005021e047627e885d097a199403b8908821f073c24883fb13220b6413f894b0502257441b8b510f161e1c39d882d18e2269c025898713ca24241878afd14b90286002800b04fe252c140895d106e02e406880d3121201b4050897b023a043c4c8411d84fe19dc27e885d060201da050c3e309162352005c679019602840058a03034e07ac0fb8af480170284002867908d6032c01e8999082a04740e781eb03ee006c4ae800512962484234897b08d6261c065819910ea005c23f82b1055e0cfc16c831d16a20d7c25e84c10f0a1e243c583fb12da1d7c50d873b0656002c1e48128823b19e406581a70143028433c846908da032c0cf85b70b722ee41e380cb037221dc002846912f6100425c83fb09261f2456c80f50852363a07ac0cb037200140da892108d200f44cc80eb0c46268c0188b6281d721dc07540a18cf211a423680cb007a12142408c2f0142067c2db8bb9077a03ae50180a99b1e204431540a1890a0014235898701960664234887505623204157833f1406257416c8415077a03a43cd894b039e0d7c5a887850ebe08bc209812906550156171800512da25ec4c883fb0efa2af4216882d0f0e1c5c02a4077800a252c4d385630a8e1e1c4168bf3109205f428384db130d015e64386dd1296269c1a58b910ac620b417187870e2e147402ac3c9018500f616d83f105f1005e00285bf00ae005c03b803d13f218a430e8505134601ec02a869f014203ac4cf80f5078216344b685e5124207ac00c805d0aea16dc2348d5f0fb602a431e8e3b1922088c08e8048815318e413e80a881eb001400b8057007a18744d189f90a0a01ec05080eb133e015434f86ad00ee16fc2c981b70342067c07a81e7067604c45f4819681eb001402b803d0c3a005c4fc850500f616fc2c980f5134602840db89210bca25b4254819900aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c4a5898713460d7417284cf0ba9015641687e1132224240c884690cf218343ed8d4312da00e446085f513460a444ff403988d219e42d485710fb6350c07b8ca105ae186c1ae8cb9134e2c1c3614007800a00d448488750002166400b897b007a00e4065847f0332015c034892100aa0fb42f984b913460fec1488375092e124c06e800680d306d469440578072032c33b8673007a000402b885d097235d430d4057800a25ec01a89091296038c01c846b130e11fc0658c2f08f611f433b8673007a00044c884cb13ca102c2f985fb0f921f344908ad90f1a0ba415f81cf080a03ac21480f5063a0aba01cc00512f600d401c848b0c1a19e441b827f05420fcc08784ca8073001401e8999006a00e413f86790ae615c4042803904fe00144bd8035000217ec1818ca51942132c156835d01ae025c27e8a0309c6123c2128987190e30e436e834f134d00e6002897b006a242400080390bf617d426584fd021e123c03b8a03084a30e201cc03d006a000401c80558996217430d4039800a25ec01a8909129600042f984090972268c2478b571322139c4748986806b000400284c3095a130425e83fb007a015401a85f501a2015c03480a11406363c01c862a80d3072c33c4057807a12b4261806d00d100d64b6897b1242186c65c8c890a42195c02b835706a20c1413f837f006a072202ac03d01a20014273850310ee280c01c89210c3632e44d38b0700aa252c13f870480ab0dac02a4039861e3302005c5a7001500de40789a68023161430280ca8017330c33c4009862a12ec002801100120de4014800f02ce002c01b80b3131d00de00b86f1123225fc051886512e629a429a840f082207546fb8785041e134c3af83130655002e48086f1094100260088017001224044228dd5094223fc47988fb11fa114455685090b1209cc20784110462202c06084eb0e3e062417b820e801300244c78979016e37da004c00912c2258c4b3891312ca27940548b628013005c004800b12e625c448a802b946a133c37c40118072250a005caa30f122b645568ac7123100264a289751316114408f4001801200040158011006e002a02ec9350cfe0e0a005c4bb043612ac6b980730d2212fc024808705b20f2c031831700ba38b404686b7049202240e7802f001502260448224811b0f2c27a88770016090c262408785b20f2c35986b509ea21dc00582450482131418b40739ae6086c1e586f3030e024c33f83e7120500de2618008802300242618009097e021c00880010012023433c813b002200240008087011a19e441b802b050623c41d58013062a12ec0318017005e00dc247829d0d221b7437981871752209c2258039016a024201bc009097600440178001010e023433c802b050623c41e388a100260c54031800500e600dc063844b0167018c05940c786be03a437880b680e7018c43b823709ce228418a8017000a01cc5d781cd06be031c074c97307122402063c0b7018e23f448a86f912c1031e1af87370a121f243e6891710c22b6438f8231066102de1cd897880e70c54031844b087a00e41658072816b20b4417878715b22ab4137408d8cea15cc2b8868f00fe023443b868d163d0236247868d13c21aca043c009005e002403184bf002600ac50986f30dba12ac25d889d030e0c540028ba91722112c416882b10621e1c38b8791161209bc40b8c1900ce0d3c249839508620ea40b2406791fa2aec4b0402b8022000400480630986019c0098585097e284c6528ca100921bcc04382610055019e00484ab00120004261801119b202d425d821b00c6019c4988935113223d44868a35011902d60b184bf0091019e25d821b0cfe0e0c37884c31206018c48d84bf12ce00b43b987a70cce0a541be40118012019c008400b801619fc496884b11e9002e481800b01c622d2028c6e516b900462348009097e00440e780b5098611ac00084bb1142014418b84890d2219fc3798383175e2514523818680a311a400484bf016a130c0658011033e073c23f846b0cee000425d8063002e001400982b1062a0cfc051803900a202ce3788072814722844c789650bba240448c80410c6d01460318315098612fc234846b000a00e4028807380e6013a028c8a1002e2d443c4878715b21e8c5568426807325144a488f7121e073451a893c8017260455389448003002c23e80090986002c2438009095600f42b5800b07820eec028822b078607e40a38009069a0c5401784bb00c62ee40a981cf02b6000436e8379006e1adc014800f067e059c01c80a3089500e6378835f16a204b44bf400180c60c540ad81530456005c01c86f30d6e00a4007833f02ce02cc21981cd06be2d4441d87890f1609ac1388ad9149a07fc3228001082e0442059c44b0456005c051885111ee25040c8840f08220adc6df4039830e2ea4335400b801200bc01e856b0976018c00b858f1c52164c4fc862710ee12ac00580b3097e19e4247803908c2033c4fd86b7078e1b74379818717521afc416882f0f0e1c5c56c8181092630fc46240b38ad6032c236819f0869002e0058067897e03a2005c4c30ad600f403184bf1abe0a2c02489fb1792041c1f0830b03e215fa004c0050016350449b856b0012163c714859313f2189c43b81a900ce02cc6af848f165e0fcc39980b908c2033c4ae86b71212) (ReplayFast.packedGroup 6 0x44cf8017006e002625e86650dee30e45018359084212e42538171001225b201bc005007a32e44d18053002a19d449089990002267c00b8991052200dc1b7880310161fb438f805701a2242417d8bc306460cfc580895c80af005c002848f076615ec0d4837f0562207c4844037806e014e00280150cea2484000899f002e140c27e8a0300a632e44d1829104e6015c4a5882515e9015e0028cb9134613f44c885031406139c00a86751242001c4c38001133e1c1448481910aca25b425483fb0aa61f7c3f487910e3e13545e18c6702420c943a2895c80a7001427e899110ee08dc2818a0309ce005433a8921000e261c000899f10ea005c4d38b07020a014c02a8909172e105c20980fb162620ac0e9879109aa048409481ed12b901563828c6d12960b640ec8098802b2c8400a40538fbe1f743c887bb066e29e44ae404b93462fcc407402d800a269c003898712f6145c01e89990002267c00b885d19122c1c1e9836d005a074c02086ad00e2104c170404190ba00144d38001133e363c1a5815112ba0d946b1402d800a001c4c385170002267c00b8b12802b00144908007130e00044cf894b03b200b44d18cb910ba269c4c8801511420262016c02d10ee00de0028921006b00144a58001133e005c57187fb15b61e34401836f1b461b74717895c805b00144908035000a00044cf803d1332252c016899103b2001c4c382e30132269c65c89a3006e1fec307878d0e6a368c0d48c8112b900de0028001133e005c5714035800a00044cf803d133224844a5802d132201ac00b80d112120ba401a89a71972268c18e80370ff62b8a01bc99f12960764307878d09be368c0d48bcd12b900d60028001133e07640038099130d00b61808c69134d00ae253897a802b005c00284c112da12b44bd83fb088d0046256897a801315a463d897a800f001423584f509b6001c6a08009069631843108172801300140038d411b2e1b7423584f509b6141c27181210096269c4ae80090d720cfc2018a78801300140038d411b2e1ab423584f519fa123c1d984db0abe257436e89990a0e012c4d38001133e005c58986bf039e20b43f6857b03520ac441b827f076e252c0b983711022196c6b1838704c614ba003c46b09ea138c002803d000e257459f86dd126e04840258de9134d001e27a846b18c202044fc84e0800300140008007001235042f48011130e11ac27a817309b5004600280090002001c6a085e9134617bc49085ed12da15ac49b8011002a032c0158aa5006a264401b86b30d721b7419f82ef04e611bc401880910161dfc016871f12120e940c18041091e0eec6af80af0631010605c80ab052e0eec4e94037819615ac4fc8587091e0324067813513f500d601a8c38805700540658011000a002400080071a8217a44d185ef1242005c4d3802b006e00e6253880f12f500ae0028001000e00246a085e9134e005406589a30bde24842f6896d1322041437287d10d7d005600280090002001c6a085e9134617b44b68015132217bc00c856b0056357c16e894b124224dc3a8895d04e611bc1a0835f10161c7c148839c802b00640028007001235042b5802b1abe004400085e9006e129c00a40378dba2fcc359803587ba161c247402b802200040028007001235042f485ed0cee11a44bd80350dba086435986b713f2189c0ae829117e612f448480370dfe00aa01bc95d129600a42318df6806b00040048007000a3504234897b0cee17a44d185ef124217b44b6856b002a1bfc01a802b13220fec23788030e2e019424980d7078e07cc2464035800a002400080071a8217a44d185ef1242005c01b402b8ad60a3c61c4015800a00244bd81990822104c00080071a8217a44d185ef124217b44b68937129600544ae82190056200c416819508de269c37b89908057252c177897b0f0e1c5c1b480c306ce158c02686f701ce01944c8401585de0d041af84b7148a030a008c005000e00246a088770022032c2408db48023002400280071a8200042f685e91346139c27e85ef00221b74015896d1322114443b8237081e104420989210ad624dc43a84871b6a00544d38d5f013e04fc4a5895d02560d0411881d1096e013409487a10a1a1e4426a402b800a26444b689fb0e660f1c4bd83fb040500560028991134621d400b810519261afc415882f0f222b6426a8bb702d2052404540119a8214144fc88770d6a0914243801480172fd44ae83650b162ef2004c007000217ac2fb85f90be212ec261821b005e026c02e825f002e002433f89671206347c22881910de21c7426780c0801324c4494802b11e9001e00380010bd617e401a84ab002217c434485f7002612ac4508d970011001e01a8001002e0014484800708d2129c254800b132225b401c8675050220dc13f895d13f623544a584870772280c54685210dba268c30d870705ca351c5bc80d7155a382c5504039800e11a46a18005095225b425389910002002c01a890910ea0a4c00b87db0cf215c42d485a50c1a064402b80550e9a03b403680f70072328416b82d3106220cc490861b06ba0b64584871f008232e408a8b071856106c1098053017d01b64c889090322252c46082e50bea268c14884510aae1fa438f821d067e0d441cf835f12b9015e002899108d2141c08284a5134e035c07b804b1972)) (q (ReplayFast.packedGroup 6 0x3f410a81230221002e00d8005134e002449b8d41000e261c00b802d001626e42ff856f17b22fe2005c0050012350449b89a7003624844d1800b0a0601e422b845908160cb200dc005134e002449b8d41000e261c00b801b005a00942be8607002a04f425c810517f21afc230882f00f2054456c84450c8a268a016c87513f218740a3835513462574208840f1bd2049c15b84d31aed0096002896d134e001c4c38001133e005c3ce897b094e00144d3801b000e261c43a89910a161afc4158791004a139c2818bf501e22572012c005134e264400d8005000e261c285896d001224dc6a08001133e005c3ce86bf12f620c4584802500f21114256855703222422012cbf512ba147c00fc4ad1211006e00280091a82001c4c3801b12da007c273850509fa27e4012860102d5009600289a71322142c4f389a2803f001400d896d134e00246a08007130e00044cf80170d7218744d1879d12f61db4626401b800a00246a084b9002a1ae435b861d0e0d0056303850513f20332004c005002a00244d18cb9134e006c0a88a030982242407c84a912f5006e0028007130e00244d18cb9134e21744c8850b19121b7400d833f06a21abc356895d00820d9453c84ad105620c4484875f16120644518832a8037001400489a319121b7442e8cb9002a00044cf801b01a212b468c8d6304fe158a00dc017000a001c4c38009134632e44d3885d1322142c64486dd0002267c4b683cd002a242400d80251296007c31f4025860636a4156887701a6188435c401f95b61e1c0028191134e142c43a80171296158c61e82e503c220c441980df16121c7c107841b031a0e7c1d1823b0281006e0c889870a1621d4140827f12ba2e444a5882d10620b943c38b0901be106c0894009802a00f40028007130e000432080250012264400d8c87003e24240c8802d09ce21dc35781bf1b52252c17288e912f612a44b68611009216ac3f087e90f0e1c7c6c1828112ba0d7c3588b50805b0014016801b0012264400f8909032200943208015000e261c35c8d8f06960cfc01b896d077a12a4214897b07f61f0c222845704fe0c0c01d855705a21f8406b871700c900de00d803d0d72001400f8909001226440128641002a001c4c38001133e005c1f68611009200cc3f087e315b62b642ce8aa9039e099411282a50451007e00280090002267c00b84ad12f60fec2608a9912d9006e002800913220094000899f003612b44bd84c10fe225b200dc005001226440128015000e261c000899f10ea005c4848191006e0fb400f84e710ee016c11b81bf1b52252c00d84130822103c17288e912ba0d7c01c8233008900e61a28125181a0e7a00fc005006e0fb40048025002a00f44cc8007130e000401c83b7077a20dc50184a9003d01160a081450f5a08fc1ea80db1655007e002890913221904100897b07f602c44a58303003e0ab201cc3ed000a24244c88641040212a44bd83fb0162252c00f80690196123a00fc005133e005c1e98201017200e40228723003e06343f087e30e2e0cbc00681fe803f01143918005081e005c00f8047144e1f24401800d15b607fc12988cc807300144cf840f0826252c00b83d30322080443a8039031a011c3a787c9021a003406b82b7140a191c0e7880315b62332023c005133e21d400b8ad913aa0cbc51388cd022206743b181e2807300144cf8875002e1f843f1874d15b60cbc08688cd033a038201bc005121200244c88025000e261c00b896d006b11440f2803388a21f3a004c02d000a00044cf801709fa0022016c025000a001c4c38001133e005c4d3802d00661e740154033800a00b4018c4b912d900b60028991134e00f44cc8001133e00b426084ad12da28044bd402d807a0014000899f134e26640128007130e264428586bf105a2b6c41483a908621d544178ad9002e2ab4197896d0952067417040258c822fcc002803d0dba19043018c870002267c14884fd151a108425e84b9094e25b44bd817114fa21ba00ac0050002248400a86730cee032c2348025005a32e44d180330dba00c41488c870d6e2a34210803510720dfc6bc8ba1032614ac2b44033800a00f40168cb913460054234897b12422664000899f006e00cc4b68da515b6200c5b14037800a248401e802d1972268c1398015004a11a44bd80cb033219dc4cc8007130e00044cf8875002e280c332899107f600d43238705100624241e9834680670ef40028921007a00b465c89a304e600044cf801700661084323880315b6166c1e384c1008d00ce0028921005a32e44d18015004a00d41de8273019619dc000899f002e1ae461c8429067e264422284570c9a200c4058adb0e3e16745e181cf12120c14019402d800a0054234897b1242001c4c38017134e012c00289a7005a0d444ae8365140600542348001133e21740a88b071ac500b600289a7007a0054012846912f6032c0cc86771242266400389870002267c00b86b70dba0db440789a310ba264402a841308220b82012c0250195005600a80051242001c4c3801700a600dc4d380570d6e1b7401689a300721c1a016c0570d7219d4016862101a6123c254810a80af00144d38007130e21d419f835112ba0d9402b8991020a068c1444057934e0d444ae8365067e217425e89a317e62424139886705f6309a01bc053000a) (q (ReplayFast.packedGroup 6 0x5c1e78a83013a02da001c00500123504001800b0fe6001c4c38875002a264433286f718720cfc10c89f912ba051c0124015800a00246a08003002a03544d18027002e002c56d880300362ab44b6401b800a002400a8d41095225ec000899f000603544d18007130e103c208800b15b6200c3fc873b004e21d400b801b13f20dbc323814712420adc02f80cf001a242200dc549000a002400a8d4109520fec1e0800b0ff22c243f9875f004e001c4c386b9067e006c26884eb003e0624016895d06c63492016cb7b1b21007e00a8009000a350400180d51346009c00b800b15b6200c5138007130e21d463f808a8037005400480051a82000c06a89a3004e005c0058adb1006289c2a484a907f60f043fc8b09000e261c43a825712ba3644222864d0aaa09ac0c78189011500560058adb10061fec38f860f0ff22c2439d87f30f22009c0028009126e350400389870002267c43a801709ce21dc27e82371322007c4d1801b12da005449082ef04e61934018802d00ea1434179816d09a9006e0028b47003625ea018c4fd1322063c1a48aa9074a25b41778015124100b62078411000a13f44c88877046e21d400b814505d60adc045872512da005449082ef03ae08441058043052a2f0a00fc005000e261c20784130012000c6a08877046e139c00587f310ea1bd43628219067e00b44ae401b800a16ac00f400b800a006c4ae8007130e002c000899f10ea08bc01d401b800a00246a08001133e000c10c86f51346005c2cd83c713f60a3400d8a9f12f62b544b688cd039e19e42be892115c6252c16184c1063d006e00d800500123504000899f0006086437a80170b360f1c4fd828d119a073c37b8007130e19cc2b78031040200cc35c8bf5078601e424780a7018a00dc25483ed01622cdc4a54037934625b456a897b17321292019c07b13f1006e00280091a8200044cf800304321bd44d180170b360f1c4fd828d119a073c00385050d5e2ce400d86730ade00c400a896d15aa25ec29c84a5015a0cea018c92115c6252c1bd85fc803700240028d4104321abc000899f00061bd44d180170b360f1c4fd828d153e25ec56a896d002a248457188d88017000c0028009126e350400389870002267c4ae801b0dee1bd44d1800b09ce00144c880170061002e00280030012006c37a89a30dee26444ae89371a82001c4c38001133e005c0058031806e166c26a83c707f60ad40028875002e1044207803715aa13544bd85070a1a11a425284ad01ae24242d587e10fc61d3456c80bd059d002e0028009126e2574001801b06821bd44d186f71322009c6a08007130e00044cf8875002e13ac00586b913f201ec2cd83c713f6011c00289371a82005c1e080450192033c07f890903660c8c490400b800a001c4c3800300121bdc4c884eb08321bd44d1895d004e24dc6a08001133e21d400b86ad0826166c01883c706b627ec11b824504820444005896d07822fe46da8607013e24846198214801700140048d410002267c00186f51346005c2cd83c713f623340e783ed15aa25ec00580330d9e14e43658262806711a425284ad0b5a0a2c07b403182be001400b84110b3600c4022896c806313ac20c8875079e25ec256890900660bc43f187e915b21c7c12682ce803700144ae8027001224dc6a08007130e00044cf8875002e0d0401b80410062135427386b313f218740a3815f1346006c4c88045008f25b4556802510010116002801700be248426082ef0646242200dc0050036129c490897b00be2b544b64031801200146a080030002267c0228c390c3a129c4d1897b15aa00c2022c005001224dc4ae80030682009c4c883fb161e0d74692875f0f422e1c00f40418d6a0eb435b40378fae1d6c3e984110826001443a801709da0d741b1835f06c208cc117894b011601342cd859d017602941e381cf01ae27ec3c782d6804f001400489371a82001c4c38001133e21d436e821912ba104c20880270d6a1acc19f84e710ee08dc01b87f30076010426a87d70eb60cac119823106c60e44026808b01760552020c0370fe6000c0138c390522001436e8001133e005c28383fb161e277423486d304c2285c252403b881e104c00b8127025204940ee808a806f002436e80051a82009c3598877046e139c00186b5067e001c4c3840f082608644ae8875005b1e443af823301e204a46e88b0e804f00140048d410dba08644ae8007130e00044cf887513f218740a3850513461adc19f815f0522129c4bd801b1242017c4b68ad50fe60096119802480370014253897b067e21d400d80cb033200943f9808f0061009620784130ebe08bc094823106560d8c045401b800a129c4bd80170972123c25e896d076624241e7802715a9000e00280091a82000c00d861d17e5006e36e86b309fa2c1a001c005134e001c4c38001133e005c00d800312da1e744bd84690016275441786bf094e0412005c469000a24840048d410002267c00b8ae30b36252c1e389fb095a0a2c3c780f7063e211a001c005003624844d380091a82001c4c38001133e21d400b83c108261044207800b004a1ae425489f90c3a25ec0a389a30a2e06540018b1300ea074c1fb4025881e1044209800510ea005c273887709fa08dc6da89910a1603ec589882d1056074c56d87910b3613541e389fb013e) (ReplayFast.packedGroup 5 0x2e18585f91171002600086950d2e12ec18a84c3001223cc48689190a3e245a004c0010d2e12ec18a80630d7a12ac009857700120de40054013843601743ea8d72801b130c255800d002612ec4b94013801a004c00d84bb1201006e0008697062a1a5400287e50036145c027401b8a8e2b7c4334013801a12ec4a1400d801a004c49e88510a1e000403186950d2e25244a083150dca1fdc207841310460056084882b0f22306408c4013801a143c2a484ab002623ec5668717105a018c71a4013801a143c000801700c61a5c18a83710d9220b441788310e2e2b645848acd0a3a144442284a10dca053c175400d8956258449f8001002e018c34b8979062a1144028400b802e313a004c06300021a4c69581870d2e0c5434a800510e21284027891f131e167c207819105f60d9428f826d0072016439c400792c2042459d400380c620c458484ab097e33ac01f40018006130c0008003002a0024005842b000e12ec220835d0de600bc03180170036004c18a83851ba612fc30a801f001a263c4bc80b719c9003600184bf0002005c010800d004a008c4c18509131900964b1850912c9008e13f83cf1b4a1fcc3fc875f0e76126406b8a05042e33b419f832b09a602744bf400d802e00340114021897e25cc4b8802112c21bc401a402392d226346e4803f100a2ab2006c01715322a0c037896310b2259447d83a9081e06440118a270c8a191c63f80250fd21f340c6800d04f100963ad85bd114a0ada011c80310121c5c56d8b09092e0034117812e803f26544ba8baf1532259a00dc09b1ae6086c284801b0cfe265454c8338803724cc54c84bf0731005600184bb0956005425f8002802b000c0178ba9030e018c0038001002e34ac35f882d15b633d433f8ce719ee004c18a801717521afc4168adb001e20bc56c844f10561e4438b87ed1062131c0118647155a104c2088c19144e044415b896104660854093816517fe1cba003c009000e000c01784bb00c634ac00184bf09862ea40c38001002e001467386bf105a20bc418871715b62b64584800f102e00fc03384130822103c12c8a7f144e0e5447d800d025d003e6a78972800f000c017803d09761bcc25f8219000e24bc4bf89650956000c25d8001131a0c5400b844112e60d7451287f30ebe198454c400780061bcc0318219062a12fc25d802f007a0004255844106ba002c0148e17098606cc00780b7000e260c2848976801f06cc0008017001e001c4bc8a9912d5001e00b800700de244c19188fa800f005c00388fd122a1bc4191400f92d224cc0c5899c801712ec22086f300c6003c4398634801312ac00140078922)))) (q (q (ReplayFast.packedGroup 4 0x22c11f8189003a002c04a4007800a000c003899110ea261c207850b051220ac3af8791001a0d0c1898779046209d2006c005000621d422940098d2a0002003c003000200143f38003000a264443a8411081e142c144882b10661d7c3c8871f1832001c4848009001608bc1fc400b800600041d78005132219c40c4812707460e8427682d9067e31b449b40098a160a244158791183220cc207841308220014001887504ce09b40458189003a03940084007800600144c8850b051220ac3c88c1910661c7c207841300020ebc43a859f0322218c136808b0222007406c82330429000e25f800100061a4c0c340038006001c00680090956130c2f5800100160c1c338866f0cda1814440807f0d3216bc24583b0800f00340048dd30dba12ec2558003098618140ba83070d7a0004338866f0cda1a543518ba9055a1afc245807f105a20c41d8871716120f1c462849300ce25ca001c4bb098612ac35e80010d2a2ea4031800d0012005c00283790d7e20b4418871715b62c240078ce7000616740e789f701ae001c3878066801300240008697062a018c34a84c30d7a12ac00b84bb175233fc1bc86bf105a20c44198adb16121c7c0078deb19ce31bc1ec8de909a223fa004c0010d2e0c5434a84c3001a12ec005800911f625944b1851f1251) (ReplayFast.packedGroup 3 0x2e0038003000200144c88a1f00120fec4bd88750d2a1a5c349898712ba269c2088413081e00540ca4009800e000c0008017000a12a44b684a70d26269c3208991144613dc57b4007800a000c00087af000a000c0038365134e1a4c0004007800a000c0008a1900021a5400380050006268c4c3800900161d7c41586c90a2e00aa005c005000621d41958125024e03ca004c4fd00060004338866f000a0cfc1a089f3126e187431286230c42129c038806101a625ec48480190562145c3f281c90cbe252a003c005000621d44c88009130e001c209840f0a160a2441588330ebe1e4438f8c19001a0d0c0a282310466)) (q (ReplayFast.packedGroup 2 0x4e0028003002e00244bd80010d2a261c34989a7001e25b411e899f0022248400386970c822fcc4d3898712f611c408480d7194100460088007000a000c0008695130e1a4c4d3800912f6042420984110d2e25744848875002e09a41eb40118006000434980070c822fca007c4b9001500361b88d2102dd) (q (ReplayFast.packedGroup 1 0x4338866d002e242434a86970d26261c4ae89a70a2e0044490800f12da08f44cf80131a8224dc2f7800d1296184c03e86a5087e020a006c2df0019) (ReplayFast.packedGroup 0 0x2c25e8003000a00244bd80070c82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543322 : (runProg 6 (evenMask 217) (s1543322,get4 s1543322 0) p1543322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h53 h54 h55 h58 h106 h108 h123 h126 h181
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543322 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,Z951,(R u108 Z1830 108),Z2686⟩,⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1249 121),(R u106 Z2148 106),(R (R u58 (R Z2972 u42 42) 58) u62 62)⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,Z1395,(R u126 Z2371 126),(R u126 Z3302 126)⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1578,Z2573,Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,(R u70 Z1947 70),Z2792⟩,⟨⟨(R u1 Z370 1),Z3962,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1301,(R u108 Z2201 108),(R u126 Z3187 126)⟩,⟨⟨Z580,Z4045,Z580,Z580⟩,Z1428,Z2409,Z3341⟩,⟨⟨(R u65 Z826 65),Z4157,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1611 32),(R (R Z2619 u55 55) u59 59),Z3615⟩⟩,⟨⟨⟨Z161,Z3901,Z161,Z161⟩,(R u70 Z1097 70),(R u71 Z2004 71),Z2859⟩,⟨⟨(R Z447 u42 42),Z3982,(R Z447 u42 42),(R Z447 u42 42)⟩,(R Z1347 u59 59),(R u108 (R u106 Z2264 106) 108),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1482 32),Z2431,Z3417⟩,⟨Z884,(R u106 Z1733 106),Z2648,Z3690⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3921,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z2059,Z2906⟩,⟨⟨Z481,Z4002,Z481,Z481⟩,Z1379,(R Z2326 u101 101),Z3270⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1536 32),(R u108 Z2468 108),Z3491⟩,⟨Z916,Z1784,Z2664,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u108 Z1839 108),Z2690⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1257 121),(R u108 (R u106 Z2156 106) 108),(R u108 Z3095 108)⟩,⟨⟨Z533,Z4029,Z533,Z533⟩,Z1409,Z2383,Z3317⟩,⟨⟨(R u32 Z749 32),Z4139,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1583 u96 96),Z2580,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R Z1952 u101 101),(R u126 Z2797 126)⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u108 (R u106 Z2251 106) 108),(R u126 Z3194 126)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R u21 Z1442 21),Z2414,Z3373⟩,⟨Z845,(R u37 (R u1 Z1653 1) 37),Z2624,Z3619⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,(R u70 Z1103 70),Z2019,(R (R Z2882 u54 54) u55 55)⟩,⟨⟨(R u106 Z454 106),Z3986,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1356,(R u108 Z2268 108),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨(R u6 Z635 6),Z4073,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1493 32),Z2435,Z3432⟩,⟨Z894,Z1748,Z2652,Z3721⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3925,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,(R u121 (R u106 Z2093 106) 121),Z2910⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,Z1383,Z2331,(R u32 Z3274 32)⟩,⟨⟨(R u7 Z688 7),Z4107,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),Z2485,Z3505⟩,⟨Z926,Z1795,Z2674,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,(R u53 (R u37 Z1866 37) 53),Z2694⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1263,Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z551 u44 44),Z4034,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,Z2389,Z3321⟩,⟨⟨(R u32 Z758 32),Z4144,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1597 32),(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u53 (R u21 Z1019 21) 53),(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨(R u65 Z409 65),Z3972,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1320 u122 122),(R u108 Z2255 108),(R u126 Z3204 126)⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,Z1460,Z2420,Z3382⟩,⟨Z860,(R Z1687 u101 101),Z2633,Z3651⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3909,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),Z2028,Z2887⟩,⟨⟨(R u106 Z463 106),Z3992,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1371 u123 123),(R u37 Z2285 37),Z3257⟩,⟨⟨(R u6 Z651 6),Z4080,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u126 Z1514 126),(R Z2457 u44 44),Z3437⟩,⟨Z900,Z1760,Z2656,Z3735⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3931,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1178 32),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4014,Z510,Z510⟩,(R u32 Z1387 32),(R u126 Z2358 126),(R u32 Z3284 32)⟩,⟨⟨(R u71 Z720 71),Z4123,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1547,(R u121 Z2528 121),Z3512⟩,⟨Z933,Z1806,Z2678,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z988,(R u37 (R u6 Z1914 6) 37),Z2698⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3956,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1296,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R u108 Z568 108),Z4040,(R u108 Z568 108),(R u108 Z568 108)⟩,(R Z1423 u96 96),Z2395,Z3333⟩,⟨⟨Z792,Z4150,Z792,Z792⟩,(R u32 Z1607 32),Z2594,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z2850⟩,⟨⟨Z421,Z3978,Z421,Z421⟩,Z1339,(R u108 (R u106 Z2260 106) 108),(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R Z1478 u85 85),Z2425,Z3388⟩,⟨Z876,(R u106 Z1724 106),(R Z2644 u123 123),Z3656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3915,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),Z2048,Z2899⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,Z1375,Z2306,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u126 Z1526 126),(R Z2461 u44 44),Z3446⟩,⟨Z907,Z1772,Z2660,Z3749⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,Z1391,(R u126 Z2363 126),Z3295⟩,⟨⟨(R u71 Z727 71),Z4128,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1572,(R u58 Z2561 58),Z3546⟩,⟨Z942,(R Z1824 u44 44),Z2682,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,Z1831,Z2687⟩,⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1251 121),(R u106 Z2150 106),Z3052⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,Z1403,(R u126 (R u106 Z2372 106) 126),(R u126 Z3304 126)⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,Z1579,Z2574,Z3572⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,(R u70 Z1949 70),(R u126 Z2793 126)⟩,⟨⟨(R u1 Z379 1),Z3963,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1303,(R u108 Z2203 108),(R u126 Z3188 126)⟩,⟨⟨Z584,Z4047,Z584,Z584⟩,(R u21 Z1430 21),Z2410,Z3351⟩,⟨⟨(R u65 Z828 65),Z4162,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1612 32),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3616⟩⟩,⟨⟨⟨Z163,Z3902,Z163,Z163⟩,(R u70 Z1099 70),(R Z2005 u101 101),Z2878⟩,⟨⟨Z450,Z3983,Z450,Z450⟩,Z1349,(R u108 (R u106 Z2265 106) 108),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R Z630 u69 69),Z4069,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1483 32),Z2432,Z3422⟩,⟨Z886,(R u106 Z1736 106),Z2649,Z3716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3922,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1158 u85 85),Z2060,Z2907⟩,⟨⟨Z484,Z4003,Z484,Z484⟩,(R u32 Z1380 32),(R Z2327 u101 101),(R u32 Z3271 32)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1537 32),Z2469,Z3498⟩,⟨Z919,Z1786,Z2665,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,(R u108 Z1842 108),Z2691⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1258 121),(R u108 (R u106 Z2158 106) 108),Z3096⟩,⟨⟨Z535,Z4031,Z535,Z535⟩,Z1410,Z2385,Z3318⟩,⟨⟨(R u32 Z751 32),Z4140,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1584 u96 96),Z2583,Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,Z1958,(R Z2802 u117 117)⟩,⟨⟨(R u65 Z402 65),Z3967,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1317 u122 122),(R u108 (R u106 Z2252 106) 108),(R u126 Z3198 126)⟩,⟨⟨(R Z601 u5 5),Z4053,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1451 u25 25) u61 61),Z2416,Z3375⟩,⟨Z847,(R u65 Z1670 65),Z2626,Z3620⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,(R Z1105 u85 85),Z2022,(R (R Z2883 u54 54) u55 55)⟩,⟨⟨(R u106 Z457 106),Z3987,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1359,(R u108 Z2274 108),Z3245⟩,⟨⟨(R u6 Z642 6),Z4074,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1506 u62 62),Z2445,Z3433⟩,⟨Z895,Z1751,Z2653,Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3926,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1172 32),(R u121 (R u106 Z2096 106) 121),Z2911⟩,⟨⟨Z495,Z4009,Z495,Z495⟩,Z1384,Z2333,Z3281⟩,⟨⟨(R u7 Z697 7),Z4109,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1541 32),(R u121 Z2516 121),Z3508⟩,⟨Z928,Z1797,Z2675,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,Z977,(R u53 (R u37 Z1869 37) 53),Z2695⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3951,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R Z552 u44 44),Z4036,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1417,Z2390,Z3322⟩,⟨⟨(R Z786 u96 96),Z4146,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1598 32),(R Z2591 u122 122),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u53 (R u21 Z1022 21) 53),(R u37 (R u7 Z1973 7) 37),Z2840⟩,⟨⟨(R u65 Z411 65),Z3973,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1321 u122 122),(R u108 Z2257 108),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z612,Z4057,Z612,Z612⟩,Z1466,Z2421,Z3384⟩,⟨Z870,Z1693,Z2636,Z3652⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3910,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u21 (R u7 Z1122 7) 21),Z2034,Z2888⟩,⟨⟨(R u106 Z466 106),Z3995,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1372 u123 123),(R u37 Z2291 37),(R Z3258 u123 123)⟩,⟨⟨(R u6 Z653 6),Z4081,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u126 Z1516 126),(R Z2458 u44 44),Z3439⟩,⟨Z902,Z1763,Z2657,Z3737⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3932,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1181 32),(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u32 Z1388 32),(R u106 Z2360 106),(R u126 Z3291 126)⟩,⟨⟨(R u71 Z721 71),Z4124,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,(R u121 Z2529 121),Z3514⟩,⟨Z935,(R Z1820 u44 44),Z2679,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u6 Z1920 6),Z2699⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1297,(R (R Z2195 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u108 Z569 108),Z4041,(R u108 Z569 108),(R u108 Z569 108)⟩,(R Z1424 u96 96),Z2398,Z3335⟩,⟨⟨(R u1 Z795 1),Z4152,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1608 32),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R u71 Z1994 71),(R Z2855 u117 117)⟩,⟨⟨Z427,Z3979,Z427,Z427⟩,(R (R Z1344 u25 25) u59 59),(R u108 (R u106 Z2261 106) 108),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,(R Z1479 u85 85),Z2427,Z3405⟩,⟨Z878,(R u106 Z1727 106),(R Z2645 u123 123),Z3658⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3916,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z2049,Z2900⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,(R u32 Z1376 32),(R Z2323 u101 101),(R Z3263 u123 123)⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1528 u96 96),(R u108 Z2462 108),Z3458⟩,⟨Z909,Z1775,Z2661,Z3756⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1210 u96 96),(R u108 (R u106 Z2144 106) 108),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z521,Z4020,Z521,Z521⟩,(R u32 Z1392 32),(R u126 Z2365 126),Z3296⟩,⟨⟨(R u71 Z729 71),Z4129,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1573,(R (R Z2564 u49 49) u54 54),Z3563⟩,⟨Z945,(R Z1825 u44 44),Z2683,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u108 Z1833 108),Z2688⟩,⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),(R u106 Z2152 106),(R u58 Z3067 58)⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,Z1404,(R u126 (R u106 Z2374 106) 126),Z3307⟩,⟨⟨(R u32 Z745 32),Z4136,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1581 u96 96),Z2577,Z3574⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,(R u70 Z1950 70),(R u126 Z2794 126)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3964,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1306,(R Z2222 u123 123),(R u126 Z3192 126)⟩,⟨⟨Z590,Z4048,Z590,Z590⟩,Z1431,Z2411,Z3353⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1613 32),Z2621,Z3617⟩⟩,⟨⟨⟨Z164,Z3903,Z164,Z164⟩,(R u70 Z1100 70),Z2011,(R (R Z2880 u54 54) u55 55)⟩,⟨⟨(R u106 Z451 106),Z3984,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1350,(R u108 Z2266 108),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R Z631 u69 69),Z4070,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1484 32),Z2433,Z3424⟩,⟨Z889,Z1742,Z2650,Z3718⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3923,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z2061,Z2908⟩,⟨⟨Z487,Z4004,Z487,Z487⟩,(R u32 Z1381 32),(R Z2328 u101 101),Z3272⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,(R u32 Z1538 32),(R u108 Z2472 108),Z3500⟩,⟨Z924,Z1789,Z2666,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,Z974,Z1848,Z2692⟩,⟨⟨Z315,Z3948,Z315,Z315⟩,(R u121 Z1260 121),(R u106 Z2161 106),(R u108 Z3097 108)⟩,⟨⟨(R Z549 u44 44),Z4032,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1411,Z2386,Z3319⟩,⟨⟨Z752,Z4141,Z752,Z752⟩,(R Z1585 u96 96),Z2586,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u21 Z1009 21),(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1318 u122 122),(R u108 (R u106 Z2253 106) 108),(R u126 Z3199 126)⟩,⟨⟨(R Z602 u5 5),Z4054,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,Z2418,Z3376⟩,⟨Z856,(R u65 Z1676 65),Z2627,Z3644⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3907,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,Z2023,(R Z2884 u55 55)⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,Z1360,Z2276,Z3246⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2450,Z3434⟩,⟨Z896,Z1752,Z2654,Z3724⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3927,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1174 32),(R u121 (R u106 Z2098 106) 121),(R u121 Z2939 121)⟩,⟨⟨Z500,Z4010,Z500,Z500⟩,Z1385,(R (R Z2354 u42 42) u62 62),(R u32 Z3282 32)⟩,⟨⟨(R u7 Z700 7),Z4110,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1543 32),(R u121 Z2522 121),Z3509⟩,⟨Z929,Z1799,Z2676,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,Z1905,Z2696⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3952,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u58 Z1287 58),(R (R Z2192 u41 41) u44 44),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R Z553 u44 44),Z4038,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1421,Z2393,Z3327⟩,⟨⟨(R Z789 u96 96),Z4147,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1601 32),(R Z2592 u122 122),Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u21 (R Z1025 u5 5) 21),(R u7 Z1976 7),Z2841⟩,⟨⟨(R u65 Z412 65),Z3974,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1322,(R u108 Z2258 108),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,(R Z1476 u85 85),Z2422,Z3385⟩,⟨Z873,Z1696,(R Z2641 u123 123),Z3653⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3911,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1127 7),Z2035,Z2890⟩,⟨⟨Z468,Z3996,Z468,Z468⟩,(R Z1373 u123 123),(R (R Z2299 u41 41) u61 61),(R Z3259 u123 123)⟩,⟨⟨Z656,Z4082,Z656,Z656⟩,(R u126 Z1517 126),Z2459,Z3443⟩,⟨Z903,Z1768,Z2658,Z3739⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3933,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1186,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,Z1389,(R u126 (R u106 Z2361 106) 126),(R u126 Z3292 126)⟩,⟨⟨(R u71 Z723 71),Z4125,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1553,(R Z2537 u117 117),Z3515⟩,⟨Z937,(R Z1821 u44 44),Z2680,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3863,Z35,Z35⟩,Z992,(R u70 Z1944 70),(R u126 Z2790 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3960,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1298,(R (R Z2196 u41 41) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u108 Z573 108),Z4042,(R u108 Z573 108),(R u108 Z573 108)⟩,(R Z1426 u96 96),Z2399,Z3337⟩,⟨⟨(R u21 (R u1 Z804 1) 21),Z4154,(R u21 (R u1 Z804 1) 21),(R u21 (R u1 Z804 1) 21)⟩,(R u32 Z1609 32),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R u71 Z2002 71),(R Z2856 u117 117)⟩,⟨⟨Z433,Z3980,Z433,Z433⟩,(R (R Z1345 u25 25) u59 59),(R u108 (R u106 Z2262 106) 108),Z3211⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,(R Z1480 u85 85),Z2429,Z3408⟩,⟨Z880,(R u106 Z1730 106),(R Z2646 u123 123),Z3660⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3919,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z2051,Z2902⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,Z1377,(R Z2324 u101 101),Z3264⟩,⟨⟨(R u70 Z673 70),Z4087,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R u108 Z2466 108),Z3462⟩,⟨Z911,Z1778,Z2662,Z3758⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1213 u96 96),(R u108 (R u106 Z2145 106) 108),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,(R u32 Z1393 32),(R u126 (R u106 Z2367 106) 126),Z3298⟩,⟨⟨(R u71 Z730 71),Z4131,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,Z2568,Z3564⟩,⟨Z947,(R u108 Z1827 108),Z2684,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u108 Z1836 108),Z2689⟩,⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),(R u108 (R u106 Z2154 106) 108),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z532,Z4028,Z532,Z532⟩,Z1405,Z2382,(R Z3315 u96 96)⟩,⟨⟨Z746,Z4137,Z746,Z746⟩,(R Z1582 u96 96),Z2579,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,(R u70 Z1951 70),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R u108 (R u106 Z2250 106) 108),(R u126 Z3193 126)⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R u21 Z1436 21),Z2412,Z3372⟩,⟨⟨(R Z840 u85 85),Z4166,(R Z840 u85 85),(R Z840 u85 85)⟩,Z1640,Z2623,Z3618⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,(R u70 Z1102 70),Z2016,(R (R Z2881 u54 54) u55 55)⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,Z1353,(R u108 Z2267 108),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,(R u32 Z1492 32),Z2434,Z3425⟩,⟨Z892,Z1746,Z2651,Z3719⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1168 32),Z2062,Z2909⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,(R u32 Z1382 32),Z2329,(R u32 Z3273 32)⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,(R u32 Z1539 32),(R u108 Z2478 108),Z3501⟩,⟨Z925,Z1794,Z2667,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,Z975,(R u53 (R u37 Z1860 37) 53),Z2693⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),(R (R u106 Z2168 106) u122 122),(R u108 Z3098 108)⟩,⟨⟨(R Z550 u44 44),Z4033,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1415,Z2388,Z3320⟩,⟨⟨(R u32 Z755 32),Z4143,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1595 32),(R Z2588 u122 122),Z3589⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,(R u53 (R u21 Z1013 21) 53),(R u7 Z1965 7),Z2838⟩,⟨⟨(R u65 Z408 65),Z3971,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1319 u122 122),(R u108 Z2254 108),(R u126 Z3200 126)⟩,⟨⟨Z607,Z4055,Z607,Z607⟩,Z1457,Z2419,Z3380⟩,⟨Z858,(R u65 Z1681 65),Z2630,Z3645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3908,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),Z2025,(R Z2885 u54 54)⟩,⟨⟨(R u106 Z460 106),Z3991,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1370 u123 123),(R u37 Z2278 37),Z3247⟩,⟨⟨(R u6 Z648 6),Z4078,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,(R Z2456 u44 44),Z3436⟩,⟨Z898,Z1754,Z2655,Z3733⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3928,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u121 (R u106 Z2100 106) 121),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,(R u32 Z1386 32),(R u106 Z2356 106),(R u32 Z3283 32)⟩,⟨⟨Z709,Z4112,Z709,Z709⟩,(R u32 Z1544 32),(R u121 Z2523 121),Z3510⟩,⟨Z931,Z1805,Z2677,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u37 (R u6 Z1909 6) 37),Z2697⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3955,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1290 u25 25),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u108 Z563 108),Z4039,(R u108 Z563 108),(R u108 Z563 108)⟩,(R Z1422 u96 96),Z2394,Z3331⟩,⟨⟨(R Z791 u96 96),Z4149,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1604 32),(R Z2593 u122 122),Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,(R u71 Z1991 71),Z2849⟩,⟨⟨Z417,Z3977,Z417,Z417⟩,Z1330,(R u108 Z2259 108),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1477,Z2424,Z3386⟩,⟨Z875,(R u106 Z1721 106),(R Z2642 u123 123),Z3654⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3912,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1142 71),Z2038,Z2896⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R Z1374 u123 123),Z2305,(R Z3260 u123 123)⟩,⟨⟨(R u70 Z664 70),Z4083,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1525 126),(R Z2460 u44 44),Z3445⟩,⟨Z905,Z1769,Z2659,Z3741⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1390,(R u106 Z2362 106),(R u126 Z3293 126)⟩,⟨⟨(R u71 Z726 71),Z4126,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1571,Z2541,Z3522⟩,⟨Z939,(R Z1823 u44 44),Z2681,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3864,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z995,(R u70 Z1946 70),Z2791⟩,⟨⟨Z368,Z3961,Z368,Z368⟩,Z1300,(R u108 Z2198 108),(R u126 Z3186 126)⟩,⟨⟨Z574,Z4044,Z574,Z574⟩,(R Z1427 u96 96),Z2401,Z3339⟩,⟨⟨(R u65 Z821 65),Z4155,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1610 32),(R (R Z2618 u49 49) u59 59),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),(R u71 Z2003 71),(R Z2858 u117 117)⟩,⟨⟨(R Z446 u42 42),Z3981,(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R Z1346 u25 25) u59 59),(R u108 (R u106 Z2263 106) 108),(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4067,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2430,Z3415⟩,⟨Z882,Z1731,Z2647,Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3920,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2054,Z2903⟩,⟨⟨Z480,Z4001,Z480,Z480⟩,Z1378,Z2325,Z3269⟩,⟨⟨(R u70 Z676 70),Z4089,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1535 32),(R u108 Z2467 108),Z3467⟩,⟨Z913,Z1780,Z2663,Z3759⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1246 121),(R u108 (R u106 Z2147 106) 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z524,Z4023,Z524,Z524⟩,(R u32 Z1394 32),(R u126 Z2369 126),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z732 71),Z4132,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,Z2570,Z3566⟩,⟨Z950,Z1828,Z2685,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543322 ok1543322)
