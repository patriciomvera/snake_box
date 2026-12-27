import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2477701 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (lf 1387141674337476628) (lf 1712209) (lf 7449927759)) (node (node (lf 46732801155093) (lf 12080685108) (lf 46732801155093) (lf 46732801155093)) (lf 105016045559963) (lf 136904298930329) (lf 2039929)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 9371806279240076607646) (lf 69825364451407) (lf 141304358969537)) (node (node (lf 1026919682631049348) (lf 17047175294) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 40136939708425) (lf 1892455) (lf 3408169))) (node (node (node (lf 1188972293469110281) (lf 3408231) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 104465954168998) (lf 1008921229322190992) (lf 1974385)) (node (node (lf 152835740385303) (lf 10201653272) (lf 152835740385303) (lf 152835740385303)) (lf 106115557187765) (lf 120960977551514) (lf 1024123)) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197744829) (lf 140202699612319) (lf 9482770506747171569856)) (node (node (lf 92919941079177) (lf 16107044936) (lf 92919941079177) (lf 92919941079177)) (lf 120410282221763) (lf 136904835916005) (lf 3424567))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (lf 35737953542185) (lf 12544200349672429617172) (lf 141303419347121)) (node (node (lf 84628054252196339615170568) (lf 10200743953) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9298010295745849426076) (lf 68725987057693) (lf 141304224653533)) (node (node (lf 14966579355) (lf 12080185396) (lf 14966579355) (lf 14966579355)) (lf 9445602264933327044768) (lf 123710025212121) (lf 3178765)) (node (node (lf 11879686309) (lf 136354072559706) (lf 11879686309) (lf 11879686309)) (lf 13758980293) (lf 1630370142700273738) (lf 3522881))) (node (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 136902151184567) (lf 66526963769429) (lf 2040037)) (node (node (lf 155033153011739) (lf 14630469649) (lf 155033153011739) (lf 155033153011739)) (lf 106115691372703) (lf 123709890928797) (lf 141304358887647)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 954875284410613892) (lf 8302034753247350751392) (lf 3277079)) (node (node (lf 1369129474381381648) (lf 138553901154406) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 6375989323) (lf 139104396091565) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 169328817643540) (lf 62128917192783) (lf 132507192058063)) (node (node (lf 86321931657363) (lf 1089608) (lf 86321931657363) (lf 86321931657363)) (lf 104466222637210) (lf 52233044189259) (lf 1693419988264353848)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 35738356260897) (lf 123710025195727) (lf 141304224751857)) (node (node (lf 127005875364007) (lf 123158187999296) (lf 127005875364007) (lf 127005875364007)) (lf 44535120437257) (lf 1612353545167495238) (lf 3178801))) (node (node (node (lf 237585) (lf 3359083) (lf 237585) (lf 237585)) (lf 104465886920854) (lf 48933972369429) (lf 13577312605488510795824)) (node (node (lf 10671562903) (lf 1523847) (lf 10671562903) (lf 10671562903)) (lf 103916399665325) (lf 53332555817037) (lf 1007707)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 141300197744817) (lf 1843297) (lf 3187075)) (node (node (lf 128104984289447) (lf 119860995244116) (lf 128104984289447) (lf 128104984289447)) (lf 119860459299010) (lf 136904835915945) (lf 3195197))) (node (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 66524279119913) (lf 990910679573102740) (lf 132506789224625)) (node (node (lf 119307817394327) (lf 12080021521) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956087) (lf 105181121531399715726917660) (lf 16980353213)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624729795) (lf 123710025179345) (lf 3293453)) (node (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 7584194637) (lf 3342661))) (node (node (node (lf 663569) (lf 3359103) (lf 663569) (lf 663569)) (lf 106115288703145) (lf 66526426865689) (lf 2072789)) (node (node (lf 120407060603027) (lf 15301640209) (lf 120407060603027) (lf 120407060603027)) (lf 105015911309487) (lf 9298167940976811344076) (lf 140754603065566)) (node (node (lf 106113677893785) (lf 138550679928886) (lf 106113677893785) (lf 106113677893785)) (lf 1026937276964839556) (lf 9445746396616225063072) (lf 3473689)) (node (node (lf 106114751783085) (lf 139654083887216) (lf 106114751783085) (lf 106114751783085)) (lf 7449862223) (lf 1135039063399366828) (lf 3391829)))) (node (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (lf 1499191) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 15301910628) (lf 117110136316053) (lf 117110136316053)) (lf 35738221977629) (lf 104576584825608357357895706) (lf 17249018041)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 35738221944865) (lf 17114603743) (lf 141304224686273)) (node (node (lf 1035927981531652230) (lf 136352327729216) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12101460473106039095304) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (lf 31339772813337) (lf 51133264076869) (lf 132507192107217)) (node (node (lf 12282224791) (lf 14630838362) (lf 12282224791) (lf 12282224791)) (lf 139100906021021) (lf 68725718605909) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 141300197728441) (lf 53332555800657) (lf 3449251)) (node (node (lf 128105521160357) (lf 131955623329876) (lf 128105521160357) (lf 128105521160357)) (lf 6241755211) (lf 136905372803241) (lf 3211583))) (node (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (lf 66524816023577) (lf 14966907031) (lf 9445818464107209818288)) (node (node (lf 119309428072601) (lf 1523729) (lf 119309428072601) (lf 119309428072601)) (lf 11732696719620923899934) (lf 123709890977949) (lf 69827243663423)) (node (node (lf 53330676293663) (lf 138550545711156) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 123709890961617) (lf 3244303)) (node (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (lf 15906611405) (lf 68727060930661) (lf 3375433))) (node (node (node (lf 1712273) (lf 3473791) (lf 1712273) (lf 1712273)) (lf 136901614280873) (lf 66526426767385) (lf 1745077)) (node (node (lf 120409073901723) (lf 16107044881) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 9298154428528259072156) (lf 1153061708313116862)) (node (node (lf 7084274890716363292816) (lf 14228602964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 179227241070663) (lf 195720318328900) (lf 3195163)) (node (lf 132504104607919) (lf 16040730831) (lf 1957999) (lf 3539285)))) (node (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 11437512784544570728470) (lf 123709085573325) (lf 1080995317645164718)) (node (node (lf 7822230220957885309060) (lf 16912523388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1423172670715232284) (lf 122610245001371) (lf 141303956185305)) (node (node (lf 12684894365) (lf 136349643374616) (lf 12684894365) (lf 12684894365)) (lf 11806208975238511067168) (lf 14967070927) (lf 141303956119745)) (node (node (lf 1333096279248805896) (lf 14630469704) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 6107553867) (lf 1071984270166769830) (lf 3506485))) (node (node (node (lf 1417349) (lf 3457393) (lf 1417349) (lf 1417349)) (lf 66524816023607) (lf 12544200349672429731908) (lf 132507191877809)) (node (node (lf 13745439023113) (lf 16107233392) (lf 13745439023113) (lf 13745439023113)) (lf 139101174472877) (lf 53332555767885) (lf 14020088513050138345532)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 7121298999747529801888) (lf 12986944728738600517664) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241755205) (lf 1117024664621465768) (lf 3375425))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 101717107974297) (lf 122060287819926) (lf 974931)) (node (node (lf 7969822186296669536392) (lf 589841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691405487) (lf 139103053766861) (lf 14093884496544902398014)) (node (node (lf 53330676293657) (lf 12214403126) (lf 53330676293657) (lf 53330676293657)) (lf 1459221260487196741) (lf 141302345474209) (lf 3227925)) (node (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 139104396091621) (lf 3490121))) (node (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (lf 136902151184537) (lf 16711950553) (lf 8121147447)) (node (node (lf 1286173) (lf 16912449553) (lf 1286173) (lf 1286173)) (lf 9371810785588751548590) (lf 69825498701915) (lf 141304359002337)) (node (node (lf 125905692598437) (lf 15436562534) (lf 125905692598437) (lf 125905692598437)) (lf 15503843527) (lf 15638241477) (lf 3211553)) (node (lf 132504104607913) (lf 14966972615) (lf 69826572574823) (lf 3277149))))) (node (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (lf 169328817668149) (lf 53331750412365) (lf 8523735119)) (node (node (lf 46732801187861) (lf 12214902838) (lf 46732801187861) (lf 46732801187861)) (lf 104466222637210) (lf 1117015867454554264) (lf 206716307161176)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 1581121) (lf 69825364451359) (lf 141304358904033)) (node (node (lf 100617059377319) (lf 12885491776) (lf 100617059377319) (lf 100617059377319)) (lf 48933703852103) (lf 1612353545167495238) (lf 3424553))) (node (node (node (lf 1188989885655154697) (lf 3424615) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 104465954168982) (lf 1080978823360118928) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 11275395112) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187757) (lf 122060489179290) (lf 8389615707)) (node (node (lf 1302559) (lf 12483625000) (lf 1302559) (lf 1302559)) (lf 106115691389105) (lf 17114587343) (lf 9482770506746634698944)) (node (node (lf 128104447402149) (lf 16643981384) (lf 128104447402149) (lf 128104447402149)) (lf 120410416439491) (lf 128108608659625) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 3473779) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542169) (lf 14832836821) (lf 132507057660081)) (node (node (lf 84628054252200188107210760) (lf 10201735192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9298023808193998979228) (lf 68725718556749) (lf 141304224522429)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 9445602263833815416992) (lf 123710025212113) (lf 3195149)) (node (node (lf 12685025453) (lf 138553095848026) (lf 12685025453) (lf 12685025453)) (lf 14832738507) (lf 1941613) (lf 3547567))) (node (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 101717107875993) (lf 53332287332377) (lf 2040021)) (node (node (lf 155037179559963) (lf 14630920282) (lf 155037179559963) (lf 155037179559963)) (lf 140200686117047) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 1026932878448541828) (lf 9445746397716005191840) (lf 3375385)) (node (node (lf 1369155862660448272) (lf 139653412798566) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 7449731147) (lf 139104127590605) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3408225) (lf 106662426886276) (lf 106662426886276)) (lf 1387141674337476628) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 99516071190675) (lf 14228168788) (lf 99516071190675) (lf 99516071190675)) (lf 12617998490) (lf 52232909905995) (lf 206716306915384)) (node (node (lf 6241624093) (lf 10201137176) (lf 6241624093) (lf 6241624093)) (lf 35738356228129) (lf 140202833862875) (lf 141304224751841)) (node (node (lf 819750800968704134) (lf 125357211287616) (lf 819750800968704134) (lf 819750800968704134)) (lf 12101460473106039095364) (lf 1612353545167495238) (lf 3211569))) (node (node (node (lf 630801) (lf 3391851) (lf 630801) (lf 630801)) (lf 1515577) (lf 51132995625029) (lf 1657386792661942320)) (node (node (lf 12282175639) (lf 12886007872) (lf 12282175639) (lf 12282175639)) (lf 103916399665309) (lf 68725987057755) (lf 2072701)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 141300197744801) (lf 53332690051161) (lf 3219847)) (node (node (lf 128105521160359) (lf 123159530176596) (lf 128105521160359) (lf 128105521160359)) (lf 119860593516738) (lf 136905372803301) (lf 3277117))) (node (node (node (lf 148439304486928) (lf 3408249) (lf 148439304486928) (lf 148439304486928)) (lf 66524279119897) (lf 14967054535) (lf 9445818464107210014928)) (node (node (lf 119307280507017) (lf 12080783412) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956063) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 111063963566275) (lf 141302345490649) (lf 3326221)) (node (node (lf 15906349229) (lf 131956428636256) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 8389501029) (lf 3162439))) (node (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (lf 106115288703129) (lf 66526963769417) (lf 2072757)) (node (node (lf 120409073885339) (lf 15302008932) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309471) (lf 8265136760400524181660) (lf 140754603065534)) (node (node (lf 123705863938201) (lf 139650191573046) (lf 123705863938201) (lf 123705863938201)) (lf 1630279) (lf 1876069) (lf 3490073)) (node (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 14027448523) (lf 1080994217999302828) (lf 3424597)))) (node (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (lf 1396180759832100919) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 15436128358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311925) (lf 104576584816600607743361050) (lf 16712016089)) (node (node (lf 12684861595) (lf 125354526933016) (lf 12684861595) (lf 12684861595)) (lf 11806208975238779568176) (lf 15101321375) (lf 141304224555201)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 12101460473106039078920) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 1417361) (lf 3375473) (lf 1417361) (lf 1417361)) (lf 66524279136309) (lf 51133264076821) (lf 132507192107185)) (node (node (lf 6715326495144419672198) (lf 15033491552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557138605) (lf 51133398294557) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (lf 106115557105825) (lf 53332555800609) (lf 3482023)) (node (node (lf 128105521225897) (lf 136353669906516) (lf 128105521225897) (lf 128105521225897)) (lf 5436448837) (lf 1117024664621465828) (lf 3277119))) (node (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (lf 66524279021593) (lf 14899937478) (lf 9445818464106941382832)) (node (node (lf 6789122479188201341064) (lf 1523857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1432213955031851038) (lf 121510733455565) (lf 69826438225983)) (node (node (lf 35736342732825) (lf 139650057355316) (lf 35736342732825) (lf 35736342732825)) (lf 55531042054213) (lf 141302345474265) (lf 3260687)) (node (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898132676) (lf 62129722662989) (lf 3408201))) (node (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 15101272277) (lf 1135043460841767092)) (node (node (lf 120409073868947) (lf 16107315312) (lf 120409073868947) (lf 120409073868947)) (lf 140200551833775) (lf 9298167940976408625308) (lf 140203706269886)) (node (node (lf 8264866511433774596240) (lf 14631256154) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13893165251) (lf 23891583044) (lf 3277083)) (node (lf 106114751766697) (lf 13893198023) (lf 7584211047) (lf 3359067)))) (node (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (lf 105015777091735) (lf 132505178595533) (lf 1144046262788145326)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 1423205656265465908) (lf 122060556427466) (lf 141303956054201)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (lf 11806208974138999439392) (lf 17114587355) (lf 141303419248833)) (node (node (lf 1333096279248805896) (lf 15033172040) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 1486237360290627659) (lf 127558852591782) (lf 3522869))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (lf 31339772715033) (lf 12544200349672429731860) (lf 141303419347177)) (node (node (lf 18143619768329) (lf 16644104312) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472861) (lf 68725987057749) (lf 1711436585126035516)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595545776) (lf 12986944728738600452128) (lf 3178761)) (node (node (lf 8560118005452542083208) (lf 125358956118106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7315497029) (lf 1117024664621449384) (lf 3408193))) (node (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 136901614297269) (lf 14899789974) (lf 1007699)) (node (node (lf 7969822190145161576584) (lf 1187912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405471) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 117111747289283) (lf 123709622460577) (lf 3277077)) (node (node (lf 1071961176731410598) (lf 139653278580836) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6376005711) (lf 132507057823949) (lf 3162443))) (node (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 15101272217) (lf 8523800679)) (node (node (lf 2214830107) (lf 16912621692) (lf 2214830107) (lf 2214830107)) (lf 9371810785588751548574) (lf 53332690034719) (lf 141304359002305)) (node (node (lf 125906229469349) (lf 16107651184) (lf 125906229469349) (lf 125906229469349)) (lf 1035941177349128326) (lf 15638241445) (lf 3244321)) (node (lf 7084346957107568115856) (lf 16040714439) (lf 62129856897103) (lf 3342685))))) (node (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 1387141674337476628) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 1243022086335823893) (lf 1523845) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 12752224443) (lf 1794139) (lf 206716307161144)) (node (node (lf 6241394717) (lf 100065759117336) (lf 6241394717) (lf 6241394717)) (lf 35738356260921) (lf 12913153249393756454942) (lf 141304358904001)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453641) (lf 196820501119079) (lf 3457321))) (node (node (node (lf 684626317392527492) (lf 3457383) (lf 684626317392527492) (lf 684626317392527492)) (lf 101167352037526) (lf 6107603027) (lf 1657386792662171728)) (node (node (lf 10268893331) (lf 12080701492) (lf 10268893331) (lf 10268893331)) (lf 106115557187741) (lf 1810525) (lf 1040507)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 141300197744825) (lf 17114587295) (lf 9482770504547611443392)) (node (node (lf 101716705222823) (lf 16912449608) (lf 101716705222823) (lf 101716705222823)) (lf 113263389532354) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (lf 66524816023605) (lf 14564368581) (lf 141303419314385)) (node (node (lf 84628054252200188107194376) (lf 11274616849) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1564735) (lf 68725718556701) (lf 16980484317)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 13356277955) (lf 141302345490653) (lf 3244301)) (node (node (lf 15906250925) (lf 139652607492186) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 7584194661) (lf 3195205))) (node (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (lf 136901614297257) (lf 66526426865737) (lf 2039989)) (node (node (lf 102815008792731) (lf 15033171985) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 139103322218653) (lf 141304358756543)) (node (node (lf 123705863954585) (lf 131953610063926) (lf 123705863954585) (lf 123705863954585)) (lf 1026937276495052932) (lf 9445746397716005126304) (lf 3408153)) (node (node (lf 1369155863667154960) (lf 136355548954736) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 6375989319) (lf 139104127590573) (lf 3342673)))) (node (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (lf 12685090997) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 117108257235091) (lf 14630821978) (lf 117108257235091) (lf 117108257235091)) (lf 12752216218) (lf 104576584825608357357961290) (lf 17249018089)) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356162593) (lf 123710025195679) (lf 141304224751809)) (node (node (lf 1035923583082487942) (lf 126456722931776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12101424440460528091144) (lf 131407277777095) (lf 3260721))) (node (node (node (lf 630813) (lf 3441003) (lf 630813) (lf 630813)) (lf 35737953558581) (lf 51132995624981) (lf 1657386792527724592)) (node (node (lf 10671546515) (lf 1105992) (lf 10671546515) (lf 10671546515)) (lf 139100906021045) (lf 53332555816989) (lf 68727732019261)) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (lf 106115557171377) (lf 53332690018385) (lf 3350935)) (node (node (lf 128104447402121) (lf 125358553464916) (lf 128104447402121) (lf 128104447402121)) (lf 1679437) (lf 132506789388457) (lf 3309885))) (node (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (lf 35737953443865) (lf 14967054487) (lf 9445818464107210014896)) (node (node (lf 119309428007063) (lf 12214255633) (lf 119309428007063) (lf 119309428007063)) (lf 69823216672799) (lf 123709890977997) (lf 1153060608667254972)) (node (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 123710025113761) (lf 3162383)) (node (node (lf 1062952877965025444) (lf 136354475212896) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14832738501) (lf 7315693645) (lf 3227975))) (node (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (lf 136902151184565) (lf 53332287234073) (lf 1876181)) (node (node (lf 102815008776339) (lf 15435874321) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866551) (lf 9298167940976811344028) (lf 140754602934462)) (node (node (lf 123708011454621) (lf 12886425664) (lf 123708011454621) (lf 123708011454621)) (lf 56630151028807) (lf 195720318328900) (lf 3522841)) (node (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (lf 14027448519) (lf 1135039063399170220) (lf 3473749)))) (node (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 11437512784544570728470) (lf 101553901283135817486237712) (lf 1144046262788341966)) (node (node (lf 7822122132367603810436) (lf 16107217008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311901) (lf 122610379350171) (lf 16712016057)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 11806208975238779568160) (lf 140202833862863) (lf 141303956250849)) (node (node (lf 162731479400489) (lf 139650862661696) (lf 162731479400489) (lf 162731479400489)) (lf 1663051) (lf 130857454854342) (lf 3424565))) (node (node (node (lf 1679505) (lf 3408241) (lf 1679505) (lf 1679505)) (lf 35737953558569) (lf 48933972254741) (lf 141303419363561)) (node (node (lf 1253401) (lf 15301927012) (lf 1253401) (lf 1253401)) (lf 106115557138589) (lf 68725718605901) (lf 1711436586065559612)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 141300197728433) (lf 53332287299617) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6241787981) (lf 1080992019110461608) (lf 3309887))) (node (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (lf 106115288719541) (lf 14899937430) (lf 9445818463007429755056)) (node (node (lf 7969714099905612644488) (lf 12885426193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1432213954964668446) (lf 139103053766869) (lf 14093884496544902529118)) (node (node (lf 53328528777241) (lf 12483739702) (lf 53328528777241) (lf 53328528777241)) (lf 55531042086981) (lf 123709890961569) (lf 3293455)) (node (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 68727060930637) (lf 3424585))) (node (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 106115288604825) (lf 16711885013) (lf 8523817079)) (node (node (lf 837756402579759250) (lf 16643981329) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551833759) (lf 1826911) (lf 141304359002361)) (node (node (lf 8265006124671624773776) (lf 15033909344) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127007486173379) (lf 195720318328900) (lf 3440925)) (node (lf 132503030833321) (lf 14966972619) (lf 8523751535) (lf 3391835)))) (node (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 101717107859607) (lf 132506252353743) (lf 9372026984762097385646)) (node (node (lf 30238650343447) (lf 1105937) (lf 30238650343447) (lf 30238650343447)) (lf 1423205656265465884) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 12684861589) (lf 139648178307096) (lf 12684861589) (lf 12684861589)) (lf 106115691421873) (lf 14967070879) (lf 9482770506747171700960)) (node (node (lf 97318121824421) (lf 15301640264) (lf 97318121824421) (lf 97318121824421)) (lf 113813212455107) (lf 130857387475110) (lf 3359031))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (lf 66524279136297) (lf 12544182333624451366932) (lf 132507057856721)) (node (node (lf 18143619751945) (lf 16912539772) (lf 18143619751945) (lf 18143619751945)) (lf 7084401006900703232156) (lf 53332555767837) (lf 17249050845)) (node (node (lf 10671579287) (lf 12483723316) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595545760) (lf 12986944728738332016672) (lf 3211529)) (node (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7315628109) (lf 7449976907) (lf 3440961))) (node (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 106115288719529) (lf 1777753) (lf 203417839386706)) (node (node (lf 7969822190145161560200) (lf 14227767313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200686117051) (lf 123709890928845) (lf 14093884494345342271550)) (node (node (lf 87046200935750735069642768) (lf 119858981978166) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125907840311491) (lf 141302345441441) (lf 3162391)) (node (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 132507057823917) (lf 3195211))) (node (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 9150418326558640242840) (lf 16711884953) (lf 8523800631)) (node (node (lf 1946378261) (lf 17046683665) (lf 1946378261) (lf 1946378261)) (lf 9371810785588751483038) (lf 69825498701903) (lf 141304358969585)) (node (node (lf 810742502202318980) (lf 16644522104) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120453701) (lf 128108474179749) (lf 3277089)) (node (lf 8855301943827497320592) (lf 16040845519) (lf 69826572574799) (lf 3162463))))) (node (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (lf 169328549208084) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 1243039678521868309) (lf 12885991488) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 104466222637210) (lf 52233044189267) (lf 1693419988264353848)) (node (node (lf 4093878293) (lf 12483493912) (lf 4093878293) (lf 4093878293)) (lf 35738356260913) (lf 15101321435) (lf 141304358772929)) (node (node (lf 127005875314855) (lf 119859653066816) (lf 127005875314855) (lf 127005875314855)) (lf 48933703852101) (lf 196820501061702) (lf 3522857))) (node (node (node (lf 756683911430455428) (lf 3539303) (lf 756683911430455428) (lf 756683911430455428)) (lf 855785096552431766) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 100615985504407) (lf 12214919222) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472891) (lf 53332555817045) (lf 8523833435)) (node (node (lf 2214846487) (lf 11274879016) (lf 2214846487) (lf 2214846487)) (lf 106115691323553) (lf 9371954918371161129118) (lf 9482761497348356702400)) (node (node (lf 97318121824393) (lf 17046683720) (lf 97318121824393) (lf 97318121824393)) (lf 119860593524939) (lf 132506789404841) (lf 3178813))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 31339638497305) (lf 14832804037) (lf 141303419314353)) (node (node (lf 101715631349911) (lf 11275477032) (lf 101715631349911) (lf 101715631349911)) (lf 35738356211743) (lf 105180088500219139439820828) (lf 16980484285)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (lf 13624713411) (lf 123710025212065) (lf 3260685)) (node (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 8389533805) (lf 3227973))) (node (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (lf 136901614297241) (lf 48933972287513) (lf 2072805)) (node (node (lf 102814874558611) (lf 15033573472) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117023) (lf 139103053717661) (lf 140203773386943)) (node (node (lf 123708011454623) (lf 136351656640566) (lf 123708011454623) (lf 123708011454623)) (lf 8412670172895966150788) (lf 9445746397715736690848) (lf 3424537)) (node (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 7449731143) (lf 1135039063399366860) (lf 3375445)))) (node (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (lf 846777897163456660) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 104576584825608357357961242) (lf 17249018073)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 35738222010401) (lf 15101321423) (lf 141304224686305)) (node (node (lf 1035927981128999046) (lf 131954281152576) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12101460469257547055112) (lf 131407277777063) (lf 3309873))) (node (node (node (lf 147339658625040) (lf 3457387) (lf 147339658625040) (lf 147339658625040)) (lf 31339772813353) (lf 46734814781461) (lf 141303419363565)) (node (node (lf 12282159251) (lf 14228185172) (lf 12282159251) (lf 12282159251)) (lf 139100906021037) (lf 51133398294605) (lf 68726792364093)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 106115557171361) (lf 53332689952801) (lf 3416479)) (node (node (lf 101716705222821) (lf 126458065109076) (lf 101716705222821) (lf 101716705222821)) (lf 5167996997) (lf 136904835899561) (lf 3162431))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (lf 66524816023593) (lf 14564253847) (lf 8892402629997261095088)) (node (node (lf 119309428007061) (lf 12215001142) (lf 119309428007061) (lf 119309428007061)) (lf 1432179870104207390) (lf 139103322218715) (lf 2089087)) (node (node (lf 53328528793625) (lf 136351522422836) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 141302345490593) (lf 3211535)) (node (node (lf 11879702695) (lf 138553498501216) (lf 11879702695) (lf 11879702695)) (lf 15906480325) (lf 8389501005) (lf 3342663))) (node (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (lf 101716973658265) (lf 66526963769369) (lf 1876149)) (node (node (lf 120407194820755) (lf 15436226662) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866543) (lf 9298167940976811278492) (lf 1153061708313116862)) (node (node (lf 123708011454617) (lf 1523784) (lf 123708011454617) (lf 123708011454617)) (lf 179225630408775) (lf 23891640421) (lf 3162395)) (node (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 14966989007) (lf 1135037413527748780) (lf 3490133)))) (node (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 1396180759429439510) (lf 101553901350691461298487312) (lf 1144046262788341934)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570810909) (lf 121510733373595) (lf 16711884985)) (node (node (lf 10805813397) (lf 131951596797976) (lf 10805813397) (lf 10805813397)) (lf 11806208975238779502624) (lf 140202833862815) (lf 141303956250817)) (node (node (lf 162731479343112) (lf 14227767368) (lf 162731479343112) (lf 162731479343112)) (lf 6107537483) (lf 130857454854310) (lf 3473717))) (node (node (node (lf 1286277) (lf 3441009) (lf 1286277) (lf 1286277)) (lf 35737953558553) (lf 51132995510293) (lf 132507192074417)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472885) (lf 68725718605853) (lf 14020088513050138345532)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 141300197728417) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7315529805) (lf 1117020816129425576) (lf 3350935))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 101717107974313) (lf 14497136790) (lf 1007735)) (node (node (lf 7969822190145161576596) (lf 12886089792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115691405495) (lf 121510733455517) (lf 14093884496544902529086)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (lf 1459212463857270853) (lf 123709890896033) (lf 3326223)) (node (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 68726792429645) (lf 3457353))) (node (node (node (lf 10403111059) (lf 1106053) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 14564368537) (lf 8121147495)) (node (node (lf 981871590655615122) (lf 16644186232) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084410014100092207262) (lf 53332690034767) (lf 141304359002353)) (node (node (lf 99517413531813) (lf 15302344804) (lf 99517413531813) (lf 99517413531813)) (lf 15503777987) (lf 15906709733) (lf 3178785)) (node (lf 132504104607917) (lf 16040714443) (lf 7584211023) (lf 3440987)))) (node (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 105015642742935) (lf 132506252353741) (lf 1144045712428351662)) (node (node (lf 152834129723415) (lf 1187975) (lf 152834129723415) (lf 152834129723415)) (lf 1423205656064065564) (lf 122060556427418) (lf 8523849851)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 106115691421857) (lf 140202699612367) (lf 9482770506747171700928)) (node (node (lf 101716168335525) (lf 15435874376) (lf 101716168335525) (lf 101716168335525)) (lf 120410416455883) (lf 132506789404901) (lf 3408183))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (lf 66524279136281) (lf 12544200348022960848916) (lf 132507057856689)) (node (node (lf 84628054252200188107210772) (lf 17046757502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9298023808194401632412) (lf 68725987057741) (lf 17249050813)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 9445602264933595480224) (lf 12986944727638820388896) (lf 3227913)) (node (node (lf 8560118009301034107016) (lf 131956025983066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027432139) (lf 909421) (lf 3473729))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288719513) (lf 53332287332425) (lf 2072825)) (node (node (lf 1269787) (lf 14228267092) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 139103322218709) (lf 115457101795695841518534718)) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 125908377182403) (lf 9445746397716005191888) (lf 3227927)) (node (node (lf 62126769446953) (lf 136354877866086) (lf 62126769446953) (lf 62126769446953)) (lf 5302214727) (lf 139104396091597) (lf 3342667))) (node (node (node (lf 46731190542357) (lf 11275378728) (lf 46731190542357) (lf 46731190542357)) (lf 9150449853405299277976) (lf 123709622493337) (lf 7986798647)) (node (node (lf 4093878299) (lf 17046839422) (lf 4093878299) (lf 4093878299)) (lf 9371810785588483047582) (lf 69825498701855) (lf 141304358969569)) (node (node (lf 1026915284316102788) (lf 16912957564) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 48933166964805) (lf 1062977070777794724) (lf 3293473)) (node (lf 1482805) (lf 8781650092566125297862) (lf 8523735143) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p2477701 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9e41e865c974b2e744674ba38d0602045d0c8530e6a10ea5cfc6750d0d2e5e3508b97172623ac22e86610cde23dc46586b110ba2184397873110961fac34186590876020423d88c2973b0b8c1a04b9b85ba234a5cbc07100de170c2e388f3172e19525ccc2930d692e5e22e807100de1a4c47b8b9311d6167c33785770b5a23bc4658651118e19dc2f8824914421a225cac08104092e4e35085cb06a62e462b68b8f9416205a5c6c353171715b455a843897132e1c556856e970f020412382068fb7215c3ed4367868e0f041b34b2b883e2caa5c2c18703792afe15d8abe970709741104b818dd21bb41738a6096a70de45a94b7f879a0d825bec37716f6165422d860b0c1202c402f4b7b86ee16542cd860b03152de623c89c696ef11e44cd4b758c16194a5b9c06d00e2239c23c856696e3091c5b7c01f01892db623a89b69473136c51c4b6b86e60d2a5b4c3f707d6194a5b3c6b910b61ce4414883d0b82122c32e46f185ca183c3784b6585c61bb25b1c16f01b52d8623b845694e3182c5384b5f8b4e19525aec1f906752d6e52b868296b31a9c5a14b5790de2bd43414b5590761f5a5a9c6090b292d463458b4f955e212a5a6c2c90dad2d2e557844096931ac45a3caa510b52d1639c881f0b0d2d0e33e82c90db12d060ef819a967f29fc4094b3d80960b3c3d9c75310621eca3d4c8590f512c1e1ed8b06967709a45734ac584d22b123fec8570ff9201e0f683388eaf201c396c04b0e5a1d5a59cc4110a791f4640f886b0fa12cde1a2837a966b19ec30286d4966703cc1464b318bb6010a597c855032e1e1e39b87868f07213c3c14b27954a204a105c20b164e1ad2596c4fd0db92cae2ed865495f7177c57d4b2985c62b2a593ca090f292c9650487ea964717e42c14b2185ae088a58fc1870b2d2c761768286963715cc58ccafd0f012c5e2918b158c221ba2589c6d5154a2022588cb030ec92c3e0ea805e961b1cc44064a3b947621a2585c36b0b052c2627e853d160f0f7436a4b058f4e0a72581c85f0f252c06283845495ff1f4c57ec85f10292bee2f0804295f3214c3b5c8110ed5162e2ff858a95ef1e7443587b895eb1cc4426476f90ae1dba579c84d109e1ef2578c6790d0d2bbe36c83e90dad1dc642c877095db0a9c1434aeb954e1b62574c5fd0da92b9e0fc834095cb0ab41434ae3949e161a3c2c41d0ca11cce399878495c319743c8886b10792b7e2f2804295bb181c3754adb86ee116a56cc6b515af212c56ac85f10b92b4e16e8a1a95a31cbc4104acf89f21b62566c4f508a92b2e12a8222959311cc2888454951f2a3c3c24ac78a3a116a562c1f906852b0e265849e8f371cdc3cd4ac184ee07e40de4abf8572010a55ec84b1577217c3c982069573095c11247358e6a1fba55bc43d156b206441d87ec9567081c3f788110f312ac63e98aaf90be1fa2556ca410f2d2aae2fc868b15531b5c553c849154b21ac4344aa38b062a8653f8848953f295c3444a9d8c562a6e426884f106d2a6628d845a952f12ac35a4a9590a21a2a549c36d0b052a463eb8a8f90762142546c853071e1f6639a87d895171d443e6c8470f992a2612a8a84950f181c3294a5594aa1e4a542c2b706852a0e12d8224950308bc10385870f2229fe435881e94fb0d4c2b94a7b8baa00ba53cc6a9084a197253bc47508a929d6434886f0e721cc43c887b90f42081418a80b7042929861fd8a6094e7184c1fd805e94e3182402f4a6f8cea1b5a536c5cb0b8129ae2e58a170b8229a642d8a6790d620a2532c3f714c3076402f4a258dfa1ba250ac8e71166223c35486a51372274450a8a6114ca299c079849b0de628945264a678516299450a86a91372127c5328a610d4a274414086f294cb1aa44dc86a50a362742531c5f31391298635289d10d5226e428d8a150d4a274435489b911ce22cc5308a631499298650a86a913722984531c3f70935298635289d10d42273c37686fb13121bd44e68285051a1a844e782ad128e091414786a513a21aa44dc88e7116603c402f86131392297e51789fa94bb0abc1424a4d85e20bbc02f4a158d42273c35489b909b2239c44784db00860abc1428a4d0d42273c35489b909b2239c44784db00860abc35289d111660b7417882ef1312017c51e828b01e622cc4478a150015296e3068a598dee1ba250ac6a1139e1a944e886570d7a1ba41fd860d1396199c335865f0696271c4a389cd069a1714122856d142a295e40a8a5590be212a529c9110102251a528c2130b0a1e8e3d18a4f90762092526c6a1139e1aa44dc84d911ce223c26d8043055e125c1454a4b85e2292629286f2948f01ec1034a4581e6127a521c8510ada29063998818947f11742294a3d8a42147c02f4a3b8e721f9a51cc4d9008528de3a78a35805e1cae3958742946706140ed4a318be61612517c84b145b1cbc3c982029457084c514c849144f21ac3ce4a258746002a511c2ef050928864248a1f8e72207c2c24a1d8a36126a50dc2a1050d28662e88a1785261aca50ac65f0d0a2732509c353133528461d1834a941f1cac506c74f0095282e3588a098e622182503c86b1091281633c86829407116c500c36b0b0d27fe232899a93fb02ac22b49fb8cee1a124fcc1870b3527de122895693eb255c127892093e727c44ab8245127527c61198239127d) (ReplayFast.packedGroup 6 0x31be1278c4794421a1261cca210d052e4e2378c388d972edc34246c1806a00c436085110a3613aa360cc4711be13d436588e718de1b04479470988fa230a360c8ff0d8219d463346c191fe1a9463a86d50be217fc477870911ee31ac425872f102a1b042cf8b9311d51b06038806f0ca61b04327470980e201bc3848c778b4a194a63ac8690e7221246358c6698df1b2c47388ff188e237c27a84a518de236a639c84918e31ce44348c238d4a308a637cc670cea31ba545ca8b009531be2308c6918db2c343414c6b88c21a0a61ac463186931a622f84110a6d1b2e62386cb18cf197c47b4ad18cba1614568883e943f287c3f34c658426318e43787a1909e1e82630c86f18bb213c4114b9f84062b965568a7c8d9723fc28388e30d4e237c21286751756237c47f850711c6109457288cb0a821b2c46b8c5d119e08cc6258b9e886b081c21a857298bf2ea43f34c5d8cea12946288c5b18aa230a62dc06d00d63166055825f01b53156234808117432e843444c5180da01ac115824b18a11b2e33a850711c61a9c46f84250a8a311c27a84a500e201bc1228c550e721fcc434848f0daa1b6406f85f1058a234c14386cb0ca22f5a572c50711c6237c2a28541188e129447f86a709ea2b9462c88ce907b212439c883d14f1316662b867509ea01bc0368c550e7221a45a186d911ae0b1415b833e98af01bc036822b04722a1446b4c559092314e3438c4b88ca236a572c675084a01b40358a8911ae2b9439c884918963134628c8c3189f02ac06d4c4d88d209443434c4b84560964343846911852b9633a86a70fe621a424786d901be0b145724c49806221ec05580af01292a26037806d15112b9657288d2988f00d401884f30a0e13c2622c0cf019a01e2621cb9b0dd531063f4872f187f202c29c4c3d80da01ac115825101b6230a61dc2d711a530e612881590d0e14e4586cb0d109930de00f8b40986b056429c4c338fd21cbc42586869863077c3134c2f86a610e2616cc1d14f930ae2f8864e98530a3c1014c27894a1592612c06f00d609945c24c238bea1b52610c64f0ca61c242f74c1f964e15ba60ecba91025306e30f8650983309941124c1796b615ba5eac06f00d608ac11f8bd4982b2edc3454c13874a128a35cc6a10d712ffe5ff88ca8f8321d418a87378e6e1f02504ca09102d30462088624981f10443164c0d8cee1a0a605c06f00d6061c0da4bcb858a2f2c19f4c0986a215b2603c5cb0d71301635085cb0d65300e5148214980317341aa856c97ff0ab44694bfd85da234a5fdc22b042d2fe62e2856c97ef054c03e80be97eb0b141144bf382ae28de51b804a950f01c403780350066181c54385ef0c9d2fc635285ff059229ba5f3c151058e0c625d2c06f00da09141198ba511ad20a633b86888e531174394882917ce235a40fc8490e72207c5f7c5ff0b092a1e038806f0dee2a1a5f3c66711d619a446f8bed0cd6232c32f8be711ed2fb6425872f102a2e4a5f5c6eb17d317c42c24be7848a1a2a414c72910522f2e15388d297831d04017482990521ca25c9ca7d11b5281e0408206905311744148b930cd2237c33388eb0cd6232c32f88f717a6281c5e04b938d4a2e4a5e0c8f708ba01bc0368bc117960d0c37d871117cb23fc5ebc5f511e52f2e2f8807100de08ac1928b9b11fe19d42fa868711e6212c328872f0b8620545e34bc190d20b1447b8a6f17272e6c47f48298cce23ac32f88f700de01b419f83390d7a1c4c37d87110456239c47f88f30d4a19d42e285f50d0e212439c882910d2170436a839509ea13e45e0472980c223ec3508b9311ce2f2c46f86630cda19c447b88eb1196172c5eb884910961ce4397886910ba1ac435984bf09820a3c149802f11ae234c3a087290e9a0a143508061058a0b7447f867514de1b6430184ff00952f8e037806d045608cc19c82d7119d2f5e33888cb0cc623dc22e8bd297972e4c47388fb09762f5c5e54be190c22f7e398879504092f6e2e38a0b941621325ebc8e70cc223dc33788cb0d421174037806d00c22f5c424884b0e721cbc434885d0d621ad45cc85c30b8e173c147829711ae23cc01788d30e821ca43a68bdb11fe1c145eec2dd067d2f6e350807100de2f6c2f885ff0c9e167c4774bdb8cea018453786d502662f6627e804a97af19bc465866117a623da5eac1bd030e233a5e9c68b0d06091411982490cea19dc46b88cf118e23fc4778bd185c62f3e0c38b82979b020421d4bcb91f623ac2e58b9311ce12ec35086b1179321843988817178f236c5dfc3530ad92e4e47d845d17261a3c47b847b08e6236c46188df177e23ac2e583530ada2054397884b0d061a2c33a825111fe1c1c46b4bbf8cde232c12580810d1619bc465884b177e1cbc2e3879311e61c6c46b8bc585260812507ca0f0e852f0e12586869783126c4714bbf8cde232c425872f10ba212439c88690d421acc147829311ae234c383871b11fe23cc2fa8a6f177b0b141424b93972611e447b4bbb956e15b25c9cb93177311cc46f4bb790962ed639788150add2e8e162828f067d2e4e5d7807100da159447d8b930962141c4714b9388ba1444283847b11fe238c46d88c30cea10945c98ba311d62ece33788ca9763172c2b74baf91f600d401884a50886237c2798553172f2e5c46d4bad8d062eae4248ba98e72)) (q (ReplayFast.packedGroup 6 0x129426588e708de33ba682cbdb13f5325e5cd86c108aa02bc229887b113e32525cdc7e911f612944678bdb1735312613a8338973719e434186851926312c46f47e98d8211545cd88ff094a1b0427784cf11ce135446f84610fd22134427880d1892214441d882510f6227c68280af08a60dac5918c969a0b233c25286c109de133c47384d511be11843f4884d109e2034624884910d61e7468282330cd6232a682c8cf1a03026c10b4cf9809a227c672c0b300ee0a1a5cdc4a50d8213bc26788e709aa237c23087e9109a213c4068c49109221ac3ce84550136339405588cf1736235c11c8215058a1af43764b9b8df62e6a672c04d113e014401a88c319ca02cc674c00900ee304a672c46119ba235c0ac8cd599aa14fa624c6750cf2115447f88cf19ca02ac46d88d7118610440ac853e8fd31184635868b0cea19e422a88ff119e33940558ce889df1b04038806d00d600c401a88e30fd213bc46f84eb09e2159c3878cf91a021c4c36188f311fe23dc46b86a70cea34142fa86d710de213c4268c4d0d0a230c1158239187a037462488ce9a5b214441d8825192134ae37b86070dd134a63538d278d06349655386d499b7341c36c4ba799b62e9a691c84d109e21bc690c5ff0da913be33484ee9a3b17fc4774bcb80de01b45e54d1b89f2308a686cc610da913be68688eb0fd2238c360807100da00c401a84a511f613bc35185671a3634744798d1f8ba2346268ec71b0e2a235c63e88f69a371b0403887e900da00c401a84ef0ace238c47d86a31a1a23ac25286630ce2115447b88cb1a3619d433c88ff119e1c0c38380ab11e6235c46188db143211c46894d1b8d0a32bc42588f310be1c6c42e8b9911ad34663588d1790c2345642788170add344e56b868a9a23212c42f885d1a1f172c3584d0d806200d4333866d09e1342e00f819698a3324c62888ce9a1311c43454d07954e1a12682c2c5009a00c4469828701ee01dc22a4d03907620e2680c70b0acd33fe208838a99fb1a0c67dcb4f087133e637c856699cf20942c247e991c61b040188035094a339c294855316e611cc23d88f711be13c446d88c3084a2a243f48cf78cce23aa40cc01f03351fa622e835308721fa43f6885f1076212c40c88290d1223bc33a88ff0dd2181c67accd311e5315e1158ba518ae232a3a8c751009533ce42f883f14f1282e505868299e32a8c3414cef995633b656b868299d703f40704a8984a208fc12588d7119e2a244654ce99186094446b4ce7806200d422184ea97372e6c3764ce58cf233744674ce38be21942670c1590a72337e586868a97ab094c5ea88c699bb1bec5b24cdb90d621243444a29842a28a43434cd990a614fc407c811101d1cbe397885d19571a846554bdb8d422f6a66bc00901e6304a66ac41111b5334e2e2856e99a3026c10a4ccf85da0a12666c22d1997329c6384cc98b8e189a5a2cb4510b51cc639887950405331e35088fa998b1a845cc4ca58cb61ad264cc84b0e5e217463dc6a10d6131c635086b498b7208439cc72f107e1972360c6c1194631c462d88cf194a31ec64c88fb11fe1b0427a84a519261ce2661c5f10b861942657c6850ba2282a39cc69f00de01b4657873910d21b645a182c511ae0cfc14786b5198321743978cbf90961a1265ecc610b1132ee53f885a99731ad4653c8670f36080a638cc5b18f6326465284f5094a014402685450a4e12546538c7111ed32de3128cad90d221ac4194c7191f632b438b88f311fe23ec34f8cb70d6231c442d4cb78b8e23ca656c8cf11fe1a7c027804d11ae0bfc5a188690e72216c35a828f1959329e63d8051009a1514293849511ce32643408721194e0c941988cac994f1b0462d88cf192631ec64c88fb194a23fc27a84a5194e32a663a8686994f1a7c037806d1092212c39c872f10d2217436c86b5058a0a3c19c4c9380da01ac1158233047e232c46184770122037262dcc7b11fe326447d869f194a1b0427a84a500de01b465488f7192608ac63e88d7196e151462d88e7194e084447d869f00c2216c42e87390e5e21a440586d90a6e14e45838129167932de34f806f00da0d041a182c5051e1b6465acb470d69324e6498ca911ee32943424cb3968e1b5262dc45d195223dc63d8c990a8a1c844738c5b196311bc4614c93992623cc63d8c9911f623fc34f8ca509ea1294038806f00a20134424884b0e721cbc434885d0daa1b6435a86b10be20b1414785c30ca215142938495195b0a1c4694c9398f6326447d8ca911ee23fc65286c109ea12946498545196232b2639cc730d0932c6638822b195f21243424cad8d3e01bc0368cab10b6217439c872f10d2212c36c82c50682235c63e86849957171c3584c93995223dc65284f5094a324c4734ca98cc61b02653c6b5051e30ee61d8338994b31ec47f86c10cea328e33188f699431e1c0cd4c9f8a721ad464ecad51015326e036806b0156099c06d4c998d82014402684d509be149a64bc8ef192b0ddc0054c93991e236a5cec06f00da1bec5ce4c918be6160a647c46b18da3222646c33f11ad322e1628212991310442358536990f17143164c858182026c22b4c838be618aa640c585058a31fe2f886ea98fb01b4035822b0472094446788c3015611dc06d4c7b806200d4288851b09de19a43604c7981562d8263ac46b11b5) (ReplayFast.packedGroup 6 0x1aca6ccc69f1b2717443594d8f8cc226b2686c8af11be222c12e8b210442061c4d78d8f1366060c6c989b70162017c057800b06e619ec6868479089a26ac330865f136a1a7c2ff85851046213c43786d509f226a41d1849b06960f341b44d0d8cf6114c27a851913521a9c6cc869d0e2e34326ccc67b0b6234364d885f91a1a360a6c9c7011b25363e12e822103062c846c7845d115e237c44580ab016202bc486805f001611bc1b989ab0a1e114a6cbc37308a5363e12e8221030e26bc33b868310a220ec412825d0442061c4d78677164202c445788df0306017c6c789b70b0a097411081871b2b17fc4d74d8f8a46363a6c9c6eb0dda0ff40a2805e9b2304f41464d8f97d21bca6c6c6271b171acc6c4cad51069339e115823312862cc61508338949b24a40c289af0d16214441d86790be6339a2f4ca4d050917762ee8b308bcf179c02085e89b0f0914119898505ae256a6c2c6a10d65355e0f0804b1aae1e223e5c8570f95360e33d8d4c9b0332ec2c24d7f830e088217dc5c50cea307c61142f985f6016417c4d7d90c2203426086b5020614e26bdc2eb14c135e632b8d77945e1a1a6bac4e309ca010a190c3310642088215ec03f00820af26b9c14705f935c620885f31adf171c3124d6d8cee2b8c3424d6b85c2029c1114d698cfe19725c5c3cb08412c3e212845f171529e61bf837d0a6d29461a98998908b19fc528481180322c3a3f7c7ef14f220444224d678c1e0bbc3754d6588be10946174d6386a62ad26b0c35314f215b452088429abf017c5268d5d8a4a1bb26aacd550add356e45d805e9ab3050c22d48b7916e224c0054b199632065a6abc8570e99355655682029aa70d1c1d24d518b062cfc2b64d4f8de61ba416e872695c72b8c4284d4d8bf216126a5c4150fc2315e42b874d00952e7637d822b18ae2e744674ab588722ad42b94d4985da08a2558cab10871351e37a86e89a8b217c42e8d438d42343a6a0c69f0d6132c60ef862c992b17441a98c3b8d622c9421c47eb909e1faa514c84f102d1fa651487e918cd306e55d8820975f0d241d24767909e1d9a514cbaf14512f5e1648aa294531fa447b866314512e5e18a8af7042928a636087e911ee28a446788fb00e201b40188035094a13cc2b387150dfe1c6447988ff11ae1a7c33e82c917ae1b5c5b9c72f10d92a8e5cc822d154528a647d87e911ee13bc36084a5145214a4265847916e6237c64d86ff0e32230c47f88d70d3e19944658a85852602041218be1173128a63f488f7006200d433184f2913f11b446d47d5909e1f523f4cb9711fe19d45428a29192a1a0c60d822b14522e5c47f88fb0d3e1fa4479807100de01b40188035094a212c426885f109e217443786b10d6a170c1478c3b09e6227c1a1865111ae17c41828a6e98771a7c425885f10ba1ad4147822b00de01b463e8c3b11ad306e5148c95172e23fc33a8c1b0d0d325627786c108ba115405588c308de11a447384cb11bd306e47d84a5172e23fc34f884b10be217435a828f183628a4340889f0e42234c646c2d70509227e5cb885110762094360887b113e154c22a8453015e32541b588ff0cea23bc2c588fe983728a45cb88ff11f61a7c33a87e911e61b04038806f009e01442528c8d0d0e212c42f885d0d62170c6548c1a991b01c4036845d0ace115447380ab196128a65cb88ff11f619d43f488f3094a233c5148d410d0a1a7c038806f00da212c426885f109e217443786b10d6a170c14786510be229bc16282c91919350651488cf0d8201c40368031006a324c11f84f3118611ec2b34ca980e201bc2e186550b3e350a514c8cf172e23fc47d86750fd223cc3608031006a350465488df09e6154c38d845511ae026c16488db08ca28a2654cb9711fe19d427784cb11ce32a434f84a51096217c42e86b10cda350e2e588ea9a831fa44798031006a324c11c84f30e36235a67cc84d109e21bc2ff8a6e954721843d08214950b13bc26788e709aa237c2308b9711fe1fa447986c100de01b455188cf1a82114c22d809b19f2350c11582390466235c46587111509350e33a8a288f4b1f0c3d24d41972e1fa44798d4311fe23bc1b584ef099e239c26a88df0cea31ac428883b104a162a551c6c115461ca422a4aa3972e23fc3f488f30156230c6a0836b1a8623bc27784cf11ce135446f84610cea1af42ff8a89154620a26a1c07100de1af436286510b1a19526a0c0ab09de135426786810d8234fe2418452972f1fa447984ef0d822e5c26784d50dee34ac47388df0dd223bc2f88677144231aa5cbc8fb1a7e13bc3f488f30d8201c403684a509961c0c46f8b970acd34fe3f488f30d8200c401a88e709e634fc428883b104a35042f8860711de19dc2c1836b0886114a6a0c6c10fd223cc4738031006a13cc69f884910d61e7437986e9058a1c1446b8c7d11a60bb422188cf08aa19e46684d3f9a7e19e433b88cf11de181c37982e311ae31f463a868a9a7f1a0c342845d08de324c22a8d3d918602ac4674d3b84962eca69cc5f51a6f1a9436b4d35854e0a1267cc2c5119e01bc03682c911a6235c1538339019a33e23f4c7290fd134ce04084409a6321ec44f800a9a5f2f6c3454c9780120ddc059845a973717445df47e98d8212943f488fb1736115405588c3192e23bc33b8d2f11be11a46774d2f89de))) (q (q (ReplayFast.packedGroup 6 0x37f6294890d0606237446f84110c4a18ac0ee81e10f1621643a18dfd136a0a9c6d74dfd9bfa29ea434c7d710d2382e4d58e038a221bb2434c9970bd226cc686895b0cf21f5c4348e03128608cc342884b10be1e4c614486986760cf40ee81f9029621a44d84e038bd226cc3eb8d0d12b619e44cb88af11be0a8450d833b067a04d40ee81f903da052c4d8805f10d226ac28a86ec90d311ac208868310a2213441d884f10722034315853d0be213d437747d79a1a256c2f489b3132e21a44d881f90e0a1c4438d89b7136a26ac705822b04ea09a448689430e831d0405ec69f0cf211ac341884b10be2174704884d109e21bc700884910d61e74406885110761f5c46e80bd0daa13f4025874f10b21d0c701802f076e0eec29f83931c1b02ec10b40bd8cf21a7c2358683109a213c4378e01101a214441d87d71096217c3c9885d13621f1470684fd07ba0f9c29b83910d5e02f41024e0d8d3e382446e8bd980961d3c42c87430e9b173c01747418cf21a7c2358683109a213c4378e011096217c42e88dd1c0a1d0442b874d1c1a2f6436a4e0d91ba1a7c33c846b0d06212c42f885d1c0a1d0442b874d109a213c4378e010c06012a705cd0d12b617a44d9867910d226c438289b70e3626ac38889b50d3e265c2358683109a213c4378e01101a212c42f885d03f2237470586d509fa012c3a788590e8628f44a18e091c0a380c35a802f051e0edc19c814b0a7d382e686895b0bd226cc33c886913621c144db871b13561c444da899708d61a0c425885f0f2607e451e894304661f140a58c2906711f1634f867908d61a0c425885f10ba3824424886b0f3a08cc2f8884d109e21bc700880d10a220ec3eb879303262374584804b0e9e1d3442c88570e861f1439d8e050b86382c4d685ad0c9e100429e853f0da612fc3578359042a081405c802086b30d641c94e0b8bae00ba704c4c11c0f0a5c35a4e058d661ac414b8e03897e00ba700c2cd19cf13fc36c4a3d85420a12507ca0f14f521a651e85e91366265c4348275121a11c4686895b0cf209a44a18bc3109a213c4378851107620e4425885f0f2621741158303032623746738713136a1a7c2fa872b94de0b343958dfd14f61d043a1885710b21d343c5804b03c2101c3154dfd80fa0a5c1024ce78d9e26cc23886791786214441d88390c4226ac38e841119cd28f651e89b69bf70a5c35a8de182120812434ca3d136e17a44d98d0d12b619e44cb88691bc1208e4118d829bf321344278cc190c237ba434c5c710d1293624d89a890d328f44db86210bd21aac38e85f50d3e26cc686895b0cf222bc46f8a4d03ba07b431388371066213c4358823109a21a434286830daa08fc22e84f5121a360c4d7845308aa0de4054805e949b1a7c4ad8679115e33045264de1936a1c4c4d5846b08221a0c428883b1072339e2fa862519cb171433389ac8e571acc3128817052e10343954749805e20143a44cc1851e0cdc3598ce71981293619c854f0aba05bc6728454947b17a44d98d0d12b619e44cb86fb0e0e26d44d5846b0d06214441d8839147a10446f04a3d9a1a256c2f489b30cf2265c2358683109a213c4068411032622bc46f86f309ea323c29e84ab029626a451e81ed19ce29340ed4df78d4237be2e386b29bc317c46b74dc9895626a22adc55b0ca9371632683cb0ca52c8e3378942902f078431345e984ee237c6fc85e9136216c40fc869d068211e423e8dc48bd309dc6fc8661135a237c32f89b51bde265c686895b0bd226dc34f85d11bfa205c34e8479135637242088dfa902f22bc46f8d0d12b6265c6f78df90bd226dc13b865f136a19844d685d10d3e19f42d489af1bee26ac23c8de11c020a3c3598861109e205c411856d06fa2c8a700c33b067a07b40b3805f1b3a143c5918dff86d6114a6fbc4111bed37f633e82770cc226b423e869d0b52197c4d789b51bc21a7c2e88411135605bc1a0833d03ba0a3c6c645e99bf237bc4cb88af11be1bb428885230a3626ac4d4865f082217a44da86a90b8e37ee1478d8b9b1618926fccdef132e1c0438b870d0e3226dc4d889b5135610446fc4b7396e6308a6fcc69f0cc226b42e88625106a217c42e8dc10d6537866c7869f0ba2189441b8833109e21ac411886916460dac6f04df78ba237d63128df39a2a20da6f7c27711be222c2f88def1be626c42d881f90c9a0cec32982a505460f2c0214df38be21bac6f8c5f5136d37be3808ded8e2e26dc6f5c5f5136137a61538afb1bcf05b419f4de58d3e1aca6f1c6791bb21a126f0cda50da936be6d7833e9bbf16144d74ddd86d61b546edc4f508b537664288dd7907620946d84dd5895632aa6e9c9af1ba317fc4db472b805e1cac3c54dcf9a02116a3e3c8470f8d2056425885f102a334a6e6c02f0e8621643c581e09b9730a419d4dc99b5e0cf26e3c2a71aea1b326e2cda10519370e03a8111012d370614782849b7f0dac2ca4dbd995a189a6ddc6a31b7312ac35847458e8a00ba6dbc85f10ba1aca6dac5f10de536ce2e88c169b6319fc2c247b38bf6012c3d982d29b5f36841434dad8ba215ba694c4f91a5136ae2e88bb69b5313d436a4da78d3e174431386b303ba0a3c19d4ce5826e0cdc6724da589ea114a6d1c51b0de5368609a810f02e5367e0b380f10291207e40f86829b3b2ed44104d9b851e) (ReplayFast.packedGroup 6 0x169c39586528e8726c405e82d712b60b744db867d0e8608ac13b89b30bea20ec427886f0fad20ee4268684904b17d43eb4743904a26cc4d880bd05ae256c16e89b70cfa0b143a189b50bea19ac4a1823318ca1f5e1628d368e8726cc05e82d712b60b744db82c5060629343a189ad0fae2992412c9b10f3a1c3405e82d712b60b744db86610b52197c4d6869d10d2209423c89aa904b26d434f89b10cfa0b1465b4823995a1b5a3cec823135e1c3405e88af11be0b6416d805f11161e744d58825136620ec05e82d712b60b744db867d058a17fc67c483b817a0b5c4ad8d87047e250c48682a102de2b12412c1f904ee19842d8869d1b2a19942408025037e07240c0479d935e02f416b895b05ba26dc33e82c510ba26d432f866b1366250c119868510a22134424883b109e21ac412886f0f3a085404d8d690b061b741b58dda90bb26bc05e82d712b60b744db867d058a1a7c42e8d690dae21bc427884d16d136be0b4834296d326cc606846b132d217605e82dd136e1a7c41181f90e1a0b5c4ad867d115e237c16c82db00be0b142d88b691ad21b5c436885f10ba36542e186b1094a12ac4d4849b1b4f0ff41f786529b2b19341f886549ad302f44d782dd1ba1357e0ee86269aaf0df431248698ba2197c4da470d817a1c3443485a7115e237c16c82db16a6017a41cc46b182d1c3605e870d13660b744db82d712b60b144d888390fae17d4532c67d0426318c69b4839936202f438689b305ba26dc1628303135a29944d58713136a1d0e2e8869f032623742fa8a6f10da21c442f883b10ba20e435887431a1b0ed43124a658e1a26cc4d880bd05ae256c16e89b70cfa0b144cb846b0bea33943414a4d817a0b746f8470d90d202f416b895b05ba26dc33e88af11be0b6416d805f058a1c5c3868719136226d44d5869f1a1a1b5c436885f10ba0de42d488af11be165453283fd195612942558a4c9a1b02f416e8dec996f265c2088deb196e1b5a40bc5f50c491d0e2e886b10d66042c017874310b21e2c40b4cf98d0a3396672884c90d302f443489b3135e0b5c4ad82dd136e19f416288230e221c6c4da89ab0d3e265c2358cf90d05208e4d780bd05ba26dc4d885f905ae256c33e82c5104633964278b2390de34da519c09b08b5283e40a868290d326bc05e82d712b60b744db867d058a1c5c3868719136226d44d585f90d3e1b5c438883b107235c44cb483f89061152417c83b105d06c60d88686905705e40df47db8fb60e6a3ebc23316451e5607882868f27213c3ca474f90961d3642f882a8e83043c19e472b87da16522f4c69f1c12180c025874f10b21d0c3a68e04836336dc42540bd8fae34344ad85e9136619e44cb88df1116283c13a8269121a250c2388bc310a220ec412872b136207e405e8741136a0a9c19f8daf1bd205b40b38a3303611d0605e872b136207e42f489b3132e283c13a890d08e209a44a18d0d12b619e45e1884d109e21bc425885f10ba08ac43487d711be222c34f86d509ea1d044d58793051e0a9419782a30d6a010c25287c5883e15923c9cd0d12b6265c2f489b310d2283c1158275121a09a44a1872b136207e405e8741135611c433c8bc3109a213c437869f0daa214441d88251096217c41f882b10ba1f5c45788df11160cfc0b6816714661e4c0d889af0b861f143584a33915e237c5388dde8f8b129427a8d690b82121c1ca8a4c83631944326841f0362073402140bd8e5626c40fc8a0f04ea1f5c46f888b0be202f44da82a7067e36bc6f486510aae1b3205ec5f10e5626c40fc85e91366265c5078275121a11c413489431a1a256c33c8bc31096217c42e822b10d21f5c46f888b0d3e1f1414782a505461acc02185c3017a194420f89aa8f8b17c439589b103f2283c134894310d21f5c2f489b3132e34344ad88af11be0cfc0a587c51356059c6ca87938b4e194c20e8a3300bd1cae2f489b3132e283c13a890d08e209a44a18d0d12b619e45e1884d109e21bc428883b107208ac4348303032623746fe872b136a23746118d37026633943138625080e355a395c4710cf22f0c426884f10de214441d88391096217c3c9885d0d3e1caa507c7d71a1a256c2f489b30cf2283c4d881f906760a3c1508943046629ee5178684941f283c4d585e9136621a43eb8d0d12b619e44cb88dd11be222c6af894304661a144258851109a217c41d884f10ba1e4c41c886f1bfa369c0ee81f30c56189c20385c314f6371c4da4a7b84661a7c53782cd00961d3c42c87431bf629ea6d3cd0d12b617a44d986791abe250c11986851096217c3c987d71b95357e50789ab0bd226cc43487d71a1a256c33c8997054219bc19e89ad02de243423886831096214442f883b10ba20e42fa8da70cd626d2507c5e913661f5c686895b0cf2265c23586831096217c3c98a0f136207e419d828f0542250c1198202941f34344ad85e9136619e44cb846b0d062134427886f101a214441d88391096217c42e88690fae23742088d5f128637f4312862b03ba0cec1a082a7029626d429e84fd141d37f62fa8868941f1a7c7008e09141d357e43487d705420cec0ee85f50c5521a64db87d71c1617a44d98997136e21a413a890d08e209a44a18d0d12b619e45e18851107620e4425885f0f2608ac3eb8c7f115e237c0c98dfd13621bb46b385231abd)) (q (ReplayFast.packedGroup 6 0x32f459a4eb795aa2b326f8c0691be13ad60a78a369d670fcc1d24ead9d5a126a758c40d0b921892757c01f071d386e3018e1a9d5b05042504eab82b61d2c3be4ea98a7a0ed429c4ea7803e3a52752c1890b393a8e04d80c09d4338dc48a4e9f822201d40494e9d803e3a6e1b883909d330ef451a4e9788ba118471b89189d2b2c1c1f383909d270b7c7474c6d98da38d2748c3bf08413a3e4658005000e210271ace6318ae39fc3bb83b71c69372625d8dc89d1b097c7154e8b935e17e44d847f9825e04a406144c7898e1d1c3fc4e8992ce3a0448c4e8788de2f0a70cce19010d38be25f8e2e9cff28d473f8a0c9d0b17fc4ef4e83880a14f2740c4f51c7139fe27e8e63160e12fc708853c9cfb02ac06c4e7b825214e273cc47d1c6d398e27e8e629cef25342fc894a9ceb17d44a64e7380fe0312738c131042939be2fa89ca959b1e7c43682150db2026c5664e6d84f211f434e80ab08ae088c112859105be0632735c0830e8a1cfc01181969cd3399c22d85191ca5399e1bc8e529ccb018c033819a9c2b085470a809e9cc72c1c29b4e6188c21a1a72fc8cf1646230a72ec5f91319396e2fa89d49cb317d44c74e5786a6110272ac0830409394e00380050031394600f83929c9f0fd441d4e4d838e05f26d4c5f11b51392e4e485f91395392625e84b9146910be21785729c8f03043aa8826956702045598bcc9c8b12e47174e43882211b429b4e418156035a5e6c463179929de27a809b14ed0f8e1f18a369c7f1d443af80a0902f104440b4e3d91da28da71dc01f02b2030a71cc4771c6f02ac22a4e3582b614fa719cd250d0938c62548e2f881614da716c2490d0d38ae05582229c5309844c44e258b4216ac712841113b9389e429880f0a6d21d639b88749c4b16844cf4e238bfe388639c8e1f90da1b5270ec35f0695386e2b78a0d0b9a28d270cc7590e89385e03480650a79238e4718007000a1f7270ac75f0ea1384e39c886c9c23056c3a3877c9c1f12e41aa84389c17382c1278245123d382e4928249127d3816702823d049224ea702c91f04662482700c6a712e537f64e684ab138137ee2918525000d37c62078409146d37b6427886b100a217c5788de995ae30126efcddf1242094c4824ddf847e08f44804ddb8b9625826e5c92d08d6249a6e3c6830cea19e44b54dc3828203da6dbc253103136864e884ab1389361e1fc83f5069535ee00d801708ad35ae0ac853a9ad319ec5f748bf917e354e2e589da9a5327a44f18cf98be61702576c14101e922fe2b689da917b172c2b648bb92da2d0c4aa48b98ada201245ac5c70b962752459c69f130122c645888b308d611c448848b3933611bc48548b1939a246423689a2804f01ac01348af815e088a456c6a312e522ae3ee84ab10ad22a601f80f4914f006c00c859c914b258413389129147090410148a182b2093418d489d95ee0c4a44cc67718d5162e33d858a80172254005488d91162272435c88710d5217e441885e90b3226442c4857911e215a427c897109d211e44d884690872224421484191022102418c87d1061201644888048feb21fc3fa47f3910a1fca3eec88d0fb921de16b8aec80bf21ec02f47b790f21eda00ac00d0029009e0068026804b0034012402380c6008a010c0630041017e43b805e800f001c02f4005800a017a005c8b900152276457800a90d722ac005485f914e002a42cc8bd0015215e459800a909f22ec0054847917e002a421c8ad00152106452800a906322840054805916a002a3fac8a300151fce454800a8fbb22c400547b7913a002a02ac0550015014e029800a8037006c00540198032002a00ac0150015015e02b800a802f005c005402f8f6e00ba025c80500951dfe402877e8e9720c43a5474790621d1a3c6c8310f191d7e423875e8eb3211c3ac473f908e1cfa3e1c8590fb91ebe42b87ae8ebb215c3ae465d909e19723bac85f0fe91db643587f28eab1f0c3b6465d908219723a9c8430cb904363ba810c80971d54025474b8ea6012a017c74b005d1d1e3a3802e96cf1a845b34a818cfe2a0253ac23114e91ece2fc87b296fb001c5be4b7b800e2dea584c67516112aae33a8aaa996f19d46944c558496315264bc007192d2e0600d8b8097f719f45fd4a6b8d4229aa656c67d1c012fde1218bf6993719d43424c25803635ea5d2c25f1ad51bc638286f0971708ac5d24af184722bc2539c01b14e5079603381e483c7019c0f1415b80ca056a0afc06502bd0576032815c83c3019c0f0441380d2104a20bc069082d1056034841496ff1a7c50b4b698d3e29ba536c6a114d92cde0388b8a964711f464d4a7180362cda530c01316fd29362d48c2486f7006c1bd436580260d92013c015004d10860388420884701c42114093801e024a04ac00f0129025e007809683f701bc0fd417180da05c2012c015004905ce036817290d3006c53040b3802e02ca0c5c01903150d8600983608133003c04c41fd80de07f20bac06d02e9063e00c818e832300640c8418d803206321b1c01306c50da60098368830300440c0417f802205fa0bec01102f921760368da0909b003c6e1483b8782354a1b3c01306cd1f5e23c84528f3b056412183148e87047c279804105851cae426884f0bea2c8a386c5f514dd02f605e88af11be0b6416d805f0e1a1e743a181f914e2) (q (ReplayFast.packedGroup 6 0x3f4600980110b5a15fa7e7c0df050d3f364258fcb9606281a7e4c001000621643348fc7940e222a7e2c29d1f871d1c3d54fc18cce22427dfcbbd04253ef63888b5c9f7700040018fb78cd222327d5c7391ec31e7c1094f1584f23c527acc4c30d613c56007800d1e29357e2408f149abb3d6400080031ec2357c6ae88830dd61c1c3808705109e002c28d8faa9cc32b5c7304fab911e00040018859006e1f746e188ab0d46221433c80030002286c1438841051e08cc35a8caf10c2224457a866d1cc2222a7b0cd5d1abe1bec7b04d5f9aba3d643794d5d9106357c1738fab1aba1c1c28b86ec9abb000c0008d5d109e19e47db4fb9854222127dbc88f11020b9c00180010a4a1bb437d870510b2002c338866f111622442308db285331d1c3d582989f57220c00180011abe3574427867905ce016c1198f230a4a1bb437d870510b2002c342884b15aa000c01d83a51f5632aa7d6c52109353e7625d8caa9abb0b9c3808d5c9eb711ac6774f2980b23d6a6afc883006e000c01d80011abe017430782e50c260e947948fad0cda199c44584251f3a1f7424d8f2309e53e9e5d586849e53220c6af860f05ca184c0e981d7000600ec02e83a51e523e9c00180010d4221647da87f29f4f220c001800100163e9c45b4f299122000c00088b70cfe002c2f8865b1e523e7444686631f6e213a7cec003000210947ce4fb78d02000c00088b7001a00447d4887f0b6606e27d4c67f047a311a794c00d0006000400886ed0e0e1bec3808859109e3eac657822b047a3ea26afc5f11106000c000805f0c1a0ff41fd83f70c2222dc6af8f291f5b000c000800b1f5a22da7dac2dd1a693eb600180011f5a3ece33388589f63189434183830b053ca6441867f000600040058f290e0e1bec42c8fab1b0232aa794c03700023ca27d7c2dd0dd9357e02f83fd1abe3ebc44b4f298dda3ca416e80f49f5f1c047ac86ec9abf017c00180010c1a002c44885c50c2222dc441867f03220fdc1fe85f11eb2357c376800300021bec42c8fad8d423e9a6afc00d00060004008865b0dda1c1c37d88591f5632bc358822b047a218c43f8d031abe06d27d5c0030002129424d88aa9e5321ec001800109461f74212888d1e52116c23b80b29f4f19fc7d34fa9836a21fa7d3c5f315a13e961258ef89f471bec5c04b2d8bfa2cb27d0c6f90dd13e7e429880f10a2340c315830d0a7d3e7628d87dc9f3706140f681da9f33184c02f4f9783060b7c1134f9594561a1a7c9c6a30e713e4651382129f1f0b241094f8d859234da7c5c2e71ab93e267b6888a82ab055429f4f878b9622427c2c69f17313e0e1718adc9f0321447bfca4f1ad13df60b783409ef735a445b4f798426220a7b5c00d00223daa7bbcf6d0d0d3dd628a8a5a9ee7003c00681650286034a7b8c51700bd3dbe4278f6d88ca210a5cbc00f001a037406c814b01362e5a7b5c1f9037d3da6307860d00bd2b9657282069837306c2c24f678e66077c0ca4f658ba23d8e68b8a169ec31bac292852305ca017a7afc00f001a39f27aec507093e3c845804f558b563d544484bbb86a62eea7adc05b0c313d6616e88849eaf1c043764f55973e22227a9cba910b53d461fa84a09e9f034c7a6c13b02e93d2e01f803d0bdd1f463e883909e9310942538bcc9e8f0a4c1014f45904216127a1c56f1aaa204c1498a7f144e161410b8213025e1eca7a0c62515361a1279fc1df0c553cf62fa856d1e7730c479ccafd10693cde60e8cd29e6b04ec0b84f3386a61094798cc1d0ad93cbe50a89749e5b239c00288569be7127c251811f0786010a6abc5d10cf617e46ab8d9d0b05355e2e88df30d3e17e433d8f2d0daa0f946ab86d702663b7c39687cf07ca0dba796c5d1183d355e2fc867b0d3e174479686d510de21c45148d031aae15b2796c36b0bf219ec2e884f51e5a3b7c41b8a2915ea15b45cd837f11ba1a0c47a847508a53cb679685d11be53c7e51a8f1e9e5b17e433d869f0ba21894206837d0ada204c5208aa510c61b5c35886b31e3e3cae0858a349e532e042294f278a463c9630886f29e471c1c7014f21827a02ca78fc3e51e3b04cc5064f1b830e09940dd4f198526090c3984f17800e005a78ac16f01b93c4e2808b349e230d842bf4f0f80d2018c1c988d89e1b140436a4f0b8b8615ba784cba90f22081a783c41f0ad13c160fb833e9e0710942474f0180e6024a77fc1f70ca13bf60b7833c9df707940ca4433840a10cc3434ef988d202045e18a5594aa081277bc08101813bd63318d8e9de717443124e4182de097c7204ef195ea326a777c16f0ac53bb61218b948eaf1d5c2824eeb8ac615a41f784229dd31de40af4ee78a26143c7294ee597f23b8e5938c229dc3340c3124edf80d2019c3154adf80da01c43f485648bc7178c56f4edd81821de476cc12702bd1b0676c806d00e21b042b44edb82de11ec62c4ed980da01c42b348038e9628344018505084a28d41a78ed7895e10e243ac8750db13b561f283909da7092412089909d3b11b474e4eb5897e17543584e43882211b47218e2f0a7a130475a4ed1901a35f47178bc09d9f02ec0cc4ecd849a056418c4e9385c23a4a765c34707820d8a764cc9d0a753b1e64e853e9d8b1cfc3a24ec382b2021a760c42508713afe2ea86249d7b2b543cf4ebb848e2e5275cc60506da) (ReplayFast.packedGroup 6 0x34001800101aa026c3dc884f0cf228b410a47b98f5a221c14980c7111e220c331888b09763332219c22d194d031e01c803703fe1eb47b982c30f72226c2888e3510fa10cc43d8883018e19e433f889711261bfc3748b978c223e6243dc00300020b147f8443388f6003c006816501520352063c00100061ee444d85110f5a221c7b988591c6a21f423d8883045a21ec06386a30fba2c04229809b015208543d2885508661ba44348e028867000c00086ff0d0a213a063c8830f5a221c116800100063dcc42c82931c6a21f423d8b970f72226c28890110136031c10a8aa30f3e1e942528b0310aa3adc2b1888b0dfe10cc4275011852611ec007800d0006000406a8ac91602052c44587dd062a12c4803c7bb15aa2e623dcc7ad110e00040018f7310b20a4c71a887d08f6220c1168879001e003433e82c90d3e3eec10a809b01aa052c18a87b9154a2bbc7f18e149f770a4c5164f739ee6226c0008003200e141c3ee86a71f7610943d6888711060b2433e900f845a3eaa806c09b08a9401e3d6888711063dcc44d82c90cfa3eec0008003045a401c04d82150f4a215432f8f77109d402e32f8896a013119434350079c6a21f4802c47b08a9400e1fd8452a0030a344424ff383b20bfa7b9ce3510fa0004001847b0a221be437486ed1cae076432f884f1ee6400406380a91fe6159a800c47b10f6003c00680d508b205944344f73910619e40ec8e3510fa0004001847b0f5a221c116800f001a03647b9809b00be085430887a5116e21544fd4e57806e000c00082c50dda1fcc2858e569fff142c6e14ffd852608b47fdc73110dd28b6516879e9cab0a4472a4ff785860a127f8c2850fe53ade009800f089138d644187ad110e08b400180011c6a213c33c8ff1111e3adc2528ff710b23be44468013001e11cc2244ff7910619a444580810f5a221c1168003000238d442786791fed3fe636c8aef0ead3ade00080030f5a221c441822d1c6a213c33c8eb7111602047fbcabd18992aae1648aaa9df30a4c77c4eb79fe2223c00180011c6a213c44186790f5a221c1168013001e3adc3ee866909962164224829308ba28bc5e14eb79fe2223c0ff8eb70f5a221c44182c91136000400187f3058a02d401c8037159219a479082c3050d3fd633488589d6f3fc444788830006000471a884f0cf21eb4443822d1fea226c35384730cd2216475b8f849feb3fc444788830006000471a884f0cf21eb4443866910b21a8c551809b15913fce1f8805e9fe3000c0008e35109e220c33c87ad110e08b42378bc31092289c109800100063fc442c88830f5a221c3f982c51c6a213c33c822d0cd2222c6e08ef89fe3000c0008e35109e11bc44186790f5a221c5e1884b16063c561168f469c6b220c3d68887045a000c0008e35111e197c42c8f150f330a4c04084bb08c608143cc87930e6a218421d865b17313d763d68887110600dc0018001058a0b243f9889b0dea1bb428d8e579b860a3271ac0b50006000423c8663111638d4252865f10b212c47ae87dc9c6b1eb444380010006197c42c8293110608b404082050f321cd471a80030002210c6aec4671cad1eb600180010f5a225c6ae8fef8cbe21627f6c0811e112b960408ae49abb000400187ad112e357478ac663111935763d688971aba000c000884308ba117c233888f1e2a21f27f5c47908a938d633088909abb357444887ad0cc2225a6aec00100061eb444b86651082357444d869f110619f418188791a22204c40d881d14822a94407879b10c63fac3fa822f040e020c040887d1fda223c25d8cad1c6a1ac27f5c69f0006000413b8fd7001617446ab86b1112612ec7f5888f10fa3fb62408f149fd70204118869f0cfa000c00082770b523dac00585d1040e000c00087910f26289c43082170d62026c25d84b1111e1f7423c8b009fbf2f843594fd78b623daa688c003000229f442147ad910a220c6ae889b0cfa003c001800100221eb444082a1041e08ac64d8851149e34445f788b69ef7062c2ce4d119aba226c00080030f5a220433588590022003c44282a1041e08ac134866f19362124552869f0d0200e401d8285058a0b6416d8325064629bc0c5805f0be2165c2ce83ed0b7617bc32847ad9106357444d8003000208cc64d8851149e3dec00888831aba226c00180010f5a22440098d1110b219b44458fdf0afe08cc34f8c9b10922a945138fe310a22d544258b0315aa19f443c859f001622242328feb14de1b5465584bb0986131478f8fd7146a1abc5068205160e10dc1c54feb9aba17d444d4fdf84661a7c64d8849154a289c7f1884b15aa21e400180010b861ac425284c3096213145e087dd1fbe3fa63018c569fbf19f443c800300761b5427a8c5709360f541d24fd790f228d43f1869f193621245528a271fc62144681867d1fbe3d047eb8b0708253f7e43c8fde9f833e0464d4d119f821eb668887ac9fcf0fcc2ce47ad846619f4342884b15fa2c0c10382030d96041c1818879053b0a743d687491fcb0eec2b94fe38cfa0b3410a81310db13f862eb857107721ac2688cd110466326c4258b03040619f435786ca9fbf17f45064fdd8cfa0b347edc09d04293f661a883b507153f5e34f867d10f21b545b486250266101c2068a36997732ec6b44d118d3e08cc6888c9a9fab081c7e9c42f0e71))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4418805f0486148c7ab886a9ef3004c4488afd1a213c6e063800d00223be62d48f1a807708ac0638039001a0044606889300763be443f8187036a06ec0e885a703fa3fc43414ef98076031c0018001049e1a0c43586751ef100ee0638c0d112608ac00180011afe088c3fa82530075333600988910456003c001800100223be4666887d0456031c8138fb8a05f360c44d4ff1818e19dc33a889311360b8c6bf4fb99c56031a666c22b001e000c000801104a2092c666886a9df3221c12288810cd6083c6f68858999b22047dc820e8027031c00180010cde1984420884f1df2004c115824b044600ee055887c8027000c0008661109e19b444580c7001a004c234846110fa223c76d8ff1110d004e00180010cc2213c3338859205e1a1c4258ad50076226c34f8ef90006000433388590026002c2e38ccc8077000c0008661109e199c42c8013001640bc343884b15aa32ac336888b0002000c3338859094a12ec258888f0fba142c01d4ff1807200dc337866706060b0c77c800300023fc281ac12902561b6201dcef90de6000c01d849b20670fdc1d2502f9df2000c0008661109e031c33b86751126226c817822901622e5c818c59d08a21bca817c00100061984427867711263be433a889b1e4e031c0c4805f0a4a02c4379902d8b26116a77cc0030002198442780c71df219dc33a889311360bcc17a805f172e0de4291902b8b3a087c22d502583a207f277cc2c5000600040638ef9204e21aa77cc00300021984427866710b2004c005866d111619bc420824505261a1442a873706260c540ef814b10fe409477c8830a04b031c007800d0156098c0694fff8de618d43764f6da04e031a666d0250d65004e009800300021984427866f10820914124886b1ffe21fa524c0811eb9004e0018001149221ac330884f002622dc33b8f6d0d0e212c58180c70fe6333443e8fd184be3e0e0558b20999b19b44458001000619bc5038840949333340018001002622dc336888b0cce21643378841018e0a4c524884b15aa2c0c7c18fd10fea2e6425d84b1111e1f748148ebb106140a6055847b1601333600080030cce33327c1c0010006199c42c866f1082170c7bbc6a1142d3db6336888b000600043308f6e9493000c000866113f6213a009c66d1116000c0008661109e199c42c866f1082004c008859f0afe170c3508f6d110e091450b886115ea292444d86751eed292606386070b2e06245a9805f05ea29227b6c0030002198442780c71eda19d444d87051f053db60638f6d204f0b5c4424f6d8002000c33788410cc2213c7ff87f50492167c00080030cce21643508011002615fc2e1866d1116198442790251eda06c2812c00100060a3c7f8502382e2159a810c6a50cf61b5a80fc1d50319407600f8842a037075c0c6501983be0a4c6c650178d66405656a87ba8e1b1a94386501384be05bc19c5011831a08a2805c851149e3e52800c7051f113e664288a4f1f313ffe063825d0b5a3daa7ccc5f31f2b19dc2c24f8985c61baa7bcc2e31135395e518800a91070f6420b47ad8a7e0f6c20a40c7818e220444187ad0cf23e526f6c28f18091eb672b888f0002000c3d68f790fe60b1406388810cd61994338866f10b2213c44584611b8237b272bc7ad110e220c7bc82c9113600040018f99018e220472b884f20021be43818f8910b2002c425885115aa340c33788910ba23014000800311061eb444387f30592226c1628037051e0c1c14386270be23ffc37950019ef2220c3d688870592226c1628e029f771a8439c4e5791061eb444382c911361bfc72b4f799f323de27b8c5151ee13e6606388810f5a221c44182391f293de606388811ef21e9442a8f891f2b199444b4f89818e220400180010ce23e243434f7389621a8c35a4f5d884a12c421d4e3583be10443154ccd8d422162517c0f10519031e44288830f5a221c06381ff007200dc666813f028228bc164889b0dda0a1435f82c2945f000c0008e3510fa28bc23e884f0f5a11744418679110e08b47ca4ccd8f5a221c441822d1c6a21f40018001145e11f4427867908ba1a1c4248a2719160a32517c0c71c6a21f4054800d001e035409c813520011ee601b800f001a11dc06a8f4d08a9031e0638e3510fa1eb44438883006e004c007800d000600040ba87b9113619f41648a2f111a11dc334844901aa2164252809b0d3e2a8a517c7ad110e220c3dc889b0592031c447867d045a000c0008a2f199a213a52fc4bb1f0928be3d6888711061ee444d82c90cfa031c01b81751c6a21f4116800f001a000c000847d0cbe035442c809b1f76085243dccad15de38523dcc00100061ee428d852300be00dc6e187f305de0a323dcc7b9110628bc52f828f10f6402c3348f5d11153b1676280209ebb031c44788830f5a221c1168ccd88c23e5252fc8830f7228bc3d680c7006e05d4443822d0006000466682c51eba1bcc4278b9714be22da6bbc3e50b0533360638e3510fa220c3d68887045a003c00680030002333410a809b01aa117423e8d77109d3336447800300021e9442a865f109e1a1c2308fb6945f19e433f889711262e5c6a347b98f5a031c01b81751c6a21f44418887045a07fc01c800300022164161829310f61ee422e847d109e28b65178af08f731eb444382931c6a21f4441822d001e) (ReplayFast.packedGroup 6 0x2aec3b2901d01811efe3df889b018e000c00087f51bda221c006800f110a18145c988411a4a225c13386631062222c0ac808115761d945b888429a4b004c448800300021fd43df889b110a18145c988410a5237b4006800f018e1a04606827f1096214405587b915fa1ccc44585731ee239ac55d4b938cf637b4443800d018e21e4001800104b60964335884f1062216460681590d3e212c4298ad5101e34945c9853f0d621ad427f83b7052a28da692c003000212ec60dc671111922163df889b0cf6003406380030002306c27a888504b619ac4278859181a1a7c69248858a5237b43df889b0cf6004c44880030002003400780c7110a099c05587b9109e222c444cc0d208e222260dc7bf113619ec06380131122000c000800d001e306c10d845b06d6160c4448a4f10a21a2c44b825b04ce198c420883115ca222a60dc7bf113619ec0638003000237b42c0800d001e306c02e818d045202ac7aa4c1b8b021efc44d867b018e000c0008ded001a003c60d8f55910a096c61c884e9837031c00180ab172f0dec22d48858002000c420883104fe198c445808118351efe3c28885018e000c00087f51bda221c2c0800f05da146c7aa86ed0de617c47b48b97001608a405588311eda223c3df8f571ef30a3c66747bf801e004c448800300021ef43df8af51a061a2c61888970ba21bd442c4f6d9bda221c00988910006000437f86f9109e216460685d110a2340c6184f6b8aa6127a7abc00300021fd40ac88a1062a077c16288951eaa3da43794785910a000400187dd002622446f68887001e031c01c8f57058a0bb47bc82e911360f540fd867b1ed621043c2856f0d96290444b886316fe3fba3c2c6a70cf6170c7b6866311163e1c43686d90dae13e42f885f9111e225438a87849f0f109439c4f6d8002000c353867b018e37b4006884f04fe3034425884915fa2a9436c84f51c7240fc4454f6b8d4e19ec6f68887001a004c44880c710f2000c000825b0cd6213c42c8c0d1096212456a8aa50db2140c5068c571ed6175c5e08295096e1ad27b5c013112230344258ad515fa37b4443800f10f206c42b686b1052a0ee451a4f57800200dc2c08f5501ee0a327aac0c700b202c48084e5780263e1a6f6c003000200340638261109e0954420825f1062004c4488677001e1b2c606884b1606172c7e44d0f816208a25f7c67717dd21fe6ab800a87030b5c69a405f95fa15ca006c889001a222c001800100be412c427400d801e0034001800100be213c345884b15aa3d5406390271a1e11cc00180010076031c01b8223016211340b983811fea1aac43f8d6d867a0ce4323871c8703031c11080130701343e00080030026031c33488590fe60b5c1108d0f0d461a7c3ee889b0a360e02687c001000619a442c8eb7094a004c687889090ff0004001866910b2004c6f6889087031bb437987050b1e16ca02fc05f11110036444800d112e017e331888b001e004c4488001000619944208ae51ead004625d8d1e801b3d5400780c7001a000c00080110d162144527805f10fe3fc40dd81871ed6395c45b405fa09a003c00988910d162144399884b15fa3d54828856f0026224444480c7000600042e185cb10b21c441c088931eda088c1108189032a07746ca8341026e017a1c0cd6d0702065a828c0130ae62242827c40103ba193a826c00f00262244345884b15fa000c0008cd300153d567aa88889ef3031c17582e900bd3d5600180011eaa213c7bc888b2097003c009889120931a2c823d04110954116283849aa0871074325503b82b202fa735c01311220d5443c80811cd53dc60098a7d11213d5600180011fde40ec44780010006199442088871ee2226c7aa87152086002a7aac00f110e3de4445903b111e3dc444d84790002000c332884105261a748218f551129410e34f80131eca22427b8c6ff110a031c17686eb04421bb40eb8f709eaf3d5c43e503b8002000c81d8feea0832bf453e503b8002000c33288411ef2222c443800f1eae1e644184f798cc63de281cc2ed0dd540be6898b98a04b0b2c51b4f79800600047bc884e9f731ef457a868a9ef3000400186711f723de47fa4fd78dee1bb27bcc001000621047bc88869f73003c3454f798526004c6f48890807711dc01d4f1b8cd22164666c2931809003e0018001001e2234331884f0ce22104125887d08ee000c000800f111a198c427822b0ce22104125887d00773d7c063400f999a218457a803b112e003c78d4f57a04a031a78dc001000608ac666886115ea00ec44b8665108231744188247048621fc4358f1b1fae3d5c45b902f0015333611580030002333444b866510823de4410903911363ee44188247048621fc4358f1b1fae22dc6c1800a9f73333444b800f818e3ee4813800ea04b11f47af400f8002000c11586651082031c01b800f001a221c120887f207640927dcc22b1f7140e600080030456333444b8665108241044438241048621fc43e8fb9018e00dc007800d05ea409410f80d320720362812c039001a00440da81bb0b624092820c22b199a225c06382e3044602ac7abc0c705c600040018665108220c41238f5710fd40fe0098d1111212e5e5cb901aa07b11f434e503b843e034c06c8139207312040ba50378b962dfa7abc0c7045608840c182230002000c33288410156)) (q (ReplayFast.packedGroup 6 0x23cc026804f00a204b469d909311fe11a484586870cde3a3c7d2817b11f6212455282971846171c4258ad502f623ec03086b1212a130c17d509590922a944288d0302f623ec29483db0a0a04cc2fa8b689767230c5ff812d211605ec5d988faa12704b4845817b11f61c1c5d9c8d7176642461498fa4a11711a40bd88fb009e0134028867511fe1c1c46b866f1d1e1a2c040829314a934ee234817b11f612c469d867511fe1c0c69788f29a7710942588469174202045d9412d88d21fa40bd88fb00e201b4030804f009a01442b28adf09ea141c47f88db11c619d434f84b1084a1a1c5d0884b109201fc5578775154a10e4781848d0daa1b641a7812d07c52ffe69d88c287b70f6c1f4862485f728d43ff417b99ee4234387870b11ee1c4c46b86f911fe19d403682fb00e205ec27a856108ba11ec461908510962bf446d847311be15ac848908b051e3e945ff50918b862efa847c6750d0527e62d189f8a11b1ca4360508b85f623ac84584f50d9a1c3c0bd508b85f623fc33a807100da15842b2845d0e1e283c479508980e201b4605c5070ac10bee26784ee82f723fc17d88eb0e26235c479908710de317457a8c9b045608e41278245119e231c465817b181635a447750878cea308a842c2510d1534f611c8f8e85f70bec4794c3d847230f41288d3ca107411c34150818216081283fc2290356088a834d0690d0541f635286d4a0f70dac6485079981a41de6a2884aa0eb03cc145507398be3d72838caa51a413b9633a8ee4a0df12342de86d4a0db00cc01a85eea0d712c46554b918ba22e42834c05f109530ee2e38c3aa0cf1b54832c86f18ba35a280ad0150629418e2e58b8ea0c303cc250472f9ae212ec3978834a0bf10443128f391f91417625d845f171f0d4c5c6856d0cb62e3a5eec06f00da2f7244dc67f1135416e23c86c0a0b312c455a4adf8a222b7a82bc34105ba0b0282acdf10c49414e42590518d4a1ce2826c061146d412e1248206966301bc0368b30a07f07e43265027855a0a1280ec5c50b81404632b8586985f196c2328c2e9fe335a44c04fef844a407c1114fd385520aac0214121854a03ac0904fc98b8a2efa7e3c51d01de127a7b8c3d1023e010a7b7c6090a1e0ffa6a5c6a709f231ac230884b1092214c67e8775154a203c1aa83531e061b647318537025a352a7b6c42508ca2e9a7b4ca290ae53d7e2d381850b2d30262eb8c089eaf0b3c3d78bc09eab38bc29b8539080a040c51b4f518df62c5c78e8f8b1dcd3d0e17386ec9e3b1bec78dc6131e2f0b943754ee7919e0014003885e9dc31c440fc86549d6f2bbc81a8a0c9cd72b546624e698d0a399e52b8bf89caf3d4424f4e539186001c00288309be708b41094ded82ae12f429c4001800237ca6bdc0011dcd35d60008f168bc700042f14d258002399a5cfc0011ca52d3e0008e6880ab000402a40538002014a00bc001002d015e00080568033000400c4b2f800235ea00dc0010035229e00088a68bbb00042ee4afb800235d255fc00115f52aee0008abe9473000451c40438002010a53dc11f022a0a2244dc22f1e8522561e7836291273b844284891822603d2447c2d70fe5220608b833e90fb08cc33c8a7a8fbb0f6c78e46bb85261aea3dcc25d05ae35fa3c2c25d044d096e00f8b2e818f2d3c21e403b8102222a01bc0b10445004e1208b9e801f0994006c5b10d39000e1718f22800300340018001001e3dbc007800d00060004009884308ba031c2338f5f10f9004e007800d018e000c00082671062119c421400f8002000c006888d0cd2216422e8eb7006e132c3ee86a3094a004c4488d190002000c007888c806f031c0018001111e198c427846f10fa00ec055825f0f71003e0098891000600042e58ff4801b004c44880c700060004007800d04b621f41338259109e2104345884b006e226c33a86a50d96172c42c8fb715fa004c44880399fa62aea01bc0010006031c006825b10fa096412f87f30f0a224c01c803705da220444a8add0dee0b0c66748818002000c0098891018e003412d887d04ce213c007829d902a1a2a12dc29d110219ac12d4b938dee1baa12dcb93053a22040008003001a031c007825b109e004c60a8890972700040018e5710b1221e00f8e5111060e3a14ec0010006221c446829d17263fd2688c6310ac92e4e009889105262e4c4308c049727003c001800115ea198c345884e912f169c58f429d8002000c063800d001e21ac130884f0d16212c5818203001e000c000800d018e21ac130884f0d16212c581820700fa0a7243cc7450f8e342c1ab429d801e000c000800d018e21ac130884f00262244345884b15fa21e444b829d1725306e1dd8fc49727004c2b78890912f003c0018001001a031c130884f00262244345884b15fa395c2b74887801e0204443488b86a62adc53e4887802622441038797148234423c2c00d001e031c00180010f0a09941318257109e20c44208c0d10962c0c7e380131122000c00080c7001a1e14132884f181a212c56a8257108237b478d88869113147422a48859e3221823dfc8611f091e166f6800d001e031c00180010f0a1efc44785072052221460d80131122000c000800d018e003c6f687850f7e223c2839029110a096c444884e910b000c00088310fea210413f866308f2222c22a80810136) (ReplayFast.packedGroup 6 0x203c42a8737187a13bc5f688de89df3cac71f8035025a239c03086d915de13d40258e3908aa1e3c46d88c30136056427780c30632007c0f146d191ee04b433a8c931896212c56a83030d9e013c02680510da22fb446f86690ce223ec3908e8f16fe286465488f297db19d45f68c4a994723dc46d8ca3118611dc46f8675208e312a651c8f711b6117409688e70cea00d464985f11896215439b8853101e1dac4248aa510a22d543998211016a0564128848309de23cc65185a7118e007c0618f2b1a763a0e27e8e829e5704b447384ff05961b6471fc69f0cd223ea69dc0611c7d13be09688e702b200d464985f100c217f420884ef0a7a14fc2ce84ff0da60dac50683151fb23caa651c8f700e201bc32785c3182d324e01a8211192619d433d88f711de397c52688c711b6093469d8ca298e72b546394d3b95ca34c633188de992704b44738c9311ee312c4248aa51a621b5434f88fb0cd2237c230908311b534c609688e711a6324c47b8c4b10a2293c3f4804f009a014427a84f911c6127c079858511de34c41bb872908a5324e01a82110cc6237c09688e7009e0134028865f0cca23ec7478e5f0f33090c3cc4c73825a239c027804d00a2197c331866511f6237c52f8e8e98971a14341845d187930862558d429047093c3424035919e19f401a88c7046a208c62588f6977308d433e8585104e1e947c748238cbe208a3d4c7a91419208e47d85cb177223ec34f8035118e233c33e82c9009e1b3c026830305fe208c4798c210dae21b456a8d3b0d653086367812d00e201bc2f885ff0c9e194447785a50e41208e2fa882318612ee62b5906c806b15ac038806f006600d45dc88f3192617c463988f70b623082683c4ab16b22d1c6a04cd5830206fa639c8cf0cfa31ca5acc4f916b133461a4837a9927233c33e8cd111ee08e46838c9299a3233c33e82c91a6e233c33e82c910de233c63e8ca38cca232a63ec7a11be52ee64678bb918f9324e467867d1f1931f633e88f718e708e4625c6851092289c11c8c0b8cfa3e3a5dcc6631772230c13d847d0cca01ca5dcc66311be233c33e82c9025a239c030846302b22ee427a84fd09fe302c4068a0d1c923352605c8cf046e04b447384630f421f5446d841106a60e2c1b58bff99a2116a5dcc237025a239c0ac8463177221bc43987a1101e37b429e840f08123f748264bb996861a7c360c65f11f504b609688da82f7041418a412d825a2ffc47f412d825a237c0bd8ca285072b542e38b7e82f705ec47d869f17721b04141812d11be01c4036867508e631f42b084f51c652f9633688ea977342345dc88f70dfe1c545f24bb98d8204b446f8bb920b631f447f86750d0a04b446f817b11f6013c026805110962b54338866d1d1e40dc4754bb9825a2ee25ffc12d11be11cc82d46c1a11a0a0c09688df00e201b403588d70e0e1c6438d88ff11ee23cc33a86c108ba11c42b088c309ea3b6c4678c9318e51b0684688d70e3223dc38388ff0cea1c6c4798283025a237c038806d211e21245528473213513be0c38c37118d0a0e09688df099613ba096c283025a01c4036804f009a014421287e911c611ec6054283825a11ec14143e38be20b145b442839896425c14188d7211623fc096817b11f601c4036806b009e013402886c10e3223dc3f48edb0ac2422446784f511c612c45ff843b00f60f8c06e4bff8cea2abc5ff4c4b8506235c22e86c10e32312c47b43e38cea1a7c030804f009a0144115826b19363a3c425884915aa1dd45528a271fc61ad424686d5052e0f8a84bc28311ae05ec47d908b11fe1a7c038806d0986425c358886110b61fac552876d2132117436087190e3623dc47986750fd2426e2b084f5184542660bd88fb0986422c47f869f025a01c4036804f009a01443f4847b0ac213d428388e3084a12341d78438a12f05ec2e788fa850704b423d8282a12b0a54629c4c50d692c8e261834f08710a0e84588ff164623dc33a817b11f60c0c34f812d084e01c4036806b009e0134019803100a21fa4844856111c613d42588425212a314c5a186d9119e0b14055825911a60354161884d0505314e59188f710de2bd46295095987a19d4036806b01ba01ec6258ba09647422c47f812d212a0b2459188cea12b422c47f812d016a425433e8e5ea12b01b4096848102f623ec84588ff0fd201c42b084f50d3e1b644368ad5025a1204360871511e601b43f480710ac205ec47d804f009a0144283906b11c501ce036806b0062037406d8073012d314e84588ff0cea04b423d8c3d18a5422e845812ca1270634113508b88f6416e038806d0fd214442b05019909636a62e58bb498ef01c4037860718ed34ee147828511a532562e388fa9683171c80c4a0b803e09345a042fb8ba2282a096c8c302f623ec038806d009e013402887e9025a23dc23c85610a0e238c258842505f62ece33088ea95bf2c947ae42fb82f623ec82d86ff11fe1a7c38a88f311b6119c64a412d918611a417d88eb025a094446b8adf11fe19d45d98bff90961a0a56fc70715bd2ece57e812d04a2235c23487e902f623ec038806f00da19d434f88db177e1a0c2e185d1109223cc552871b0aca36a4328412d88d204b446d868b10962bf45d988ff0cea420a5d9c17b11f61c0c5cd88f285f705ec47d86a111862ffc0968bb30e36))) (q (q (ReplayFast.packedGroup 6 0x1345988e8f192623da598c031025a2a1c310872704b6230c01a88ff04d6234c16e8b30950f23cc47d85cb006a23fc018870511ae23dc5ce8a87006a23fc018870511ae23dc32b867711de1b442d388c7049e2a2434588cb10962b545c54a87806a23fc47b856b179219dc54388ee9793172c01a88ff00621c1446b88f7173b2edc62547e98316165a018c8f7006a23fc3f488fb00622e745e488d2973b314446b8b9d118e093c5fd4c51825a239c2308c7497fb026c54c4b9d8b96096c461826f0da22ff411c88cf18a2212c56a8b9d1715314612d88c3181a23bc621c187183702ac1124bfd8da22fee80c868a971704b447386b1097631d2018c8fb0b9600d447f804f009a01447478b8b0062235c544cd1510c215bc50b8a410cae00ce4288684806300d447f8051009e01347478b8b11f6096c461803104be233c6d48679197d00c6037806d006600c482b83428fd3236c47b812d11ce11ac027804d00a219a433588df1d1e411c5e9425b951223ec2e5812d11ce096c47787e9148221445ea88f710c62ff45fd86b097fb2a246634bfb897634c2544cbfb0fd22904428825b11de04b4473865f11ee11bc544882897f71fa4520885104b623bc01a88ff025a239c5fd86f517aa23da5fdc7e91482214440e879b04b623bc01a88ff025a239c027804d00a223ec5ea88f70e02235c3328e8f04863d1a5eac46f18191fa63f48bd497c7172c60b4bd5976223ea5e4c2a117b92f1e0f1831a972b0b7437547e98cd21fa409688e711be118c66988f3006a23fc5e386f704b623bc32f88f7151219dc344884b160615bc01a88ff0dee013c02680510b861b34335828f172a3a3a5e3c8df11f6172c5e3425b84b6236a5cec657182d2c661a68bf8913f1e6c5c347a994822a521c4c6fb05ed096e09688e704b623cc1c488f70f5223ec3508d3106a612ec5c847a998ce0e2609688e704b623cc208803511fe0e243d488d7173a1bec68488511a06171431285f118851ea612d88f30b8a04b4473825b11e610440ac846d04a23424429880f0a7a13d429f88550e6e212451388511a0600d447f83890d56018431283db0be21bcc16283150216227c4678679043237cc14f809d0f51227e09688e704b623cc208815908da09446848853101e14f427a803511fe214468186250be22ff43794389825a239c12d88f30d021044236803511fe23ec2e8838911ae1c9c0ac82511a1221444298d03101e189429e85f109ea1ba21c4c56b0d02096c1c485bb006a23fc44f8bd1119d227e12d88f3025a239c2368679141d21e604e80c28713096c4798bd5102a342212dc03511fe15ac12d88c70b4e2a1a12dc879006a23fc1c488f70e0a235c128825b1a1121e601a88ff071223dc303807100de194c2d388c704a6007c58c806f00e200d447f86071e1619421c4c6fd18ed01261718b82806b328c428873310962c0c028804f009a2f24747889f11ee19d409688e700c22f8c461846f049600d446386cb20d2081c50383bb00fa21e201ac051009e01345e48e8f113e23dc5f188c3049604b4473846f1946214c4078849144e2a944288b5510962b5433a803511ae01bc036806111a6314447d869f1c120e2402484fd15de2c2473186d5058a12fc3a487b5059e172c0d8828f0672236c74a80bb17f50e2644f88f700a2013c0268bc91d1e04b44738be3118611bc1258ca310962b5462888fb0d3e3824429880f0ed621245138aa50cea00d446b806118b2306c2eb802f146a1f94506814f09fe14f436c84150ff20e248344c1b825a239c34f8e09049611bc33a80610362306c6a04c59913e23dc028804f009a2f24747812d11ce11bc1258ca310962b5447d869f1c1221245138675006a235c03085d105f606c460dc4bf051e28d460d88cf1fba2832628c051009e01345e48e8f17c6230c62880810cd2237a628cca300a2013c0268bc91d1e227c47b8be31186092c55e4c1b80de01b412e82d706712f8e028804f009a2f24747889f11ee3164469803511ae1a7c47d82a717c632a462888df1946212c581867500c21b2c101820720d2020c60d4c5980a2013c0268bc91d1e314446f8ca310962c0c57e889f11ee19d462c88cf04663f5262cc03511ae097c0558b2111a5314623b8ca9016a328c4248a27154a212c5818afd00a2013c0268bc91d1e227c47b8675025a239c01a88d700da01ac03087e918b23144467887d040e01ec083844901aa19a41a6809b11f615c410a869f0d5e0b346364ca99946212c5818afd00a2013c0268bc91d1e227c47b812d11ce117423087e911be3144103807b089219a41a688bd11f5328e028804f009a2f24747889f11ee19d4649c12d11ce1a0c635868508ba314446f4bc9979231d633888de9793227c47b812d11ce118433588fb0976227c47b867519da350a44fc89f1a61293657e857081270024049489f825a239c32f88fb0b9612ec5e48d4089df32d436b4035806a324c2778a4d113d30f625d8d40913f13bc463866311be324c68e8035042213bc72f8c93113e17c409688e711b6007c1a98c3d1ca20e3c208836b11e631ce2d28594987b13bc63987d2949b293468e489f842204b4473889f1cbd13be64984ef1a392fb61de83b70a7d13be47b84ef0da304b463a88e689df23dc65186d10cea312c428873316aa212455288530ed6) (ReplayFast.packedGroup 6 0x1bb4379868f20051b8632c86630cc2197c3328681192619fc47b86ff0e021bf434886e10de6237c68e89cf136a25444b489930a36331c71589c30306246c2538937049a2aca68ec6810cca19843318c9311ee1bfc38086fd0d22237c37086f30cae34741118145173e060c45a8d31129a251c4a48011128534c633186611c5634c4492890913162e244c24d318cc634ec69889289a77195c50b8861145219842b78ef50526195c50b886114521e4c2b78ebb122534c649687991201347633f89611276257c68e896491bf19fc11089611276257c4b288df1a3b256c4ab84bb0ba233de35d886119a328a46d646e191ee1a3c34886fd0e021bfc33f86570cc6198432f86650d021b846688cf5044225844af896511be00444ad4cf583ae2e7a668ccd112d23386058845499a3115405880a91276257c4ad8957194b1e644824b9f80622e7a47bc6ed0dd619fc33186610cbe1994663860f03ae32944ec89b512a225a44f382210b8a099413388f7126d329637581d70c1e19fc33186610cca329445a89d5136225344b2822104ca099c4998b89122d331e01885251bf600147738019002e08a2652c6210dda146c70186eb0cfe195c33186610cca075c45a8ca5197e257c4e38947044228647144cbf9b921ac2652c6610c4222d433f866310c2216c514876d198e372465f8ca512e1331e330856f138d32fe330886110b61db45148621116a19fc25d8ca50cc215bc4bb4ca589ea196432b828d050a037c089848f1b86257403b82289927195c33186610cbe26bc4f08c93194a380c37689c909ea149428d84bb11f626f430788b50d62216c3b68f0312f232a606f828c994b19844e9865f13c2198c4d7865719471bfc37e89c9192b00444ee4c938cc2274c32f89e10cc626bc332894b0cae1bac37f87010dfa1a444e4898d13ba2864149879910c224543c98e2b025a258a63ac29318e9226e2e8889a990b091c5724c678b8a3cf25f9c67b18cd185e33a90088c2b11bc5f944ed8c2a017430b44e989d200fc2764c778d3e39fa63ac2971ead30ee3508c3a98db118c74b4c678d4a388a62cc4652105314612486ca989701947554bf384a233825f5c6750da92f9622f8e4497bb17fc8104bd38c163d7a3eec0690fb92f2e3538f12979309747cb4b9d87e63342598c0771e4123fe176897891f700c40028007116d21ae0188005000e21aa47bcb89123523ce176897e91d700c40028007114d239e0a2822891bf25a432f896691b724d40c389de902300c440848d788c212ec345884b155e2b54652843891a71d543f848cf89762aca461c25505c60882018c03111b504b6116820280e32bd4847406f82a22fca028c7d90715013e27c84ab0a6d013654d868a806b20ec24d4031806a00c4475866711f62cc42e1812d11ce19b446f84bb0cc223dc2358051009e01343378e8f00e201bc5e9884b10922b5455288d3119e235c46188f30caa193c38285f111fe2da434f82c511df370435a48cf848a0a4c6bc8b98918f214434148c3806223ac33388fb0b8e2cc2030c2ed044100d601888eb006a23cc2d585ad0b3e23dc46380610456094c11e88c3119e232e0558fee80c301845ce88ca80db02ac12c822480d7007c0cb87331529018601a88f3006223ac2d588f70b3e23bc33b812d11ce11ac2d688c7009e1a24425885110a6293c3b58061119e01ac46f866711f612ec73588d311ae0b5c5d98a0100d92ece055825f212501b646f812d11ce23dc23588c30906020400f8c8480c300c447580610cda237a030c03111d623cc2d588f70b3e23bc33b86891092289c2d68217042604bc1628aa510a2293c4258ad5025a239c5d988d7179223ec25d80610e0a2faa030c12d11ce23dc47d8b3111ae0b1410881ff00da018447f869f1c121ad41478d6d18da02d413e4bc98e222f2a5d9c03111d623cc2d588f70b3e23bc33b86891092289c10982c510a2293c4258f8f11fe2fa4375863b025a239c21388f300e201bc32886f30dee146c47d8dc91cd500d601a88f700622eca01ac03111d604b4473804f009a0144235803515ea1a2c5ce8e8f04921a0c46386770b4623ba5cec0310cde23aa01ac035173a3252574c67509fa2ba25cec03119ed00d641b812d11ce104459886250c5a23ec01a85f5173a23fa01ac03111d6235c0ef88c70b4600d25cec8d30df60a9c5ee4b31825a239c03588df09762cc44308c7a966304b4473803111d6198447b846100a2013c026866f1d1e2bd45e94a878976350433a8e608fd3020411882048e5329d45a1470989fa2cd2368c293194d1b062f887e884b70b246f9407380f61dac062406b80622f9201ac5f311dd00c6018866300d623ec01886d100a2013c02686c11d1e00d412d88c3025a239c46f8073097609e446b8d170d751b46018825b0e111b06332803080d7197c01840358062172c360403184b6230c47b8b310cf2233c368803511fe00c454386fb11ae1bdc479806b0456098c34588c71ece2142035c25b118623dc5988679119e02ac036806b0e52036a5c5cfc3053d2cc601a88ff00622a1c37d88d711ee312c4258afd0dee33d2543c03111ee096c461812d11f62a1c31085d10e4e2cc4115825f119e19e43654b31806204b454386210e4e23ec2e888f704b6230c4698b8b176e2cc25c5c6791f06233a598c051009e)) (q (ReplayFast.packedGroup 6 0x197c4a886611292172c331894312820d4c028894b0bfe15b44098a4114ce218c536839520763502028c6651282425c4a38665206e253438a85a50cc22524331894306a60144654865f12a22d4c23c8e8f08aa114c09e813701520ddc2b385631206107c2528467074a350c2518861128a1fac76050978cca19844a48663128625041a989530cbe25442e5908d897642266a0904d90c228a42ba5021815a03bc03c40518cca254c32f89510cc225242e58663128601444a384bb1a8221845148bbf12810146654866512a640dc4a6865f12a219844a485cb0cc6250c02885f10c16252c33d89411aa20dac3eb40518cca40dc4a687151952254c32f89510cc225242e586631286423423c845308aa0dac028894b0bfe25046a8c3531aa101461b58665206e253432f89510cc225242e58663128616941bb8597128221040e78353014a2dd42b689030802206c2338050995319944a99037129a198c4a184f5211240842ff894b0b4a1654823904d00b2423484b8507128a1094654509787f21994293837710822ccc49e504d8cca40842ff894b211240dc4a685a50b2a0fe4826865f12a219844a485cb0cc6250c84c8e8f128e350443087eb0a3a25046b28944a043422482684f50cca40dc4a6865f12a219844a490972042415c747867b07f231cc4a550998cca144c2878e8ea12f422482684f50cca40dc4a6865f12a219844a49057211b199433d867d129624ec2d2908b8312165a844d04d09ea199481b894d0cbe254433089490be20ff481090571d1e19ec305894aa1071ce443686dea0af1a846598d42a09b199432f89510cc6250c25d904ca04319940a39020a06f199482b9036a04305048105037a06e17c433086651292197c4a886a10cc6250c4a083531f92204c5c88a6720760e54536506d9a86416e4308a29176140de81b866520af250433086651292197c4a886a10cc6250c1a98011172241364a384b10a0e2512823c1470b2e16541fc8810a06f199432f89510cc225243508663128640dc4a986e90dfe00444a350378cca197c4a88663128619844a485f5206e29b41ca903b1a86218c5209002a077199432f89510cc6250c25284b10936251281bc6650cc225243318943105a28a4801cfc912813f764a685f512a532a6332865f12a21a7c331894309623f746549002a0430a3449e50038cc619944a1865f12a212c43308d4312913f76332865f12a21a7c3308949058a1b646a2886c9fb33a3c177893c977317fc5dc4fd5831209841104ca990b61db42478ca912792d8e13c8b629f870b7449e4f9783b219943068f669f1f0d4c61d4f679ece3a3a7c6c2ed12793d9e178893c9ebf3d4c3584f5782860bda74ac4a30936045407a4cf788a611547898cf7173a3a5279ec03d09e53cae4bd85d112ed3c8603b80f49e2700c43768d1d0dd133de64984530cc23c4c45a8cf69e27114c1f9834907553aee4cf8cff86a6117c67f4eab806200146ba4cf78cca324c3808e950cc63724755885b0dc2198467b8ef513761a8c2128ba899ef199464987011d2a198c6e4836b0dc233da755c6b10d46251435d89869d2f25342f9894a9b9337244d584b113713a5664986610936129445a870106d6324c37086630cc2199467b89d3138e275477a8e7f8e5e267267bccf7139626c4711d05d134133de2e88cf7129626bc4e4898d133e1aec22f841106a621843ea838a99ef17447118e7f128633dc4c24e7f8ba20d4c82e8f2f1721388e4a089830d76218462e8c909927197c4f088f31c46324a730d0410fa5397e1e183a49c8b0d9c251849b022a38fe1e684f29c5302a422a4e238cc2197c4ec86fd13ce273c3318e2313693106231815918822f32711c5f30b8a34c26bcc183044134ee04082432075324e69d8c930dd6183c6bc4c938cbe388c37481d90c1a324c5bb4e23828e388c2918b769c47359c4bf4dc3828a33d26bcc65f0dda237c2928b769a77198432f89d913ce17144f085f311e6273c33189b51a63417c4d24ca383b21862649c2f112fd2dde0188007000a2162479c6ff1a62380a370c65f0dc22ddc4f0867f11e625a25bbc6e10cb2195c33186610cca324c2918ca30cfe34ec69886e90c1a0fec1fb88b508a6117423e8b771af226b44d8895b1286265c1718d71130a20d456a8a189af322d425d8d79171a36b639789d49af325644a0890b05c61e644c14b7788ba198c33089ab138e2ddc5c684a50962126c4dc4d3b8a460b1433186610cca1bfc38086fd0d1e22d469d89ab138e251c4c489cb1336285c5048b9a9a7734ec4d689b112b6250c4c28a191c6e0a4c433890d0e6e1e7269dcd3b20ba25244c589610f3238dc4894d3b930625644a087991c6e242a651c6570cc619844d789d3194634ec4c68663135e19944a58c930a461b8469886e913920fec3cc845308fa245269dc66113a6198c4d78c930a461b8432b87011a621ba44e4860d1929324e3708c931a76263417382e511f534ee33086e11926274c33189af0cae328c33286e11926252c47b89630526198c4d786571a62272425d843388662e62698c03108f2144422a86e908a634760a18868992723dc33186650cfe24ec4ad8c931dce3296177895499270b9c0a1852512ae115423c847d194a257a47bc03105ea0bcc4088007000a2cbc6ba869704491b8637088df8a46) (q (ReplayFast.packedGroup 6 0x14942918004a1fb00c46fd884ea1f7119434150f993d20b244c750f78ac6159c1e484229fa700c47e950f5823e0afa879c1cb0392083a878c4bb1a8543be018804314720e8424d4d118c5e3442872c031000e1fd268ec031044a166c68e8596a10b1174606898d0c421a0435590f113c64214877872721c9421622e847b210943c622e908ea1cb1174606898d15e2258c87286ed05ea0bcc47d50efa1ca1174606898d15e2258c31086810d561494288844d11f61c9c17990ed8dd633d411450e58a461174606898d15e2258c31086810d56439471c847b135e2724393899f0976104437485f121d7171c874ccab21cf362431250e588ba30344c69085a10a2452871c3f721c3128c54c849b21bf045479050dd92c6257c44c8966a1b70db42028390960b08bc33f85731026207453f8a270f0e1e6c2c285870426085c0ca8203040e0f9c0978307020e315c58250d983ae062a86bc03109ba138402150d589a61282869c2c90db9434686689ef0d462712866c69f0d4e270a864c9e70d3e27a2861c031000a001c3f9400d84ee1c5c00650c18b52165a85fc0af045140c630986f29edf01444a788030cf219d449d8953030e08a479380b11d1e184c8184d4b8cee118465b84a7084a17e46a54f21827a3c82401c8030cce2524334894300a2253c7c689530cea31644a04e7586f210747b748039d2625444258afd10062ec44a4480380a2253c7c68953058a3a4c4248aa512a22da42fa894d17ba252c401859f16a5200e73a90bf12a2200c86690ce90073e344a9880300a2253c33a8e9310922a9416290bf12a21a7c36c84f9128a13d40a1813f08b6128c5d7c49f07862eba85fcf8d12a601444a786751d26199c4a4894110962abc85f894321820d4c2328cfd15fa10be2178440a183200c85f89431d2621245528051129e3e344a98675058a232472486a51a6e180c36c84ff141939d64018941217e250c749884b15aa2bf47c68953187a430a401ce9310922a947c68953058a01444a7880312a22da48648e749007200c85f894312823a4c4258afd2181200e4018945128e42fc4a189411d262124552885116aa212c57e8f8d12a60b14028894f0b86434433384cf129242ec747881103b207445ee8fc9129625342ce870f06d6194420090c4a177051c85d50d192a24324867c5c712994326028894f1f1a254c33a8e9310922a9416289510d3e1b6427a8803128a251c86681432192116a866c051129e3e344a982c51d262124552895116d217c485f867310222f744a590cb8b3e165a864c13f0946127c1a484cd0749431e2588d40a18b11941a9838aa1872544860c667177e2522401cf8d12a601444a786751d26212455282c50d4e1b642818aef217e250c212894108ca212c56a8aaf1192283486089510cce25241a98cfd0966200a860c4251eba3dcc5918107146942fe749884b15fa19b433489491762254285ec6a50db142ee09f849ea17303ac14550b7858a2f7285ad0b712053a4e028894f1f1a254c33a90b50d0a3e34028894f1d26016c02e90b7120642ec85c82fea1773a4c7c68953128201444a790b7120611742358465128e250c0b7850f0cda19a4229894912a20de41f6894b0ace355c38d894ca17325042358465128e250c2878e38a16f11c44a04e9380a2253c749845d216e051c0a18454a16f08ac7478811183601444a7893b13e20b6449e50b580a2253c7c6908f12a53a4e4818251047e24fc749893aa16708fc49d4fd98e3640fa7c6cf8d0a463f62858c84b21571aa439c4fd99f1a051c7ec4f8d9f1a42aa857c5c70b8142ae7e1893b215621245138051129e0b144f88051129e19e410950aba15601444a78679215e27c434250af8dd201444a78707214e1a0a855cfc3215542b60b78566a15701444a7867913e21a140ec85f10cf22144527893d05e23a3c30890a98b0a252a853c94700a2253c2358940a14703cc02b50a18d423e1a54fc60d0dd11b2601890a50d4a199c4a48051129e2a7c4a586750d9213d485086cd0b862afc0b685ff067a0b1460f86dea14300c457d8547186707dc1a146c9a14a1b240188abf0d8a05b42b2864306851b2601890a50d9a2bec0fb83430d920cec2aa8557214621a42294a9f80622a7c61981f70c662bec8534c33953e182c3048e8f0d9230cc4a0509b828e1592364c03102ce0d0c1a086c91576051c3e24c338cce2524028894f0cd2250c1a984650cea08ac344884b15fa2abc2b685c3214e1294267909a953f00c433389490cd2250c028894f0cea42844a084651866170c3638abf0c7e05b41a18bbf04562a7a619c051129e19d4334894321422504232866712920d4c61990a3214f1b34852c2a71279428e01886c51dfe2bea619c0310c7a107c3248abb0d9a12942678557128a0d0c212822b186610e2850c031213e2afc0b686c50d8e170c2ca836b0cce2524334894300a2253c4a0846506a615b440d8a410fb221441c58689080208ac2b290470679427e018864d0c9607dc20f8afb15761b3284ec0ad00a53a461f58e90a13710e42128944a133108c2af509781de014a81dcd030c4d32ce34f8d410cfa32ca81bc145028e088a7cbc183170532a632b8b9080a319940288ca9206e253437e85230a4a3a3c6b3893c9953199481b894d00a21bf45128f970dd90146654866512a6) (ReplayFast.packedGroup 6 0x19420d3c0ed130101ce33b8675034e0ab448e89e3151a45c4039814722ae0ba47a7407388a23c9449c8253134e007c238837708962cbc1148acb031235ec4ca8d2513a205640a08d0900f201cc4295171855a19d433b89e322e22ae449c81a7123a45e64d3917788e201aa8bac34d072a0d2a8b8c1a7151a051c8b88811043e115c287868122e719c424151718cea0ab454691670cee16744f15167828e0ff40ec9153800a001c4234a8d8cea069c156891d22ce19dc4f1915306f245ac4ca8251134e11c41bb836b108e02bc7928a8d127145b633789da9ce7054c7395153a2ce19d433b82ad13c6069c48e916f22da2654128884708b6114c0a1821f22d211742ce859b13d207648a98eab0d16276c58cc3f710960d2c57e8b18a2a7168c49c9153134d45be057845aa2db0ab433a916705ae26028b5c2e11022095416f8eab044945a610f91610b39459e33a8677055a278c0d3891d157224e48b3845308ba0ab433a81a722be2472546c01f1519459e55c8939134e007c238836b04a62a3633789db0ce226dc1a98a8d1a11459685f8846a2c710444e851618c12182c755515f80d6269a8aec6530c9607140fd515b88ba01aa156c2ad05ea02c411182570452149402c86f3205a0632882c733033140b629280b1205940ee30387050ddd2ae612b8d7e855b2ae415682f305da4414288903b08b6455e1bb8379000a006a81dc67712f13ee608c817095730ab41768677157225e2792c25722652ae615682f3220a2ae437186e511d60de422d4ab9a20a2ca415682f3058a069c7928225157208ac81d86e910d2184430382bf1e5a001443590e51ca63ee4005503b855a0bcc176852321853c964088523229d0ab6882822304ae08ac1148b29034e0ab47928189173e14548a74f258cee24544c689310a222b2489889af13c211a488086f313ba17c40ef868b10a2171c81d42ada20a08a459481a70cee3c9427a9157122a26344e4851b137a0564237867712f20ab414251578312406e2918b9e9e4b441411182570452406c0c48f25173d453e0c48d2508b5450e3068cf4a037406c37951058d02453c8ab9143147a4412156c657051e0ab44f091598956327a882c0af22b2146c1469105199d4566376913d22aa409c39351438cee450c4bc439d873a0ffc1e3834a856b0ad40b94fb988de3ee476651578cee450c47f514f815e14448a787030dd24556307860d1ae9220e1c788830725453e33b914313ba069c8a791552262278423989af133e19bc79189d3210a295c7e45155804a267c4ee89150d020bcc171821b043e26348a98931037619bc2d9515384a234244288733186d454689e8978a29f19dc8a189dd034e24544cf866f13a6453c75582f32262452c4f089310ba2094c684884b15fa2efc33889aea29f14440fec0af1b2e005a0ddc1bd037607040fe514d86e6015a8a5c2571af1450e05781ad228645262ce914786ee005a8a2c99d180a26928a1c0af043e06247938d74a2832b546dd4af984a6007c3458af9018143ce3aa886680d7094c03541a78156069a5a8c18905e608820d6c6110c263aaa0d3c1ad034e450412c82250446062417a801910220dd415f455d8e4e1ba215fcdfb08b506b633b914104b238ac17a82f311f6148c055806d034e116c1b98018834f45045a882590d02028c0458b29044a088c17a881122863fbc29180791c6e116c23d83ed07f615740d681a1034e083c089866b0dd21c9c15f90f30c9d450e8a080a304b2089411182f305ea450c408455d81b2034c08781750aba1ba28a1cd250a46116a8a0cb511e9f19d44c04b5184b219dc33a86592286278c715806d015606240c382eb10222d3c6929141138a2d844db8f4f108e115c22d845d08f6361c4e8834d094e2d4421c4f4f80da096471582eb0312349416b81870156022c22b845b00f2009c23d80e71e9d450e12c82ed1c55450611589391c56093c16b8994a27f11cc4af513d85da1bca89dc98512e2256c4d787b912512c4e589853a8d1308cc344513984be2c8289bc5a71dc144d66b386eb0c1a3aaa899c18704493ade2348bc2892712c424942b3856a0acc0214e9985261a7c3de886110de0c545bf8b991d6e041474c51318df2380a897c6770cf2258a896d12b121208e4482512b84a208fc4ab4f358ad23cd42af51298d5225ca893c28f163a25e2892c42518752f9e5f38df0a0cf17fc8334ecd83be3b32891c6130dd519163228562a2430a941518042a23f0ac41578042a23b0e5c51b511b85ae08827b8c23518152a5e24288ad152d00c60188f709f4700c47d14001806200026bdc0311af535d60188d748bc700c42f14d25806234925a7c031169d00160188004800f00c40034dfb806237ea2eec0310bb930960188c2495f700c457d4b7d80622df255fc031157d2e060188b80957700c455d4a39806228e2539c03114e50096018802490d300c443440438062010a88cd11713b2197c4eb51178cce19844f5511580a2253c33789d6945719dc5158684a2270b74142511180622e7c002800700361662627c263189d443e01884d709a6010a886c24513f5442e0e38180a21300c401281b4a20f2b242888473015e02c4379845307f63aac511828d220b044c07b510384c638aa880c7031c0543fe0188007109d356e018851f0a42356a87ec03121fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc5a8806b00ba233c4bc913d07f63d3c45b4b8391fe01aa467c67716a201ac47f867716a2233c4d78b830cd227825c1c67716a201ac81b898d04ba2e0c6fd818300c225e25c1c67700d62d44039894b119e26bc8cd8d87122a092c5c180090cae116c37980b122aa27744cf8df91a11466e1478ccf12f140de33b8b51119e26bc3349036a31b19a44d751598f1e2f1a81bc30316a219dc03588cf135e361c48a8b83001201cc4a586810cae2784149903709ea144428d89c9137a11bc0ac9158a06f116c37986ed08a602c423991550e4d2e0e33b88cf16a226bc039894b00d60dcc4cf90371b0e2454125866913c234244258979160646343798b831e8e26325c1c25d17062c840588cf4a32b05641498a19178d46361b9903708a245e46fd503785e60bd40034d87815638e41318dfb1837060c1134b5196a201aa5e8c5151f412d460c38d86919f01ac03988cf0cee252c5a8822b206d2d460c381a722662d448a491570b39233e03588cf04560914125918d030e2f4460d8908a31b233c125824500d619dc4c6891522e30b8c88148cf80d619dc81b918d015624548b88c3713c2465446789c8a32b19dc0359037231a02ac48a846922e230dc4f08081000646544c651978692005a467c659119d45c632c85110a3627248b889bc986f19dc0558915013625e433b806b19ba263423482ed226230dc4e4518d8cee40dc035918d0012459c8cb9199a2de14947a7519786f6148c1fd9150a31b19dc81b899f08ca109c0358681231a0bd429284550446440c12e891509062634040913113c246561499193840a4646581918f90961a2a8c6c677206e22dc0359175230b0bcc8bcc183045145d60038373057d459e1798183217d458e2288228a2c3029c113515b86ee006a8a4c0b1035940de0c3806b034e2c6c179915713f23d3c2cd859d0b4e18440d686e7000e11644218805001611743d48fc89e9f45bc29180049b0f069c58d82f322ae0bb486186110b392c6e0d38229217e06b48a44a8d88d2119448541a785ea343a035c0730cea254c33b89e31e9e2654122806b034e02ac05880af123a2a340c481871a4a2e7c49c884708a614642878d8709ea27144e88615094e269c4db801f16352a3633a89a7034e19d433b89e3015e02ac48e8471151a19d433b89e300e6254c7a7899500d6069c81b82450d16212c57e874d0cea19dc4f181a7016202bc2ce916113d217c40558f4f00e61a0432b822104fe27e44ed8bf9203a45d44235037815e2a348c78452988b0a4c18a41a78cea01ac22a867713c6115c1bb81a70452051c1bc8847000a0ba44c041a78cea19dc4f1806b08ae269c1bb845500e6254c7a78995048a06246928d7b108e05044e8807908d61a2c03d8abc80d701cc33a8f4f0cee278c340806b06ee113c8b1915b031234944239037044609fc0d38c44a2b7113c8ad51638cea19dc4f1806b089e061c8adc229206f260455bc379184a0ba417588ea80d71174039867512a63d3c4ca82450cee278c035809b0156247481b8939030e27e42cd859d134e276c2d385f10d1627a44288ab70b8a340c4db862508e6458a81bc45d048a19d44d3801f0d162be442980810ed626dc061847302b2274261bcd3b1f961d92035c675134e19d433b89e308ba30dc4ed806b1272116c81b85a713d201cc4a98f4f132a091414e5037830e16648b38228986f19d422d84f508ba01cc4a98f4f132a091447e867713c627e449c8c3716c211ec4d389b713a21a2c425885110a62c0c3ba8d03101e39545f28bc1206e27a42cf8b530b2a456c8afccf50b35456e47e8bc10ede13d432c8657024614744e284a701c2123a81bc4111e7e14f42fb815118ad30de33a867713c627e422d845d00e6254c7a78995048a1a0481b89e90d16214439989a7123a265461b8938a06f167c5a9859b0b2a061c67a827f206d3d3e8af86750cee278c8bc818712723d3c8ad859f134e276c035845d08e2115c055891c80d701cc33a895304921a2c035884b123a2bf40558b6114fa26da8afc6750cee278c8bc8187127206247a7915b16a62e7c5d280b1123a115c22e915ea2f33d3c8ad86750cee278c8b2917922a6182c2ce51798cea19dc4f1915b0c1216728b2c0b105c208a28adc6750cee278c1bb917f179e24e48b286750cee278c4d38189231a34927a7c6750cee278c7a79179015e46148c189a71272456c8ab918d974a45dc48e515b8cea24e405789a716c2115c8ad891ca313007c1ac51798cea19dc4f18f4f231224748c6917908ae460c4d3845d00d624e28c7d1670b3945e68c680730cea254c33b89e31e9e462448e824b108e2c640c3917912712c668c4891d13d2166c58c86810cda16ea58cc0b10b3a166c5e785a305be269c4ed8d75163234228c6c6750cee2a344f1518b8ba21ac28c4c0ab151a2d827a7c67513d226dc039867512a619dc4f18f4f0156247423491891272061c12e8bcf1a3a269c2d18ab713b53d3e33a867713c6460c49c91891e9e24728c4c0730cea254c12484691f9b3f34345518786ee16728c2c18905be42fa8c1c25d2265460616b8286a2ff0b8416f9156a2f7061c12e85a722f545f63aa8ea3045145ee68e8bce956f0d4c32c80ab123a020455b8fc8a2e3129c5594b1b869a0d7c4ed8b1b032d3d3e89c8980951b0ddc42342ad83a2) (ReplayFast.packedGroup 6 0x2a241818ca50cea25ac89786130d021c9c880c5110de540de4b286670b8e25a2652c6750cf201ac652896a986f255c1228c3712753cee2d18596986f0d4c85d4a898cf201ac33a896b225e2a244ab8607186e40ec37882e71dce0de45a9859d0b4e062a660c86121e130de33c806b0cea25ac54489570e0a14942918ee71ace2552544c6750cf201ac4b58cc11e762a2461b85110a4a148c28d901b12be20444ae8b9312d2376c4ac90371b7530de61b867900d644bc33a896b1512181c0c581d50de540de2358d12986f19e4035912f0cea25ac3038c37151201ac89781850b4e2d4c5cf501b8a4a406a544c67900d640dc49d8f3b19822584897867512d62564544895f08d61a2c4258afd160629f4101895b052619a44b44a8992c2144469589691bb62a2281bc06b225e40dc33a867912d6181c58d50378cf201ac897867512d6181c2ce806b1e7619e433a896b0cb2195c4ac903709ea144428d845112be2574235868b10961dd48808615091e241406f808b00f1440625390bb8ce2256a81bc06b0cf233044b08f3b225e19d44b58d2b12d240dc4828d0910962bf4338895b1bb62efa81bc06b0cf21964052845508ba11dc23d868b12b6257c425835309762abc21c4f3b8cea19e4035896b225e181c12789210b4e165c0358679049e248489781850b4e19d44b586070b2a30dc8ab4cc18cf201ac6608ea1848a34be337893a998301ac897859f16a619d433c896b0c0e165c4ac88cd0cae330427a85110a4a146c4af88eb102225742358b930d1625a4425885309562b5440785390d6a05447aa4cc180d644bc2cf8b530cea19e44b586070b2e330440886f2998319e4035912f0cea25ac3038c37949625525c1c7050dd51b9e051827e8dcb334c2e28f3a80e70504146406b80e601ac33c852f8a5e148c37386e511fe331a58dd15b0b3923fe0c48b1a919f00140c490be8dcf14bc29185250dce228e37582ed05e6430a373c52f0a46184c3738cc68a5f233c451852e919f45bc46782f305ea455a467d16f0de6164c85f48a391461bcc8a4915b08b5228e17982f50dc6455c475805722ea19de10f859c8a5f2c5c092c6ed01fb0bb417980fb85ea430a039c6770a5e277409289e101fa03ec467806b00e61a0445191010de61bb44e4860f0c1a1c1425d88fb135e02c471c827f2125228e33b8b828edf218c50b452f8cee04944f080fd094a03ec039894b119e24c4124806b0cae23fc297898d0006272475084ab0d1626f4425849b1b462b543a683950be21dbc35785c08edf195c6f7452f8cee01cc4a5812513c2195c1498cc100e619dc4a5812513c20a4c46788a31261049633b806b11fe19dc07d806b19ba26344678931024a2774039894b049244c437989c90be23a8434588511a063cfc208899e81fb03ec03586770a5e278407e89dd024b3f5c179876e81fb03f433b80fb00d614bc4f08cdd131a40dc4e48ea100e6252c46789310492077c345885310aa203c39b8313063604a40928c89133d03f633b80fb00d614bc4f080fd137a01cc4a588cf12620924147912712f244f451180f111f60fec1fb845b093630dc26a89ae8a5f19dc03580fb206e272475080731296233c49882490a5e26345b287051a5e277281bc06b0cee03f44de80fb00e6252c46789310cae000c4c690bb206e278285dd131099e3e8485d82f309360fdc47d40fd8cee03f44e4806b22a2278447f9130a2a319dc07e89c900e619dc4a588cf126201ac32b8003131a40de1498f4f97322184451c79311452c76055847b08b2380c37482f510d103f607d80730cee252c467893104923a848c7867700d603ec07e84fb024a14bc4c68ad516ca1c1465589dc8a5f19dc039894b119e24c412486571bf5049633b806b01f63a84039894b119e24c412489e119ba263429782f31fae0494379452f8cee03ec03589e119ba263475080731296233c498876f22a2092433b812593ba1a2c42a873710a2340c0ef85f11e7e14bc18d82911be103f633b80fb1d4201cc4a588cf1262092403580fd122a0494345476f9fae296c17a88fa824b212c4298b1d101e278429c8cdd02b2263207ec67701f63a84039894b119e24c412488ed0cb2195c71c89af0d16212c4298aaf0eea203c21d8439091e14e429b80fd076604945e0876f01c13a8622e846f1d4137e6230868a81f701cc33b894b119e24c4124806b0cae13d4288851b139226f407d89e109562c744258b51122a37e44c68dfb8526329c5cc4df9815644e44bc4b5188de1a2a58ec6590cae2b543ba86b5091e0a3c4bc80df163903ee03586770a46149447d82f30a222724039894b119e24c41248b9313ba03ec37d86eb19ea14d448a846f0d16212c57e8cd30cce274a29ac0ab04be089a07dc67700d6146c4de851113922d4433b8073129601ac291852511f60bcc4c68dfb119e24c45c989dd03be14444e4851b137a13d412486590cae03ec6fc87bb106a0c6c45185350f223cfc658876d0b7a12326fdc28f050a25e26fcc51b137a13d432c865716061dd424780df224e228a07dc2490cb2195c345884b10a61dd4407848f0a7214dc07d81251be12e4e3078b929b0f19b44d74b51894e4632467c06b0cee2d444678d870a4a148c47d9167116d361e4678b511b0e016c0588b969b0f19dc5a888cf1b0e0dec8b788b69b0f)) (q (ReplayFast.packedGroup 6 0x1b328e9c9ed00d6276c4ca89e912d608e473451d193a6473e8328bdca38f1a848e351cd9c0a1a128e5c93913da254c12489e313da28ac4b551b590de28a48da51c99166471e35289eea38b19ec33e8962a3871c6c3284a8b951626da8d3d1a713d947062838720a37f204c5208aa510a21b6434289eca37b051c09f849ca37725fc4918c5112ed46e64c0897712f2355c4bd51b7822203d28dac57312ed46ce45a91b18ae225da8d7c0c70d0546b64f589e7126e25a44f085f31f511576171855ca35715b435890eba1d626b28d4c9d7117a27aa192c32506461942628c5cb18a1469e4eb89df13d62f7459388bca34b295c45f519fa33e468c8348e84a34717fc4e951a19c161a2a8cfc6d710de28a457a85730d06275a8ced06913b5466e4f689db22cf01ac834515180d631428a3c9d911f2278449b8969160a254289fc9e920ce2772897cb570db144ae36c8b270ad943ae25d89c6a15f279c4f789eb1dca27627d6c9ad136e26c477289b29ed71a8450b86b1130a12ec4c44f51929e01ac49d894d129227c47344f07878e0d82750c2c51caf01ac69b4db38d3e18943598d41081a042c2634d2f876a131a43fc87f100933460ea82fe988f00fc02082c0986f092c338895297871c6c8564b9b80d6311a545c4610a0e2742544c06b17852486289850f22a519e638d8f068ceb01ac6d9465783da0f9e16f8340835b2144527858507ce2124513821704260dbc0978a8a815b395c41d84a080d701ac33c89210cea25ac5cd80ad12b606b43368960835b06b4490867512d62e6c056895b1512259432b86690ce225a449d85d1186e286435886b312ae0a3c4aa82e7050e3c8c078895f0956257261bc1ad15122594490867512d62e6c89780ad12b62564430886315ea340c61b895f227e454456490371e262414383912b1a1130de61b841105ce36d431241ad9512259433a896b225e24845cd80ad12b63b9c1bc9151186e3d444b4845b08a611dc0d689610ba22cc466888611a8636ec2528e5712b9334654489650cea25ac8978921173602b44ad8ee706f2454461b8f5112d2116c0d68cd112c12e6e29185251dcd02b633a896b225e24845cd83791dce02b41788954815b256454489650cea25ac7b58969015a1bcc79185f112be12ec20890ea815b02b461b895f200a2a244b28f6b12d244bc5cd895908ca24841bc8ee70cea25ac32c8657120a44b4345884b15fa3a844b08fad010234ba7d6c74d155e10ec7ae84a512ba368c7d685f1072a42ba7b5c67512d644bc8988f51186e257a056c921225e2e6c1bc8ee7015a451a5cdc4531512259433a896b225e2e6c7a889690cae3dac4b085d12336459c54c895d096234628cdc47b0022257a8b3ca8912ca19d44b5912f17363d444b48f6b12c2174432b8b311a321294258849f12b93dae5cd845b124244bc33a896b1ed606b417384270d023c8c2414f6ba25e19d44b58921015206b60d68e66973719d44b589211736114c7b582bf10bd3dae61b895f12b211ec89689051a12212c56a867512d602cc5988143226225a48b3895d1ed61bb28b3ca8920d625928a8c06b0cea19e44b5895f0a2244fc2294ea180d619e45448fc912c92e6e03586750cf225ac61b895f0a222a244b28921225e3a8422d84531dce06b4052913f17a22414896895912b625a4684884b15fa16742ca818b0b462e6c4b04c378cf201ac61b89589d4302b422d4c3780d619e461b896108d62a244b289570cae199c4b485c722a23a84345515190962b5450b8d2e809b093c0ef804c9ccf16742ca85a3031530de035867912ae248433a896b225e399c122912d186e24ec8a884a50ce2256c253895d0a36127c24d916708b602a475580770746217a8b3c37906ee3b9c7e3885ea2a301ac33c8a8912ca195c5c8866b12d13b160bb820e9ccf11ac33c806b151225944ab86570d16212c56a8e6706a63b144ad503788a611541bc80a91d553b162e286710cd224ec50b89689ccf19e40358a8912ca11ac733868a994b055c0ac8ec4924319e40358a8912ca19d44b5912f0c2632946d1895d12b2459c81b895f082211ac37984f5124225a48a8868b10a6203c29b84a7231b19a44ad515192ae0914335893a924319e4035912f0cea25ac3098921030a256481b895f08d62a244b291671e7625846528da312ba195c2559151172230dc3455167994a19d433c806b12d644bc30991672292257a8b3c06b225e24840c286750cf225ac3098a8912ca3cec4b08f5112d232946d1895d0cae44062558d1e85ab1ed416a50378cf201ac652867512d644bc30991009243329433a867900d625ac8978613206e255c49091498a221c1c37749218cf201ac54489650cea25ac897903712ae3d444b489210c2632946d1895d12be12ac8a48959082211ac8a8868b04a619b44ad85c71956218443188650fd6340c4078f5d0c4a322429f85f702560404625515180d619e433a896b225e184c6528da312ba12ac5448bdb12c9452633c806b0cea25ac8978f5112d22a24893c96512c2174468b8dbaa06f19e40358a8912ca248433a896b229240dc89386f912be454412781df009a25628a8c9610b8a2592893d127229319e40358ca50cea25ac891912ea06f19e4035867512d62564544896503be093c81b91270df2257c026c46b009a303a893c67900d6) (ReplayFast.packedGroup 6 0x33069348cc093e327c44fb893a97c748745f1897d23d725bc2358974918f269c4f691eb13a201ac520846b118d49f65d88976a4f349e44b0527b90962bf44bb88bd12fd49e66ed856ca4ef11cc580527590a2293c939cd6912f149c67658363079a126a937cad524ce25fa936c1f10ca149ae00280f4a4d328a445e4a1d9d960d8c1e68a1ca4cf350c4bb52658bea17fc4ee52638a120ffa930c1d10399497e2e3898ea4bb25841198948a0d3276c4e889b708c241a259fcb3f1ad1496e4d389d113d227b47ad89eea4b34734425885110922b545278aa5244e29bc36c8aef0d621ad48d3829717ba496427f89c8a4b32f742e78e3ca4af2014834884ea4ab146c92988690dd1494e28d8452a4a3050c755524f8b8e2592926cfd30515492e11e8a2a806b15e401a524989a2010a923c55107fd48fe91f89b6a48b32ac4a652438be21672920c86110b62bd455286830dae27b291fcbdd135d48e602d9238a47b02bc00b50ad8e0e42b25a0c93513ca253c5a08990a46b050c09f807900a500d601a844724690ab60ec82aca477061c2ce4be392ee25fc5f1897ca47301741805237879a0d8a917d1d9245d48d601a9233879a0da2918c1f7240948be57e8ad50d6247ea916c2390d0947c64eb89ed13d647c44ef40358af200d2630cc6117b90c96522832509350fd600283f520c148ae90e89ed22d21a12914cd69135d489e6b489e0a44b1ad425d8def1361488e4f789b7134e27a44f1872f13a1488622d845308fa2cc27f9c9b31fe627aa90fc50723553fc68e68851149e3fc44bc521d80d6476c4f643c18c3623aa1b0c3c1068e0d820fec1fd08a9485e790849ca42b212455286d71301477e4e591d5946227228d9ce0b0d093fce4d189cd13be1cbc4f24cd18b8e27a2628c97f12e225bc4bc897b0e5e25d258cc9ef0cf6278236dcbdd13190d9e02e82f6806b0b141a6836723be00d405680f30cd20c9424d86db05b20b5c16e91c709ea14648a9800716ee3b9c402867d18a11b6e1b38035015a03cc192849b0cd2477c36d8a1d05fe3fcc668805d03a201541a28b18a25717fc36f4b198a0e16748d586630e4219442d946db85d20bb4331834d09ea0b1428c88111d5643fc112806b22550c9641d834700ad00d61b3866906ce477c8ea86db064a2c6418080350a0e198c27a8b19069a42bc8fe82c5242a476c8d9521593a2269c4f6920108d6295c6e34b199632477c90e4aff95fe394261bc473242d2c6616f91df1632485c23a85b296330b7c8fe91df058a38e490b915708ba11d42dd845b22de061c75580570b3a17c49068b190dae21bc57a868312f92c664f6891d186e2c628d3c5ff129545a64b5823312a544ae11591a8864b0c942838c0298a3172c89543258db647541b391df22d20c0402e81d903a200d48d583250ca21c5c195844509ea477c162834d18a247848d391a90ce2200c119895498a30d342d39215004e037433888b118a145a636d91d506ce477c8b4921d85be1464861521b8a3248660038005165d466e28c91571d56115a8b4c66323be0b7c1a69169242e11748ff91fd058a469c8cd8682a42f1154909c4531d5602bc8a65169a2ae45a422d46dba3aa0d9c8ef82c505fa0be40ec81d5006a485c36d86630b651b6e27a91fd069a484c33285a90db627644c989ef126e319c4f346dba3c622d44bd91b110262a942fa86daa427484c056521786ce477c8ea82fd006a07440ec805d0a0e485a2a5c5490a96194290bd1ab0ca2198c3905215a36e02b28efc05b23bd00d602e8034a4270d342d9859d068a006c03b8225045646fc906c06b12f9466e4258afd233e47aa628d19b23b625dc4bf897d1246314449e520b8bfe27828eac51b180546fe4bb897d1cd225ea8d5c3c70841300e765849a915316a47bd46dd894203cc34a80171fdd0d9e36e8367237a482c1b3849a8dbb22a41b391e7058a07640ea82d905de074417484a109360a048d5866b0d9a197c401859d13ee47548f084f523ce0d343878c030136115c22e86dd233b27b44ef86a520cd1b7634286dd233927de4fb8967045a26424fbc9f113ed300e60191bf10de42f28dfc7a115ea1a1410a8966980726dc4e889ed12d6300c63551aba3d2479c1a691bf238e13d4283859d23c246aa8dfc6510d1a47028d4d1c7237e47ac36c886f15ea1a148d452098a3e126a454d209027e22a2904d20906ce483424e52118a32001a907c9db136e27bc4f4801113a148360a3920b8a32001c1b2520986ce0164903c8a9094148163888650a4071a944c0520193b62fe44f451ff80d6277c33d89eca3671b644378a29236546de03a91b6a37346e44bf51fd8d4225fa8d5d1f30db221bc4368a2915aa47ec45a91aaa3f727645fc89e6a3f322d435951f78f32241a8fac67b135e24c44e9899f1296321448a51f393b626dc4d389ef1aa641744e851f19aae27928f7c06b136a31ac4e751ed917a25da8f5c8bf13dd22a61b28369001222a28f4c3c706d1479e1a28364a3cb262c1498948a3c7276c4a989e9132a22fc5048a189aab276c4a9896b127226546a9822f052635528f0d1c512d619fc4f14b27964e2ec28efc147027e20ec24e51dd83be262a8ecc8b523b227628edc06b0cfa259a8ecc5c513cd475e89686848dbb212c4248afd154a15cc8d186dca3ab141c25087250502))) (q (q (ReplayFast.packedGroup 6 0x24520f3c68510922a943528e33064a1b620d1c0ad0af219a41b440ad8a3600cc1a384a11d5a13d401a834d238e1114056857923b2191c7d681e70b7619cc55c91d3243a068c1af886f15ea411490f41e78af2191c0f382a10ce5079e2bc8519000e00d42dd81ed0a0e079a323c34d09ea15e485791d9238e00d42dd864700d648744eb87b9157215b47b7899114821dba323c5790b760d6c1a684f5215e47648e383451c9e0a3c7e991210d66478c42d8aa50daa068c2f8923a86bf275c4f28ee30ad9079e38e91ec83471b6461192e0815b11142d991ff00660d1c22284ed238e12840758ead09ea00d41a6835f06ba16e428c8043000e079c0d181db051e3f4c8908183015a27c482288d72445111601983471d5a231c2228e4f0c8e167c6d9926ca59b259c1648990a383262c5a18960888b393c97384450c8f0a848e04445869a0a3c3238635006a11146d99120888b4bb496691ff238e13d439092cf088a1424003818303b54b9e1ae926da242470290fc68318d627fa8f7d1a70bfe2784149898ca0c3172c82e41a383460732463c033068e3ab41a28035118e169c83082851fa60aa415083c7228a182c8d4c651039e16724fac9f5047208f44925145800e07ec36e5061918e00cc1a384a11d5a03ac01a82850a32001c305906100820f1c93682c2a0c3231c01983471d5a12840758035050a1464003860b0086070c90f8650918f00cc1a38ead0af2231c8ff91c709ea00d41a685b70a32001c0f78285051e3f4c96692ed078e0d6c32885f10daa21bc4368af515aa1a0c8a28465135a22f44da48c78a0e47fc01983471d5a15e48e384f5006a0d342db88c71c9e0a3c88592cd0a32001c8d581ef0ca217c467a86d51c6621bc436822b15ea2b540da802520c20d6c8f786b5117a43aa830c28f069a448471584449c9f00d41424db386b619ca36ec3ef07fa1942222d2ed259a47fc8e389f1235238cc192c5ff25bd00ce22283250066197c22286dd006522e637e8d66902f471c9769265102e1b5458c867b117a274a40bc86f10da28a456a91f923f51b7628d92f3238e393c83084f5069a12143db88590016211c2fa85c70dba4b2c45c92e714822bf4421842710c620d440b8db28dbb418442385a10b5e1b7445b91e120cd4bce8e38e4f09ea16948308847116e4bc633d9066a5df17fc49852ed93b622f44f752cfa366212c57e8573259d4bae93286d4a5d3183c382926ca59b27ac45e89d691af235c71952c392a626dc7d2891c815b259c4f292cd13d500ce0198445258600d419284f51c9e41844278841116e02b4035851b108e17fc772c6a51c6502b600b8019045608cc113885e806711149618579015a169c7659061006520ee62b8ed080670d344278841100a1fd403582490ae6290401940ad8af2111401a80ad01e620ec7724dbd984617d46de4ee5869a0c9427a8ee4a5cf16841b241a38346076a972c05500ae014c1e052e393ce17d44f752e1a1f2259296fc98d0592258a96ec99f13062fc44ac52bfa57e26c296dc6a1131a277496cc2931bdd47464b0898b0592474296bc2c925ab172c4c552c38ce24b0a772c84f100a002c7728846a5a72144527858a917b22f45048c04a59f275c497898b23464b3a968c441020e1ad25dcc9af125226145dc895aa59f093c71952cd8d4237bc4308c5d15ea28c44ef922d131946d68da867d12a91b964bd8977124625b42fa86e4a597015402b805310fd4b266ab8976a36b46d494e52c783120882631cc631be54b167fe8b4ca42f485c22a4445888a198c961c57906c94b068cd89aea57f279c25d89caa337466c4f052bd88a60dac2c552bb91661ad295cc6830d0a22c411589f1015638dc7a680d6a56f260449e8f8512d94ad649e8b9912d92a565aa8a94a5274a4c49e52b3814e3aaa222c5790889235e2ff89e1135e235c4e452b1973e3aac11352af8bfe25e2943c8511a064a1c4bf52ad95223942955c28f1bde2592954c16d1e42127a953c25d115e4a62952c5c71bde32ac2fa8625021634ba951c97f246e25d294fc145253d4a8609e845aa53f04f424e529d984625ea94dcd6d03660cfa0f4c1e903994a6600b80190f094a5e4a982451329397672e898e917722ec4c05295849e248a949c29312d91d060898740a50f25d44b789791ae225ea440c11d11014a0670b88e4a46f12ec4b851ed86760cfc13a885ca3bb47744974a5594aa1a12222d2810889466e25d89c8943b08cc125890490ff00145bb88fb10fe454a222ca1d006a111494348cfa4ca47b2222d29324e248dc1b284450ce202b40a0834d06c616cc01f8f2115da115c28c88cf233616442c6921d12fa076c86a81ed25114a4e91b883b8a3620ea8d8c68310962bf48d8529180ee005a41dc6f31076126a947c50708a547b68f686d4a4d349a44be528d92c2355c4b2528b9aae263a944c9f71ea14a1e50e85ba90770fdc41d528580d638ca941c96d05922552373c22904421b9c00b51ed90de28a48f64a1d943a4a063348364943b49c42838a1ca4ff2cfc45e5269a40649a4342527b8c1607c48e150d5a4f61a125f1c189045128769388a1d006a0d34765836306ca00fc86a8f2102822f8c2d3851924d60dec8bc897d24f6371c5b088b097c72f8c2db8229169f06245a752699096212457e8aa50daa25dc2ff88bd13c1) (ReplayFast.packedGroup 6 0x38245ec8c3c9cd702ac24148efa3fe02bc2d691c703ce23bc24f849b173a2914229845b090603240668e6b1ada44841d080169cd703c416c91a89c8f0e8c02b4c6f8746001a477c3250d062144527884b15aa129447792270d6a31b61478c8c93ff010479e48ef894a0c943418851149e489c4779258864b0c9423089fe91df0b148e6884b15aa129447741e7815e16b4636849b173a19bc8e391ff08b6114c24180ab03ce26dc4e889ef12a6265491584bb1cd5079e0f389df13d626444a789670bfe4b12636c0af0b5a19bc25291ff18da26dc4f689d1134e27bc4a9899508be39ac3414c6d894a471c8ff8c6f1c8e0b1477289df136627ac4c8894f139a31b42ff924117313b9670591b310922bd455291aa9c8f1d0c1424c6f894a47fc63789df13d63b946b44c6fa38e079a467c4a307864932057d19d015e16b48e9866f208a2e7422d84530136117463789b7119e27b2637cc6f13be26cc49a89a3129e24641238e46a3c73dfc3b44c6fa3fe1a0c4288a4f18dd474e23d816f0c8946d6726828483cf46cc4248aa51c162bd48d58851149e079c96f91b18da616128d5c6db0dae469c5ee88ed1d3227828cec66f015e41145ce85ad0ad6116c229809b08ba11ec8ce51a99d560e8c00b519da3fe46744ef89b3126a268c88a89ed12323b4c723cd69003e0204723519d9c161a144288a4f18de26dc467c939134e254c467891c98df31bc8a2cd69129531be6b48931133e26bc48a88cf81022be22bdc9e1126e27ac4c98969049e28aa2bcc1c7058502be05784cd09a2010c2bd88ce892f217c45b884f24961fd2057c5ad23fe02bc4f0893713d627bc4c985ff18dd02be33785ad094a471c8ff80af06d6125c430886f0d6a15e416291448af3471c1b5849710c223ba24bd1ff18ba2bd48d9857913d902be019845308b6154c2a8849702860ab417f8eab015e284400b4497851a03cc24b834b002d45e65538bdca28b45144a98b99132945168f78d368af3162c4ef4369800e03c425140ad88a611ec64b4033815a00cc1e6857906d144fe4c88293129d435603589df0cfe259a857c83720d331746d84ff7935610444cb4fd59c06154c9294fad8aae0cfa555c9eb136a27bc4f38993134a27844b489f108ca2aaa772c821149e2b5442891b32456253c7c289909d5b041c5e04e6b9cd6212a727c7931e2936ce677800a91af006c00b8458919f07dc89081cc8dcb29ec279457da3c244fa223c41113490d1e890828883d3267c23289ae815b111c0194035892a0a32019c033068e02b432f8035093503760f48950806b146c06e88d709ea00cc0568035187e198c2838e4f069a1b942d4857d23fa483c1af91e1119d1b968fe920f0b6a36cc372435fa3b20d7c4f34e4f8b4231426d9cfd5236a260261fc5190a3a001a40bc3fd0c351a36284850d000d07a64d289b5126e2764642891a81bb03740198347094203ac05680350cc615e40f4457d84ca35e20f4c3690082393a06ec51b0a0e00cc1a384a101d63ab446b84f5015a00d41a68db3242207a406e85a904ee07b440b828f0d1a0cea06ec1e9238e0d14004834d0d261a543328457050a025c147857d241e4b1c01391d9166203740a58c3f06be3b9482691f89edf257c25d895a86bf26944da89d906be273a772d0eb12c217d46594c3f934226c495f89cb08be48bc61f457d8b6a07a62be835d224207a40214aed83e20cfa46bc033068e235c05685ab001236cc1b4803f15da128246bc0ad0cbe02b42d58db306d201040198347094203ac01a88d71c9f19947fb48d78a0e02b42d285ab00660d1c6d98ead11ae47cc2d891e9238e13d401a834d0e2e199428c800703e21a5432882850be233d4147822123c2451c36a886f10da28a456a857321d61ad26d9c6630159235e28f88b9000d231e4ce89ad08ce244a448c1f904ba0ce2056c0ad00660d1c24d46458c8a15820d1c5cb12ed02b60198347015a068c33485791d5a481a3b7c23d12b50d6e341921f064b265c23589aa8347146c0198347094202b40048aed007e3ab401a857903460d6c192464788c225d2192c4f523b247f41a283690b6616ec4c085070a32001c0c2859d0be248341a683250c8e38cc22e88b108ae19c405592888c8f46c4192435b80122bb408788910b76141c38e929a83470d3401a8033015a0d1c75684a100122244576810f0af20d6c01e803f068a0da40d185a70a0e1c848a2805d0c1646ac8d441a3a3fa13d41a691ff0b6e26044be9269034608ac4378af50d06117433889f10442060c90d435b86b635b44be822b00d643521adc71b0a120cfc0f8800683474abc36a40ad8a3600cc1a380ad0cd215e43358ead09ea0d1401a834d03463eb414282a70a0e0d6c4f689d7134627944e684458b8a0d7e2fa905e86b713d42dd85b300d6146400381850b3a17c41ad8d7f04561a14425884915fa2a9483e920086b701ac8e992891dc9068e0198347015a15e433491e91d5a0d1401a81a3050a4844305859d039e1afc328432593ae27942e2835e834700cc1a384a101d602b42bc866b1d5a13d40048035069a47fc0d1835b0b6e025c727828f054e14640038507233a47fc27a8445030645e4881822101361134458822b2572214c3b58325258511168ff84f520d227c48ff81e6864b1a9471991a70bfe27244d7898d1a76)) (q (ReplayFast.packedGroup 6 0x1c6c56251ef8d061a148f791e9a39611ac8f4530184ea05bc1a152ff934a2efc4da41cd82ee073297ec0eb093d4bee4ef92878bfe4a1a940d28113bd4be603f80bea5ef1a7c43090251d314bd617582e91dc94bce2eb929b141230f2976cfd112794b9e5278b0aa59f01940338318a1cb001487252cd8fc21052962c69f09fa13fc5068a3509820a5435a52c3877a15b20bdc8550e6e212c56a829502f61ad295ccad515fa175c2b683b91a81314e14b8c52a04b425481252a58136116294dc3550bae15b2944c3e107354a1e3528b270da94a066d49258a4fb288464d526d854e1b32934c291062904d609a810f02e1498605785b6a4b320846b4524d95fa49f2924c74d15aa350c87f8a6ca48317cc43088632477317457a8d031f6148be04d80c2a4572a344868471132d48568148906a42345ac1114e7b8e36117473d85630abe05b420f8042a41b25bc2328970a413093c1288900a40f34a44255071872a17026e5c82f10e102be33380af1302372c057897c8147028c00b4e3387b60f9441b8c5d0b15372e71980af1b9641c2900caa714dd41c68e491ff090a25bc83890fb0ce225c2838c97f12f625e44b788d124ca212c4288849250e2b546818a4f154a14a46558eb1254a162c9759071098a3c7a8d4c1e10c5538ce0578dcb23fe38cc8d451ef88ba114c71b8455173a22c424d84a309a23c82719d26523921214468897f12de25e44bd893d1c66092c483902923d625d46068a9b1ae138ce2e386851c663d0490a8411080e04cc3ab51a9890a46a28f4c9470466257a8e5c941046625628d5c9430466256a8d4d265239223444bf896f12f225ec49e89550b8e08cc4fd8f411c6648542088407059a1d5a1c7c72d0fca0e3a1d9c1310765467626591d2882f09241298902876704ac061438f871e0e441d984169b9719bc6e550d38ce224a285dc95908ca42ea7f8c923047a25526e5c0af0b5a26044be893d1fe247fc93a8c9b0d0609241258dcb205224027f8d1ff1fe115de2bb90c90d3e27844b489930bf2434a2bbc6d90daa4b842fc92de815f15dc0575071a4ca29ba833c2a305093a4e51889de9bdf340c6b84d298e9a170263ed2cd13d928ae887849e87eb15ec4d24035815e00d41fa851b1ffd15ee4cb84bb13350fd617782f10af60fd4522457b892a001c755801b153112567239208806b16b405784a50cda19bc6948d6d006a1c143a18def058a0bb4401857b21aa27dc24a899112ce1a845cc8c7d10c1125634286a110962b545cc898d1456255a01acd6d092a1d0c16e80351ffd12566f782c505da0bc424a44978a3e2a7a24acd6720ea0a2c24b8495153e001a6f7c287092a3ffa694c04113fe142c3818fff0dd2359c16282ed05e2183466b8007092d2dae30686509693183437740af8cce02ba3d1c6a520e116e627a9066835735a43d18c0a815f02bc8ff91c7035627b44f785b90cde254a2dcc9e313d217cc66888fd0b722b543a68cab1bde4b64694810b07621d243c78a31149e317442888370d0a189c12481e08b73208441a884b0b0618943418383134d0a065a486d6835719bc2dc80af24ca471c8ff8b6b03560b1436b886f10da2bd456a874d050227944f585c7195643fc2e04281a3fe1a0c1408d759cf6291424f849b01d635d40214e7ba21e35b41924d7588ba0e8446b42818d06117434281790cda3a4c192824504960a042518ced973a114a140c0f1050249840e681f305fe40a44844b6ba38e47fc27a92eb10e2340c676866d16d533b64ef89a313ca27ac6b8850713992dae8e384f50a0e39ea161c49f093603ac1d08042835706ac4ef80af13ca27ac93291c723fe0a141478d811bdd06ae0d585b9015e00cc336828d01d6010c0788b33238e47fc142828f058602f45b589e113ce269442c90fb074221441a58a4f20f52dae5b580550742126c2528d6d0d6a0c946764b6b96d6015c5454b6b87422dac0034aab9922279a0d5c5b9238e02bc019828d01e603c43368285051e0a8c0e18d75035600648ce8aab030646a28ced265238e47fc8d58183233a4ac26bad265238e13b48ff81db235246ac83f8d75233a005a8d5c9f11936212c4248ad5154a1b5c6f792e0a3532ddc42c919d87462daa87fc4a5072a126a79ecd6913b916e605785b89dcb001487f4d6d899a49225f2c47b17852e5e5ce845a9517001c7558b96815f2f944d385ad015e471c33691ff136e27b4545868310a6203c4258ad515ea27bc47e84f50a0e146428e89d122a635f471784bb0d6a14e4147814b1eaa04a40a8814f132a0a6448e82d903fe35b412f91ca95db0b645764be5815e13d48e391ff0a0e3cf433891ff238e02bc27a85071e7a07fc77283250d06212c424885315ea2b54552880f0daa4a0430185ff13c2267c4d789c91afa466c5f286b50a7238f40a882989e7b19b473d8ee5a0ce277a73dc3250d06212c424885315aa2a9440786d50db24a048d385ff13c226bc4e485e9233639ea467c0f3119e2912477cc570f120792057c66d0cde02ba0f3c325103d02be0f38303015e471c2d691ff11de23f44db89ed13a227bc4a98c6b0976212c4248ad5144e382435a86b1051e173c51a87b1191a27b44a98939049247fc8e5896b17b30b4c097821691df02bc8e391ff11de23d44ef89b313d6253c4e68d6920ce208427e84ff15aa) (q (ReplayFast.packedGroup 6 0x171c92092d8a68f0fec1fb834b00ad4d162e38cf8a68711ec05953418e0e3d0a1adc5b30cda01ac01a835b109625fc8fe8ad50e9a4cec25292bf2582126c2e3934099d301dc67484a30786127a871c3fb21c54d061ca8cf8a67b212c56a933b995625ea2aec55d0de54cbe37681d9265d16ce01a85b2a3df3cac358463b83e60ce231ac74d0b8217cc4bd40358c6a02bc31d932d0cce00d231dc97d0c6a199c31a91ef015e4cb401ac63b006947be057851b0c6a199c8f753378786128a8f7c0af265a25fc05786350e064cdc8fe866f254647ba99bc66d0c6947be05787050e0647bc56b92b48c6b02bc31a933b267a4cdc6ad82ef17254cde37b86ed05de0bc499b533d815e146c0578fff015e18d499d89eb13ae0bbc1788ee5267a4cfe5228494a67b1294836533b8c6a25f299bc4971dc918d605786350e0a4cb2994c2e7218518d6057863526593336176913521d927c600388048c6b02bc28d89f1015e333431a8a451496368c1778495151527c605786f70c6a333425289f12652212c4248a2715aa2bf40358da3227a0b1499b898b12c208e410953379a8626d453e89a493e318d405786f7199a12940578da3227a0b14338806b13e21a14425884915aa289c99b93399a861a844c58b9912914cde4c9896924d737cc4a84c13a4d6001c609533595fa25dc4b789710b962efa999c2f30dd54cc67898454a65f0bd45bb4ccd815e3334996c51b263a125c7ff932b8c1e2a2c28d9325828604fc5cb84a2999b02bc28d8ccca49b49344254ccd815e1bdc3818ccd2652212c56a9324a6531c0c993c06b06b5333633880af0dee1c0c8f7884b15aa3332992c97f26474a8c9334ccd92fe3ffc7c68977199a25b28f7c06b23dd4c860b68564a63f09d41a0531d8a361ba298dc007000a223298cc0a5002d1f063e08bdca62f0a3c3665315928e11bc4815313927a092c4835311817a25c2987c98d048a252a0e6ce3700da38ac28c851d102102be05781cd0b654c364e7846f12354c266ab89caa60f100431552cb915e4b2a3fdc6a517d5132601787fb09914bfe1198214a5f71754940c4bf1a8149865538bea9b0721445278d82a33f091448148399362355c4da47a3854e0b643d141cd907219a40e689a7015e276c4f691ff18b226da5adc7110d9a0d0c0b48abe9073073405791ff16b626dc94089a713b627bc6a989ed107227425adc9ef13b627b46a98b5b134d467633889b69e5b0d4c4d34aad8ae62ab409645b98d4a08bc2dc4d459b52208269fc2a3224235b43e24c03800e3cb25a5d12105b20cfa2dcd25900732bf401c41e7951202045a5884a836b09a40bb81b4839b073433481e70d4a277c8ff85b903ce25f40579261039a079c6018d451366268c4e6845f1806275c1a986a523fe127c24d8b9d233e0b1469f8c7d0e220a9c0fc91ec9a7f440c69f4d45839a29140f3870f25fa2afc36682af2339300e4d989a313ae47fc26789cd08be3514601897c9a8b0d4c352919e9807136488f8bbc8f4747b414641e7815e07348ff81e709ea1e8c4e9899d1a4221bc57a850725f51e8e33487a30d06141c19247a389ea212c4248aa518061e8c82089ae8f4713d43d14c039a42267a0f3c1cd015e47fc0f3899d180619a46a252fb938e11ac3414d45a1f626b2601cf8113a5079e0f3897903ce02bc0e692ff23fe4bec9838c031f023512983cf810d061a1422e8465245619ac71b91aaa5f725bc0f3c1cd23fe079c4cf866925f51e8e3d1884883cf073405792ff23fe19a40f3870f25fa2afc366911f083e157c22e881ea5ff47fc26784d5064a1a0c4288a4f25fe274c8d18584a5ff3e0497f4d218d4a348297fc99f25f731644d75287a23e1b325abc06900ca14fa0e6c0af23fe07345ab89d725f627aa693c105178d2d5e8e381cd015e47fc6939281250e468c4ce8b57138d4a1e8ff91c725024bfc943899f1392172c41c5287a3fe471c940928725ff269490589cf16af1b542358b569a4f471c8ff92ff2346267469389aca5ff47fc8e3930725fe267c4d785cb16b711945ad8bbea60f26944da920b1a4f119469352ff9a4221bc4368af50d060c9428385ff24914a06265850719db11cc6769044a3a707e4134871b05660cea0e6c0af039a275c94089eaa33b0b0c42750bb897e175c6a0463d89fa13fc979863d1cf721846baca2914f918f634f8c53146d073627a80af23fe073431e89d3133a3e04341868508d611c44e38d75122518f60e684f523fe18f44f089a51f021a0c342846b08e2273c48d8d758996474c3388e3913e118f60e6901923fe1a1431e86829a8b1a0c338845d089247bc24f86451d3e05948db463d89ea19c46d488211ad2267c4a5846b08e209144e48915233a26320e6c0af23fe07344e9899d260e26b20e6c4f524c247fc0e685c30c7618fc31e8d7520321a0c22e83250abe35b40e58d45261135d64d289b525fe11945ad4d4589ea4064341868508ba0c94915855f260240a425289f121763514916828510da0b1436d41cd815e13d493091ff039a35d473d901912fd39ee3418685064a48ac73d902913e242ec916930b930611944c24d7589ea35d44289019149e489a6bad1ff1aea1a0a0e6c1f5039a25fc984d1ff20324834341530788ca207a0e6c1cd0ce5220e39e87e30042220a0e6c2a903994c1602b83a4a607) (ReplayFast.packedGroup 6 0xfc01e85ec9a932e7c7558d491dcd302e3d08c0aa6ff090c9bf53cd85263bb2290c52127970bc437653c9845a302a9e3c9290482302c4ad4ec79d8e1aea9e2c159245d4f0e3c9939a9b3b36742c2487b8d3e0b24116887aa6d31a7c9b453c1954a3482535c4a5093617fc1ca8a6aa77f345c35950b982ea046485c53bd81e24eee24f93b98e860a2a946d28d12d120e641c89b6a7574a2c4c54d5b8e0a4ee424b8d5b269e4eaa9dcc7050dda125c9a753ad85e64eb2857d0af18614ede1318c1aa76b16c49be455b84ee156c00653b38ca62cde59b864ca7632c9435853af85ca4eb637e93ab8c1e1baa9d4c42d04094e9e2f9905ea74b00140038842a747020c25e843aa743020c21d4a8185262a02753c06b1d4d4906035924083cf11940f346c98e261b2290dc51d243532960328ca491ff0bcc47f4af988e22be29cfc14700e54bc635292f0a01301ac8044acf80d62b3a249c42509254e761558c8ca737090c5034f558462281a0d6c67f0359385e70b8f54a04b1a7c8125195848646528ddc06b23753a9e2388ea6959b19f45664f0980d63c222adc71b0ab516e633f85b89b6701ac6d94f6d80d63db244ec22d11391e8e0f687a2a43f01ac90f520fa38e483a364c66b0d914e660358fa69a7f1c6c69f48ef80ce23ba0d5c241035546ce03591b2815b0ddc05652d98d424b629a0c2d90509475e03591d6a39b01ac8e64a5580d6295243fc00710fd3d060358f408d9701ac36551af80d646ba344c67f0d1133de4798cf6998f148c6634c1780d6305a0d8c06b03612e860358ba099fb01ac67e522d80d648b201dc46700754bfe2388a88959f1a9c56744938d46124a69dc4631a7543ee03590faa1c3146c870509f8e36427a883c2ed220d283e0358a0e9cd301ac73442fb80d60bea62cc06b18b1424603590909eb701ac7ad4fa580d63e92647c06b191d33be0358cee995f01ac6574c5580d631520e6c25903994a3e03592fe9a4319ec69052318a2e4d020dac1f3036917862f09230a51311cc9474eb780d63ada32bc25d0cad390623d8e40963b144458e482380d6208a743c06b1d0d34960c48d249c5b01ac7164c6b80d631aa626c06b18991a1e03586868d0701ac341468580d61a1237fc5070dfd0ebe1d7928893ef07fc4fb49218a2224829cbc3af07354e5636791c88063072c018431b80ca019c18d45fb8bf628329c9c6f714b61ba47eb860f01f50c5e0f18316a723274c4d7938f9392277482f899ea71b006400b8224a7170f142f5538992ee25d44bd896f20bf171482f5373a3c24dcc4e453878caa365421040958cbe198404a538582b21f029c1ccf503794e06240937ca6ff02045ef5369859208b49b4537d84f61a729bdc3670de51bfe23c84550fae1bfc78948bd86a622f29b0c719090209e434e4095a6c20252995c4790d39156e0fc81bf221606041a181c90ab502564bf897712ea25c404a8f2b20ba25ba992c7991291025604a8a258dfa1bb424b932b144940ce9928a8a81eb00140038e95206600fc1e180f5093d4c264e789c713924c244e84095812a46e241cc83913594da632e8e98812b02544ba4a8184860204368cbdf1d31025633280950da22a0422a8453093e126c03b834911ad2a0623e937b127904468318982812b199404a827704f24da204ac6d106b61c5c24f849b26be2e7422d80b11e4200fc01e874105be3aac1fb83eb0bde192a03ac07502220252368c6d10d1e4102368ca8100a219949be835b0d3a1294115897f12da472436892b4a6fb014423e897526f725c44bf91f712d94de64c1890926df02046ae4a8180a20d6c9b7827704c209e434b897908a60dac4b88923120e2a044aa536f8d3a16ac0fc866526dd4dde3cc893ca6eb0d4c9b55373938e26ac4e88947125a16e44af45ab8b564dcc27945ab87a216aa9b9c11f02360d0a2d5c3c90ca90d6e1ad865f0b554dc62e28948a6df11f49b44a3b947635729b6c34900354da69b48976a6d7317c21c5369927a25c4491896f190a241a2d5c5ab12f1227644e8df28b570d6c33085aaa6cf4d9c6ab85f3136e35444d3536793d226c44d092651aa137be6f79223257e0d7c6ab90eaa6bf127c24d8b9d244137be8ec922306be35049af886313aa26746f789c6a6cb279c2fc89eea59327542fc89da9503020454047d18fa2160a34cc3bf084516ae4bf86990b564b2234cc35b0b56410434c9350a6bf488c6ab883913424cb682e89caa1cf439c35852c9a59226024f8c00513e14b26964897aa0834d7c22a4eb98cf6117c31e904114fa3ae4405886d145214e436c8d7d190a04a462545ab86b6198c9b2835b0b564cb44e989c9135e267c83089e0a65b25fc1ad85ab12ee25bc4b8932d06a649fa996d32d13014d969b0835aa6c721846f2536188f22c049afc453173a437a9aed1a712a54d6e2ff89a6a6b3468c4ed532d86b61bf4996535794da25da0e3c1c1038e0cfa9a8c6e926a21bb29aaca5b1dc94d4e117894ea6a3438c65150df8936437c251435b86b625f29a7c2e505ce3b922d9c985127e281c484435b86b6199c2d9534d99461bb29a5c5f31b610d9e02d8366a693016c00483a301ea128a961c11300853e361dc92c286b725fc2d9866f23fa0d6c01a80af1f1a24f49a490e319463c8a7c6c6e90de61c1c7c6934980d625e44bd896f12da))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc98c40018cc2014432f8001012a147428c8111060639fc20d897912fe2604459897511a225c4951896f12463ae44bb441b8e2e09dc00681f90b6211f49d980252705063e0f882df27ad03769d2931b21ca394c7478c8513e1000632f841b01ba044400084f50a3214742be86650cc23af40c78847187e0b640f881db23c217c4142828f0f81211e42380f3000a0b6414647c1a38e47cc3e086d4908f211c97888b68afb471c8f0922325d621bc4398c5d101e477c2be92f1135d215e01c8820908723a451b40018cbe03749af89ff0222210c16d82d91516000400b8c6f06e629d2000c0f3000241d2421c66108360374332865f1d7a044473f871726be478459983ff051a005c075922109e60dac1b983d10792001c0f886510be24d041478843135e3bd46a285829087210c4e988bd133d210e8e391e123e62d145cb484187a217b200bc01b002e116a418cb2f08fa22343fa8843100a20c4642884088371994088865f0cc2106c28c851d04ee37bc00681f90b6211f401281bd037e2044885828488371984088865f04ee037420d935e8e5f002c42b872f108522ee4a889691eaa246a31ec9d91a62279a20dcdef0e2e07e42d885aa87ff016c02c80f100a60da41e1834681bb199408882d70cbe098459080b1044238ac33080dd0a3222ec95840dd8c7a044416b865f0cc209847158b210162037411091c7051a21746f791f30e2e47d41a0833d03e20a3c8908b9f172e0e7c20d8861145231741ff89af13a629f44cf43ff950a113c5f483fe950b280422948bb839e0a3442e83410e2e37ba31ec11104c22c8405882d7115e08845428d79173e4a641d183730946126c075865f09e60f241e883ff09da1c5c0fc85b10ca90446088809509ea197c5dc866100a222ec991863c9177480c42d8aa5117518f690191e10c7a27ba5dcc65f00a2044404a851d0a3225fc51d896d12ea47dc4b84a3b8156099c9ec8e2a907707bc0c181bc8f832d1c5cb41ab89761f02088c1110cbe014433286611476478475e91c726e647cc5dc883b08fa06aa51dc65f0cc2199408893db01ba471c8f99147147626128a3c6650cc2197c06e805105262e5c4308a291e32451c5d889c6a28f501c8a34f1980a23c64486514789761e649ee50578caa192c0e981fa835704440d5866120ad06ae8f093fd059206ac4a5935d20ca34da0d5c799122a06ac480505793062424492898b190a24fa75ec9b513b226941a991469ba34e3c6904c6581623aaa088c6610cbe47cc3328110972f1ad46f285cb21d529d691084a2862f07bc0de411182224784330865f238e0c5c23e8051107626144d6895b136a0a4c60282c9045a29ae56a8acc907718f441d887b147726244c19061131521ee14982c9045a2b3456a8b030e724ea435a483b92c2257c4ac8ddb20b918f64c9896924160b241168c64862f4784a01831727ea26ba18bd1e128060c5c4c2890d12b626d44a193f705264e1218bd1e12806501c8e38e7f0326188418b84a509764d7c2ff899309ea29d436a4317a38e478431e831710da2b543e0d0f12802262a31ec91b12a227644c98969134a482c04082c914761b5a18bc69f062e23544ab8983131624fc65693790c7a1fac59a883a862f1f0443d92f30f32232418b893a90f7240c46089051f0a3af443d47c1a64a244a088d26b0cbe014408889af139226348f1891482232e5c04d865f150a014493586610cf6044446e89ab130a26b46e8890d132e26d4a0381590b964924121829314d63b1c3b288210f82415c2058bf720c73c7c2c54111972e026c32f8665150a49ac33081111222266c23390628223501c0884b97950a099460c845b172e088c25182eb102203cc8a64a8584ca35e4542921aa7eb263448a894b23c71e644f05063935626244e389cf1336251c5359062950b09946bc93f482232a144c9898b09760442542d1c723c612ec9ee8a850f32418c4a454019a823e149ffc5cb12912a1625d8a8512814f7648590631225478e48d895123c634ea935c26527b929d6439880f10da2b5443793ff059229d493594010a7129d648689b512860a4c53a526b8f4249aaa03d407132e118c485540788be11b4486540588a611545ce93e2a80726ac4728989139e257c488894705922a02935c4bb24d550060ac89031f0a246a9ffc96912b64ff6482879912754fee4b48b99127510a62148204a7f3281c49e53f7930a243411b895aa7cb271c4e58fc913354f0e4c293eb128506ee5cf81ba8afb47848e3857d244e12ec9f24e5f8946397c24f538fa78621ba73fc65f0cc237be41c920f1cfe37bc932938ea45f48bc22d53efa7de256a9fac5190a3a11345cf8c18a7372c0c9cd4d7985d235e2630cc610b154fce1168235123d4fc6361828aa7df25844b1895f12ca4e9c4ac53eda6e225329f5c22d04294fa60bc857e96232c4469d538585924e129f3c45308aa33a41f984a2a7cb31a4518899ea7c72cc4251487f85d20bac43f53e188a62e7424d53df83a606f29eec47d1cf238ac174921aa7b702ac1338feea7b3204411253d786820cec0b9c11902e5319663286d6a7ab2c0c7aa431785921a7c5778cad16864b14506804b10ce28d43c7873702ae0a5418b53d393a6262c49789d903be1a842f98d8c9cff27544e989c71cfe27629e8d2651a6d20e641c89aea79f) (ReplayFast.packedGroup 6 0x45444995385a1be0e9472f803f1e414e0e0ab831497c32f844a0537b8de604fc72f84a306921652454c0590de604fc72f84a3069222a29bcc61126f52f861498be0a6e70bcc89140fb81f61bb2982ce9518de4c129b6c2f30de54d9e14988b6996327746588930a6bf08b41498ca725b12f865f086baa6b70014003800aa32f02948cb90de837706ec67a93de95ef085457b8c44a693170c156451f8a3e2c5299bc4111be9351e2d28d46a64b3c6404a84a2a5e7061c13292eb9a3a35fa972c095069207f296dc4a3093604549a446e588361b94737c0f11aab0bc414646e58836000437285a50dfa22e424b8d478c0e4442372c41b0a361b946aa8e6f000216843728d550002106c9658d47000e300c475931b13e24e9400585f120bd351e20d80010c22015c5a68d471c893556000841b259603cc5228005094618441cf8d471aa94b2e17790309cdf106c0008019106240cc8188006906318441ba85948dcb1bfc20d468d8f424faa24cca390e85106e20d851d0dc9106e73780010932169438b86e51e3207f4346866108360ddc8198665166620c2346cf190d1a182c0f88b751b8a4ac62a68b4a996b1a7c65a86d489331b9428e8498a3bf104487344998cbe00048ef85a10bce00cc73786e509324b9428c83c105b22cca24cc009169a001c8ad82d9069612641d08346a3bf00043728f1920662ccc96d50b993260b244b44e6f80021b94737851d0b4a3c6481990b91666006285cc5a51e32002496d4f1987f20ff42ca4e6f8cbe4ac400092cb0b421b942f380330a3a00042d480270cca477c37283c11cde112c8ad845101e601e434a90b90516047406d80989cdf00048ef86e51cde2ccc02a834b09320a32737cf191cdd4b6e8ad81fca5af1ad42e891e4a597477c000887f259601648198b3322b54b2e00091df0dca14741e052b18a0e1b92346c50d0d1a4a360028018a3ef074c0e78596a3bf1464372c6e50002477c8fb85a50e2a182420e80950ca6192c0e28d6d09354a2e4ea891700762682935c3790fad47de00091df0cbe47dc2d085e700662d3497280f30d264f9a8fbc6e50002477c04a84a301e6457a8efc6e500022c6c8afd15b0fad400e8018942a14717d44d04cd79cb6276a58dc0f319ae2912372c001163616943728609012a1654251837521451b9658d865f0dca00042d2903305b6457a6aac4f3023e41d258dcb1b00ba1b9400091df05ae35541fb809507e622a26aacb1b0002197c24d84a313fe03ac079804300ae35541ae83750695477e58d865f0cca19846aa80f32772291266bd33719ad47464ab89691ede4fea58dc6e500022c6c16d82d907812c6e00086e51e32474407880f310222c6a8e8c6650cbe4eea8afc665277940ce0fe881110d2165a78cc1d90c35372e35285c11b9634da737c1d50b391b9600086e50b4a2d4c7378717166600042d280191d7a0ffc00381f10c164eca737c65f166600042d280191d7a39bc1a483690946182c075859709e6073c1e883c90c9d006600c801b0b353af624d849f01e24db40fe4e6f8cbe00042d2859b0b2a33d407886650e860a226aac00125ca39145a6c37514211b96000865f166619847228b4d25ca456c1a583c30dc930660038016969b29145a68b45002d2d36522915b08a61a4c43f4b4580ba016c637849a914f26dc4d38953123a00ec4ed487f8b3616540eb861a8fa316a40c2859a8f7f457c45346b79cde27420fec59b19ea165204ac3f707e61652009c59707f6166a000c0010dfe000400985070129004e000850708f21f5c00987190a0e11540fe93e1099a448414282d705b25014545816f0afb0fb42b341fd81e2050c14640138002141c3eb836b08f2198433280510cbe4f842528013280a2d149118ebd238e35548e881fd052640cc4c241fd9aaa1ad435b88610f42477a009c0010a0e1f5c5ce84a301e211e49f084d1094a0dac33080510cbe39e40b881fd0e2a159c8e38401083a2a2c60c82e9050a0a3c2be8013130a26dc78c87be80271adc4d3899513b6004c49c46b78d6a21845148c5d0fa229f44cf925f0d6d1f464e993590d6f19ec2c1457d963226944f089ef136a482c49b891b003e119c3e841fd8002141c23c86610cbe20e42be81fd10fd15f632f85070fae2e7425180f108f24f84252836b0cc20a1414791c723b22d3435b886123ee34542be51f784ca30641b992ca983347dc60c525fa6b6267a60cceab1831488e38a85b1270147de1328d78969b2c648fb4b45a3b2471c41c91e1117a47dc5a289e326ce276a5a2d1e1169a2d128fbc9ef241626944f08d5113b133de67b891aa3eb0aa41454a25944a47d25a2cb4510da2b546a092451732497a8fad28b1319478e96d894a8ab71c542d8855b270200928efc985278e250a8a3c69f0db22d1c6f25033931a249449f85b912ad3ae696b8dda89df1a7c2774e7f83f6070c1424def839206026dec0551ada0b0a6a2c5c71b7930661328c191022088a698c025037d0a0634f828099ef245448b8d5712252d3696f92e105922d325c7c5d1171d2ee69d5898c969b355c4c54b45a4ca1b5a542d035062928969328b4c917b25ac9468962916f08b4105484785d60a322bed1d927a62752000c0010a360254512851b19ee1f04347931d0dda0bbc17688690afa40ca3e0cf29149515f61fb8a748223)) (q (ReplayFast.packedGroup 6 0x368a190d0ef05de016402e851b1b461bb467a872706420bbc00b90ef2582368c2f8851b142a18f44d889e712ca118444c866f129a08cc6ec8df8913327549dc86828c7b2854877851b05de005c96086ed0e4e368c0e980590be24b2c90f863d002e368c2f8921f11322144527884b15aa2ccc0358f9d192246b41b5866f1532114c059827501920ce414792708c7b22644288d0308c2476431284110c7a0fd4561521f92b602f47d48928942b4b04177851b21de005c96589ab11ca28544e789cb12be298c3768fa90e4e0c0c90f866f128e08cc4fd884b10a22b546818cab18a633242618dcca43f273c4e392491096487a960c2ef0a3643bc00b92cb139227849608da30c1e27747ad899ea1df0bbc28d8a23166643ba161ca39058505e60bc8042a77b0a4c43e4a598c1e2962877c2b1055e43bc02a53bb801216749a6c3491d294cfe37290c2a67b16840fe4db3800a18846d953399a92430a8c8c89912f1306e8c88202858308ac60d8e0a82330cec1a091210566072c08c82c0a05f0914817505d939a268c4f593ab20b94c764bb930598b225ba79ccf39181d49de93b89b0a543005c4b85289941e25da93bca0f135948be66989c6a40f26845df89d4a3bf3fdc4d8518fa7ca26aa8aad11f0509443e0fb864ca167030c4604baf975e128a763c1591d8d076e0c481da9fbf1a841054fc78d423f7a7bdc21712c13bbe42886849d7b27dc4f9894e9ae328748598902975f0fcc5d74ced9e5204fc3794a6994d229b2545c6a105f5110e4a68df712a1005e28d80170886132c67647c188fe3bba3ced10d092b2b5c96c44438a36005c3318443134627344ef866913d61a8424a8d5b13ca10442f985c71ae220d43a68cf9072a126c25290e6892b198c221897d0cc6110c33489eb002e146c3e08495094a19b483689d6892b005c24d849f148a4f845ce80f108ee116c598915522790e161b58385245d110e338849509aa129428d801708861e74820845d12fe4cf437887050dda125c1738a8a97d32bd4341482b83e620aa3cec443092a443c16e90668887125428d80170f3a110c820479d892a1354252851b002e1f043ce8be913e619b499c8c9990c230ae57a868497d3146c24a801709aa1f043ce89cf134a264c4a8846b048a2fa23cec2ed0f392fa63438849144e2144527896912a2264c0358be9058a37ca5f4c01713c22fa46d147c18cc61c9c6a787c10dda0bb4651886924aa0fdc22d847727c505de0fa8177037d304e2008c2a9587476464c86828f3b084489e828d0c1e18340788d48892b146c00b849b093e2e743ce845b00ee04f424a8eaa8f3b005c28d849b173a0e5424f866300ba01643ce86f105ca19a49f0845b08ee368c376845d166217c467a83210cda4fd2190c321199d1e7600b851b09362e7424f879d0c1e4f8422d84771b460bcc598479d80ba146c00b86630cd21c9c9a686e889af2a441c942f785e64eda00bc66d0a36005c3038da305ee0164a0085a71ef50bde26b80170c0e0bdc269931d0e0a1e74515c51b00ba0de49bc916f26091e766d188110a3616741bb93850886115217bc0170cd2135c8fe8607263a1c146d182c505ee146c331849b093e3b2c09f91b7240e11242d386711006117423b918f12fa1a0c425885527ba1cdc4bf86af12ea25b43ce890689af005c303931d0e0a368c16286630cd2146c96593bb149623ac1bc845b08a6026c23b8c971662127c51584a5277a47d42d393d3239a01ac425884915aa289c9eb93d9132625449f58968868f27644a89151126d03d60778e5e802f0d1c07a84d523fa198c17b91d9002e184c28d861109ae134c60984a50be2477c1b4c3771cbe03bc00d40f5802e184c30883470a36127c07a8fc7027a456c563401785ee005c1b4858d86f216521b4c51b280240cc6d1434785ee005c28d866325960da42c6861116363af426984d5068e18445a68a730f7d163628d92cb0cc6292c6a7911109aa4cfa17bc51b24ee2b0c944807722b5005e28d8663002e129426a91d905ee47f495085f10b1a477e8708453072a11748ef52a189aa47f4331851b26ae12946d1931d0e4e0b9c475837908a611749fe933d27ed0bde331801709aa146c9ab84d31a9e18442c6845b068e3aaa00bc6630b76146c24d849f1d96005c9f382f70c22163495080f485ef146c24f8da305ee04fc17191b711d611241bc84771662116a00bc51b093e126c9658a4501e231bc00b526fa25a1a1a8c7c97d24de382c8c7540180b64dea9fec9e513ae347c4f552078936025424f813f2065477e9038683134627344f291df13d54fee4f389371862264a7bdc05b027e0bd472f84a306923dea9fbc9e7141e27629abc61320621ba417287269fcf47f43a6935713ce40744ec42f7893e126c379813f05ee061c7f388eaa7eb47648fe92070d0625f29f3c6630c2640c437482e50cd21c9a9efcad70d054cf699e8682912717144498682a7bb2b544bf8a1712d94f666a191e4a7af31c4938c96910fa25425a6cb4d000d0d1e29082f101e20d1a418c5c71e810d1e1a3872686d34b2c9388ecb10620da29e9c9d713d64eac68b8d42a77b015c07984a307d60fcc2cc818b03ea193c0e59074a7774b2c108913d05da18445178d489893058c62453b9a492212a9d5c9d70b9627aa9d4c1851e754e3e4f289d5129a) (ReplayFast.packedGroup 6 0x351c2f88b44834f00d400b80010196146c37686f30dfa17c43088b448167197c01ac0b312fa005c05989b3139a032c28d803505da44f437685f1034e27ac25d8a730c1a18441fd89e50e4e277c54c8f9d0156218448c87eb18ba333c150894f179a19642c241a785da1bb489e81a707ee1af20d3d13d1dca487c0d0d02d034d00d61b4856b0166273400b89b3035e27ac25d89670196146c35083ff1ab626441ad860d1b460b143379115227e27dc5cc88670e6e0c4c0ee80351532126404d90d5154500d60d083f307da00d4251864f01d617721ffc1af0166146c00b8d4f07fe18447f943ff8a36353c06583ff0c310da60598017136606bc82e89d686b702cc96041af81662734065851b06b6199c0d7435b8dee46b20d7c9d7002e26cc4f2835b15320da40d78ee5013648cc4c88967002e26cc7938ac3058a24645988237093e129451c91f5129e34ec3b28763155e289c5e6865904290da61788a5c86b7279400b89b3034206be52c89de83430de41bb8ee502eb03c472f40b38196146c1b480b3088e438c361855d02ea06842c390e08343146c8718da305c6224c1ad805b0196005c1f9837307da3a5424d84a321be27fc53080e90bba193c2bf81fb035e06741124175888e146c1b490e31b461b0c17180b3112605d454c80ab1d7505d68718da305c6224c02d801707e63aec74a849b0946437c4ff90f5236e03a4339817500da096410780d30342407a449c05b06f228ac1cf90e08d87111c059851b06d2438c37483670e0a005c7114447802e0da428d8447227a0fec3614447802e02cc1b4851b088e0b746d18b3307ee126c25180eb09e60f349a344478a36111c467845308ba2a6404d80b306d2224c6d186ed0c1a1c9a449c017058a19bc40189f30d0e212c4248ad5144e4a3c4b486a123a112662cf8594888f02cc1b4851b002e2914467845308ba126416e84471b45126628d88cf002e02cc722836914221262223c5f10c1a111c44948cf81660da41fd8373119e368a522c0170166146c722836900b6032c7938b4d119f0b7424cc51b002e015c52289ff119e126483a40b38cce02ca2c3d1991c8d0d9e87183671b450e264c6899f1c6a24c2059c01706d2146c52d80b30712161c9a886bd07e61b0e54c8e6b08a51af635e849a8b0f146c1c4836905da44f437683f709361b0c667438981660da428d8a5b00b6032c2c390e326a20e246d145878a3648cc1b48a5b0166005c19293ef0d06212c428884915fa2d545278a27112643bc16285871532026c947866b19fd161e00b851b14b6463c035836b0b0e3062877c3690a36296c0598017064a1a0c4288a4f00d6368c2f885852721224e4d789b10be6224a059c3691e4e0de43088a990cee146c1b483791532147c37d805b01964de456180b316624fc45225041a786256a561c3791532016c0528ac29eb70d342204ebb802e120c8204c1993ba3aec4e941bb837625ea1b4c51b01962c6c00b8c190a36032c58d92a11b460da453990ef0be20dac4bc8cf180d633c21b4c51b002e032c58d8c190a36032c1b48b1a9c4725d44bd897f25463d6c4b74447a3b2111c4f389cb1c462752223d1d90d06212c4288afd15aa340c8c786251f3a111a950c143027e2ebc54c4e6f953203be077915a98332b1c22980a909052c6e0028c1894e7032c28d8b1b1cde30621ffc51b01962c6c9dc8da3254229cc07883ff093d4ee61788c1894bb03c452e86ec94e73aac5398a98a6af47649ef86b0a6ab2594119894c9b67001c6d953298c0e1c1437452c1819639bc77252a18de61bb43038726a4e301ac7dd52338df63eba90fd13d05da3f5c30c51ad8a424d528c8ca31129543763768b1505ba4ca279dc1871e75418642586829ea308e44aa4cff92823d441a9894897fb21245138df2968b00141614ac380ae005c5a292331699297624f86c30511284e4d1835313ad224e4d98ff7112626b2427c9ab1426271a161d31b1806001c9d289f120be002a065c0cb0a36005c00080590c261b9481881d527761ba402e93850d1e1152065c51b002e032c161884f05ca356c8188ff2909f032c161851b109e0bbc4be484f8dda1bcc30787268587032c4be80cb0a360bbc02e8b1b109e29741614a59a74e268a323c985245a256a190c64712e1032e87786830642032c00b851b14b21bc4307936d1b460b1456190ef12e20d6c0e88853101e2124513884b15aa47f4035897511a225fc951896d12aa425435882390b86173c327874708021d8429f815102b2027c10c4ac3802e0c840658a590c1e368c0ea90cb12e225d44bf896f20c225da52cc0170642032c28d935712e225d44bf897b23222b5c7ce40cb8a36296406541bb92e225d44bb8cff12dd032e87786830a360c84065936d0be22b0c0358851149e16144bc40cb864225ec28d832121de2b0c9a886fb2542032c86e8c0d0d0e08e44c640cb86422b0c28d93510df6032c035897912da255411c8bfc8197214452793510df60b1437985f106b601ac02c805d12f225546488fa906d6248c54c845319d202cc06580cd037543be00b832497fb21444248a4f144e324410a836b17f92b0e190805900ba146c00b90310c2607549dd938508aa1174333897b12e21a0c4258afd231e31ac4258afd0c7928564c18fc9131518f64b78fc912ed0c8617783210c1e))) (q (q (ReplayFast.packedGroup 6 0x26dc25d89ee964b3aec76089c287eb260c4a084270a52242c62080170dea26644d283f51e921a8c5928b98966f39ac8fb860b166d43d6228814503f943be78c81fd028a115a620c9a71282260c213890b12de106c4cc8425094e13e462050e380fe10ea57fc35308c6104457f8fc8a1b343642cd50e1949e4af285fc24b040900664fc8377030e168c85f8018a10b17e49308c0c82e3046c0b85075873218042e0505d95b21a12816c8e1002e23f2803c96b002e25727f9cd1526c53fae8ae93b3084201040fd4fe793de13e44e14fd5884a25fc37289c296b32a945ac4f9d858a0a147b4d28313013d664bb8c0512fd376e6ed89689aa7354c4f74f2d9376172c4e14ec59eba10f475dc9a506a6276274ac41f20ad3a4e4ae82c9130d39be4c984b1130939ae8fb8b749cbf1264304933c9c9f144c7f54e479eba234e46980c49c8b14442af404983060122711c0ff05312f164ca8953178a27ba701d2830dad36f623a8b2e9b47251c4c4895f05924faa6adccd313d1353e4ed82a91ed1351e46789c49a5b197c4f74cff8102119c21e4ce592d6478410b4ca59026207451387870f36085c0cb80b9040d30666e489c3139e129c4da4b6da80e266c2338910968b38dc11282230a26143c4084b3384663db2368c2930da12c7e2d492f2958702541d24aa3963e27e417088689543148c2294a999d2627920dac1b5008502be00b80ae94e706140f681bc94bb0acc762804294b70fc41fe856694b307fc0284a45884e2db2517c5f313c528ae21289c494471fb45578b5510160e4c652853e942311540548b1a916f22dc467c41b130122de1388953136e09944b5827b123a020413b8995138a197c4f790d1052612c445b43138526077c803831291530a4c16487311d31224e149830303fe2a5c95b86ff802e25ca371c2c919ca48b2361c23f0d0d18d609482128a4311ac4d0451f97d221ba28dc5c50d95142e1928686892f21bc11c8af51bf10d6e3529284855326dc79689da806b284c4d94017802e1bfc01a4237846e2462030c1c503960cfa00bc2a900c2005c1ad849713c90d9e7dd8f6086b70184154851f00b600d428586211c061ba49a8925507ee0fec2ae86e28553018400b82a90c6a25f2154c2a9002e00d437c89eb0d421c0c4f2870700c2016c285836701e6146c361836b13be43541ad88211921018600b80611dca224c290897c9127018400b8ee5055203c44be4017806a142c00b88931152438c37448a9802e018401a850b1c064a8458d4899a462430a449c01700c200d428585210aba380c3748b1b10d249541fb86e3953211ec9f1455d85da1bb200bc0350e0e157403086e312da0aa401a87070e06142c4498ced16360d9c814897b002e25c4350890712f231341ad884a91270aa401a87070a16224c58d813d1cdd1b8e01a850b00c20aa40788b1b01e618d48a6851a8c6b00d428586348d870de479382ed0a351af649282531211161e2ea8f588abb018401a850b0aba380c37492a1163621a41fb925521c62a64251847b05da2cc22aec061006a142c38187070df2161c1548ced16ee25fc01a850b19da03cc2ae863585da44f41fb83fb1faa41122aec55d06d6146a2c3c0350df225fc01a86f900c2161c15480f101e62ddc1bc851a8b0f00d437c850b05da44f43088a2f16ed154e0358df280c300d4285806106d3380c0ec86e886b7171c01a850b15aa1d3465590ff19f1032e30986e880c301844be80350df201844f5870313ca171c3838991002e26cc17783690196368c4308863205217c43c98d031232288c618828f126a452c776894e855300d4285849f175e154c22940cb80c200d438189e50df227ac02c850b05de4b2c59990d513be146c1b582a880c300d437c87070e06016428580cb05e64db481885f103ae42fc03080551d2a4d341ca897b12fe00d4285845323fa42144258ad50e9a3f9c337934523c5018606582f3006a142c9b681d70be240c481480170df21c0c6678061051e08ac2c3835b1362245c23488990cde3e944a6435b806a1c0c37c80cb0a160bcc818936d199e0a3c0eb80610456161c81480170d42171c915835a8b0f00d48148017136a279c48d89e113f6212c57e89a51f9227643378fa512a1032e01a86f90e0e1c0c065897f0b0e25ec8fe806b0b8e25e431a882110963244842836b24a518d601a8ad50c6a4cec1ca84a52089161e4bf805900ba00d42858017015a4e14580845d08f625c4937884b12f62bf48fe85c727ba24f4337863c819700d438187070a164b2c02c82ef1666146c1b58da30be2032c4c789dd12ca01ac2c18aa12459032e01a87030e0e1be428592cb00b20bbc599851b06d6157403580cb055332444108ad506d1032e01a87030e0e1be428592cb00b20bbc599851b06d615744b180cb14460aa46de40cb931a252c06591e28abb01ac4b489e11326279c696922c8a3700d42858a992686114a223c86125b10ffe35091f886b70d6c0d843699bee0d6e1478a22834f058c98f40b38c1e4cca01ac0350cc202ca065ce4f10c102ce0598017006a1b949518017006a000428d80cb034e181c05991d90be21b948fe9389035f26d44d891df21cd069e37982f500b6005c00088a926f5032e00b80350dca000406581a7035e1c04371889311d506be01a80170002032c28d8b150dd2) (ReplayFast.packedGroup 6 0x6e06e8ee5233220145bb868310962bf43678bb113e206b447d8007000a006c3df859f07812a0e26189218b9e3502435c2070406041c7e24805900a005487280dd1dca46643358e8f156638b2402c005000e06b447d80dd1dca01ac8cc801b173e17c42cc85f526b6167c9d2880524ae0d4c7db485f803e0e3a42cc08120951fce59a86051aed1ede6d886d3249506b606e8ee523321a0c4288a4f035a35a48a941ad81ba3b948cc8eab000e001400b88e310b22014155868710962b540d68425111a2b24601866918422dda155c01521ca03747728eab000e2e7c002824f055621aa0d6c0dd1dca01ac00b88e3035a3e4c5bb41ad95fa001c0028859100a0374772801521ca01ac8cc87b70cd219ac4468e8f04921a1c01c885114fa293c3f98d49035a404242cd199000e0014336888d002e238c21280dd1dca1a0c42587f580d642aa397c6831096109493842ab845608f4541885e802b001c002801513e20aac336888c8aa7168c2cd40158fea454c00b88e31d56001c00282ab111a00545bb80dd1dca4664341884b15aa154c6dd8ac91805154e00a85cb16ed124e4258b03048a3d1a155c7f522a6001c002801711c61cbc2588859002b00543358e8e802b03747729199002a21ac24982390d0e212451382ab0aa51cbe3fa9153000e001462d80070e5e005443580dd1dca08e43fa9153002e238c2129199000a1a1c4258aaf087224844028353274924863378e8e8e5f1fd48a9801711c61aa43fa9153002a21ac06e8ee5002e238c155842500d6403a249c7f50e5d0aae3fa9153002e238c00a886b01ba3b948cc8007000a1edc16282ab16ee1a8c341884b155e2b543ba8921111a10942588f73212a1fcc3588439051e35241dd828717820b1c06f8c571e060f84249492181ba3b941558b770fea454c00b801510d6001c002801b1d562b245b08c0311562c6c72984f50c290aae00380051f6e005443580dd1dca1fd48a990c31a9208e416291312332005c155868710aa1cdc429880f10962c0c60188e31caa129c4908309060e14e429f84f517ce3f5c9ad49218fea454c00b801510d6037477290c31a9208e4162919918360aae0028e8f051a03dc1558284911f01ac1228e988feb1fd44248aa501ba3b9403589211a722f749ad888f11f5248600a886b000e00147558b9f058a0b24114885e911f1fd44248aa501ba3b940358007000a006c5cf85a70b3217c469b4015800e001400a866f100a037477291990cd63b445bb401581ba3b9400380051d1e0054119888f10bd0056490801522a6037477291990d0e2ace4248aa500d61a9436a84f51635248600a9153000e001400d8b9f0be217fc2fa88fb26b6169c2cc488f800e0014447929891431a9465642c39cc6312c29c401581ba3b948cc8683274a212c5818aaf002e238c1618c0301ba3b948cc8007000a006c75588a11ca62d8444684a7084a10e41a989f1163613d4647935b03f216b400a48a1858603740038005016a22842418b2e9143005c47182c318062c6c27a8853101e212c56a9199000e0014450866916ee12ac35a88d78a72053c70b48a18d463fd2161c007000a22849ad871b11ae454c49082c291af001c0028dbd11ae11cc44680dd1dca2acc450935b03f201ac8cc868310962c0c00a80af11c61a9c7c34dbd81ba3b9455988fb233213d4582c68327822122063d2ff0102031a559c8a126b6001c002801b173e169c2cd48a1914223ec55986cf0c420f02559c007000a2aca450c007000a2284559d15312421c1c16148a18d4a466406e8ee5211e21245528851149e17e4003800514de0b1494c8db11dcd1fd606e8ee523321a0a00ac007000a00545cf81bd045609a413a8e8f140e394a397d33922a50b0e7d787f281bb001400380dd0016006c6de888d243211f423c93a51ca6300c161872f267a16a44028aff21c91cbe90c82c308f2300c002800701ba002c9d28dbd111a23ec39787f50b5e4e9c402472fa43211e46018007000a36f4446800111c6129c21288a11dce11f4729823b0e5e21643358ab31d1d1cbe003921908f200146de888d01ba2c12161d21908f2001c0028dbd111a037416188fb0cbe1cbc5bb42c3a43211e400280071b7a037400d8b9f267a16642f882c295070b8c11348a1800e00149c6921908fa394c00380051b7a22347558b9f15063a3c04084791806037400593a5082246643db826104ca21ac872815903be007c5b887690ece340c5aa87bd101a303c1c888a11d9a14f45f682911e3d316e6a487f2960b1cbc47d40dda74a001c0028dbd2332001c002888d0cc220141a98e5f0b4a0004471842520b2001c0028661100a397c2d288fb0b624394446835301ba3b9c3db8b0518b5397e0038005111a1984402835301ba3b9c8cc933f11c610948a688fb0cfe197c5bb86a309624daa62dc6651d1d2b0662d8db0911716c456040dd800e00146de8007000a22348d682651d562e7c5418e8f23a2394c04080dd0002001c002888d11c610948cc93a51116457206ec007000a006c72f80dca3a3001c0028267271946b6003800527191b46164822d0da105ae047816b01a9466622e9218a2bb19844f8514d800e4a32217c353085e33f2768d0190d053a9e717869f1afa01ac7688c771d4e315a8a5cad521e10f1e1e383cd0ac943fe11c8df89d83)) (q (ReplayFast.packedGroup 6 0x13d42298455035e0ddc9c24365a54632ca07ac0010b5216ac58f847d001a005c9ec859706ca061407a8e8e8b57197c30d863d00022f4c58f81f90e2e09dc00685a908f22d4c2d58025000a4ecc445851d0b26488424f463d94d200943e88665000218f430d85a9037a1a6c0dc4a75802e106c34b938508a91a6e00081811bde010434d84790a0e2c0453a915e8d3708ac00b841b1ed2197c649898112fe4c8c9c3895515aa1a6c56647d18002199431e861b0b5206143e84a698002199431e861b0b5207bc3e8c001002e106c32f80f516a6456c0298005158e40442ca8c3f21be11e42f8839512ee25fc53493228c7b16a413280251df22e140e081808c3718f430d866500021f4423c8507160229d69358ce88fa3197c8ec8017083625ec4c0897f264621844318a291a06463c62084110c4a37ac7ee900f0f32396231ec61b000216a413b863d0fa234c413b8665000216a40c0803d01320094539902100091f4630d80010b5214641bc926b22de06ba31ec1ed0c3600042d48b1f01e906be00b865f241e0d7c8ec80010836324c1bc80950b2a48842f8849d094a4cec0d78861145218f207ac0f5000a455c78c87d081eb147407a47d1812a29d207ac00900b603d230dc0170002014c2d4915b27b21f442cd81870c3518f631e897aa7bb18f44b8444592c2256c4b2895f088a256257fc9b713d2274448e89a713b62bfc49c53d986ee1652649cc93002e197c8e353d78d4a265264bc6a512a5324e89493c326f6325c64940cb8dda2c5406593d385e2001279cc1df0b8a3ce4669537b8d424dea649d3c30d42324a03bc2ed0aba1bac1fe8f2921da333c14682b100ee03da9e1c6a50d5227129e0c8211b614ee61a993b8a777144437448a9848219f445453b98ba242229d3cdc915bf2b7c5cc53a58076271a9cad407179a10e43df8912a713246c4da938913494e4602d81670a2643da9c6cbb9132505c652d83f102e133de67b891ca713254401d89d8953f148c54f4c9d993a3dca9bdc6a913854de64f389931236273c15589a491571a8c455536d938e17144e553639f922662801c94d200625229adc4a71e9247544898fc912152b4633f8ad0988331044cb535189f2348264bc6f523a1186e40b861b00b6325a9a6d3f9120d4d1e4b98971120e3d2449e4817a036205a88ec399223933fe9ac8584920324041a98cfea68b1554619534389c62aea99fc0c9044d44d62ae826705da088c0a291349f570b247d54f1b9e3626a299ec9bd084a26ba99cc9bb084a26b2990c90d084a243a55ac35315693dd67ba895ca63f129c9ba4f75937626644958945121e2b944d44b9398be3d22100cae1040122367ba8b930166223203cc07900a52e4e5c985171fad4bce37581470dd14bae173833e945728ac4db52c183ae073c32652bd8e022e5284cd0f7007e046c84c52b782de1c6c1a152a180da02ac5d28b4e831f01640c741c987a207242ee85eea53302cc5b2528d83e20b941a04fcf8d462b543ba86b5091e0a3c7e752838c9e0cd432552718b9624ba586d08f161a2ce2930c91f049624047058e05045649847154c3398662bea937c47b0ad1498616b892298670ae461952558d9a0c7436e43e783e20f9a5b2cb65246249523dfc7bf1219436686c8594a4af1c4c36652558a2a001228bc5150a2e0012929c1870b4e4baa6c8c5a7030e166c2cb8d911a91458613191609b2326046128d91045148ce09c81370451366636b84ef10da12c456a89bf1b3226ea915c6e90dd6359c90fc1470009486612e8b2085fb016c02e82fca3eb29047e451e38cb610944dc89bf138600444dd4e23884a117c866880d10161fac56a8775164a35945918f73091e23a471151df934226944ce8d57133d2ad622f8ab4a3ab26846b289d485ff0a2c142813f05fd474658b9199235b0bc41778004a3332c5c376912322bb149400242ab88220aaa8a9c4f919654536426828ca1cb2b7c863509b8cfe47525d6c06b175941be38d9320835b0b9c17281aca0b30ddc811c4530a1e404622b90f508a5403e2fa891c9feb47643654fc588d225c27dbcf1903f93ece91589191366119c4d14f938d6227ba78dc4f913553b9e4cd84f9134d3b964ed89c709f226ea766c2db05093aae16d80049d1f456c2ca934710fd13ae02184eb03e64c0272fc5970026186a729c91d047e25aa6acc1471ab1015e389816721360cf202ac5f513c9014e029805700aa0012722c4b1136d386689082db067d36f64db8939123a2e1c4a94ae5845e2b926d9c279207935de4d984b11381352630586090009316e6bd845a9843097c1119139058a4e54537407180e221ba60dc9eb196a27b2601c7071e352f9e12c8e2a89c33914564851109c202c48114b77a15621b2597c455014b02948ad4b1b90922a94425877520dd2b9e38185110ddd05c60b8855e956710947af49f1840e080c0838e1891f711ac34148eb8a4a148c0d648e384ea2b9a455c4110956439a446c2f5000920162f989b08f7f0d4c48543c1858a38aa1b4c5d11b750aae0ac846d0a7d0a762888368803717144ce40078b8a26b2002c29d13e2001c0028fb30017001c00d9153000a0f04005801711c6037477291991d5636cc45584b11592223214ec01b22a6001400383c100160aac06e8ee523320a721e0c01b22a606b447d860711d5) (q (ReplayFast.packedGroup 6 0x146428e90c281df126c24f80ef18de430c1bc923d08b503be05880ef08b53f86468893d002e22cc4ba846f151228d43c58849154a26044bc8fe11fde430c091870914193fbe00b898111a20f5450684ff1a413f864bb86ab127a005c459897508de2a244258ad510aa1cdc7f082212376064c12e919512d93f8649e818323752cd68f5895512ea224c4b893811f9a12ac4b980171302241c74088b3098212fc338893d11a23f84122868710922bd4552888f146a0b141658a0d166a25e40558e3908ee2f8c90d4fe192aa25d4449897127023f342558973002e26044838e81116601ac4b6825f0d06212455283c10db13f3644989710cda25dc338893d270201ac4ba895511a23f344838fef130222cc8f5902f05f625b44bd907712f245ec49182491c5a4174425884910a60a5c57e8ad5154a203c7f08a350ef241e47408538a0f340d40ad5077a05e01ac606884b1092214c56a92b9154a203c7048c77200313fc81a85389fdf19b44bb8671127a47ac00b88ad205e0bec4b6897b174a097c1719001228608827e6c89312e219b44bb8671127a4e044ba846f20ee2a22449d38112ea255425d84611fde224c8a589791f9a19bc83c89769f9b02d4230893d26263f328a5c89308c2109c34086ab229624f43398a890102168c4258bcf16064a4c85f514b830e19bc12b8ab912ee34742d38c6b1e5625bc610c84b149b0d4c5264893a29612ec21386810d5607fc3398c6b10962b54449896d18424f2e2d18bce9843241c3558c6b109212ec4258ad5112625b49f18981154a02ac9578c20979f2a8c5e7514b88c2418449e866f229625da95dc10708813fbe9c0897512aa248c95d82530492093c483896d18d6212c57a8ad51fdd4aee4ba846127022554343884b279624f456a866f12ee43c44ba4fef927a19bc4bb84610976234418193e3130222cc95d8c3d0bae0a646be84f91fde25ca9e5c97508c21a1c4258b0315aa12ec449896d279610944b98fef140e241a7f7c25f174a02ac1128b4f1fdd4f2e2308687109601ac9e553e384be0b8c71553cba14225cc00b88b30e71480e894801724054e064bf865f0cd2199c4bb897d260a25c29b5c65b00714cb628b86eca64b059c2b2532386f631e2945c47b1c6d48865978452a4030df41c18438a3ab273c20889e69b331a7c6cc51538cfe4da2512c69f144901de00b807696371a9458d4ca5847632921b3c67f06cd2e5e3528b96a20f19ec3f946d18cfa1b42063c469018d1b8e03586e2961b11ac586431384820c4a676c14119d914be108852e967311948a9461b8c3602ba4f9c46b16710b0616089f29b3f03b414640f38a1a367a073c017220d014e073805281db03b402940898112014a046c08d00a5022e0458052812f03cc02940098012025a07bc00901ed46de49b9177134946be17a8810a2df39bc4c341718df205c47d0515f88d202048d7515b8a221c9a8a9c425095e0d3c67e50f98102439286fc9870f32243a45dc8bb136943260d789169dd705b477550b9a17227ba712c35f127532c64a5898d1c4a1aec6c48cb096db501c5b689aa91d723ac9e580dca1833624607503d939e264c0ac891aa04302c48495011982230c44c14f539d82274278cc9ef26ca48046064ef989762f32457c9c91d0e2452215c8af00a503a60748052839f08840e78b64838b196c358842b0ad9046e1e8833d0676046c0e280429d1f01ac5d34bab80d62eaa0d7c65f1d1e23cc0d78663000226fc4d889e7096210944d089cb08be19846b189d4968b02ac5a24e8f8fa23a3c33189b1035e00044df84251342198461689d49d1f279c35190c9002e26fa6f7c4ab22a534c639c81958f021e7c410886d032a3f8c3f988ee99d31a8c620c4250e633d4c7b94433852610ca11ac2350e612c3e35184ab197129a6116873088370b7419e41af8cbe06bc4d089e70cc2198c4ea91d911e64cb44d841af8cca22244b2894d14d206bc499822f0cc2197c4bd8b0f058a198c4f387d112ca24cc117802713aa432413c89a11362106c4df84b11882272c38c816f1abe0cf403d828f041531062128c3f86a6117c9b541af8b52198c0d7936113952c3e23e865f219222244b289e9159a25ec33187d11362106c7c389be94d322244b2894d131e08b487c89e90fa223c434d87319d320a4c39848cf86ee40423e8c06b13ca27a433d867d13ba25943e8888984ce11f44fe8889111722bc8ad488988fa27f41bc8e37028e28ea009d03300263c64444459ba2fe0b842cd8fb71113087c8a747d180d627943328889129a1f444d8865925152226035866113c91f46035866313c91c8e2538353161d06be4d881af137e129c33091d50fd6218433089d50cbe43c44f341af8cc206ba34dc65f13cd18f633180008c3706bc2da45ab9b524f022acc9c90bfe2742222c1570a790d966a48598830337bc0c08041270d0d7e49f82c912a506be33180f580020d7c07a8185218103d600b841b000216a42d5827b01ea0d94002844516a606ba222c5a904f612049c08509012a4c9424d90df236e156406b436586ca16aa1afc5ab00020d7c6a4836588fa02a4444435f81ea16ac13d80010b52005c20d81af0902141c82c8b0124d64e120d7c0170cbe1c8c81e40f58b5600042d480170836197c9b0847d119e003458f91d906be111407a85f106ca) (ReplayFast.packedGroup 6 0x47f456a8bcf10a6203c4248a27154a40bc2128973002e26047f18a83002e2604483843d08c625f44b78b6508ca01ac4688c7712ea141c23d8b01232e114a5e7cf5516c903be2318b65085e24f44be90f110962c0c07789072626281a077c21101de10bc49e91fd08c625f44b78b6508ca25fc1f9902f12da2af623d8e7887e710bc5b28427094a4a8c4bf84b112e624f455e8081120e4114283902908f6127c58093e108a604f405683f327092af65b28463085e24f44be896f08ca2f3c4aa8233157a1a1a5e7d0c312fe2d942588973084e118c2178673127a47f44be90f110962b545818a1712da2f3c8258922979f43c44288a4f002e26042319129179e49ca8a1d03502bd44a62d180aea18725fc21786af225243c44258b030b862d9421392a308c619cc49e85c712f6081449e846312fa09241229313124625b42d6871b03f205bc5d28d950cae430a894c93d08c625f44b78b6508ca25541199192885f25fc5b2842f08c625f44b784650cde25dc341884b15fa2b546028b6512de19bc4bb86af177d10be231897d12de2d94232866f12ee1a0c4258afd155e10ba21ec46312fa25bc5b28465087a24f4337866b12ee25fc8fe8353098a1a0c4258aaf15aa4b4221ecb6508c625f44b78465087a25dc333897f23fa42063418ad718a510f6231897d12de2d942328353210210f40775081810608cc343884b155e2c0c8408440887b118c5b2896f06a6020c4be846512aa43c44258aaf160610f42208425021625cc85f9214a1e3118c4be896f21f62d9284cc47b13f941de1198fe28c0b18145494fe184660a5c6f0905c9d4f3a9c9424fcd89fa180c9424f578592223a5b2c9710cd225fc33689772032118c4be8671127a1a14341822b262608cc22e8b649df3140c16586d89d9705bc38d88e29d3f17c46d84e7984be2d12652c2931ee5328603588998d0e42844254885a0321a12346c081274d118e32f897f23fa1984219897b0cc625c4346897712de0d4c5c844338866199449e44339cf2118c483888512da197c8fe897f0d1a10ca442cca11131118e73c896d0cbe25fc3468ca50cca1c5449e8e9f08c626044428f849d3f198c4b88e7912da199449e80810cbe47f44bf868d26cd39e673c88990b4a198c4b886650e2e003449e869d0cc2248c13c826112ee241c4aa8ae512dd39e623e8479120e25bc73c88610cc625c44ba865f12fe198487889769cf3198c4b88665127a020434687eb1aba19844bb4ca592ea197c4bf866312e219949bb468d8d1a198c4b84c0b98161ef2505c7871415328644489548d1b109c34685290cbe4a8a3d4cca110391a3633288990d1a16844bb85a512f625d425284790f521c6432f897f096225cc283926b0abe426421183bf242d1ea649e920312da3d943d4468d927a25d4252889911a211e4479865f20b226044bf84b112e62c0404d8c2d12da48f44aa8f690cfa08b43468e98985b141c23c87192552158a44cc6611131237e6528bb09133198c46f8979000222644b84b6592aa2d1407748df92de00044b989710cbe47f44bb84250dc230b244cc973084a25dc4c0867b1c0230b44b747a98cbe25fa07dc7a90cbe25f433580fa8f53199c32f897d0df2237c4bd8e7916ca145c44c86ed0f521ba273cc6f90539328e0b7825f06811ea64bb805b10d22554229845d08f611cc4b7890712e23f2411f87a891bf1be432f88df12f9226637c889912f2145c58ac1ad0dd9226628b8b15113105c611c86ca81f71be428886e9053a44c44b7896d002e25cc901893d048a3b2c74f80fb163a0bd4651817108e639e274fc96d127a09144b7801712e6480c74f4ecb92da24f412286f9053a44c400b89732406223474fcf57159239e67b6897081f74dcc28b8b1501f51bfe27e84f70dfe26021f4c3e918ad31be1ed8c56966b01b494581831af50ad60fc870505c62ca45448b3b026e0ad2544c2e304ba0cea521c4730ac523de52188fa91bf19ac4468955127a005c4b9866912e244a4599896e915b131403f8ba0913f01ec03c46978c061b52349d09515062f048128fe914dd166e95c8a3688c703bc4aa80b30a2e1bb437482f50c1a430a077c955270203bc4be869308c621bc3f580510d56198c951897512e219844bb859b1126241c0408d5d12dd1a4e3558663254625c402889750cb2166c4c088930cf6241c4bc8ef9163e1fc444f892288c74e0435580ef12fa198c951897512aa118c2cdc017115a014433186650b360b8c47b896d0a462e6443087eb1cf24d1a2cdc66112ee198c33288df0b36088c34b869108aa1494876459b802e25cc05580b1268e430c3f593ad10c20da44bd4463a70203bc4be866312e219844bb805112ea25544c088b31126241c23180810f3225b4130859b0446088434989730b964392349c0b100020624861923d0a3231bc96d459b8cc60b1436c84f509f225cc000859b22fe1a4c22948938cc6099c444847d015638ac00084571c6e0fe40a3852681df4e044ba8955112625c4338893d1f9a129425584bf098225cc59a846f1512212c4248ad5154a03bc00b88b3130201ac46882c516d21b6427f85e881df19c449e897508de2a244248aa5109602d400b88b3130219b44bb806b1fc203bc5f181891fde126c24f8ecb1d3e1124227859d0be249227f7c4f508a2490c36a40ef81de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16945a7901b27563cb48b28d528a93356422d84570a1e152c0e8800486232b1c71d91970622116c752850f0a26002a188c8b5158e49cc938921b0d5638ec8cb8ae71aa6296463993ab1936214c3b588510e66212c56a909922ce11c42a492d5003e026c058923d018616747528d7b0016066461b8e750622490c1d18f731e5938ee45a8ac70d5638ec63993aa9c77152496a86ab116a2b1c9398a5924e2486c108846b23061a146a988530ed638ec22d8ea5198d49ce2d381870b31460e90d846b00d61a7c2a492d50d5649c452c8c9b1092214c57a8aa50ed6203c71d845b09ea35f436a8e2f0db20b2c89ac603232538ee04d80ab1c76459a2a4cac7243622d43558549013602c4055923d22ce4f6444b859d1d4a16949388a59043a087c00593ab003e0f54238868710a2214c399876b0332030406181dd029604041a083390e360a3c8cb86a120ba053c1de91928a932b1c45a85c30d56116c22b8549232e44d416291fd05c60fbc28c8d531e5a460c52c91652756169438b864aa2cb2a9c64d51358d56486c8c1822324e2098412f93ab22ee459a2a4c5130a1e152493d8004958f44d445a8d49158e465c28980b108b544d635588b50c0e354c89a93ab1a9202c42f88593044a08a411582c516d22fd6615886e958f1aac45a86071aa644d49d58d4901621a842f8921b08d62b1c96a927327fe3c9452c8c9b196e2fd2563d21b0d5644d49d5846b116a352405886071aa617c48b28593158e32dc7965273a4361aac89a93ab08d622d43038d531a9202c435085f1205e0914255868717eb3cb44248ac7154a164c5fa8a6ea26b22d46a480b1111219948b393ff1c9e465c23182eb044608a4130859325aa115c3cc84752485410e04d8bf69dcb1a0c42586ab1e5a32dc8cb8ea388e6490c258842519fa0d4c9394c8188d632da5b5c70516d52ebe28e851900092de63268d950c3d29d62e589d28eab22d43aa85a5026d1d5635086ab13a60d9c8b386632486000479693390cca4ffc04087551bb619fc5d487e7118e3d723aac66324861aac0008f2d09624ce41b391670a5222d4130921b118e2de4332800d27fe29649388081003e10ec21987f116421d5475143678d020d9c35593ab14ea198c0008f2d267242aa560d223276a1bf44494a7593a61aac33f867b14ea376a1b3c86d10421aac9d5847d13a622d4331800106ce488c9da86fd1aa63b94690436793a61aac9d583671ad229d66a988b50dfa44d423143678d564eac33180012672274c52c88b51bb629d46a986fd0cfe3eec1b38821190129d64e986ab1bb619fc9d5866300024ce435091a315811f5e3728462889f07dc86b41758e36352482192a8826f22d438d86ab0b862cec3eb837906ee4aa40b381750286113c2b38563083e04dc9d5869d0cc629d42788a7b086504de45a85c30e361f5c1bc92a902ce2cec90d8175089e159c20f92910ac602a409b90d703ee38644bb41758d560ddc1bc84551c9e117423d84732756459c0ba917f159619ca5bdc2e7207505d63558ddb047e05d23ebc6ab0b8622d459d87d72756116c229921b08f611cc09b80b11a924f6491e4b3b8e36143c28992a8826f459c45a85c3175e04dc38d81450a1e4aa209bc8b50b861c6c09b8609208504de3558ddb248622d42e192a9026e35649508b7b03f22cec19f93ff051e3e92954cd49001607c43264baf96621aac6ed9167047e490c23288b50b860de41bb8451175e262c9508d49001607c4326864f0e363a4421086870792212c24e9272a54308fc921846502eb1a1c425817524e54a461bb923c975f459c23882510d0e212c5988baf24e701ac35093390e71499e1318c429133119444c4fb788ae114c0548fb6a4c70f24210417582ea25da924c0a91a924f6498c521783f2193a8cbc5cb138d464e2e588429fcf1c6c20e92630a123bfc1cf80431ada41ba52cd1931fce49c490b8a59275608f46ed8be72492464c7f3927114b24eac11e8ddb232e485c16282e31aa6009c90d8671248611949508edb0d063cb46e48849084a33f45528acf109d492690b8fe724e229649d5823d1bb6464c80fcbe7203e01b252cca59242f3f9c8c9919723b249c490b93fea487172c4d6521b8b9626727f3d1972326476449b8fe712a2485e11782491bb64eac38b8e6c9fcf24dc7f38ddb047a485633293aaa3fb0b7c1708004a2d745ac5f351bb85c62f9a7f3d193232e199401389a523764eac0358be71db645fc95082e3139e31e47968c191fce354c47d89b5084a2c6a8ddc9a5004e464c8cb8665275627845f38edb058a0b8c4e78d5322f223ea8cbd197126e264c1278241275619944a85197a4e2172c4c5824f04824eac8cac66527fd464e8ca9167232649c28cac9371236464e123825300a24eaa8b3c5cb1225452e38d82b3067a0cec0b6912983ee010a878c5170ddd430e38286070c960fbc9944b958e0a181c5ca4aa7954e2b3a822c86110b62bd455286870db2270427c89cc9cf30a849ce825505ae2c841448bcfa52204f407b4b65a676432c933442f88e60de422943f382ce4baa037c5370a720edc03740ef92de118c4be8b6508ca03bc333897706a6459a077d1fd08c625f44b78b6508ca01ac217893d01de2554119868710961ce44bf842f127a118c5b283f301de25544be896f08ca08cc343884b1606) (ReplayFast.packedGroup 6 0x8e403585cf07d62bc44248aa501fe354c3508eb9195a0c4207fc03325aa1aac00b937b0026376c1f58af110962b5479684ab0d6a0a542e780ff09ee13ec8c940ff83461aac00b937b00664b541f58f2d0956004c6ed8af110962b5435a8295051e214c40787750a6e14e40a885cf0516464c06f83d7092100ce019919707d600cc8cb86ab116a04dc3038d530d4217c407f80131bb61a0c091806b0b9e1aac425884907522b545528f2d0daa2da40d184fd058a10f48c98e0927fd00ce35588b5026e181c6a986a101fe00cc0098ddb0b861c6c0b3854b0b3207e432a841f243618e4343822b04660d0c15993fe8c73117423891670a2638a22ccc6ab006603fc09b88b50c0e354c350854b14b21a122a5c167116a1c6c2f8812300d6173c2e186ab109621245578ad5154a1b540d184f5094215942b38655094a11740fb86b521ae35b49218f2d1eba140408391928943059c38d8639083e386209bc0330942465c2e58136894303fc01988b50b861aac1f584a11aa6005c3828b7b1e5a40fc32584f5095629642008800894303fc35584a11e5a152c25281a300b203c45d7849e8a971aac2508f2d0d3e0fac29480ff0a961a1c4258ad50d6a068c14782db0f29152e07f805b00661aac0098ddb116a170c52c823f03f2459c32781631d2210841e4929f237a14749ec9097029112861f5803300d61aac0098ddb116a170c1d4868714b208cc0fc93ff0c9e1004027880b0ce2428492143a989f212ac34f806b1092214c57a8aa5101e35f47318b6481ff03fc00588b51a9200cc2c640ff916a35242e1803302ea465c1f586ab0752354c07f8f2d09f212ac18180131bb607c43278401009e203457a868704664ffc338921b1c46490a1f5c46b24350ea638290c3255103fe0d185c3116a00cc00980ff05b2002c6a480f3175e0de4251859907d6485c0c540ff8b8622d401981751a9203cc143912125063a441e484a081e735249ec809680670ea427a86ab0026376c45a85a714b21a1407f80171aa62b1c4258b030d02173c2e580330246152c8c984fd232e25dc38d816701e634fc21e833d015209f22a5c6a11fc24ffc0d1843d81e2286a019c3a90d56004c6ed88b50b4e296421e868510922a9407f80170d42354c2e18033158e212c58185cf1a92002c5a683d50a96464c7f093ff03460a8404b828687531aac0098ddb116a169c52c868510922a9407f80170d42354c563884b160601ac2e792850db20b340d185cb0c06210c7f08a3d27fd03fe45a86ab17fe31cc21e83a9000a048c3558f2d26f622d42d38a590d0a212c3ba85cf250a44d425b905d01fe16f42484c73887a0ea400281230d563cb49bd8ac7116a169c9388a5924361a14429876b10962c0c0098ddb0b9e13d481d8d5309f214048cb871b02ce464c7f084b727fe41741478103020e0cfc19e864904d6159c8b3845d16dd0ea63558f2d158e22d41d4919718e613d427c903b1aa531ce1d491970d5622d42d38a5924361a1423583d526f621245528af50026376c6be8b6517ff354c5ca81a296cb173c6569192875322d430483d50d563cb49bd8ac70b4e296490d843d0d0a2124552884b0eea01ac0098ddb0b9e1c6c8788d5307521b641669193096e417407f8491072a39d21d4c8b5083a016c3558f2d002613d40568e7507520f0c2af845d1d452d3e2128353096233f2563c8b50b4e1aac52c843d0d0a068c5ca86a10026376c6a982db0016212455282c500d61b6427a8a2706f22ffa2a5c6ab0026376c45a85c30a0632b4796919706f23f9a21ec43d05b2068a21ec8b524361aac2d38a5924e20c0c0098ddb0b9e170c5638d530d42326c4258b0316ca13d421e8f2d169e465c27f854b23263f849ff8a3d01dd2d3e02c805d24f6107c5a780ad270a0e9422a8551093510f65b286ab158e354c45a85cf0b86140427c85032326465c5a7843c96cb1aac45a85a714b22b1c6a98c9b10922a9457a86a1243649c4181806b0026376c2e785c30db20b340778b4f232e11ac6be854b23252d3e93d841f22424d02563c8b50c16486c35585a714b2170c00b903b25d23cb427a840115ce465c23584ab1003389c342454b88d6326c429880f10922a944288b5515ea1a7c02384fd1d4d152614b807d20ba04145b8431182f62bbc8c94013958e1aac18880131aa61bcc10888ff198d004e0098377062215240588229030e49c42c8822300b20de41b58ac7243622d42a582611c9e1a447f5454b8162088c11588b50b861aac9d58c9b1096214456a873316aa152c8b38be7174a4ffc96a82931b3e3d622a5c471003e066482783908a930c440098d25252208a2188c01306f21aac162917f0a92002c17a82eb1aa61a842a585910621152e009917f0d560de42a4800b05ea354c350813f05d6051c05882c506ee2b1c90d88b50a96061c9388a5900f201ec4008feb08661c82400c0b108aa117409182110d5614a49458e4f08e6459c9d5924300d61a1c57c884b109202845578aa50ebe3d7457786d9100214122a5cac70b2d1526009917f058a2b1c355818905e60ba46a986a10b2e0c4645a86ab0b4e0c442d293aa86231aac52c92d5158e01ac64d884b109221540bd8ad5154a1cdc5b28aef0d5e0ef454291928027170c45a8ac7062219dc2a4919708b6356416286ab24e62964009859d1d4a)) (q (ReplayFast.packedGroup 6 0x3fc212843c81ff1aac6ed93ff00164b5414991670922324c07f843c8c7b405435a443388660fce37e88b9153e23aa1b3d19500260d9c1f9835308790fce00592d50526004c1b386ab02762ab46ed413b82761aac0b58f2d1926002c96a845d08ea11f423c924322ce06ae3468050827722d40d58ac11c6e099c05589fd004e036c1fc813b147506ae33293ff0d5605ac7968c9300164b548b3866324860204258846715bd05ae009863c80171aac00593ab0cc61aac00593ab02d6354c45a871701b905ae248867b0d56002c9d5801300023cb49218033192617fc2128e2080671aac00593ab002605ac6a9803300023cb427c81ab232d00ce3558033001722d41f984f5001617c440087050dde0b740d1400b892201ac0059197243611ac61c4795a2ce005c3ca92430a9311dc22943f387e6459c248800b232e486c235868310a2293c03588b51002005c2a487950be2183c9218583028a11dc6ff48018d56002c8cb921b0752354a2a4c6ab0016465c90d846b0d06214c4078681002622d42e180170e0a3cb425585370802192c32881f90b6d0fce35086ab0016465c90d846b0d06212c56a83a91aa6005c79684ab0d6a214c40788d70d56002c8cb921b0752354c0b5c8b50e0a13d40b543a988d61a0c7c0849082d73ebc0d141458a464572005c16b116a486c288854903f205ac27a806b2436002c8b384710d561a0c42485110d422a946a986d9058a1b542f888b50e36170c8e1854d028a0cfa0b5c00b22ce22d438d85c30d5605ac00b86f126f63cb490d84710d06212c56a8801075200140b383f3051e1ad47b984a51486490a400c6ab0016459c90d84710d06214439988b503ba07e49388a59103105ae0b5854924351fce690906317b9152600986ab14b21a14428873324e2002c8b386810b6e15240ee8db68a93002c8b384710d0a214452786a100261aac6a9849100d6212455287f310a61dac45a871b0b9e170c32a864d16f2107c2f881d9250a29bc6d881331bb6464c2a493ff04aa452a0b5c16b24360b143558d530016459c248847122f21a0a0b5c8b503f2002c8b3871b02d608ac125833b27fe0a840d1416b916a1a843558d530016459c294806b0922173c0b5841f23a6486c9ff8d09109621444248ad5149e2a943f985cb1a422f742c588e902663c7c3ab8599896e381a248c01314e905ae45a81f90d421aac6a9800b22ce1c6c34080130b9e170c8e186550d0a17c4057884b250a3cb490d8ad50a02140c2388ee50abe129435a828f067609a49ff82972325051645a841f2242068a005c8b50e361aac0b78491248611fc0a287550f822f0c02081f7094a132c20e937b001605ac471930123fa0a3c1598ddb100241720b5c0130d0222d42e186ab14b216dc82e864d16f20a3c0ec833e80171aac2489243116a1c6c0a287c109964dec23f8bc3083a12943aa81f702de1bc400582e707e6238c1478a5920b905160b788b50e361a0400985c3028a145c0f882e511c616620a2c5c3116a004c38d816f09ea1244921847f0d021aac6a986a1113a296494285f1028a15a477f90d6828b11fc38d841f083a16dc013864d03ee07c4021800b028a05aa44ec6a10d56354c2e188b50e3605bc27a806b03f2238c36e9301058a47f40a386d91bb6001443782ad15ea107c64d82b3100308cc9ff44918922141c3ca449182de22d438d86810026170c3ca8017015e200402081f709222de2400c7951ada11ec2b14795a4361194355937b1e5a10945d64755a1ae1f0231cc42518a9166630785b70c9912465a581a2875310745b540dda75e2a7c7c580dc8357172c3aa40ff8cfe2b843f440338cc64eaa009c0130d5600cc9d580cb8a96118a009c6ab0026376c45a80cb0c0e354c33e8d49024617c401993ab1926173c796866527fe03fc8b381ab10c221bc36a85012326198c629924283571aac01993ab0cc61e4c3558033275619949ff80131bb608c4503924281ff1aac01993ab116a169407f92d50e2e36ca07fc6ab0026376c45a80cb0c0e354c33e85f100664eac64982c90dae03fc7fe93fe81ff1aac019921481971aac01993ab0cc61aac01993ab116a03fc38a91970e2e4b540098ddb0196354c92186650fae06ac7968b5910b503fe35580131bb6032c6a9867d116a00cc9d585a50b86193432581dd0802118c1d484910cca4ffc2cc869d04f203fa2ccc6ab006611f49d544918d56354c01993ab232a459c8cb86ab00664eac90d846d09223cb42a5c6630dc9124635580332756013c40687eb1e9210f6331924287531aac01993ab08c622d42d285c30c9a07740098ddb0196354c33e8c930cc6199492186e527fe486c79684250752459c23383eb810241ca1d4c6ab00664eac45a866527fe004c6ed80cb1aa619f42d2936101ff4b5475c82931139032e45a86ab00664eac2d285c30dfa192c21986fd01960fbc91540338d5622d407f91970066354c30381a3026f1c0c6b385170dd100ce01992d50d56004c6ed82390d3e3ae409b817b075104de09b886f15ea0ea601992d50d56004c9168dda8623078c18c4137826e00cc0098eb925aa1aac6ed869f168601ac57782390b9e464c81a813115ee4ffc90d84650ce2490a09bc6ab0026376c01992d515e22124513869f00d63ae457782390b9e3f8c8c940ff80664b5435580131bb6) (ReplayFast.packedGroup 6 0x1c8e391898b1a3e264a391c1df0e462f464ec8f3913491c8e1b390c119550ea686489e7134224cc4ea89bf131e272c1268159003e11b43918dbb095626c443083a910c9186e2d785a10b52324c30d89cf138e19c460c8bc3909e2e4230dcc930c3624dc497801121a5186e8ec8c930c36270c4ec89a50e4619c44da461b8c36262c4c389830e4619c44c2461b83be19c465f886110c628a46818c0f176226722d7cc9324ca2d945e18bd10c3616bc517801711e630e453184110be626f42e385f7095632c43388bfe98732f0c93285f10be62dec4f14bff937a12ac2e3933d135e32fc22f886110ca30ec3f5880f069e3d74634853f09f6040471e461b97862d94932861b0be6324c4f189d3137a23cc8808a6297a317cc4cf4bc3a4ca27a45b28bc3032619842da4bc391e6272c00b89bf0956324c49985af23b234644ea4b7ba57a118a5b2c9e10be6279a5accda11a3d2d362588d46941328246a04b17a6ca2782476c08f089108d64c688ed238a258c96f823488eb11d423c87d71b912b862e282450d952b7e35285f520392b664258ad523f12b1e05580ff1c722f2428780049583094c3434a859df2315c7f48f0c94ef1a9c2fe850125091f3e56c8682880713dc25484030a6d102e59b8fea86bf036408b8f4c853b42844a1418b80a2253c0c5835f053a2544028894f0316252c49d893f27e6102c2f8893d0c2a1bdc74b46158dd21bac1778144881724ec4818669128611a46ec868686bf254c8d38a76853b01444a7818b129624ec481893f27e6475c4288a4f053a251400b8d6912a50a763518849154a24fc4a7829d09ea18545a18952853b253c4288a4f1092289c0358213058a0d7c74f86f2831724ec49f891f0f9e2b0449e893f120601444a7840b053a2544542861510a2340c965891f158e292c002818b15bd2b1e2f88607158d2b7e30883790b39185627a8511128e12ac30a4ac7929a077c6644a0b8a2e10f214ec051129e247c5638adf053a4c548d08855120624fc4a68a0b12810a7637c9131162e0a747b34adf927e247c3e78ac112752b1e3e7891f155a24ec49f8ac19ee2254a556c6070dee2c5c915893c8f9f01444a787a510aa2a12205c051129e24fc4a2801712a629dc7128903155a11744a78945002e254c2c0806b12764fcc48f88c9192e180c4a0801f1a122144424885310aa2d54552876b0e6e1b641d98fe90e5a1d5c3e781591d3a031418a840b1d592ab64a28051129e247c49d893f27e6005c4a98a771c4a240c4a0893f128a005c4a9806b1192007c68484711092214c552876b192e180c36c84f5076611549e2875694ef1b3c7128a7714de21bc57a8a85927e48b449d4a778d9e325a53ac9ef132a276c7b289e894d747746c64a43859234e250dc69f059229ac50b4a07a63211522bec51108a615f487b48eb851e0a1423148d783b24942451c6eb0dd20bbc28b489d8dd24ccc28b481997a24bcc4514801921e02044d4479590c221bc65685e88923183421ed3d30dd90ea63b3880f018629dc29c4367933a260c7b18940839b0b2c673416ba06a0c4209dc4c120b9002e005921a81ff144c670400b8d5603fc9d5816b1aa60d9c2329243001610f464d400b8d5603fc9d5836708ca490c0b58d5300164b5457a81cd008a0b2c447813a86cf05ac3558d5301fe4eac00592d509221a0c4248aa5039a0b2c5ee41cd8922002c96a86ab01fe4eac0b586a11aa601ac4288a4f0c0a212c56a85cf232600a414a90950d6a490c25b84c10eae10f41b3416b8d56005c9bd816b01fe4eac0e68471175907360e691970a2222d438186ab01fe4eac8b3879508f64cc20e6c6ab002e4dec0b580ff275611ac5d6416b8d5603fc9d5800b25aa173c32d816b08ba1a0c4258ad5039a354c00b8f2d084a490c2398477232e459c255861509ee1ad427d82952325073624886ab01fe4eac035800b25aa05ac22e868310a2293c4248aa510962b5432d85cf0c0a073435a8295232601143f941cd8d5603fc9d583a90d5603fc9d5849100d6002c96a816b08ba1a0c4288a4f0c0a212455288011e5a1abc32d81cd10aa1cdc8cb902922ce09441b3831b0eae068e1658a8482d71aac45a816b034607346a980171e5a10942559243232e2b2428887030d1b3c4c22941cd80164b5435580ff2756376c9168849154a2fc424841a382d61aac07f93ab00164b543469243084a12ec79691972052141c8b38251039a068a346c1a300261aac07f93ab087a1a144248aa510a2293c0b584a50cb601ac248868d1aa618144008f2d27c213d41b348018cb6002c96a806b0b9e12dc24386d90596464a346c6ab002e039c79684ab232d0d9e35580ff27561a14248806b1a45073635580ff27561a144288a4f00d61244229836b0b0617c489e858b1aa505ae32d86ab01fe4eac00592d506ce376c0e68f2d084a490c21e816b20b910f635580ff2756002c96a82450275073635580ff2756002c96a843d20ba09441229167039a4ffa21ec6ab002e354c07f93ab00164b5424885cf052a0a4c9ff81cd22ce094468488511092293c55285cb0b162f7469088e91e3d0d9e35580ff2756002c96a8491245a212455283671e5a005c5f88d5286cf002c96a86ab01fe4eac32d823920ba1094921800b25aa05ae149813b8ce24ffa07fc6ab02d63cb409d83670cca))) (q (q (ReplayFast.packedGroup 6 0x19c031910484e709cc2a5c65f11f109ce64980911192018c0328da11b7a23546f48ddb11ca09cc2d287171b66198c46088dd16da020425d80c521e61ac2139cc9300ce01a447881430c5220d456a827311a2152c4704ddb9b4237a46498dbd11aa019c0348ddb11e2050c31488371452334c6fdc66111d137a61178247119a22244604ddb8b4a018c03293610cc6230446c88dd0102119c0628765155e3d7446886e511c136f614982411b73405c18d4da1808e011401580290cc2464a048c0910cca23d2048c02b008a011c014866f108619ac47c80911da135b62e38c3a9a8737a434140919a8608f41278253119a23544608d5b11ca390446c846508e202426a1cd430cd623e26a1c68510962bf456a8047005600a4022866f0ce2210c00588dd0ada10c46a14d5b88d62362572c45d11ca11d45ab4a45948a1a1254ac741179d2a3e1248684948b2a3c732409191ba024446048b780c601a454a83908f5b1eb429c468f84d64ada30ac9d108c226da292c46901022e821d4c6630c2a11e41d486150a4a1c5445b461587522b9433186150a4a197c7a988b3001a26544f7868f17311856522847d0cbe009430a89b7116619844f789d10a4a276c0c0801113d1060613b871703f216c43328181037d185602889950c2a218432f89ef11663d4c5cc4ac188e24ab45604d4f8bfe17026a3c16f1a5a4ada69fc025107534b620e8d950ca6369c0188d10943b07fc12492610466257c4ab8ecb1439348e0fc8ca38e36328a68fc9ad096226ea68cc6eb0dd20b9428b4d098b5a40fa673c41106b122de2d888b70d3933862d3903e998f21445aa8f0e997f12dc82e420f83e21c6c0b792b7068200c4156417f841e19bc0bf4c2599321ac24fcc9f9184a0062658c465134d2f6e5ed868498e725ac11e8938987316fc6d846ad9c5a212c581824900d6305c9b587390d5a080a204c40909ee14da33ac9ef13d230e44f689a713a211ac33a4c45955e2b54629865b274530e661c89ed00d6496a61dc683153618b261cc9db0cda3d4a570cae1134d2ffe4f786a11f252b864f689d108d62b844f4868310962b544f7899517fe4b644a94bffa2da27b44e8846b15c227a433a89ee95c327b4570866713b52b864ca89e915c219ac4a94bbb815608a40c48b7b00092e0696392b304452dee23d80fe968f040c08380c495ff47f480947f38b9e1fca504c5d714124a6a459d0d10dca4722453cb47218d1a6e34d88b28a4b229c2924ae58cca254a453c661084e229c32f91f29457056412680c2914f198c57289e90cbe27bc4d389b7114e1694330866513b6014453e881d0f3636f4444936112d63c544ca48a78cca0004515865f21a211e433089db0552229c2b9881315fe2d361338b4495ff47845d44ae58c420ea253ac0a91c9d298e0b38e18900b09e40b78341067a311c0e18043023a009c6af4723850a0bac17480048d371b9486846918cfa0b2496c8b471a6d0ea633183a90d1f218430ac6611a9d0ea61d485258cc626da1d4c3a91a59111e2338690875327a42e3842719262d34358435f8e0209b2139c5c71b7109b637590470dd1050e331826d028609cc13c866104ee1a6c2f88b7b15fd09b60a1827304f2098413b826d0cc21a6c479866319ae269c48e89b712d6254c572893884e7050c1d482730e324caa139c3a90e46198c0a1865f0cc217c434d920f0e021a742ca844b1701050e33086630c2a1a6c32f8051028626544f78d4f088d050e13983a90d1e1c8c028865f0cca17c42ca83790b2e198c30a8c93002e23cc0a18525028a43d46928185004e20141af80da900b30648ec8a6317763dd48c7935b14e9050e2ca837908aa1bcc0a190328d1f1c8c2f883a90b2a198c34d84790896197c34786e9241d09ce3308665100a23cc32f80170cc6306413986151926476453190031776463c53a91e327292eee55787eb10162184358937894eb2db44da890d130a3fdc7634a639832206c520873510c61ac44e189cf12a2246c7a489b4900b198c330869b0cbe26dc4f78cd7169a41b2348c081177509ce32f82730d36324c34889530cc229d2348c4630e461a448e847238d36185451785f1100a1c8c5b248058d3618545178663100a23cc5318c93002219842d746158d3617c464990c913d2005c47989bf139618544f384ab0cca253461d8c39131e05645cc8865101e118c89e84f517fd30ee649869b13d219942f8861513ce253400b89bf11e6272c25590c912ca08c45bd8dfb131d30e63808f8897ff14e423689a08deb42844d846158dea18544bd469b8bea1a6c3e8c6631bd617d486486cf0cca3f7404087d11926118c3728b59084a428c2339072816f02dc6224bd1a47a115a5acc5f5137d201640289ae8e471bd430dc61508c516be4e985f313a90ea632f80cb075217c42d78b7b25c516be2f883a916f616bc2d091d919ae186c2fa89bf176229044318d410962198c4d8461b8b5e168466b83a90b52009c64989e916b227144d38cd71ab6206c39a8663136e28ac15484b1087210fc233807b123a09e46af43a9875223cc971861b1cb2265230dc5af0b420ea44798cd723b2324c7b18050875316bc2d091d90b52324c1d4861b0e46273c4e389891eca251a391c723126e24bc008866312511c8e3918bff17a20d9c2558f3913752ffe4c384ab1325) (ReplayFast.packedGroup 6 0x23642358687038e064442484f50b26289c6e741bd837a135c33688e889af135c0de90190cd223e226bc0330d0906f60de88d900660244462806300d2237423284d70d0e23a4428855316aa0dac1c841bd948a06f454888d4837b23640de84711182119446e845d008a011c014802b1c7a36f4472816f11961444564857d215a1bc40548a9d883a0012465c091118a09d40b788fd153a23c40fc92b711962fbe26e8678948b23640de8471118211740228047005200ac71e8dbd11ca0adc466803300ce01a45f788f1198e23540b7857d148a23f22bec7070af9331e15b88cd17de23c4162803300d20b2447e851122621bcc47c85f110612fbe1628091118a3b2c5f788d4837b01140238029005638f46de88e51bb623c46638a0b1bb623c4019868b10aa1cdc4248aa51bd2235485b81bc9bd30adc466803300ce01941648318837b00cc345885116aa3c3c1a688d900d2018c1c8836b10a61dac6de88e5056e233404888c500ca3b2c0fc871b1182009406281bd00f609a4464887d01020a3c46e833f08e6114c2a38448998f01140238029005638f46ed88f111b201a403180330d1621445aa839106d6214c3b58849154a36f447282b7119a01ac3408091118a019405788e10b5a210c26b8cc711ba13d4288847311fa115c353809b16861b6406188d5058a3b2c4604ddb80661a2c4288d030be63b7a6dec8d908d6071c27a80330d0e21445aa88530ed6331c474806900ca203c29f866d11ba12ec33388f8998f2364019806300ca01a426b839111ba0dac22984771bb6116a641c5c51e81282e47e88d1026f1c0c09b8d670c1a282a5f7c2c50592234447e87031ace4cb25bdc03300ce01a44fd88511a06320a579c46511b12a4615b88cd00662a4254ec03300ce01a45224a91a45a2bcc9674a458bf22a744fd487584ea3bf215bc03300ce019452288d510ea1a1c42988550ed61cdc18c82c5056e0244462806300ca088411482631bb50ade15b8a9111e10ade0228047005200ac04888c5030e38f452288d5056e232401988750d0e215439b878311f221445278cc70e1e22345f788fc9523011402380290056024446281871c7a00cc43a8f990d0d21d65488cc7148a2354019806b01222314055902911c22dec94584f50a22143c47e80050d4e4edc1628875259d331e4728d5b148a235415b88c900660244462806700c60194343885310aa1dac39b83190f060b1447c9103198d071e019806500d2071a522cdbd148a23926edc09b216536f604888c504ba376c6de8091118a0adc464803300c60194111910301362304061876b10a64bfc46c4dbd8122231412e8ddb0122231488182230442230405881831af611a461b88dc9adb01ac2fc8aa913f5331e66388c0970b002c0d84a458066356c3438b8511f229144294ce387f247f2522c80f00ca01a467188c1148a356c29e4ce38ed60adc464803300c601942378cc7818a020433488dc970b0244462825d056e2324019806300ca2e144608e8708de214c3b588d101860b5c04d8222970b00cc03280691ab61a1c429880f0a7a2d5c74084bb11b90ade0238045005600a415b88d90cde210c26b867111b9135e019806300d20d4c26b8686856f0adc548c8c108e2236215bc091118a2cd45484033806623946ad82b711aa08e44668b8511fa0914464825111822f9c17688d0970b011402380290056024446282b711aa08e4466825111820914464806d030e38f47bf88510d052a466ad88e4948b011c022802b005201a427a8e8111ba02ac333845b10860dac46c90c5152223ea15bc2b7119208cc466824b118208ac7c188d08d1f00945c242b78066239446c8d5b008e011401580290cde19c442188dd198e23ea019c22b00d602444628a4500662334119823f0472232446088d502de35b40fc871b1d961a3c162828f05660adc150841f11f2368447e83d10aca13d40a3914726920c021e8c4a507a2338c2774da1883e1c6c94682e70a2e00142b283d116d535b6478806700d2368447486671ada23e26d0c06700d23682019ca450456019c0348dbd1182092c12888c911aa37a401988f10c562fa441b40339bd201ac04888c50e364a6433588fd11f21a0c34f871b03f2212c4248ad5154a1b5c36a82c522960cec1478de5006637fe2d68b2a9bd302444628dff11e217c446c8de911fa018c0238045005600a4034868310a22d541c8836b24e617fc71e4dff812223142f88de90bea23f26f4c70705c601248784dbd948a02444628dbd1192091446a816f1bd223c434188511a063b7c2f885f511fa1c1c171865721e137a66de88c9048a235404888c51d96376e16b88d09b7b024459a88c49b43171461d4cc786a6331a522c091118a291446a82510472091446088cd166a2322522c45d0122231446c847108ca230446e8ac7119a08cc33888c8919744844684091812223d45228253118208f446588cc948b024452288f4812302442a54b718102119c5b8478385260c6a048c045008e00a401580910f06235433080510cc6210c46e800111c2109425888d903260d4c01d8a7d1ac6009c460881b08be09e439a88e5087e01ec6af48cb845602440c988ca8f070144149824106361ef43c18e6484e719bc46441c799be14f20bec1c702f9024613988f5012223241248eef04e623d404888c90492)) (q (ReplayFast.packedGroup 6 0x21c484a8ef900552a164988d57125d2a060ee9121067500a60148e1094d300a47ab4a45805234ba3f9c0290fe528de0148ff880df00a40374a3580522a122fdc0290bf51e560148794944700a46374a0d805244721f4c02907d1282e0148b3c8b3700a42cd49f1805229a2454c02911511a4e014869291fb00a44f8488f8052223a368c0290da121ae014886a90bf00a442f48f98052373247ac029150123c6014936891d300a48a944c980521322472c02925ed1d5e014875691c300a481248dd80524b121c7c029071d23660148e9891ab00a47f4429980520a62469c029171523460148d4a919b00a463a489b8052226a465c0291e3d23260148e42918b00a472444c78052131a460c02918ed22de0148e148f6700a470d4783805228323a8c0290ea11d2e0148c568e5b00a4396474980521d2a025c02900951d1e01487468e8b00a43a4402f805200ba3a0c0290e891c2e0148a348de300a45e045e980521eca2c9c0290bd1154e0148941134a249c4c188a912b108d64a58931046a2782009c0131849147e5d8851e8a972bf456a851f00261ac228fc9d9136a3aec2b944d78c1e2b9a20dc651055a07ea18dc4251d1d035e0b180a901ad09c63828a9f04e105fe382801704d60a8456982dd06361d0419d816303ee03dc045817e86bf0a84889431b8542106a17fc3b508250b0e6be82c2856f10942538461174109ee2878513000909ce0058c1684e31bc4002426d8a3e2b3a0e3c5a926f906062918b4881230a847d79341028901a6287928a80cf016402d872305fd019632f89c080c70cd4023d10b037d0116022916f1432347a022d2d71a8100ce0a29036805728dc014c03311ea152c04888c5006623d40148271119209ec460822b00ca235414987830f7a1e4c776826c805300cc47a86630052239403288d500c600cc47a88dd0002238446c80671bf500a6034803311ea011402380290056018c71e88f30e161c5447e88f911e219846ab884280d3019446a803311ea011402380290056018c71e8091118a198433188d91086237400088e100ce2394479847911fa1a742d8865f11e2355c47c406786a600ac0488069094e117c5118d6480cb01140238029005600cc47a806511fa40b4479866111ca210c46c866311ba0d4c253842508be2ac47874065806623d40228047005200ac0318e3d012223140e388f900ca11e4330800d1086355c4784065838e23e404888c5006623d403288f10b621c5c6d98661004a0602032c03311ea011402380290056018c71e8d571bf5018e01988f504da019c01988f50122231413988e508f22c7c466867d0cca23240e388f90d9e01942138063094a12c44708b010dca026c6168f6911aa08b457b4063806623d404888c50b5209cc472866511922c7c4668067038e23e434f8047008a00ac014866110860adc460806311b10ade01988f501222314911936111e223542e88293045a36e2031c06300ca0204118846711a60ada139c1c711f200cc47a85290cc6237425d827315ca11f440688c111b21fac15bc03311ea011c022802b00521984028936f108509ce0e388f9006623d404888c504e6235433188dd00ce1a7c0238045005600a4330800d10860044478427380ce071c47c869f0122231401988f500ca2c7c33288cd11920b2411682930c7a12ec136c66311b9071e019865f11e9019e01988f50a9623f401988f5012223142d480670dfa03ce303826c80cf2364816803311ea23f447988e509561a8c47880f311ba019c46a806500d2004422f88e90a7e202c56a8b9904e503ce019866311e9019e47e803311ea23cc00b902d012223142d48047008a00ac01482770e02198432f835f0d3a198c42188f91832181c22e88d911ba0d4c89288f0806700cc3428849144e0adc466806b191600cc342806710aa1cdc6f488d511a203cc69a88f881e700cc0158045008e00a40798885108506f638d833f0ca6059c54e406780661a1403388f111a2215439b81bd11aa2a4416280331b820c6a0dec8fd00560114023802900661c145ca82dd1c7a31fc5cd4067806600ac0228047005203cc421868510a2340c0338069190d03ce07988f1008a011c014802b037a2dec71e41bd837a0adc466803300d60244462818511b21a144248a27042e026c0e3845d08d623946bd8454838f03cc47888d900660244462868510a2340c76f85f10b4636fc45b40f381e619b446e41919096212456a8aa51bca2e8c5b440f3806603cc579868681e703cc04888c50b5a00cc031806510a61dac0c888d503f21c6c59588d10cde448446493011182020423480c48323215439b8de9141503ce47280f311aa064481688fd00662a441628d5b0d0e071c42984f5101e3f5c5ab84ab11f1064615b88cd0066302c6f440f391ca064438288fd11b2024446285ad056e2334019806b008e01140158065005201a42358687038e2144424885309ea13e45278a27101e238429f84a511a2127c07880f3042646c471e4191812223140fc88e50b5a00cc33388f90322135c2e185dd0d4223642358687038e06c44258849051e2b545528dbb0d62238481684a50aa613d432985f114de0b148f6849e8aa7024446281f90b5a10846d392fd11a1135e4728091118a07e40c885ad270d064604888c50b5a06f415b88cd006601ac2ed8dc52582) (q (ReplayFast.packedGroup 6 0xa4c4ab8925045e34c2219cad516010ec621387d6801b0ec4219847d0cc2271c50c87170cca00346d98947125a39b42d2895f01ba27242dc83a8876301442138a1910f61f5c1d8487b884a198443d4bc3a57a1c04130855d22362c841fe8dc29433272c2138bc290f724449d2899a88673cbc21389890cca251c2198b6d14a61f5c21393a707ad10ce3328a19139621ec54a8433139121ee1d4847d10f6224c4af487b8cca251c4c48f2f0cfa21ea60ec2c913e12f0e5e18c078fae0f5a50cc9890c423cbc21389470cc2271c50c88611452463a5e1c4b11e5e109c3308bc3138d24064808926971f197c0084b19884a111a178ca671752122c56f40cb884a197202fcef90f05004633189b505e2032c00884250cc2017c332938880bf017c58c93db171d2c6633189b505e2032c0088425171e198433288892711017e3308663136a0bc475d89d913de301c58c89e12416017c7a24c07963e2e3a5efc9b5139e30646b24b8f85e227bc4b4867d0cc2198c4598b8f13b2307428f4b8f8cc63f544da4b25960e1d2c96647e5805e1f9253fc3f9044a28ae0a388108c37007c51542f194fe1bf430d860d0c1e00140a286ed05e2118a30dca7f0dfa186a54ac6fd0b4a03ca53fc663134a23cc4e789b508be005c60c89e70cc2276459291f50fd9298e0898bce91731d2c57247db8dda1ba430681ac8da30b9c0d3469da0223044493469b9c022602340c9db1cd227a2273c4e7157d043e06a810f00f116fe2e88f5e8b631d143c744918ebe1d4223ac4bf09821c2a10cc4750d5643444e283d71382093c3438849144e2a9403582cb0db204c410c83d71382093c34389c50596212c35590d100d621245528491206a1b6409884f510a61dac4ae8739085a4a2c05f890e89230f5c4e0824f0d0e0b2c4258ad510922a9453785bf1a8111d6294875707ae2704127868710962b5435590d1138a2124552806b0db22a0c4e283d713821a1c4258ad511c10246380809087af0ec40a189bf0cc226ec00888f31372322c4cc43b18cc226ec32f89c30cca25141d8898719263cb47b143b18cc226ec32f89c300221bf45d8881314fe118c2488b95257a01cc4de85f11b62257213bd1c3083a107c531800480cb098459082d7152a4602008ccbb1172198479689c3075226ec5d88a4110c600445bf8986802319844dd88b9138601944dc8277137e2ec440e879b102629fc1d480111ad226f2008c0111256198c2d289a926c22e1c48742778cc226ec45c89c3075217d4669881314822bf45338863106a2b7c6558df71de60ec414b83d70fb61bc20e3c4bf098200aa032c065038d06562fe878280cb1a04032852904ee270c213869b0752257433e8011125619844dd866500a208bc454898708ea18842d889bd007206522d8c717002219842d28db31ee911d64e1842718320ea433089bb137e4ee44cc42778a52004449586611376224c4878051190a2662008c65f0cc600444e18c190b6226f42d486d104ee1c6423a869c8da332ec4c386630022306447986d10b6226f41d489c3135219841498b1f12ba3a4c0a1867d1b311b4600889c308ea16c44de8665128a198c0088c19244623cc1d489c3163e00344ae8cc7130d16c63318011183223cc1d489c3135219844dd8d57137e16c438a92230cca243c4a2808108ea003434e898704ca1b444ae40118022071e33189a88023071c4dc8bdf121e00444cc845f1172270c33089bb08fa4ed45c74011802226fc37e83a90e2e261c45c89c30cc226ec4cc8cbb1cf63e12008c8b91386071c4dc86611376324c00841c78cbe2f7c4879223137e23cc1d484810cc226ec4e18d570ba226f40e38b1f0e32257474981430cfa0a025efcbdf00a12e3e5c789be97bf07fc05a86611376109c32f89c317be301c1478463199a218467c88f30d36156c8c589be99f309dc67c870105ba0cf442e828699f3270c33084270d362c02666c0810cc233344dd4c078cbe270c04086611376324c6038861199b1fac6ae8998980f198460389ba97bf020405a898704860a4c5ef88611f0a0ea447990df137127c633e89f0998f1b443318800997719944a248b98d020192248c46311721244374407385da1bac1fe80731999322e2e29336990f2aec92b4c7f8bbe1b3263bce9d0f9a1d4263ac02f0f9131be1b58aaa98af17144c54c2d8be6375a605c4770065087610e807889c311cc2704bc196a6352484580048a63203429889f28f9732242358cde8a6305440154413a04e25ca1efc473139d0bfe1b785f90cf60bfc1ef8c230a6220b43a68c5d15ea20d47d843df90de48ec438436f8d4a17e433d8e330daa21bc4368c5d0e9a160c1ef8cf885ff1a942fc867b06de104c6118531105a20bc3a68af510c620d434186b10c4a14b417f45318f9604cc3c186a519f232ec6f286b102160ec4385441390de21b44388af515aa1d3468186830d6233e431283b10a62104a1b7c7e106de4bc23e5c6a50bf219ec83286d686df1f2c3a5813306de31825d1c45306f243da02ac14300a92e2e2f88f3b24c9201e02e825d23fa201a5bdc751042e1d7c04f4b578216131a5a4ccff13a52cf62e6886a9603002c3584af793d630144eb42f781560bdc87e4af38e0a0b8c3774ae58b9e1bc2558ce05126a4d4c4b342c3901a0b0a54ec29127052a464108a4f15aa) (ReplayFast.packedGroup 6 0x218457a8e8684cf0e5c257848c848309d46d7422f90a6203c4248aa5200103d612a841f083a47f48a540afa4ca17c4367865f0e223a14352824101ea02bc117816f0cd230cc115826724bd08be120822f01ea1294932865f1d0a1c442f886cf0ab20c4c0fc82750ca20d0c92f8401029611ac66c88fa86271a9433586690cbe3a1436785591ba61184341884b25de47fc8d382490cce00e49ac42418bfe499432f8e850e221b3c18992ef04822aec36685c30bb24d648a8866b12950906932871104810c4e93281f904ea08bc5ad42798bc22bea133c5ff135e3db44de42418bbe1b34117c2a7255d06be0fc930082cb0ce4320833c81eb1b3c9328abf09ca156426d865f09ce17fc4de84f9267a1a948ff92af14f60b1470990bc815f1c44057910f147102de25f8920801f198c000c661016e23cc1d48009135e19ec00089a9130a0a4c34f86ab107203d4911890d001e256c47882c9090e1ca2007c71508f2003a07ac00911e600044d480b7096a12dc1d489af130a0a4c34f892904821bc47fd80d58cf63be45e5874a816f23cc1d48009135e00044c282930d3e1aac06a856b10721c5423c80b7001e3d3c49440b791e60ea47c288670e6e21843d0867b00121a7c4ad93c711d22f5c9b382c9045a488c05b932081ab00246c7404580823a52004c665001100360b280a701b5002600680450c4203d4013836900a21aac21388f311660ea453a80d500020f5c11780ab23c206bc13c8d5f001208d6002841d0a1e2f92004c1f1256e04740049318845f109c06a800107ae00341b48a75008a188407a80270902014435588f311660ea422a850f147647845b181af884a1aac117823481ab00341b48a75008a1c5407a80270902109c2d28b53204640cc00280a51cd611542a680d5229a118a022c00d06d219841338a7505f2011413c8695206623ac00581ae85f3143c9354045808a23ac330800b001a1aac213836901ea099c1d881af8d56109c00688f311661acc4308a290cc203d41b38369035e0ea43e88fc914d501163558427001a0da407a826707620c4c33081af00a223cc45983a905f21b94022886110c6002c3e885531452340c3138fc923b90ec601384810e3205bc9c88d5f1746036c426850f08a20ec446b88110b390ec638c828d10090c4e1b4800d09022d32133c369035e03d405a80510cc21aac213800d11e622cc1d480010b6a2a148ef83d726c212c49c693b906260b2445282c51c56258207ac00d06d21984355842711e622cc1d480f524460f5c0d784250962099c2e890c710c20ec48ef8353195219721d8c00d11e60ea4213866101ea0f5c1b49223035e099c2e890c710c228a40288b1f0b521f449b08fc912b21a444c1426786d2003491181af084e198407a83d700a223cc1d4899d0b42099c4e98b1f0b521f444b093610d22262a133d0c710c6340c4308c5d0fd612c4212867b2592099c312436980a21984213800d11e60ea41d880f507ae10fc48988c701020da221fc4270cc20ec407a83d709621aac00688f311660ea42df843f0b42431c872885b08ce156c4d091df163e1f444ac8cb30cfa0bc22adc4270cc203d41eb800d11e60ea48728467096201442ad898304862f8221fc5bf084e19841d880f507ae12c42128051001a23cc1d487bf087e1fac4308ca5218e24242e8855b122d16fe2138661076203d41eb800d11e60ea464583530b42413486345a18cc2002a1d8c0510cc21aac213800d11e622cc2d083b107ae1094258887b14521fac3c98901170e29f448545a180a219842138913118e02042d087eb1eba301a2d0c661084e1aac00688f3116621841d88d1f16010da600590e484cf48042c441ab859208b4566406584c20b5c0328223054a2f3c14640dda1562082006c6650cc203743eb801707ae003413381ab06d236b44ce43698d46109425d80cb10c20da461f89a08a471db478141ab81ba099c0d587d7002e0f5c3518425001a12ec4e985bf13b9099e0d587d7002e0f5c351800d04ce32544e942678fae099c00b83d7001a19fc89340dd8a4606ac3eb86e101b910f637e83f39ace2a7c0a2843c81bb1f5c0d5801707ae1a8c212800d097619744308b9908c61bf41f980dd1319148e0d582670fae005c1eb86a3084a003425d893b1296252433f8c3f128111f6380919887eb055c01541ab8fae06ac3808a1883570fd43eb847d152a00342139407002e0f5c351898f0356245a1fac7d708fa2a540a18c5f002e0f5c00688930cca0fd223ec6610cca16843eb801707ae1a8c006847d233200cc54a8701206206bc27a88eb0a46002c1b345a18fae005c1eb86a3001a12ec23e803300ba01641729033152a06bc2d485a102862c046c485a10d39317e3eb8a19a3a2118a34ec00b0d39099e13387d7143223fe47f814494331f5c1338a19227a118a50cc6110c2622ae0d080048a4712ec64e8c6884cf099c33087d7002e0f5c3518425001a12ec21380510dc2317c9ca42678fae099c23e80ab1c6e38ac1128523235d224e2e388aa80e71bf4039855c8faf1f5c449842708c61b941eb842500a2198400686ab116612ec50c939499172504040890a8faf19843eb4a198fd621ee4308b008faf00341d483b107ae10943558427116612ec58088610fd61f5c33e865c8faf25646b289608e63002c683422f8e62))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec48740e594ea1c6c03883d71382039464d89c50a22183458a40e580e217c41eb900b138101c60e88071137e19244e18ae7103203944de81d100e226fc490871b10a2293c4b98d69138a1bbc87892e90a9a2bb2072c1d100e226fc4908b590c92270c38d859f02ea192c326841f03ee010c4b980e5051120661eb89c10c92270c0e88071137e1c6c4908b590bba05b419f864303e2170c3508a75103230925acc6491732270a490c071137e248420f912112e52b9e53a83d71382326c57389c492430a3c03889bf1242170c5ac89bb0bba0a944b94b598c92270c35093be92430a3c03889bf0c92270c3508a750e360f5c4e08651066607c482e8819894a09ec2b246498c921ab633389ba8c93074403889bf10321c6c39586ad0c921534321833e8d5b1cac03889bf0e3607441eb89c104f21b342e18abf02da0cf42b4822b0d59206638d88191576138c20f85df0aca0ccc32848198e360ca43248abf0c86379a324c41f0e36427c64386491f590ca638d82790d9a41bc55f407187ae270449089c30e26199c68c89bb27861714365892113861c4c1948ba3128a0f5c4e082330492092c4ae892b121e20640b784eb138a195c0384a8f8d5643341eb89c114ea2fac5b48d0d0e161f747a0492183a217944258ad51bee37044b9445188a2243a194c329138624844e28a8f14ea1202547c329124227144e184010c4221446818b591add24860e891488bcb29d454743298e2634645d18945124225741eb89c1046607444e283290e560f5c4e0871308021884603833f02da155c02186cd0bca2d6464189ba86531884200892107ae27045d1894512ba08cc19449218e260f5c4e08ba3128a2484487824b1032271464d8bd790962bf43338a3999a626ea490c71303a2097c0b7833d0e570a9c4b941d1974624840e844eb8e26137c2728afb09c60ae4275407187ae27040b785650ad228e422e807089030f5c64d89c083a30f5c4e08bd7138a074486882c50a5201ac64d8849154a289c4b982d712ba3f8c51b41d197ae27140e882c507ae270403587130e562f844df91c30ca609e42ec85df157e4f0c4dd8abb02da41bc2b484f508ba1204343892b1092169c552912b13792f865eb89c5058a2f82395cbd7138a0b143958c0312e5301e27183cb0d99300e16c8eaa8e570f5c4e0806b083a1cac4df4a8f87ae1a144e041d197ae07444e243238baa00aa0e8c32308020744194841d151e0012194c1dd07ae27044df8c9b10a2340c5ac862a86470ca41628323180634644e24c03937e2f861eb89c100d61cae3958c9a95d7199c4e14a8f85b625ca240c3d713822e8c4a28481138609e436685690b861ab622e8c1486470c8c0e8827a890301ac3508aeb151d0c8e0fc892b03ee0c9c191832907ae27045d189450ace159422e9345094a435c4e189a917ae2714716884b15aa35044b985c30d5a0b5c32589bb12ba167c2404bd785ba25ca5d1cacd0cde2e661eb89c114ea1a144258afd176226ea3f2c7e5110d2e1e0fc826906752dae1ed875696c718d40af4b5d8e0e300c9188d190c2200125a6cdab0d092b3633589c2827711bc34388530ed62d1c09d4a75924229d4563c67113512b166d082b2953f009c76d4a7592e6248454a892114ea2a7c11583d713822b144878251047e11a44c3895d05420b5c3dc89bd158e26fc38d8b5c958f36ac6064ac5924229d454f83d713822b144ae8239130e26640b782a10e024c0c34189bf149b212c2e88a4c958b248453a8b35153f0f5c4e0892b049e08f44c3843f12b92a5633789ba950b040c29f4a75924226e41eb89c1133219bc4dd8a6ba03223ea42ec85d112128ee25283d2924324844a24a3987ae270403584f50a2e271436a86d9058a3b2c5ac4a1988fe2b1a490c3d71382092c487823312ba09144c3822b1f0625ca480c1f9256d23ae09b89c4918f0b1c3c148b38a2e1c9a452cf8d16ad21ee1da8b56900b041c14c47d78df2228c03b86ed0c26145a3e8c9b907ae27043bfc46b13311ca64008206890326f438084808e3323e4315448187ae27044e286ab21a221245528a2720ee212c56a8c5310a2293c557806b042e441c213874b0f061d2437884810ec235041dd8d33013d1aee1eb89c127be0f5c4e084c30e322514122902f0d761a1c32d83bb19f51c661eb89c112e61ca4127823904a224ac4ae890f0cde440c4dd82ed0e311ca61eb89c10d0e212c55784c30e52196c2e786b08e53130c21c83bb18f51c662eb8355098642244e247158c2e2662380c3d713821bf623289988dc3251459a890e8d87005c35ec9730d3b0b747914695936a26cc81789848d233524865467f85be0cfa10fc21f1a391906429880f045e398c50542c3859e282c3da8e830efe41e2090caf5045e0b0a047c5c30bba35046dd8955011e05a4252812112b90b5602582d48bc3448c28b45bf8956323a2dac66312b616a60048b8e8b431a7c40688611afa14dc35886b5076e0a622cec9eb12d21b0c48d455b8ee233aa2a9ccf31365139e90486bc8903120425a870a890326a4261870a88cf212c56a8d8488a30f5c4e089a904963f2a0daced915f104e620e841f0e36474c1598ac5027205b440881b4887f0a8464643b18016285a1cbc00f171d0b9e17282e7000a0c740188b6a86d307841b3c04b0f1d0c4e4f089c91b76) (ReplayFast.packedGroup 6 0x12fc01540338d3626f427a83d7002a1ab44e18a7513820c0c4dc806b006605144ae86130ae215ac9d4892b133211ac34588511092214c5aa8a27101e25cc7178b95137e323c20889f30976130431a874100521f1c8c4457193760f5c3568571138523ae78e8144915737c4014853c8d5b19a435689a907ae1bf44e048199092289c519928e8eff1bec78e90dc8d370f5c4e08ba3128a00544dc89730d3626a4230877f058a0b7416b89c512ba08cc8bc86868eff1dfc4e18d3512e51a6e34d877f802a26e43bf89c5103213fc2f28849154a1aac8688709174625144258ad51c121e0c05b870a914b12fc625853e90331dfc2f28849154a34844e2477f8efe09c44df47fd881e3afa3bfc3d7138229d4394cf9913f51c560838ba08e0312fc2e78c2484e31c1413881450c1e3c5a138c7051e8609c2370cc1113311b0e3bf84508d77063c0a2436586f20d92240c255044111461eb89c114ea1a1a177c77f0d0d0a0e00a87d082d705046aa403391fe00ca038c6f715b900ce4b9913d25961844455401592e60a0c038801525960bbc487847b006500561eb89c1002a261c0b58481128a0a0c12286851092289c4258ad50c4201c4035845112ba0bbc487847b0d764b644e146bba2623e8479482c510d24a949f542ef890225141eb89c1002a261c0b582ef048a1a144258afd2122270c3339363137511461eb89c1002a261c1778481128a0914342884b084e01c494584508507271435d83d7138200544c3816b0902251412286850506212a35ec2450d0a212c5818e548d77270c17783d71032270212dc6851092289c035825a8903266433589c3152a05ac1eb89c105de293487d416b937e05ac361421985961d5a0b5c16b12ba0f5c4e0821914ea326c4258015130e0bbc58186bb137601c4945890f279a120235dc3d71382266462c82ee8433270c10c801507ae05ac4ae89c1130e093c12282510dc224aa10cc16b12ba0864335894510962c0c177842700e24a2c394421982d625744df870f111a27141eb89c10e2a0bba0b5c6bd128a2b3400a898707ae270403582ef047226fc380868710962b544248aa510aa1cdc36182c90d4242545778b430d9e14a410c86bb0de21c2c3fe878b02d61412380c70105dd1af61eb89c105de1af44e188198cce26ec37ecc5913311af61eb89c105de1bf400a898705260f5c4e0823914590bbe17789c512e61af409b89be8d7b2b1c4a28015130e0f5c40089c3138226a435e8495892a1a12400c66913511cae45286b28d8723ac4b946bd802a261c1eb89c1048a074a319c47116dd0bbe4d486330ad61af434f82ee8d7b26a434dc669138518ce33689ba8ae3270453a888485df29d41eb89c10a521a144258afd15aa26ec0058b01180a2d5c1dc857083a719c44a2407180e2270c53a8511138a005428781d309ea13ac749897305de18c63918a6305190bbe28889c500e2270c53a801503a609ec27a84eb1d2608a40c492f1137901c603882ef12ba00544c383d7138214444e2827b03a613d403582450d4a1a1494288490bfe2a944de84e597c606247f742ef802a261c1eb89c10a22271427a806b059219ac4a28c632179074e13d81d305de25ca0e9c27b09ea00544c389c509ca25740e98849154a18763528b4289d70f5c4e0806b219a336a272c2e912e51206337894483a70f5c4e08015245a261a038c66b128900561eb89c100e217c400a84f50d7a271449081d30e26270c8668a752509074e24083d713821af44e2801509ea01c42f8827b03a60d0419f822b250a1a6c15390d089030f5c4e086bd138a01c400a84f50be22e8c4a2816f121e092c942869b1a6a434200ac0150d862712072c7b505a5005607289bf002a270c2e384e480c3097c5c0401580c21c4c39583d713822e8c4a2801502de243c125814b09be15544d488011d6e11a4429876b201a02fa00ac0e5137e0f5c4e0801517ae1a1200ac71300c21b3c0728071174625141eb89c104660924125895d1256243c32b84eb190e159420c801523fa18740c3916080c30f5c4e08ba3128a170c27289c30e2601842408249049624ac48784eb0f8226a487d899880c3170c27289c301ca26fc425806115fa05b42f18a3880c3170c27289c30e2603944df80710be221444248d03154a01842b284010c49018638980e5137e0f5c4e0806b15f6209403044e581ca26fc03885f11746251434f8a7507ae27046128685109621444248ad51a062a943598297151d039603883d713821c6c07285c30c6213944e18819094a18cc837855f0bba117460b89ba8c6701c427a8633138a183c28b463380e2039427289c30d4229d42f883d7250a2702272c6310c661c6c2ef8abf157613940b6833f0aca24860ec814707fa001240cc6a114ea03942e183d7184a2702072c99907ae270407289bb1732270c40c892109be26a453e8a57201124860728b9913861c6c39548198e362e8c4a283d7138208cc124824b12ba24ac4878d2302de13ac8fe92550a991cae39586cc8f8b1a1c324c0391095153638d87c5190d03960728aea83a307e46ff40e58e3601c42f883d713822e8c4a283030a5229d435080e5137a181c2cf8175138a048c0b39285193613d4425885315aa1dac4b984a10aca159c32a84a503f207dc6128c711256435c2e7829713521c2c3bc815f16e2)) (q (ReplayFast.packedGroup 6 0xfe41f7828502260cc41cb84990bba06920cbc2ed032d11b604082b688c705ac1768463032f0a3400b819688c700042f889eb05da08a41118cf5045618445cd89e082d70bb400b805b0c6205ac9cf913c82d70bb46cf81a102d50afe2bf866f236905ae02d816b265e0bb4111822900b218640c6862f1ffe067c2bf8345057d10f69bd8017238d104e00085f113d6088c1158b9a834b00041118229031a486483f81a50c9e1c9a044c08900f10ea609785e8872f000437588b30de50be6381856485e3094448e42838c1e00120a1c001132a39744ab899113264e345b4886f15ea19b49858a04812313e42538c69101a1fac6b2939512910146475877e80371bb4008822103ae0512000c00108c5004637493330289003e00d89a08013005c01940018cc61984000865f00220024028800f087a16d46e989af0b5626b2000c6630122050c000866100a2003c2da85a9136226bc4948985000e42ba048c65f00021984028800f0b6a00440048663136220e44d78929135a024444d89428003198c02885a9017a0bc45c7800105050bc62d480bd130a19844d68051135e1b9400a800f0b6a26ac17881431362001c5da93c085e3198400785b50cbe10f40088731075108b627c91411c3d014633185a9171e01444c286e5002a003c2da8665128608b477a85cb05e20ea468389ab08f2286a178c43d001e16d4332894300a226149af89b080a3003c05e892900a21c5c2d28db3121a16d417c86651286197c00883a90cfa237c77a4051801e16d417c83a90cfa1b9400a8c9313622e3c33089ad19a60144178881285f30b7423e4265930a129c4c44261927e250471a891e832f2f3c0898cce80e711b430d40659b761acc4a382931311003e331800e80a33b8c5d8400f8dca099432f866100a200440048929001e01944c2826105ae2c849638011001200543518889016224344cb931b048e007c17c81971832152c3c040658cbe00440048ef50dca005435180510cc23d944d8807300220ea4149800b1fe5003e132865f0022002449486e5002a1a8c0288065130a003c1498c191e9d019632f8011001219843728bc310721c5c03242658cbe099420992530dca004400480bd08260e5c03983a91e3626bc33d8c19130a01441498dd319690e5e3328943163e0e5a209c6610022002420988f30a35104e00880090cc226b44d885d10dca00543518c190d6221844328a29101e104c28dcb1f1071104e008800913561b9460c8661135a174405e898505da15b4881899705561efa1ebc14522790a0e332894283a705441658314820f118c4be4085875227b200ac015278600ce4b98085137e00cc27589c2810b02144dd8ba3128a2054083408595d600ce3508015810a251420989c30066261c1eb89c103a600544dc828309270914035902f0d0e130425f8849154a1c2c0e688fe882702144a2810710962bf44cc8667137629f440043e981422fda10ed14f0451033e0558e3708b60ddc55b8e2b0452033c10e80ed1a490bbe05a8d3b013620fa083c3d7138200cc4c38245002a0bbc4dc408587ae270400a89b90066261c042890f08de094408388490d0d041e0198987002a26e4042890f02b20f5c4e0825108de074c0358aa5039a041c4e186871096214c57a8ad5101e2c243a5829f063335f475486f0820f2a9408382c50825041e1eb89c1002a26e4019898700d6074c0e68085121e1b645378aef0632041c4e143198066261c00a89b902b20f5c4e0825108de074c0358687208a214c407829f91ba078e5f69280820f00cc4c38015137205641eb89c104a211bc0ff86ab0d0e214c42a876b101e1cdc18c831507d21e243d387e1053e00b4083810b0a7e188c20a863303c5114603588b6810b00543e8808510c22bd42288acc810b19c40ff80150cde26ec33589c31832021435a41d3892625140e98a94888305441fa41d387ae27040e986fd1351021605a83d7138200544dc89a908c200cc4c38a751b9237e414a884b155e2b5435885d70e821d6452880850881074e0e98493938a0f5c4e08033130e09144b9849313861a6c275851b137d1a6e4dd849315d513ae37b83f289270f5c4e0801513721b0c019898707ae124c4e04033802a26e41eb89c10d3626f435689c314ea00cc141868710a2340c4b984eb138a4ca416e86f3137e17c42e386e089d700544dc83d70d5a270c4e08a750d3626f4141868710962b545d189450d42382405b86cf09d626fc3858849154a2bf403588ff024632b44ae8bb1137624862cf8bc091ff15c42f2c4fd0f0513ae35690d113860f5c00a89c114ea0a0c343884b15aa26e475a801509d626e44e284ff0d5a270c5d1894507ae270453a82830d0e212c56a90d110922a945748e09005513ae35689c307ae00544e08a7505061a1c86889b9138a214c4078849154a01ac275903513e62662275c3d7002a1ab44e189c121a229d41418687174625144258ad513723824429880f09d637c438584bf0a6d13ae35689c307ae00544e08a7505061a1c4248aa5137227148688ae90f0500ce2758033138913ae00a86ad219a13ac09184f507ae270c5d189451372270403585e50ae3212c4248ad5154a164c36a44eb8ae20054019852707fa1a6c4de837907aa1ab44e284f507ae270c53a89c1137212644cc89bf161a323c27581050252) (ReplayFast.packedGroup 6 0x4c342d5488d8dee22320e4cabf03910c86190810693474c4c0834999a62a152a4c8d1cb0b51261e92e847c92fb46ac2d249739fe2041a4b3d20d020d25768b48084929f47ac0834945a52e02121a2c3451e0d24d6930865e91d708ac44d8e0b127e092c6218908909b352444b40d39c16226c115892b048a092c48480d3188626323bdc06b11f6323c586884910a6130425f8aa5101e40d446040d3925609144c180d31256091412589091312382c44d910311d60b1449a444ba20628ac47540d39256091412589091c16226c11580d312da35e4881894511d5034e22580d3125609144c4898308d61a0c4248aa5113621344c9855d0ef52136225892b048a26244c1846b0d062124552889b0d5625b407b877b9a424a5a225c92b048a26244c1846b0d062144527824b121201ac44d84f502b702ac50140d3925609144c4898308d61a0c4288a4f04962424035889b131e02ac06984f520f6116a069c89b1256091412589091306263c0558989082211ac3418853101e21445aa85811c1608ac4f98c89029612940ad836b173a0e4400e8c4f01a611dc225884d04ca127624e801482b724ac12289831312263c235868310a6203c4f98e0b0326092c4288b55191204140ad81291212226c49a88ea82b7056c3bd873f0042436c625492b928e226c705893f04a2240c4a0892b2206382c44d822b127e094448180ab22664c3c03582c5126a0dac57188fa928b051c1fc8b9e926b382c44d81830156116c80d8baf11f64a5c55380149257226c705893f04a223ac48144a3894600522aec6f70aba4e4a00bc93f04a2240c705889b0456005c945827b1af224f200bc90f1136251c00b935d01ee00cc425830f91f6250200bc017002a104c4a3893f121e4c3c035889b12564a5c9a884f910e632d4407830f128211ac29c492b81ee24f248cc94d219e0bfa00bc93f087a0944481930f1136005c94b935d00d602ac8148947128211ac34188511092293c5528ddd0b15243e4a885ab048a264a479c45b07da0dea475c0ab04c6089246fc0ab276d236e21e89e70b5642144f048b38c9e192c0f885b685df10f44b48f6f0d61022698c80888003000417748b180023a122cec0010b39154e00085528d2b000434a489b80023af2444c001156120fe0008af685ef000417b480180022b8233ac0010ce91f46000883e8f4f000460d477f80023eca3acc001153100d600080348e630004509472780024e3a392c00127551c8600092f48e3f00049a7471d8002435238bc00118f91bf6000913e8de700048ed46e980024872373c00113ed1b9600091fe8dc300048f846c3800246fa356c0010dcd1a6e00088da8ce70004769466580023a22331c001116109fe000827e8cc3000438f465f800224d231ec001139918c600089908c5f0004392427d800209f2311c00112cd186e00089e48b77000438e45b780021c822dac0010ce516ae00089ea8b5300044d144838002120a2d2c0011365152e000894e8a47000448c451b8002277a23ec00113ad11e600085ba88c700042db4433800247fc5f1921c88272544255894687af0a540ab8c9e80672b5400b803325262a5c4ba439784a22d4216acb53000908de1a98cfc834b00048968967046e26420d0c00101ee25f20cbc00113d627644f389b51d7639a207bc19705da08a407b8189072e0682032c00b00c9068607b82ed045206840c38223045605ac21e91d90d0a212c4288ad51a060b5489e855d0be2069438383d727f5069600082d50aba05ac07b82ed04520684111822b030e1a144258ad515fa476400b8033034a1c9a16ac0f705da08a40c48144834b39e49c7922f1b760d1a0d0c00105da08a407b8187126a05ac9d589eb0312005c21e839713ca068489e855d0be20b543838991034a30c433888351aee10ca16ac00113ca05ac00b819f00650686000816b01ee0bb41148189072e279400b80330a2e067a07bc0f705da08a4146818d24320b540d043d79ef247e2106c00118ba2bd43428a9881ef00040b582ed0446005c02e805907ae4614142828d06620834089827f0ce603dc99143d780b2017417680170c6243b216ac1450002486409b82ed0446098c12b8229030e08ac0b58211002e00cc21e913d0c1a001409183d7001601944308af50d0a44fc16a43d78826278216ac001002e00cc367843d13d64eac4ef8991139a37f448c86b302b2218c31e882f20ea0b521cbc60707ad067e000843d13d6275c88089cc82d7333c0b582ed051a065c114819f230a061c90c81a199da0e5c00283fd07f6116a0cfc16b032e0bb414682290342067c02e8f270319068667681a11495067e00082ed044608a467a90ed227a0cc48ad416b85da0a340cb8229033e118c000827102d6065c0cf8113026e037c14782ed044608a400b805d00b2075c0c480f7227a13d41bd845708ba11e412c917288f3000400b8033087a09fc63c8dc90d6a1f3c42d85231365118e0c686070932167c89e83f9273e44420cfc1130bba0bb41118229230a061c83f819f0afe051489e845b0c1a29c20d2c001168105ae176828d05da065c231913d02d6005c06f81a5050a044c07b851105da08a40c4805d09ea0dec00082ed044608ac4f5845708ba1a2c42587750cda005c019843d136a306478141a585da065c1118463207244f40b580050a2e))) (q (q (ReplayFast.packedGroup 6 0x288c1748432956f18c42a586a50dae2bbc55b85f108821bc43739268956f1a940e688d50dad2ad62a58a95156212942d48aa30cbe29f46b18c85102619642918a271fa2188c444821295631c449364aad9446182c8454aa79aea16a2551c711054e23ac89b86cd0c12498a54ac63d1527117c2d44a8f884e18f42918a758fa2026c69d4a4b8906114a511c51d0a320012495cab50b5123ae3888ce08feb091c29147cb812e0a323e4c56b0e4a1bde33485a48dcf152c3738673112e197a35dc56b0e4a12a4345c6f707e6041a059c0b3009a19ac8ec45e1884a1fd22aec91702b2272a222cc57131d02ce05984448a634f8c57982550e0a270435d44a98c36171423e43f58df20fd2222c00b082703dc4bf42d59436246a155c5c70c3505460198151128d01360198947009a25340a8c137127901360a8884b15aa1884026894905aa254400482ab248905462a581510d090fd62f086ec85ab01343338948855712c4209404d82a20134365854a82a30b1c531893f0a96226c705825124ce240a026c56b26e100ce4a080330b8600242a5846b14c614a4069893f058e1a1c425885110a62bd456a8d03101e36ec4a8804d1c620544556894c82a311ac2088445095101362a58a63127e002401985c308d614a4069868710962b546dd895110a6203c4288b551a060b1c2c084f509f613dc695894d08220132032c7cd11d500ce00486a90a9611ac531852901a60b1c0a8894d0c0e0aac27a8d2b12a21a1c4258ad50066019452592cb0b3e0b52155c54b08d6298c29480d319be0aac00486a90a9611ac531852901a601ac29b840107ea2544343884b15aa428403284138cda250a1fac2c702a2253469586f715ba0ab40a242ab8a52002420984a70cd2250a0a8c54b08d6298c29480d3127e0b1c2c0800908221a2c428885315ea340c5aa880f055638c43e589f3088a129c0a88159095217141fa870b005e17dc39e87c91c6a00841ac44a98a6217dc60842ab8a9611ac3458853101e21445aa8d03082213ec27b855d009b0134511873b0ea21f3425482ab11d7008474d44a9895229d22aec4f709f6152c235868b10a6203c2088a8f07eb17241fa448788d610444f984870a7d0b1e4a082c714c6152c2ae8821149e2bf442888eb1136005c495888d0cd2400a475c6850a9515762a58a630aba214447580170d0923ae2ae88510a961a14531893f1526152a2aeca4111d624f2059c6f70aba02cc0a248eb80121aa42a582c714c62a5455184eb12a21a144258ad511d508de25382369547152c4a5894900d6253474b93ed1e8232441be8bf8952b298c2a5889b002e13c44954a93913624ac12886f9163a240a163c2c7127918063008a92858f2a54531893f0a9601ac00484eb12a2005c0b58aa31276173c09b89470826429c578884b1092214c56a8a27101e31c414a870b04260b1c184878309ee14e2551ca9514c6152c00b854b12a200243548c25026e104a54ac94b14c6152c74b8667127a005c0b589fb1bb224ea547c53f17da29d6256802a94c7152c53a8947061e2a3c3828a62951f212c56a8a75001225345478a94953335c47658888952f05bc23d857c94c70fcc49e42e591121c1c17281ed14c52a564a8841324892a3e4288a4f0a9601ac028919094eb3f0c7914a6384563df46b84a5d828a02c49094a5783fe268a348c8110d21289631383b70c5523ae00483f30e0601921b2c5a7030e0d9236fc06b225d075603681d517cd0b06035893f01a623ac44d824b131a2424449928b0156277c27a85110a0e0b043548995058a17fc65e86de93bf09ec945489386d64262048c42701211a8621e86a0839f09540e7467d8cfa28921ebc4c107ad138658e84e08faf10947624267928a2f1210fc6a904cd086e10d821e85ff171c17f4527a752277a278c2ed0fad10be287842e890b121429344e9890a13c224dc48509d10e9e24283a6875712141d540158936005224fc49f002920ce84b8014812f025c00a40e981d200521d1c3a30029134e269801489b7136c00a40eb81d60052078c0f10029135626a801487430e8400a44d989b2005228ec51d0029143628680148a13142400a45078a0e0052268c4d10029133e2678014899b133400a44cb8996005228cc51900290e7e1cf8014838f171c29486210d5617cc21e84110c4a224c00486750b021b944198aa50daa13fc38481c721cd2946355843d1c112936355843d195d0f461bb90d8870b0f241e8438387060e12048c4250121147e2b5851e8d433c642d545778d564d5a249c6e90aed0cc6350849280bf1a9c02f40638662018a51ac6a514691e5634f87949473109c9ca4a3380ba2cda116c6a3045928b62428bde81ab1a9c06a47018d421c0234ac43d0d2928ae38d8d46943b00fc7754a1ba36e16aa456c4691159284e3798e02940b3e542d546478c8e1692501d3f70b550d1e1a385aa91e319f447849f7a5ba16a24f6c6f3253908de232823684cf1094133463384a618ca3edc7050fb527ae1228a1c80cf3b3403346058cf618124f2c6a71df1277e79d8e66915f22bc28d42b593820ad24ebc7131865273613d8c36938b0b7c7cb4061a3fa01823ebc1370fad270e12a9210823700c408d481783ae205a4e0c705253126fe3549074937b09a452e49bb88f62d124dcc4a71ac926ce2d18aa29353) (ReplayFast.packedGroup 6 0x2c1558a93010a1ba445480dd02be059c0ba85ca82bf0bdc2d2842515261ba4354873901e614a410088a90606173c38587790556188c17b81070b4a10940058a93010a1ba40bc865f01ba170c57381750246057c16d86ab0eca16a41e88b3b15d6148c3bf823b003e030c04d8b0981da0522575c2db0e362f9423d841f0ac629ec2744ae7884a021437485cb8a3642ac92c40dd81ba2b72100c00b02f22a4c37482f70b4a172c21286a90cde4454444829701060802478c2ab01e61c6c00585c30be222c42cf81750c9a192c09181f7083e235402180f915c922a60bc865f152602142e586230c6222a488a417995260214155800b05ee169421281070c4603cc2d68179116219bc5e98b530a96001447881b90c6105e6155800b0b5a2a4c374808505ee1694258810701e605e43378bd316a600140dc87170dfa13ba0dcc5ad0e3607e40b38b2b1c3105e6155800b0b5a2a4c17b85a5084a041c07985c315ce1c6c0fc8b2b16f2448457681b902da05e2573c6e9010a1c5c5bb8d3695270aac083813701e523ce22e8e290efd209e159841f17c9085622d821508a5205e1188522842b11ec04d852304620852089c507002a127c0898f2108b60d261a48eb28fb709c4374468b826e041a17bc66d05ed14d6601810687df0b1419f833b02de09f20dcc71b035e16b40fc8d09004a2de40eb81b88733448408342f78cd21c92079c0f307322c2217ac71d0aa64f02008c6fb19ba0b8c00888170a690676153810682b301dc08340f382b202141cc80f303390bce0ac808505e61a2c2d542f382b2021407982f30a960e64337847c85e71aac00485a50c621aa41498c4103421c720cec0090d5211f431e85c30cde19b488c91150b4a12ac3ed83ef04e218c437e8799188232e4291871d045619cc0558223044a197c07e82f505e6067417b860d22ea23cc32747db801218f425585ad0cbe09c4307c6fd15cd0fbe004866d0b4a109431e84ab0cde15fc1a683ef0c1e09c40a286310dfa33143cc8c4110c2148c38e87eb092210e21f7c66d0a36209c38287db1706192c1f7871e904f15fc1a680090b4a109431e84ab0c62331443087eb152610e2079c159010a0024354839908fa18f43379119222a0aac255859f0c0e03cc38286fd0dce32e23deca950b4905661cc8b0902b20e6423e859f15d6209c32f810716a61694352863d162a109455687bd163f300c3e54ac38946127c1e18ac2916713d428e8a230a6e352420088b2955b0f445568b7c962b11f42cf865f16a6170c2d286a50c7a2a5488c87bd0976300c58a87eb10c237046384b15897610e41a682be904f0e644138b09855644624d9c1871cbd209e1cc847d0d9e0564413878515d62c241628bd30b462d4c0028107027b367c1468377027a050422d47858b461ba44d981870f0a2f02584c47d17a6168c2d2911916a62c2400286231366061c3c2c0b10f092c2631e84bb03f211f42e1866f0a96168c3528b53000a2c242f887950c9e4f6432e8421084a0f244198a23093d2c2669b84ef10de0a3c3c9810705b631244f8cf550a45209e0ac839908fa19bc2a58631104e225c3118c1d222d209e318847d0cde152c36786090f4a188c38b89f122311e96083872100310566575839908fa1e9408388270cce16ac2e7863d0b4a1b3c37288b108fa199c2d584bb0d4a2c2414784ef058a1c5c881852316da19bc0ac4b0996122ef42774b098c620a4c88a4a3d8b5a2de432681d90509209e1cc847d0cce0e6423e8aeb0f4a209c2d2851b020e19bc2a588b10c7a16ac51e862305ae09741118d79016248f4511828d000a0e8c0758373002a38fc1a54a3d8d4a28f44368709195a1d2c5728c53052e020c104c8610f26082251ec5cf0d4a2b54629870b147a1c246568782947b41a443748278a361db42d247a595d6169435283990c7a197c3d287bd88fa19bc88c91150dfa12ec57347a58a361e949788211060618f427f84fd1416473a3d2c1070a361b3c3728aeb0b4a18f431187bd058a0b349788d6909fa2084413875116061e943af8a3d0a96222457bc2171eaa027a2f2d2f109fe1792445c6e904be31e48bf888a95e70eb48aa4af18cde152a575c3990cda11f2573c6731971056631881590a961bf41218c9f041613fc27e807d00551eb600f87ac95c723845ee485789b6215a570c4150a6d2b762cf87c8959b13e42d04aa7872a005243bc6a50d75215e26c80428f9335a428d46bb839a2bbc3c1449188ba38da1ccc56b0e4a041c3e484270d760214352863d0732146c37288b110ee0b1469a86310e2e0b2416588570a462db424890270a9512460ac939b048602043b2886d017e1c2424880a090af2f9c715854b0456215c2c248778d7602141cc87bda39e146a2dcc5b90c451db631e84f9084a2fca1ccc56b0e4a1f2435d87bd152a18f42538425010a13e408386a5154e1f9c557876d1752202c2468f030dd20e6406f887700de18c2553c9b90b511ef62b58725020e1f2435d84a90cd61ef41628aa7156a34d438b4ab5819e02ac5f18a22954f170c335854b0a462a9c3188acd0e2d2a9e335854b0b522a8c642865e8f7b15ac25487c90e4a041c35d80850b9a18f42e1854b154e1ef44378ab50c622adc37484330a462b365638a23151e4e6c3b24ac797a60ba40c4827f044110ce37480cf0156)) (q (ReplayFast.packedGroup 6 0x144c04289210a361b944588d2110de31742c1836b1c3a2f420bac0f3024a150c2a284f5094a170c2d285070a2209ec2898425010a05f457d81eb0ca23524372817482fb170c156808501ba1c942d589210a3634840be810683eb010401e84e882fb3f3c43641758d5219743fb848f091a037c2de9083058a0a34083412582fa037407985c3024a1c9426781750d524a2c44686e50b4a133c212847d094a16a43bf937482eb1694267842515f61c3c25285a9006a4a2c0ba85230efe00146a4843903d61fb4328864d16aa10042d38e510cbd05d605885a90b4a129494580ff08b623cc291855106d610e43f68b551d5e197c0fa8b5e82c30ddc1a541258cce03740be85a5094a047c31880f3087a16ac10a81d7024a001449081750a36021437288b1020e1c842e78585084a208454885011f9d049607980dd023e129402c80b102c209e4381812484f3146c2d58085020e1c84114822304f231c44308c5d0db909e637e82570319058606e80b102fa03cc2e1811f04f2058408a81490e42041a13cc59f042a075c27483cd0afe19bc2bc8723020d0856252928b0a4601042d585a50c62041c3908285051e3f4c638854b26fe21820bec17d01e505d607e84d6823f03cc08f85a502ea05f626f866d0e4905d608f85a505ee03cc38d87c107dd047e17b80f30e36037408f817502fa159420e91fd067a097c1f7417d81e605d40b783ee82eb047c17b80f30e3603740ba888d099e2bec354842503ee05f40b3816f0aae148c1948d490dca085419d822b04aa3fb42a5417d81e605d457d81f701ba047c38d8215067d05d608f842705ee03cc38d80dd0b861c942d582df04f2167c0ba91fd02ce224419e825502ce167c38d8b7d14c205f42bf42df8e4a047c17b80f30e3603742e189c105be0c7432a8b790aae19fa18ec6e5084e07e40fb802703ae3b6c291877f06390b7e3728085084e16b40138edb0a461dfc16f81f703ae0c7657884250b5610f41f542df8b5a197c2d480271db6148c00f84270efe146c38d8af10102091c08382d7067e052c2aa80c521c21da210ac2d7020d075e26684d10085047e21382f701e603740eb93430e4a085408f82a3020d047e213811f05be009c76d877f0a46146c4e0808511621b949a185ab00861334337854b0102287c7ae42dfa51609742d681d1004a20ac021421581e64d0c39282f701ba170c13c91fd0032167c5be8a610afe19bc72641d781ba109c17b80f30e36170c1e8854703ae2f041708167016200642b28acb16fa107c0be8f1083af151c17b80f30e3603742e189c1042a075c945825d03f2009441d8b78842b0b7c18e8b7883af151c06e80f30e36170c0eb864b0c9a10740f8832d204200120ebc0f301ba1e5c0eb8215020d1e5e06e8bb307dd151e1e880f301ba16b40138edb07dd0f460ce872484f303cc20e871b0b86182413c864b0b3e1c9217bc0f301ba170c17b8725033a1c6c3668afb0a8e150c13c81f707fa47f419f42f781e603743f482df03e2328c17b866d0efd0bde07987e901ba0b7c0f88ca30e36170c1e8879705ed0f4606e83d10b5a197c3f480f30a0e16a416f81f11946148c00f84810a96091c1f784a50cda16940408425087645f43f847e984f603ca1e8c0dd0b8603cc38d83d123fa144c00281f1194619543cbc54307df057c08343d1883a0ff4325432f883a41ba0afc0f301ba170c16b815f050a0b5c38d9121083e0a340788507042a005417b839f0009074638d81d082bf170c55880dd0e4a03cc0af8ab101ee1c6c19793cb0b5a07e44e28b78865f448420f8ab10cde152c2d5871b0a46197c123821505ee09ec2b2855f0296117423985a90b4a007c0408e4685ef07c40eb8650842b448420f82d70e36446c114832f0cf211342b2415f991a03760af866f01b9080626684d122520852096cc030679037609680f3020e03740af86670b560aac38d8009010a23c431185c302f2080426684d12242010c0fb82150b3e16b428d83ef1089085638d8d950caa300c7d642018c46152c06e8009010a04b4079810702be199c2d582ab05ee16942e18201058a08541e885230fd21e5c52785cb15ba05d428d8507093e2cc436ec58b06d6116a2e5c0f10a1a127a1e8c71b02de0a1c1e880050a1a09dc2b2841f22410f460b7871b03e22d2c23d8678850f10742848564842b037400480850c46080416682c50a9604b4079810702be199c2d582ab0e36170c147829715ca1d2c1ea821502de2bb4002827781e20a1a10ac71b042a00140dc816704fa0cf210ac00903e20cec13e8bd3147908062e180f3020e04b40af80dd0cce16ac15581790c46002404288f114c905e62a5871b0c46222411885ad03f2148c6ca8c031d95057e09680dd020e03cc2e187250952133c558412d81ba0024374862301e6170c318871702be152c44d81790e4a12a4267870f0d9a0a3c0968f910f2105e6311815f01ba002404291170a963074318415f8cd619bc39240dd81ba057c88b84a882bf057c318810701ba16ac17b85a5084a1aa431180f3026e19ac04286e90a961ce43cf93c882bf041c06e85ab05ee169421286a90c4603cc2e182a70e26199c33586cd0952152c57d84e30fb607dc5d4879102be05bc4f8415f8e721e7c576833f1c32001413b82c510d21b7410a40dd85ee169421280f30b86) (q (ReplayFast.packedGroup 6 0x4d540d6895d003a26444c3893b049622240c9889b0456257c15882c502510ac63118991008e4d544af88fb10922a94156c1ad0e1a2572094c8fb10a6203c4288d03082211ac1818279191e27cc0a5810502520ce40ee8c3b0ba622aa13cc4ff09fa1b4c1b4862a835b188c02393551322261c0d6895f03f711ac50741ad913606b44b486fb0c4600746b8822b02de07ea0d6c0090c46011c9aa801d130e26446b8889b045606b44af816f0e0e07ee090833c835b1a8c23584ab05f5011e00e8889113608ac0fc804712d61c1419d812185ba2552031c849154a13e42558120808f261c31189911ae208ac00e889b111207e495b895f11f6212c0238b5b1b5225a2023c9870c4626446b8822b003a226c44481f9256e257c47d8853101e2124552884b15aa2abc23584a500c6052c29c853f09f210040d68fbd008d06b644d86231ae205a4252888903f22644162832b035a2afc26a920512fa17c46178a6e835b188c035843d12d21b5c6618d4080c7188c4c88d710456007444d888903f24adc4af88fb10962b541a18711008f10f45808968803b188c4c3893b1ae201ac444889b051e0074023896503f2169c4b1806312be27ac0b7871b058a06b44ae81b7087a25a40fd8385042b44844aa41fb8e3605bc0fd84f508f619120fdc623058a1b7c12482d912a906de38d8abb05760a9c55f9343083e48e4156921f0a9906b66b8889b02de0b9428b81ad083a0b9c17c4063913607ec0db4047851e264431189871136011c4af88fb10962b540fd8214808f226c0fd889b0c42188c6b8816f051e26444c38969042a21844318a2915ea340c341845d0afa257493c85f5070e3bca00ec28f1322188c4c3804712c600749aa806312d217449208214803b261c4c886231ae2226c444822b03f209e40e18abb0572100420f8cd512be0074235866912fa0d4c730839284f3222444d81f90c4624ec6b881b712be27ac0b7871b056106de4b4828f1322188c2358d42808f261c3118d711112226c1158047036e05bc0b18169066e0c7c199895f063a35246708dc5157e04620dbc047130e188c6b88889113606dc4af8279063a238c1628889113607e44af828f1322188c03588fb1096212456a8aa5065a4e1c55d85c3087a1acc4b4432d9112226c0fc8dc50be2181c69b895c863b2644311846b003a0a3c9aa88fb0822212c4288ad516aa08541c98353231909e64c8862308d60a3c47d884b15aa09e49aa86bf042909e644d828f0c461c446a18968836f222444d822b04f207b40c2910b036d09e614789910c46261c6b8889b04f21c4c38d843d12d24d542e886b310c22bd434190fb08ba0bde4ad82df84f610bc50842798c46222444d8279153207e4158cd2d1806255213cc6231ae2226c13c845d1f6e4e448ab42798c464d5414789870d06212c56a8063042b10f46c9896880c707ec44d40479112226c1158a7300c6011c0ee81f90666226c4c3828f0c464d540fd821484931174110c27b0ac508564c88623087a25a42e886b310c2218c57a8d030d0623ec316845d12be100413d856683f70a9c4aa41f58e262bec2b441c38e2207e477085df157e2aec12041c193ba171c4f041b383fe092449a41a9945e27a20bac43d0b56243c94240cb819612a4155911681e7109400a40d1a58e034206ec45b0452062413d40d198ca088a065c0dd01e605d406581a90cda16940d9870301a106ce0ba8085116203cc06e811f0196199c37285ab03524a2c291843d0a3618c40d987930cde4f342a541b38b9e2184437817d212a1b5c36a83d5020e232c391858b051e20845818eed15e106a628d84f50a22141c04286e51a4221b43368552830716b40f7864c81fb025c24f40d18dda227430680fc8197032c08f80dd01e6170c392870f0d9a0344287841d00b61c3c2b280691f710346392866b02ea03740798725111a034430f80050b86032c38786cd023e07d40c181c1083e0af432582eb036606a411041838b8603cc0ba872501961c3c36680dd111a034430f81c30ca103460ba80dd01e61c942e180cb0e1e1b3408f81f503de060c2e1870f00b21b340fd8107223e0ac4390841f20fe03441108263089a3cd20fdc70f038619520fac70f08c601140e0417582ea1c9406e8921020e0374175813c83d700146a48ea482eb032c2e180f30e1e1b340ba82af020d05d62e180cb01e61c3c36681750387107c0e0d11f020d05d62e180cb01e61c3c06e81750ca219546a4858f246615940a388e682eb170c079811f0e1e032c366812501ba05d40f78005030e09ec919856482eb170c079811f0e1e032c36680dd20ae07ec31b8059055a062406891631d4903462b2855f1f72034499f412580ba107430486510c96070c2d381fa819703cc065812501ba16a426784df0b4a109435584a5223201a43bf8d62819703cc092841d023e03742e1872501960174304859f09323cec327837503f607042bf866d14c1032e092805d00b6037407989cd023e04940ba851b0dca02142d585cf0d4a0f5431885a502fa032c08f812507aa05d404284a50dca22c439280f30a5219bc2d580850c621bf43d3821909dd05f6430886f15c505d60798125083a017408f80dd0b860024381888d0c1a1c94878864b0b5a106c27081f4824b037407981250a8205d426584df09ba1c941d384f50a22) (ReplayFast.packedGroup 6 0x13c333895d0b8616ac01e828f1bca216c55281cb006200742a582310a46226c0b7861b0dd217b402ecc230796017201ec89b11120074020854b0462148c027895d0dd2186c33385ab0a6a05bc2e1822b0c7600f40218841079609244368ad5020e09dc86382e78cda1692124cc2300bb13d4124404f8cce226c020871f111208ac02781f90bb61c1408c404f8b56226c020871f003a152c1188523111208ac30d804f0c7a0174173814480bb170c30d822b11362224020801d0a9608c4291871f009e18f42d580091b76218c681805d03ba16a42088db50c51017630d822b11362224020801d0a9608c4291871f009e18f42d5805d02c20014173c0570587146c0e385a882c3058c62480a903964b0c0a4405d8c3608ac44d8889008200742a582310a461c7c027863d0b560f141e785a9038e146c02b8161000a31246cf8c4680af184c9d4404f82de1c1c1a0811b03da145c2b283cb084501062e1801d1112226c02b8041009a08cc11885230cce017428a816f0e0e0444161804f0ddd0b0e28a83f110821592088c1f303964c0202ec01d009a08cc2d582310a46186c44d800907aa0174181863d0b52051409485a508ee2a840888454825310442558dbb10ca203c43087eb08be109463493a30a7e13ec6254041858616a402080570586186c20885290dd225742e188890326226c18180550cce16ac2dd81c70a3604a45b984c105cd04a644485a30b860074020895d1bde0b0c2a582310a461ba444d822b09ea04a404a847712fa12ec14082ef858a046c00a42e798462dcc43884bf1a0623e431442c380ae01042e1801d04664d544c882bb9fba0902141c41108d614a421e89510b7623ec61d884b03ba2b546cd8342848323ec54d8c108083257402b801d008208cc9aa89470cce254412082ff085e252a120c97d003a0104119889b1112251c33389511ae205bc4ae805726aa1ba40c983030bea4f3c1208121008621041d684190ac2264422e90fb19de21442628d03042b23e4664412192ba17d435286e91112226c11581f30396264419c90fb058a2aa2020c6e912ba015c00e8889113608ac30d854b0c7a08c4291816f042a178c2d580550cda25f412080410086210420c824880831ba42e1804103e604841408dcb094a12c4553424988f61582120c4f50a1212c45b9421580ae00f601f803d0cce17b2094c5a306f23eda047c2bb0481015e2e1801d1112226c11581f90b5a17642ee85db00ae023c094854b0c7a08c451585228253222444d81f9003a08ac6b882331456251a047c6e912ba03e421e88890b5a226c0fc801d0606023c119823f12a2264423588fb109621244298ad5154a203c05b8cad1181023e115854b0b5608c42918169011e048428c8b5311620a046e584a5072a1274075810682430b141cc8338811f37bc5a988b080af08ac026870504660464027c2dd020d007644d88890456188c6b8801d00ae25940fc85ad009e25ac38286d1011e17642ed81210231023e38281f9207e3654141404f9112007402b89650b5a226c0fc89910c4624ec1248969025214a4235808f042a17c432784011d220b9c4b182c305a2108402c81230792164c432880f009e288c00a42e78bfe0852161c889003a015c4b285ad16a508564c88623025209244b482c316d2085443742e596a60b465e9800485872644311812908d609244b4843d1276092c035889b060623ec425884910a62b54552880f14a21b5409982c2855b0e7c00a408f80ae259400e862304922644094889b1ae2023c430821595ea23ea047c5c30a5225a404782ee8253188c444801d00ae259444d81f91ae208ac4af92b703a2085202bc9910c4601ac094805712be23ec4248aa5055a34e44ae42b98c4623ec4248aa500d62cb4429880f10962b54208846b0d3e06b452884ff114a2302156c623132224ec02b895f11f6214c407884b15aa1044235824b11360c0c004824912d212ac2df8a511b7614fc27d85d500510926333801c80af188c6b8889b02de188400e822b049225ac1728667087a25a402b868308ba15f202bc5170e0e212c4288ad51a06255416e833d068243c40ee80570be24c1a124c1290c4601ac69c8623132200744378af5049104a600e86671322188c49d824b1112064c44d8303087a25a4094895f11f61044425885115aa340c52881ad026609e44b582d100121ec46dd85d50e1506b6311846b0b7e1dec80341298c4625a41628d7100d6226c115816f025206b4341884b15aa0ab419e83390e0e07746a2895c8563142400a42ad92d210f431092aa835b188c00e899108ca06b2094c623132200740948249a1f606b6336895a825304cc3118d71113605bc4b4843d058a24ec181822b10962b544aa812912d60b4400487070f62166419e870b075a4482094c1331112064c44d83030252078416787af0f1104a6369896910a2340c310924f0c4d015e1478335184e1ad2023c47b20b100764c886231ae2222444d822b130e00740239355035a2574094816f00ae0b1419e83390e2607b445e82490c46117423282f6849325a42e88623176e423a02bc6231ae2226c094816f008e4d540d6895d003a222411582ad0e264c040ee81f303da2bec12486cd0b8630ec20080570aca001427a85090d4e1b7a156c98712d22c9c3118047055a4d52094c623008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c444811b006200f41478111128e23ec4c841118e264c0436681f315f501764c8801d046601344a9805d26aa39dc4a5806b05fe28844a890fb0cd225f202ec889003a08cc026803d051e08ac08d889b03f24adc4a5806b26ba28848f48682807b0074119804d12a601748d3805d003a08cc0268fdd007a261c00e82330222251c444889b006201744c8846b0be223ac6a189508223222400e8233009a226c018805d0be204447ec8fdc8223017400e8233111201344a981110b4e469a088c05d003a08cc0b440d784f62842027c43d12a21744027403d8cda00f202ec03d01ae226c02e8849154a212c56a801d046601344a98669087a29bc1628a990885035e01e801d0466035c334895081af0074119805d10922a940268953128e214c407884b15aa01ac08d80b511360c0c34f86b30d6a1b5465683bd098214ac460405d803a08cc341805d0456226c444801d00d608cc01e866912a201344a9811b02de060c06b93550d06117421e81b709ea1b54088886c830701344a990d703e6060a0dbc11b113605bc2b08401219e362a0c1c4a521ae13bc49e82c505460ce206bc03d0cd2222400e8233009a254c4a8868308ba10f403580310236226c8f48a990e3605bc16284ef16d21294436856315aa09ec35981d90306002a02ec94708d6264201ec97d00ba0074119803d01ae25444258afd0cce0074119900282d301347ee41218e26133c36640d7803a08cc355803d01ae212c088cad50885035e02e897c807b25f4444801d0466046c44d822b03f200f495b894708c203e421e80d712a103e64018fbc807b0074119889b007a42944a8403d92fa0074119803d128e118402689530d3e035e25d87ce811b1b546098536807b25f400e8233009a046c44d8a990e3605bc4c881b708ca10f44a893df1ee61ad42528287024100c608d801d1112226c11585c3007a03e40fc808f00622644119804d12a6254404689470e364adc088828f01ae37944be886108ca2fa2046c03111120074119889b023603e40478951007a261c53589908063226c444811b01f2023c01e89870b8616ac04680310c7a05a4004904d1b7505a644d8889023603e404780310dd2257431e808d0b5600f42a5843d130e170c05a801d060615d4409881b148228a4552880f10c61e5436a8d412176294429586d702c30b3446040319136222408d80f9045600f423d81f9256e00c438d811102de023c33c85ee81af05bc23f8bef0bdd02361158889023600f407c889b03f20d3401a808d0e3605bc95b847f02222fbc01888ed0085023608d80f9113609c444d8889023600f407c801d006a035c31e85a9130e0d4404785ab087a170c05a830312ba11dc0b08169176a0234436837d14f232b429e84c1005105a601e811b006a11dc27a854906d602320b2cb2f1f6d058601e8889023603e444d86e912ba00742a5863d0b52261c1a8808f0b5610f42e1880b10122b543a68aa514a236ec656802f0fbe164c36a83af0b8104b62d38b532065023e0fc8abf0e22023a06bc45d023603e401e889b0b5200d41bf8271011b046c07c803d130e170c444889b045625745da88210b16146c2d38fb716a62f4c1bb8005011a035a08dc01d1ae2205c2a540f981f216a430d889b111200f408d863d130e04b44ae85c300aa4cda08dc47b023504b6004803d01f216a44c385c3113604b44be85e700a21c746b0412d8cd2179a08dc16f0bce1c4c08885eb079607d207cc01d046601349aa85c3132203e415d894681f303e44c88889113605bc389811102362bec38981f5143a0f2c021411b803a08cc026803d130e170c22e847f1b8e30844be40f9807a179a027c41108d630ec17d84c1097e23e2020c0a51f6d00f644d801d008200f46b88233009a013c7ee8c9712a617644a8866d0bba05a407c85db0c0608fc181811b000a048c6258121132225f42328889003a08cc44d81f91ae208ac19c8a99051e251c25d816109ea327a090cc031279046e01e8889003a08cc026804f12a6469c2f893a8809f013c336897c809f013c4c8803d003a08cc115889b1ae20b1449e811b0bba05a415281648237007401e8233009a325c4a98d710b86226c9aa824121f6251c428884902de11ec6818aa5024218945f5840109ea07d44208560809f222400e803d0466013464b89531ae201ac44d822b009e4d5469c886f15ea017687d8990809f01344a9806b0b8607e42ec895116d20a0443684bb15aa251c359828f256d00f601e854b0082226c444801d0462177411585230a6a05a40fc8339054a041a01ec04f0dd2257400e854b0462148c02085c31112226c115861b0cce16ac01e863d0b7601740b1800503da01546f7812d10b62a94611882509ea046408d83c5002904b62d5843d0d66041c1478c0306750176333804f007a16ec2d5843d0082170c44d822b00ba21b456a86b3020e0a3c096405d8cce013c01e85bb0c7a16ac30d86e912ba00742e1889b0456209419e8d39020e44841e28055184637bc27a82ee807b199c2d5804f087a186c374895d003a152c11885230082170c444889b045605bc01e800503da072c436805d104a0ce202ec107009e199c4ae85c30b5600c4115889b0a9610f400e82310a4605bc020803d000a22240f681cb10da186c374805d2241072e56a86b3020e0a3c16c8338807b) (ReplayFast.packedGroup 6 0x38c435386d5146a180c3788441095a14e214dc9891686257a141c2c104a2467a13bcaf307d21bc2122c2450581092623981f58a2207d2119c40509ee14f2118cf3d13d108564c589d5125e16bc618420987460ac20fac68d08a907ce4ca824f1271072e978869a836f3d444b6419d8c62262447d898282f305bc23f8bee82d31a9c27c928482c713ec3c1411b820e046c26784df0b4a109427186a50d9e447c33581630dd2007431187390f3e3efa0b1c6670a36133c26f85a5084a12942d4847d0b4a358c3bf813f80d21c845dd411b8cf6133c26f85a5019616a46b0813c81e7146c065811b0b5203cc25284cf09be16943bf8425171a04f6333847c81e7199c2d4847d0d4a17fc33d80cb025219a42d280351e6615b4409850714ce41c4079412988fa1a9433d80cb1e6219a401a411b8e1e1a9408d8abb035e197c33485a502de17fc09486cd24de1764321841d08fa19ac57f85b90a9504a633485a502de133c4eb842504be2b44311411b8bbe138c5588106822338e47158ce318f103e65118015074603f206bd0ef08a5017625893b10fad015e2588ab2807b058c0fc8655270e238c1e48147027e1272018caa3020d007644d801d04e21ba44ae801d007a00c408d8889113608ac08f805700ba18f40948aa30b56035c08885f11a92182c11680a905b6288c07c41119136222400e80570252169c2c68c03027a0b4206bc163036d01762d381f91d963f645158d4911ae144c8024057807a041c01e851b12ba22c400e889b023e1ba42d4888903f200c408d822b00ae16ac38882a70cd244640888343067625f46a88c030eda0dac28c84530192116a02bc95d007a22c428d801d1136047c37480311b3a11f402b81790c79015e6ce847d00ba36046a0401d807a00c408d88891136007402b863d033a044202bc03d003a1bdc00e805712ba00f430d86ab0b52015482f911880af007444d8fb50251007601e85ab0c36015c4c3801d0252226c004843d0d3a440431e4057803a04a444d82dd007a16ac2d4861b00ae146c0e38f230c79015e01e80cb003a002401e85ab11362d7431e84ab1112015c2d4861b0a96046c05a83031b76302c432897d0f7a203c06b4129807a041a06bc4090251007601e895d00aa0072031c47b01ad013e2838015093e03c4010d2e501f90076031804f007a16a430d81f30dd2257401e802110e2340c0b4803d0b56152c4ae86e9004221c4681889b087a00744448407081a072c01e85ab1112064c44d83030429072e0c98303052e032c0e54021894a046c44d816f007a16ac21e854b003a222436a86d709ea0b341048021080207842b0870b08fe13144be4021841214a405a8193060607d4010420989860b9a0fac2970196362a010c8f911961c2c315873d0f0620dc01085010faa0e441c68431098d07ce44d86e912ba00f42d5861b003a152c44481930606261c2e88df50b56174421e85a9080e10340e582970e16307c0f0c6d50fba1b5a0e5c6b31b1a216c55286d703c20b341b34063809e1ba44ae803d0b5610f42d4861b003a22240c9889b0606018c20381cb130e1744358828110c60b34681804b0c4e1e3c0f041cb807a186c4ae86e90b562dcc374803d0b56186c08d88891956218462e87590b46060a031c03d0b5610f4031861a808f11ec13d8046830713d423d8047808e281a031c0cb21cd013e374895d007a00742a5811b1136222431e804f00c613fc27e8783007a16ac31e8475113600f42a585ab12ba18f4444801d02361ba4181804f00c6015427e84ff0c3616a42088193019632ac4318d030e9618a43c481e08203340c13c40f981e20522031c61b0b5218f420885ab087a018c07c84bf0e16186c2d4863d082210f408088711a0601540b4c0cb0c49040665681950da903e6031853b1626202c40485fd15aa2a946a08cad0645018e52884c11d91013e31e85ab009e0a5c52881010411013e31e80b50606013c27f84fd1895013e31e85ab087a186c05a830300c603e4437887110e61f54681880f0c3616a431e8411016a064c027853681f332b436a85fd1895018e2d5853316e5017625d82e6809f38bc385874109761cf43c587c7004207841ac85d1181d00f600e8233127a0174444889b007a0b6c6018379009e169c6a48594809f013c00e8233113626440b48947009a03e44a8822b26aa433c141404f803a08cc49e889b007a300c02e899102d2251c2358889009a254c07c8951087a01ac018811b016a064c181814b06560c9c0c1935511f6104402789870b46025403141838b4e365201ec01d046605a4444804d01f2017401e828f0236226c1158183067631242dd81b78b4e0b92031c85300c6203c29f853d094a13d400a4183932200741198169128e11ac444804d01f2254401e828f113608ac0ee81f926aa16ec47d8411067a214c61d814b101e1abc29f4169803a08cc49e805d007a0a3c444811b113608ac0b7890102d225f423f8183067207b416f4183885e300a0b4c11b113605bc4c8801d046601344a980f912a210f402e90fb10962b5423d90cf218e1ac428384a508a600542b083790d3103e600e82331136222408d8031007a0a3c088894701f24d54026816910a2340c3558193060626442088fdd0c560a6c3d5878d03c103e6444801d0466226c01e828f045603e20b4c01d0466)) (q (ReplayFast.packedGroup 6 0x21244298a270ed6368c067891116da294c05f43719b0631aa191c4b9081e3e7a17cc0cf14ea244a172cf030ab6017a0f5c441118a14fa003c667008a200400380550cd2169430d863d08fa417c2d441d38dd21c5c69b40078cce001a092c98508c2262206fc74d15fa037c5fc410d9356038e47d8996800f001c022866912e2038c4378af518d625d2071c669008a001c4bd897112ea11848308045100225b44ba874d24062ba403585f51a72038c50982c501a609445f3890681c7480c0e687830f86308c27c89770d86037e9cb8ade800f199c0358045100219a433580d3000e04949b6844527da37e44248af5154a037c25282e513aa1a9461185c9039a2ba427c87490882210c3b982910106038c08640df8cd2011431781eb0cd604942228801000e034c9b68df910aa1cdc4248aa515ea4fb403586cd051e447c0e983ad05ca27543528c2315d213d427c84411086127c25e808301be0432172cdf91096171417c41eb808a19a42e18125864a200460b89c713aa396c08dc241133902e6035803880d30c8c4254007800e26c2022c069020e01a404282e50236032c33485a501721aac33591190a960494372851b116201142d48b191aa2224c29140458cce1c3c09481eb06fa1b3420f80450a0e0ce47dc8564824b01a4172866b0a96199c3559119019619a42d280b9024a16a409f831b9632148a0f9d317040901a633380690cd226dc65881f285832c0c214873883e701a40f989e30cd62514414884b15fa276c33489b714fa269a0f9c06913020b9405c80690cd226dc6588d9103e60494089c6a9063501a63338069022619a43358971084a1a9c1bf846517561a14122894080d3044c334866b00d22614160837108ca260a1b8c4250d4e3a3a034c0b90cd60e3c1b8811300d219a41bf84650efe497c94584f506b50e3e11589bb05050dfe21286a717590dc633580b9022601a40358669135e250c6e9824506b61a1427a88511092214c9458a4f154a1dac486858b247e0dac1628a3508b62bcc378877f20850abe09a831d0de104d621284b32741044e03480b905ca1c3c334866b099e141c173849f25160e54141877f026a159420f81eb2406044c36685c312f21a1c425874d1a9d07ae267870f02524a1a022c463008901a605c82e50cd201a498e897080d307ac092866b0e1e0dc416282af00d209fc56380d104f639fc20e8609051a194409a86c50ac901a60348bba86e3029c21286a700d61a144248aa50db213d49458a8d1d1d029e11582831c1644cc053884c83d70494335806b0cd226b44c28943048a07ac1628685109621245818aa5146a0abc49491510b9a1bc417bc29104050abe2d381871a1e2f020f5c6a70b0201ac31085290d0a265c428884916aa2a944f28a6f15de42f42f8875109ea225c3e6928b12520dc43bf885f12190496335870f0cd2133c1be8d49112e04a436682af223e049420f804503d6106c2c891e70d5a0e841e94129957e1b1c17b40b98cce0dfc05c851b010a19a42d2838d084a04a21bfc0b9020e02e404286a50c4619a42d286310dd219ac00e837f084a3eaa15ec46512b102e605c86e905ca0af4334866b003a0da6342884b24063e1c4b842bd8e1e19ac267850705ce127c15e834906d2114a15ec2bd18fd02e6334866b017226dc4b5895307220e3c1c64391817219ac4a9896b0cd226dc1bf838f8d522ccc4d340b98cd619a405c838d0d4e0074374838f130a10947d3438f803a0e3c19bc95b084a0cda1c7c01d0dd20b2434286a7109621245528f87247d0e36267850705ce127c5ce832d06d3116c23d8b3081730b9433586670dd219a41bf86a7003a14a4342884b06d202e47c3898481730b2405c436995fa0da205cc6a70c42212c4248aa515de1b644f284f51f0e2124513885116aa212c581801d132e250c820881901361d441b584550ebe117404f820701720e3a1bfc4cf0a0e0df424f80ad012d0df626785ca86d325644b08a7d12b50d9e11c896a86b3141c9454355935e252c7d2891486a328d43784339a2060ba44ef433780d642c43424335a52a25b2199c3a509390cb628384528657109482942f985f2032a191c6a50071031e21280c6863f1434002431d884a0d5476b430d80d64a1458383e5218907662d18f3b003207644d942fb90962bf49ee42e58cce0b9404286690b4a186c2d480cb0c621cc423e8c670ada197c4098a6715be0e54335854b05ce109458c852305f61bcc93386e485f71a9479842e78a0e133c00a42e58cce19ac33482e7128a0b92173c66b05f619a435285f5000e0c3421282e71282260c12286e306b625645d684f525162a32173c06b21f62ce4425884915fa2a948018a1518461404173430d8cd20bec33580070bea1a9428384cf002a0e541868941133a091480e874f0d090c3628385f50d4a01ac23290fb10962144424885315fa340c552876b20063f2450a8eb1184634e412286bd05be1b8c17386f102664a2c583875d122618ac0508081061a02fa003c007135a250c12286ca85f727a4334866b129a091433389a113621194343884b05f31a94035803913a90bbe177878285cf308c69c813305cd0bde075828a85df395438542e78d7a00aa172c2a90d010b7e4c589db13aa290c4b042d9a35a184445142bb83de4eca0abc1571d85055625681548563) (ReplayFast.packedGroup 6 0x13f427f81ea800f199c03980070cd2011431e85a508fa129c212892a800f01cc042810d1162146c372847d000e011433482f30b4a18f4318815b042219ac2a5819d0a4604ac27a8c1f1a4106766e884fd09fe020412187490ec2081c0508b1082b7021431887170c46074c43787a10cd637cc2a5412b8156116c1b58d510b51043633480730b4a011454a8073000e011433482f3021a19ac095810706a614645118721033904ae2a585a50cb2021423e8717003a04ac85e886f14521cc42ba412b8c461c5c2d2865908fa021431e863109ea13f427f812b016a1cc42ba8813144e22da095c5a5151e1f443b1809b144e4faa086c073000e011433482f30b4a021409586f30cd604343b2815b0866041a0adc54b0c622a3c5118ac7020d043623e85a515fa0432095c15b00e611f400380450cd21694042863d0cd604ac828886d217a041c1628390833b2ad4563415b80e6001c0228669010a13d40ce86f30cd6056a0cec073008a13d423e86690b4a18f4003866b0256056e1a981068257021435287170e722ea43dd886d0fce383c55b410d977e16a2071c15b03aa288a04fc8d30e8a4562039c66900e626dc4ed8c59134d01ce02280e3033a038c022866900e6027c353810d084a01ac09584611bf2384c25384250d4e1b5436c89e50c060c2c02f85390ee2203440587eb0eea10ec6758f028257038c022866900e6027c353810d084a01ac1c78e13008a04ac14d40e3813e1a9c039806b000e18840228669109621244298aaf0eea2a9440780e3130a26244c58265043e11844dc8537045e2c92071c09f0d4e01ac022807310922a9436a884b0eea2abc33489e501c6271c4d684a708c2109430182e50875038e04f807300d61a9c4248aa50daa212c3ba80070c4228d430187e101c6087c13b8853101e212c55784a708c226e4570427781c61a9c035804510922a9451a86d9058a212c557866912ea409c19282af128d038e4248aa5008a01ac429880f0cd226ac19282b1132d027e03980450cd2027c0718985131226342308b0481c7027c03980450cd2038c13b8c6b071d09de04f807310922a9413b8d2113a509de334804500e6027c0718849154a0c542308853101e37b44248aa510962bf403586a50daa073446a8276862b34844e440e3935e34844378af50629027e04f898b008a06749eb80450cd22614035884b0cd6034c01c893e813f011404f80e3074201cc04f80e306fa1a941d2806b10922a9485e86d5039a25dc16286030f060e6455a8912874b470424b896086fb038c04f804506fa0e866fc866b01a50df6039809f01c60e844248aa500e601ac00380450cd21a9485e82c50cd60df42728a2287430e8447d90ff12b10e864248aa50d4a2d0c62c89588733214c40788c51869038e04f807300d619a435280e312b60e644378af5072e208c486926712510e6633486a5000e011436c8971058a19ac1c8c39106a50e4e0858de081c72d0c4378af501c5027e3348045000e01cc04f89c71e5e26ac19286df058a25d4813837d07232ad45638a22813f3cbc4af829b10de2bd4916407380d60114334807309f226ac212809f21620e3e4e48315864a303204fc07309f201144e386691356262435384f5000e027c371895f025621245528a6f12ea0b14813837c8257313441183151221027e27c89890a061a9c27a88d50256027c4af412b938e26ac192812b0d050c56933892c8257212c557831d084a25d437880cf0966438c488409f935608e42858425175501ce0358669025601cc04f8985131a118440f409f80e604ac02286690cd6034c18a8df910a2293c04f93591f2a274a04fc669008a001c310812b00e619ac06984fd09fe0c5404f8df910922a940358d3717360b146fc884b160625e44a58e5515e638f204fc0d309fe13f43698df910922a9403588d5013e21da1bfcbf112c10c5606982f9935e374c5cd41eb809611043c78310813f11846fc884b10a6215457e8aaf101e1cdc0f54073825613fc27e84f500d6001c022866900e626144c584610cd6034c49f868710962124513809f16061d243b08af6813f0df44ab4073825613d40358007008a19a403989ad0cd6034c6fc8849154a027c69b897705920d4c4b0409f935a37e4429876b129213fc27e84f50da6000404f82f912ed027e6fc8849144e01ac45b896080e704ac27f84fd09ea001c022866900e619ac04f837d01a637e44248aa500d634dc3a5831486fb4c141a9c0cf0fa22b1c058800506f2292a18ac0d31bf2212c5818afd1c4a395413bcc010de1027e022806b0cd2250c07186a51092214c552876b0dae25c416282c90e921d2c4ad8761019e24345b6827680e704ac27f84fd09ea001c02286690da619ac06980731bf2212455286d309fe13f403588d510ee37e442a873710a6203c4258aaf15fa118431081ea80e717c403587490ec2038c4b888530ed6027c067890d0fa2225c04d899700e624a204fc849144e410404d87d1016a027a0f5c7e11802231437881eb0882105418a8353257504ae27a8045131204ac4e4837d058a25d416590270eae034c1f292d30d090df65ee8c6110de0dac57a8a3f181904ae02289c70cd219ac069868512ea2124552885116aa034c79789ab131201ac0958d3705961d5c58383e5218a266a095c4f50c061d5c09581311356))) (q (q (ReplayFast.packedGroup 6 0x16a205cc66b001d01de0958c4a801f199c00780070df60674102807701f6001c00786fb040a067403b920303ea013400480110cd206cc5b68687109649dc21280b904cb271c4d6826512250b664e489af122a09962538c5483f7118408941f5800e003c0ce800302e7001c66e86fb05c61bac1fe81fb1e52186446f81ed0cae05cc544419d801e0024035801d033a1aa433489b103d609920cec007001e1bec334820505b207d400782d9003a1a1c4258007009a00240358f230a220b1416e8fa3033a480c7c342d9803a0e9c342884b15fa0ebc23082d8875f003c00e8685109600240358cf324ed0e9e007800900d6257c4d589c91e5e109439c88212135081600781fb80a2001a0b1cf55136d003e333800f13d2276c0b189d103f6269a016ce630a6e14e4592802d1895040e4628853101e212c581853f1896020c0818204874b06cc976438184963bda1b8d1fd01a10d26343884b16063d544d84277894a3d6a048c6630d0d01a63318ddf12be244435b892d133641dc00f8eb10f061c2c03e8b4714a9003e333806904ee003a034c66b001e001c03480911fa225da048c00f000e02441c0893d0b8a06cc36540918122003c034926724ca0d242e2824112dd0246007816301be25d2034c00f0422058c0358007060619a403489c7122625244d68eb710922a943528c231a722ba41cc406982c619a45b6800f000e1a0c4258b0300d20e041d2406982c619a4003800f06e201a406f809080d3064c5b68683042201ac18185810f72268c89d806912790dc65b6868310962bf41b843a585ca4d344b843a1921a092c4a14091812225c21ccc4ff14150d2600780df8702001a007c00f01be25ea17dc07b1379037e00781630cd20c9417d8682801f003c4ea80df0ce2268462c89b081bf003c3528163139600744a686691362275423086870172212a007c66b01be25840b189c719ae003c05a806b003a0d248e6835b109213fc27e8a2716f50d260b189c719ae01ac0038303032619a405e84610d0e21444248d03154a34dc611899d0537104413c40df82c6037c14d88152399037e0b180df053719c41928a0e81bf001c0b1806b003a1a1442588490e9a2a941a4829b017a037c034893a81bf058c342884b15fa0dc41a486a50d0a212c4248aa515d232b406f429b80d60a6a1a4c68510962bf44248aa506920dc20ddc1bb123d037e39687df01bd003e335800e86e34db42b7400f801e377c00383030d5647344258b0306e227544a68b3d0e4d0dc600791cd10962bf45818ddf0cd20b641b8891312922164497437180d601a49f686ca869301ac68d41bb9cee3ea44a5409192f60dc44bc400f8cd6058c3348b6d0d0621245528483001e27b427a868310a22d54229836b0375003e00381630cd2024405e816316da1a0c4258afd2006463c4248aa5155e120c1cc84a509b228e400784f50fa2114c59883490945003e32d806b001e1b542b78cd687332db4341884b15fa463c4248aa510a2340c3a68399001e13d424f8b310fa1003e007908718b227521ccc06b240e087c2fa8c1113390e464ba897712e226e44b7438f88a611545ce8b31094502469888b6d0d06212c5578391071e245c488809112150e464a3894d012225021c7c4251e92213c8af437d922e11bc4e5429b89aa087a0b1c29b02c619a4185ccb1136d0a6e333829b000e19a41858a9f02c619a43bf430b82c60bcc945877e85e7001c4e2827a85cb105c49a429b82c619a433581eb003a326c4258afd08ba01ac14d832b05b3334c4d642af9752204c3c884348537001c38984cf05ce141c196855f077e0d220f5c9b108ca26820b1c66702c60a6c157416383d62754157800700d61a0c4248aa51846058c280806b184634e409982110606282a0f5ca0f055e19a4003871300d626c435281eb13ba19ac4a682d9049606cc48b816f0cae277a0f5c9b10a521aac335894d05e607ac21285072516245c4d080810d0e212c57e8aaf160630046ae82e5217d0bce12581b324ce245a172c10b09910abe15789db13d21714335801d18290b663248828855f01ac335801d0d0e212455282af19ae25dc69b82c5056334d400342af941e19a403589b113aa1a94335801d0f8a253214dc0070702260213bc007070225ea0b1c9d5099e001c389806b2512001c1538162843f308c56f84f5154d07ae3528e8e82c71b346118d3909ea0b1400a90672715001e3338006825713ec31a8538800f19a409581630f7a058c23e8007001204ac31e86690b4a129c2128d630b51058e0b1812b0cd20c920b1c00700121aa4003800903d619ac095842502c507ae0038669135a25c42758a0f1361058e0698e8e8257001c0f5812b000e1be40b181f588ba07d20b1c007001207ac35480cb0cd60134311801d0cd21694212847d0c62058c28d871d0aa62ea43a9879f0fce20bc09a831d137e1c2c463821283d7001c0f584f101f507ae0f5845d000e1be40fa41eb82c619ac003804d048a01ac37c80090cd2144489893bb058a17c40f59203043e09962128ba6843f01ac4ad89af0d122144973819c83d7001c89882c50df24eec288866b009a091403580090cd246b41fd8687109633cc0cec81912b5058e00380fb0df20b641fa415b89ee058a095c4f1020d04363d4856e80e701cc11c812480e7256c230895e808b) (ReplayFast.packedGroup 6 0x32c5c440318cd6003c038803b000e01ac01c888b0cce1694018847c80e3003c0d386e48063001c00787db0072097c03580310c7a196449580ab094e3a345d280ae8077003c00387db05c601c201cc6ab001e01ac2919119001e01ac37b800f00d6152c32c803b0b5100c6007806b0a96001c3ed80030cb219a42d280270b523b6c291803b0279003e333866b0cd200e405c847d0b4a001c0078713011e02145ae81590061023e05c861b19a6204c533800f0d4a2b7c1ca8f37084a0b9a01cc03908fa0ebc007808f020d00e60078039011e03ba01cc0c90072069c4ed40c98072032400181b3000e1aa40948271136d032602689528073000c35380c90072247c4948b33124d00e606486a7000e003c3898039135a10944bb82a7024205bc06f4121842200744898469174d0336601800502ce0cf201cc0c9000e003c389803902de033415380df95da001c0b7871308f6018c13d841d14b60ca2066c0cd019100e6108801d0d4e001c007800304fa1b24094803912190336108801d0d4e24f40948970819303244b080df12ed032600780070192000c06682a7024206cc646833682e70af44ad4121800e24ec12f86c8819b03243538003019a044e0d9893c819b003c003816f0e26033422e81130252256c12f83e713ae0882089c94308ca2502064c0c9120e032400182e51f8a033608989708073000c172877f0071032606480df1209032600182e501be256c23481128073044c8bb8996801f19ac3348667001e169401c8009084a0024007847d000e1aa479b82710c3500e60078085020e003c2d286a5001e152c23e81210c46007415882c500723d82007c6670cd20c940b980090242007400383030d56003c4ed8953136e1a1c4258afd16063004435400f824205cc004800f000e1c4407782a7031e0ac4601851906f22d4c229845b09060324066834303ee18fc42b8ab0831f00743438851149e2d24352818f0f8a48a20c7d35d215105ce1928173001e069c090801d031e048400e868710962c0c001800706061aac06b8943135a24a459e9150831f07ec4db4173824200744e38f2f128e26ac094c425055e044a090c66b0cce037c49e8205000606cc00383030d5625dc49186851096454407dcb03167903ce22e8b6d092227f4055825f14fe3a32057c22523fa14648a7408f800e0a9c0948120806302e431180090c36146c2f982f4800700c4057808f0dca1c740018172811f02bc0478031000e01440ec86e8815f00c400381f90fb6069c37285a70791023e018806b08fa186c047863d015e0214063c055019603ea057c031000e05cc028871c811f00c4035847d0cb2001c00180510dd219a4933866b019616a42d28523088e152a001c0070dca000c38e40318cd6199c33480c7033a069c00381f901e6023c01889d1010a276c4d389b7064a02bc0558fd11792480c0f98425263d02be042801d209100c60638007033a03cc047818f064a00c405781f9038602ac7e88bc903ce07ce511845b174a440c434800507da48120f3ccb712e9070e19286a5000e02bc00e868710922a9436b82c51a6a03ba0c7c031000e07cc0ce40f3833a069c003871101e602144a989db134e26dc154891d25fe079c1258081109612940e140f3818e120c018819d01e607d4003871104ba037c0c78a2308aa114c5ce80150946136c79041f58062031c003819d0e220e3c51187a301dd07ce23e8035023e146c59f856c81e7031c5b68031033a069c00381f501e6037c0f989ab1ba632da0fac47d0a9616a42d2811f063507ce0f98947129223444a541f3884a0b6413288d112e903ce9888b6d003a035e1958686818f067406b8669018d035e003816f011e09d423d89d70cf2321a063c19d000e00c40d387110efe035c079895313b626dc48e89e3018e092c0408829099e212c0e1cafd16063c2c0f941a784e2001a079c3c50109035e0ce8007006207e438880f304ba0bcc01e80d7099e0b9c24f8b9d08b6271406f8f21065e001206bc0070062067498880d70a521094353877f0e722ea43e9884b10261f9c34381a71226252497f899c834f18840c981a714fa25020d3c77f063a04d4125870b12161efc44140f38062067400380d70efe0e3400e86a70d0e212c7c3931081af03cc00340c792a6269c4db82a9018e247201ec16705c20d02018c669000e4c441e68031000e06740fc85a707920074028871101ae023c0e18aa311d63a4490185f11a9200f40d382c503ea254c4d38b3312d507d690184250e72420c42590091dcd035e00381f90b4e0f24028848301ae07d44a989a712d61aa459941f5803a07d44e3891308da25220fac42503ea251c11b894083eb1a9c00e81f512be11b448241f5884a2ccc1e54031800e06741e6854b03ea023c01841f5800e0144042819d0d4a07e42d383c90c7a1694241852303ea035e2d38bd301ae288c1bb87d116622b0a1e6c007033a07e42d3871117a62d4c002816701de001c153833f98060cfa1e5cc8b1e110f2612e92670d1d067633380b90dee02e40ce83c5010a1a94065847d0c3616a47e48f3310260b9c533839515bd0f1600387130012199c124847d075f032c2d28d610b51067605c8007033a3ed408343a79fa2041a0cec6670339081606f810683eb10945c9419d817211f40428055019618f430d80fba66e)) (q (ReplayFast.packedGroup 6 0x2d344f740fd80de03f4001862123b207bc4e38cd7023503f629480fd02ca01bc3108031084e07bc66b8003000e18848ec8685184a3d0442583b515aa2d5c8fc41ef800618847fa416581fa01bc5a6806f01fa056434281651339079600385d5096a30920b2c003000e212455288511a06212c56a862100d6476466b91f904c6308c69c8eb1025b140c46640fd800601bc34280fd1349041613d845281fb000c4ec884b15fa18848fd85f519060e1c50740fb8a06282a037c00300de0abc4ed406f8006001c08280fb00de03f44ec89d523ca04b44e38165133904b6001800713b247944ce8b850b4e117423889130083010402840fd81fa04b20b2c46b170904b6001800713ce056407d898f05262b6434240fd800601bc07d8105025a03f42db85a717f611743318fb702ca0de4511860b057506c64c4895f0592236207ec5a7036200c45fd845d0a0e03f20d8d293000e002c64c86b2825b000c03780fb020a04b42db89cf134a23ec4248aa510aa1cdc4258afd270215bc00180071326064c2e185cd036225a485c8045168506c62d38187036235241b2864d03de00120d8c0f1016214741759233029104b6082806f2702169c018850708e603f682c80fc80df000c00380fb02b201bc4ec898b057a326450b406f910a000c08280fb068e000c003868510aa1cdc4248aa500d606c44c989cf006205642e6806f21721aec54e870a80df000c4d2846b132604b474080070d0a2124552806b0daa0734429880f10962c0c57e8fcd0f660e4c03740fd899603f20d8c5290062109c0d8800b000e1a14612884b15fa2b5439541b182b200c4265868510962bf458180310ae60d34096847f148e1122096c00305a903ee0018007020a056403581e501f627644ea917b12c207ec4e3899d001611ac0d88687052e212c4248ad5154a350465684bf025903ee44280fa825b1c2c47f40fb820a07940968265109603ec5da42658006273c47d89a481f703ec0ac425f86ee367c8ab412d910a04b20fdc0310996169c8bd871b0a0e10bc239905900a205942af8b31083e0cca096c0030062132c4f385a705b2141c239905902ca11547a5889502590796018810502b2097c4ea892f04ca25dc001800713b2002c4e383030d0a30944288849097e13043998aa5144e1d143c7899d05ce41dc0f289611b6e07ea173c003000e276461284c1097e3f3442142658006001c49789d9084e14a4265871b133a326c425897715aa002c61286b3051e0a5c5ab8a4507722b04489816f0f820a1c576831e84bf2214001815904be0d1a0d5c55f0f82158c1bb841f02da0d8c096cf0108910416001800702b2099408289d913b604b44c581ab138e12ac81782b188d626720d5c003000e27648f2898b006211cc4ce800b001e06c456a84710356244c9338960825b000c132810513aa169c4ed89d902b201ac0fc812d138e13e44ce846b02d21a1a096c00322f625842d389d90062002c239899d04c61a1c23889131d9605940a3812c84c7000c00389d900d6212c4248ad5154a289c2cc86b120ee12d442185010d2d041615881050d0906f638d81f914da17c46e28f9b224206f2082d019020905a60038853101e2124552884b15aa36ec25585c301190416342884b15fa15bc001826502b200c417382f30b6e273c00184f91326170c4f385a70d0a05a442488530be22a94407864b159e100408282c5217235ac6bf826312350bce00185291326279c2d3868510a221244298b55154a1dac1ef89a505e613d4229816508aa0dac48d809b08e22fdc14183bb076e0e2a179c00700061a144248aa5250a2d0c2f8889712d104161de800310aa1cdc4248aa51326064c0358283052204145e38a350f110b9e00189e70b860b644e784f906061a1442588531606203c4d2846b1c6221aa16cc00303f2169c38d8fd90caa3524250897e84cb000c0ac803104ca27644ed82bd05b2262c64c8b7e85b3000c003892f13aa27643428c25109621444bb84ab15aa1ccc4e386b3051e267421780631a16244a031c71b02de2bb403142bd8006002c4ec426584ca0ac600182af910a27ba132c88504c90a9e0358a3484cb000c1a3800b000609940ac89930d0a212c57e8fe50d0a2124552884b16060bdc141c06b06a109960ac800b04bf1a1407dc84b060603ea110c4b70531082e0038a4d0ba21a144258ad50d66042c4248aa500d629dc25a82990de227943a541598d0a212c57e894902b215ba0d1c0070345081608387b90cbd07ee7e8891283eb007414192671c1507ce00180f712f5079e0018412811f001c04741c3800e450a0cbc003032d069e27f84fd1415068600181a0833b21748c0418f92223f444ba415980064ffc4a840b98e3602e209ec4c3141104a60038297098a020c105412181562f244ef4109800e0a5c82e810914a9037e38183f312fd032614780cc818f212c57e800b0add02e60b783e713bd02be038884a811f441c2cd4071800e1ce2028c50708a900ee283922080731a1c9ea884a8063000c2da4011854a0cfa007c003000e262c1d889d8800f10f4001c66b0cce003c03580390a46000c018800f000e1b94008871c8007001c028800f00d611f4018861b010a00ec00786e900d600e42918003153e001a01cc00f00d600e437b403b818e18f201cc00f00d6152c001865f08fa) (q (ReplayFast.packedGroup 6 0xc40cf842f001e041c60180510a9611f41798da910da1e7c0bc917b0a46188c1a681ab052e01f47e341ab8b4e283468a882d0379014638d803108e6132c283832d03560142286c2f31b5220843e4419f801e143430d802f033e0022286c00f005e002431e82f30956152c13885098dfa332a017c00f005e0bcc279c6fd0c62152c0658ca71eed110e065844289e3187483e86230be2225a254d05b08fa0bcc59384a9051e2ef485e402f801e0bcc23e802f0c361744042863d0a96041c7f9828f052e01546698c1f15fa323441a862311424152160c8a10b2641f427e874a81bf48644e28c64805f003c042863d08fa0bcc06f851b01960b0401786e9176220743c384f10b5100be007847d05e6416c007847d0a960bcc85d8a511b7600bc3ef8bb1102620745148aa514ce1e1c2d484f10c461e5483e8a6d09fa0e6a278c00f22f63f4432f84ef9a16148a160c00f020d001e0038fcc805b001c0164069800e01a20f0c0070581017600381e080af001c02b40038006001c02e4175800605d2275c0070c1d0c36003830c811b001c04641ad800e06b20e0c003038113a600188b289cb001c2cc44e3800613a224dc00309351386003877a89bf000c48744dd8006236a00bc003002d136e00386de89b3000c8dc43d7800e0f5a26bc003135103de00180f6833f000c0cf416b800605aa0a1c00302850c66003831889ab001c2b8422f800e08ba267c0030b3904ee003813a8993000c51644bd800e190225cc00715a112ce00186948627000c18944a9800620fa250c007160112760038c24892f000c33a4493800e35b2248c0030a3d004e0038012891f001c840448d800e41da245c00314b111fe0038a3688eb001c38441cd800e0732236c003162d117e0018b64889b001c3e74449800e3f82223c0031ea511160018a1a8887001c7b14441800633da21ec0030d4110ee00191d48873000c45d4435800640f2219c003217110c600386928853000c9c6442780062ffa211c0030f4d10860038bac8837000c8ef4419800e441a20ac00720b9104e0018e6e881f000c3eb42678006099a202c007210910060018eba87fb000c76043f58006354a1f8c00315550fbe0018a048233000c08c43eb800e161a1f3c00308850f96003902e87bf000c62843d5800e15da1e9c00314050f4600188bc879f000c41c43cd80064c221e5c00723dd0f1600391c082f7001c0bd43bb800e314a1dbc00309250ed600189fe8763000c95f43af8006482a1c9c0030dc10e3e00191fa871b000c951438b800e48921c3c00323350dee00392b486c7001c5744357800e3db21a8c00717210d360038fe2868f001c81a433f800e4e6219bc0071e050cce0018f4a865f001c577432b800e398a194c0030e850c7e0038b06863b000c330431b800616ea17bc0030b6d0bd6001896885e7000c2d542e78006264a16cc00312a10b56001891a857b000c4da42bb8006279a158c00313c10abe00189ce852b000c4f7429180062692132c00309e5098e00189d88493001c2e040e7800624da06fc003010a18f42a585ab0196345c85d8a510e161792007c06f01be274c4fd800f049225dc4248a2700d600c456480e701363dea124c00301be2764037800f0012274c4fd884b15aa002c049400f8006037c4ec806f13a6003c4ea815785fe276a007c003000e037c4a489d90016003c4c591e5194e285a049c00313b236ec4e3400f84e2000c00380df13b2024c8f2898b02ae14a44ed806f13a6252403593590016003c431885b10ce20bc55287370b8234840d183e10eae122c5d440938006024c06f89d913b601bc9ac800b000e326c9428c251096122469441659b621b4c109409382ae01bc01884cb0e3611cc0b285070ac6157c3e0816d083a29c41bd8093089105a627c816882af037c4e380df00de000c00389d913b64d64005928509fe0b9a06fc003000e01bc06f8157001209244f089c90956002c61242498492000c7fa42498006055c342884b1b5209244c980030d0a2144527897f01ee25a461c8170849309c40ab42339fa22472103c0070bae12fc61241fb88d6008a0d7c003244d037e0ab804d01be07ec342884b160606bc5a68f47131d06be001803100de055c0d780df0d0a2144527806b0a2211cc637845283f7055c01881ef8e0e092206fc0df00161b2a06fc0df02ad06be001888513c1012e003868510922a940358851149e212c95c88550e6e012c81a82cb02f616c4188404b800e441c047804b052a1e3c693905c82f31c6c0bc410588e627140824179835e05e48904157910a055a0b2c4730659055e037811b800627847e089ee810f001c64d8849154a03543788295197d01be001800700de002404389d90236271c2558b0110c22bd415886868237021c037804d0236212c342411b95aa2d74007408783de021a07ec00323b1021e442800300de013401889e7010e037c3658003139e109c00189e70b8603f44c985cd001201ac342884b10a62bf4581880f12fe03dc4b4887d05221d1c3a0870b0eb61f1c10388fd0ae6055c237835717fa08cc46340fd8c0e1c1467040df8006037a043c00300de279c026808712fe2e5407b899312d20a4443e40878006013449b868510962bf42b98b03068e173401884270e8e1d043ad87c7040e021c8bb835680df01bc07e89db0006) (ReplayFast.packedGroup 6 0x18f42a582f300be19b42d284bb0f4a13ac32f405f8dd21b9449080b10a3a11545d2866d0905000603180b70b3e0004179854b010a18f402f84ab09f2020c31886fd05ee3314211885b16a617c455284f10815020e000813f0b4a017c179811f00ad017e00080850a960bcc05b806300be18c460e86230642041a02fc001027e018c05b859f00be0a14083405f80c6167c1328106800302340008947055e262402f813f135612c419283e480bf00041578947011a274405b8063027e0c943438af503620c844ba4001811a000409f805f05820a5202fc4f901ae0b6417382bd1bf2118415b84a710962124429822f01061dd4552880f066e0cac070877100bd035e25583250d0e080c1f2829d10950006046813f064a0a5c05b813f064a1a1c4248aa50002023403180d727020bdc2cf8b53064210cc5198d370be23faa06bc0b7027e0c94343884b0002023403180d710922a9419282f70b3e2d4c1908a331fd60cb42f88e251cad0cb60ee833112ad0c8619089208003023409f832500020a5e14a83fd052e254a000c0b7011a04fc19682d927020c943438849154a0b9c0e682bd10a61dac5138bd314460d4c21982f5065e000445b432d864a1a1c42580630b3e035c429880f10922a944258ad5064a2d4c5e98a23000a0d4c09180f1093e1294195832d0862250a196c3e503ba255a06bcad5246e0dea046c0b700c602344a389d101ae25d409f850b1356109415784b11096212456a8aa5144e431c2728ae516360cb427a895f12423f4405887d0865b123446a874b0a0241f2194cae50de212d463d40d7811a018c05b859f027e25d406b8284864303c442340d792ea167c132408d811a0a54190813f057a118406b4321811a018c05b859f027e0c8414293808643167c9c0826597a6288c132408d860604fc046832504071a1c425820301d742844db408d80c602dc04680eb0b3e0a165a98aad163d03ae09f830300c602dc2cf8981127a0c844b8838d0d0e2a1c42982030b8603ac40784e9124202c45d287d0840712ac57a84f9045e13542d0408d80c602dc2cf813f064a1a1c425885315aa203c04689b707fa31ec4c085c317a632842748264811b018c192868710a6203c4248aa503f2167c0b48203017a12ec54385c317a6023427a826596a6300c00280f10946127c53d83c304c9080e343893d079203ae0ee8954816f04fc05b82f30a96021431e85a5020e12ec07586310dfa331406588b110c60a041168cb5105e0b1427a8249072a0a141948014816f04fc10180b7052a2744160c3fd12a6185414bc3e5132902de10180b7027e0a5c16089c9128e0abc4c4892d0526208c20a884b10a221242628ad5149e2a943f98f6a858304fc05b8203052e11843438851149e0b0415883af0b090b0623082c0852f250c15e89ab135e261419689290526208c4248415154a14ac6904203816e04fc3108303040626dc14a89d112a624e430a8df9091e214439987010e161e2c77d4203852e04fc18a84610d0e214452781af027e0c54230868710a2293c1cd91450606080c4258ad5097631b4638439b88c249d434343159f8226ba05bc13f016e0bcc2a580850c7a169425d80eb0c621e6406588b10a460a0416291030e2d03ae2d2863d05e6146c083811f116230f4116886310b620bc552824908ea34841ca84f509fe1e0c25180150f8603ac1da8043075a0e6a05bc13f016e26dc14a89d107fa254c30a8df907ca26044258849132a2b546228a27084e31c41478ae50f5e06744b58bd904250b4e09782d2816f04fc05b84bd1392251c4d582af13120c9434383e510a2212457a84c3098a293c552888f08860c5225ec13f016e0c943438851149e0cb40d782c18d0e214c4078849154a212c56a84bb045e0cac1608431886224fa160c84b15aa12ec4248aa510a6203c195822f14be0b0436d432d92860af41988984816f2fd405b813f017a0cb42ac82af128e272418a8b69064a1a1c425885115aa293c1dd8a830887232c2c5432d88c21a1c4288a4f065a06ba1aec0df033a4a9c89083a306e60d741a5432d90a2293c4258ad5060612ec638828f033a4514101c84b15aa12ec2308849154a214c407832b045e080c5ee82c183ba282a0cec2d71fa2067205bc975027e24f44b8838d27020c846fc822f1096135456a84fd0e96294405b86f083bb212c4248ad5154a29440ee42979f822722101ca5112c6077605b82c10de1076e4248aa5095612f456741bd90a2293c0d741ab939215642c241799b7612ac09588b8827f19b4031c19f001e1a2c0bc800f033e00c437486e500c604fc083406382f2067c372871b00c505e600780510d16067a09fc473085e04fc07f872101a200145e9827e80a3003c179847d0a9601442218630821b141c1968b9d0029018e0cf800f0a9611f4179803108e610bc0838c0302f2197c2d481ab01962ec440e879b04060a3c031852304fa007c19d81dd021906ae60180ff1a9200140f881da82f300c42178c0308e645ec0bc81ab08aa2cc414641ab8b4e07e413d8b75083e4ac2082c10505ae037c1b992a680fb299c10f4051801e02142a5847d05e6032c6d4883510da014430d8055184634e477987dd0b523ac438582971fe50146018800f033e11f41798da90f02032c286842f020e014432f85a91fe60a3c03184ee80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x19c38183f327020004033870307e602dc0044083895626aa033c0010012018c03382af0cda0af421280af1bf1019e0088001001204fc0338985024a3282033c00102a200241498ce9161e26aa029c66d0649011e519871f028a40ea008c2710003018c000801100d61ba437282f30a96248402986fd00ce19b42d280470962148c0408fde80cf020c08340538002004437280630dd22484289859f00d61e140b382e116fa0464083401989621492008c06301aa0004052866d00a6011c0c2801904fe00dc0c580110e2e0264179401180c6000406a8011014a19b402980470032061413f859f006e062c3bf80590d0e212c4248af5154a03243608066819303ac14a40679cae10cc8508200806f0bac01b4019830a018c00080d5014a19b402980470032019c38b82f30a96026604286310a4623d42d2406780c6000406a8011014a19b402980470a2606143bf86871096212457a8ad516062a9400c80670be202641bb8d5908b62cc41448439051e3dcc4a18201136d026684e80ed00f201ec04c811704ce3a840a4401985d60062033c59f27b203b484e807901320474033405380c6167c5a98d49000a07f481993d917a647dc07780c90bba014c14640c98b3e193c1a282be814b018c06a859f16a60044000871b0cda029402c81670a26011c06685a50a461dfc179854b096202040838f5d180606e43f58b7d10c20464065827d01921ae2066c00100220354031866d019a0b644a088991285033603180a50a26059c02c866d0e36167c5a9810f180606e408a8b7d0756046413e80cd051e0a94890841f078e0a742ee8a3a853b1dfc14b82bd0c720b5214bcd1318e104660588b08821f018c3368368808f01642cf8046814b1c6c2cf8b531a92001449081fd20664f642cb8e6b03e22f4c960841f004e177408c888104fa11ec052810e850b18c437e82498a360bcc06588b11eee218c42d882f154a0924690848916cd080e453907c81ab035428d8085002204fc10142658102086617987ef1eb9080e2a9925881c3252c712917919350356070801100c6035414a8953132a0a4c20a84b102cb19b44db40d581c2004406a82d9129624fc4a0813f12862ce404340d581c2004403180d50562263414984150962361a06ac0d501c23e048d9415d88ca1cba06ac01101aa0ac4031866d135e07a465040d581c20614008800100c6080c17382910d0a212c428884910a621545818a4f154a289c3b587371796279406a87510eee1e243af815d05aa11c40b282110cda0fa415e8b390de1059621982f502ca42f20aec2e7032614a431080b5067219b421982bd062239540ae4203843204fc3bf8687109642844c282030965086603183390cda08642128ca108ca260c474895884333bc41004203896a021a100c98514d2256a070c0e112a60a540c280110002080416d8219022a26dc48e84b10c7108060708063000200440c289a712a60a5438d866d136e12c4212900918aa212c48e8b0302de08d46148aec81c3061400880e105b20c0c00089411936212c56a820105b6086408a820284030b6400089411936212c56a8303027e0804101c943120610947b98b39115a0a62070c18500220004031820303720b6c10c811504ca0b5414880e7057a038497f42658efe1a1c42590a10629045628981670e3611ec0548be50ac6052420f811509c5086628981670e3611cc5f78563089e3862101c01100c6080c148866d057a10948589008840706140088001027e08043bf868710962abc7e08915149226ba100c71b08f605bc11a81f115da2d2c1478679094a10520c2c1072702004405bc13f12e222644b7401180c60044000808301dd02360c283168107167c2838b5301062ab404680f11585023634887ca8107167c3368b530a0e2f4c00280f10b96128c26881d706c217749f4404188f60102008c01105e6020c37e8631010a152c00085290a0e032c4588f7701ae218c3dd886d105e068c83e808d0491020e09f80110a3602142a580830002169405b85231f9649620f0d25901af2b543a68c7b049212945534011810604fc000806301ae26dc4a9801103c2212c80489a683c30a544a9899515aa3314581829504ce10b47dd4011802224e44db80b7134e247480480e18102212c581904a81af035c09f8943129625047c0900881af035c09f80010a0e0384158898d135e0a4c4cf861715ea29a44b1928b06a9057e60e896281c3035c09f80010a52038417382bd075e0a4430b846506b633c4424836d154a08645ee40e18002141c06b813f01c23e04804868713061dfc149928b13ee0784436411f812e128a070c529130a374c149899719360d6c428884910aa293c55287370c0a068c3ab40d7810604fc00080630022038449882b1135e0c0c29480b7133e1dfc48a8c9b10962124429848f15aa2a943b58a8301ad0386041813f000202dc3bf8f810d0d035e5b8870b0ef2070a008c1d10b5a004489084d10bba080205bc5070e3605bc5f2847b0ac6107c20e81d72242300c78240839302020c083408d87c21d5a041c13f24ea259c343405f8212131a008c1f903a21c6c8908a3d0bba05b414380108003000403582f30a9618f402f84ab0a120004035808500be1ba42a582f3027e126c2d28a95020e3f440af90f90a45017e00086e90dca018c490805b00d6) (ReplayFast.packedGroup 6 0xb600880b5000201ac181802d1112011c367800914c6029c4e489cb12be24b434281e5249621240848a270e8a085c3da82d2814f00440168889060602d40238a63001212ac5ed80b5008e2224000806b13ba259449986852496214442488530212293c513880f042e026c0978009095602d403585210e5e26c423b8b6108aa0dac27a85890a7214dc1ee8c4a808f22240008497008e392c5cd89c8808f01ac00080471cee252c51091cc808f222402380a7016f258c342810910922a9445083631c7a175425f849c814f22247e04047911200044ee896512661a14925884b10a221244298109059a2b543998a4f154a203c20c875118961e0c477873f0e1606640fd81e2805b4f8c00883a5016a063c7e88001092e0844181897b12f217e4249835b0dfe0e62008c06b002200740078047001200b415889fb10964e0433680a6814b114c1b583f0805b011c0048011003a003c01680a5139227ec42585e10cda02f2053ccf3017902960238011014e0292057c68710962b546ea40a7801212ac00e8bda814b011c00484ab14c6004400e80b5000201ac18189650a421a1c425884910a62b54513880f09ca36ec638812b1342028e2558e1709ee056c6258bed0e1500b6023801112ea002400e8001005a1a1c4258ad51baa25ea023c011003a0004023846d056202266f182f4808f0c0c0088001092e00740c980471cee251c4a5894d06b6326c24988511a060a6c4a04047860602d4008804700020c6c24b801d04ea064c03580891c9627244e5849319360b1442888490212340c5528099075a2a0451240998e1623e402e862a811300440008497003a01840c980b506060224343884b15aa2944429880f10922a941b1809912c6228462581e31c7902663438853101e212455288511a0601ac2fc8493080a1ff414d816112b1022600e80010d0e212c56a8a5110a6203c4248aa5016a01ac4ee896508ea2284033cc4b03c62302031c1dd12c901860c98303000211ac4cf89a1193617e4249885106b6340c2968278808f24f4023938080b30ac424982ba808f25d40008497003a01ac01689550d0e25e44bd88511092214c2fc84931a062a9440781090ffa0582016c46b12dd00468b8802d1fa20042016c19306060a44158800105760abc24b846b11f610ec21e84dd02022142008c0110002125c0558bc9171600b44e482ff139500b6000802d196e288c71c83de805b11ac4cf82ff134100460008fd109b10006000801d0022160401680470a9618c437386730486352432f869b0a4645841758106808f0004016801d014e0042021c4170fea152a01ec2430cbe499c291402d8002007401681a1005a0004008801d22f624d42a582470a4600f40838061227218240518375093100f601680850002004400e917b126a152c123852305e60844018847d0cca222c2548106805b0004008801d22f6006e0d992ed05c90046000801d0022054407b801b048a041a00dc01100020074115870505c6006a008c6e500020074008804705e6152c042802d0c621bf4121824906b2148a016c54b00020074115871b0172148c123865f03f200f401685ad03a2018c012877f0b4a20ec415808104f600140218219083a075c837402d8a960004115801d0172148c123802d0cbd011e0088001003a08ac00b871b01720b940fc805912a60b6402385ad03a24d7401290b5107620ac5bc80430d06170c0b68190808f011c0004059800208ac00880170e36007405c82e503f200f412582d500b216b40e88063074200943bf883b105609ec00280430e5e1074268906e80c716b469f89cc80b300040088017008f007411580b905ca00b601881051345005e122801680231b94000801d0022152c02c802d0a46091c121865f0c62018c023866d017a03cc1324047805a011a031c001003a152c29182470cbe090c3188067134500b600880850a960bcc3728001003a00b41d38284805b18f404282f30dca08ac01685a50976032c45883c105010166008863d010a152c000801d045600c402c8523048e090c318806309f2268c0e5911a80c7152c0008523048618c4123865f003a041c16b80df033a4a9c28c83a32242134c00a4059810a084411580b5015638e463c866507f200b42428059028e089c8498193039500b671c822b14460e9c339865f1af2041a008c6e50002034c031801105ca16b40fc8089005a254c16c8947133205a4187402d81120004069801105ca07e403185ad06061b94310824b123a244416a84f9095619b45b683a102d2428447d880b10da00b429c408980020074069806300220b94023806785ae0d72023c9a30001004600080d3003a3f4449e8001003a034c7e880ab0022011c031822b03660c940338089055e1cbc4d5408981120a5415882910bfe3202044c3250002034c18186e5003a0844044402d868e00b2044c98112de076c47d406783f216b40558a2308b638ac8fe83fb06e60fb432785dd01d20222031c031008e018c4a989471296240c7c08bd480c700c402380010496244c16a89150cc6031c60640478002034c00e822b02210046069801d1792044a000c001002201ac345806700c60044000859f00d60bcc0a880090c7a12ac2848b530e0a011a033c01100d600040d0871c8023000400481510022019c34582f30dfa2c3c31e40678002)) (q (ReplayFast.packedGroup 6 0x1d4439d80648073000424b8063012200440378303109621444248ad51606340c5528a27007203cc246810e82232944080410f832601ac2248089016e04061b1878325f61c2a079c853101e212455288511a0600449e5806b12be24141b1895903260c0c464829b1a71018e008806f0002125c03180530d0d019e29089ca80c7004403793cb0606212c428884910a62b545818d03154a289c4078039016a064c0358063091a1124044806681db29dc0f2802a80cf112405a805300ce02de33689aa811303541f581950131019e035836300cd018e4af8959082206b413c82b88073004403793cb000200b603580631395004600880390d3a00b404482d505620b6412580e913f50226000802d05760ac416c806b060602240d980e70d0a2124513803901da03dc05b82f481db00b416c80890366046a074c851149e0ac46b482948113004401c869d005a000423682b10022048400e808880734e04016c02d002200e400e894b0366092c0908914805b00b407482c701d903a601c801d0022092c07980e90d3a08ca079c039003a00440d9812114ad00e60168039058e252c076c2ff12a503ae000926481d30bfc016409d8bf2033483e4039802200b407480eb013a258c01c869d13c6326c0f28a77021221245528a27091a38f2075c01100721a74074809d005a01ac18189fb03ca212c4248ad5144e13940758ce512d61c2c10987b105a503ae4fd884b15aa13944248aa503ca01ac2fc8a7720fa140c01540e9813a00b4008852900d6000400480e912c6278c34288511092340c5528a27091a00244f18c2303822daa030c4930bf20d6c09989fb10922a944288a4f00c103a601689fb1096004428382ff001200040d48cd101ad039606a80cc813b00e4007802d002201ac1818001042205ac07289e3013a1a14932884906b62a9453b850314164f4200cc425003102767e8891502d6278c294806b060619b44d78eb708d20204425884910a62abc56a8aa50ed602741dd80d512621de40e18b71133d0396394802c81ab0fac1dd870a819b04cc3d882ce81930c7c76a40b7a496402c1d4821680c310643ab4039805a1ca44bc402d800200e448b894d005a06cc342884b160624cc030885913610186000894d005a06cc023c66d001d00e600089dd129a00b40d986851092289c4288a4f109625ec008806b08f63f444b28217013600e44d890a10a0e280422c4039959208c2016c02d0002277401c801d008e1a0c4288a4f12f605ac6b489e8808f000401686832032275201cc02d00022534008806b0d0e212c557897b00c2245c02380bd0102428404e8001129a245c01c8964813b097416b842b01be0e8c104837304ee0d2a023c0010022011c0f789e880c300040168687109625ec008806b02de09d402389e900121c1c16e90a1067a0d044d882a303da145c3aa4047800200b43438851149e3cf2016c00112f60044016869d13d100b600089dd129a00b40d98fc0805b00040088047003a2534125802d122d011e007866d000207aa016ca1903d50046016804705ea0004158801109ae30344288a4f00c100ce27d814f00650186158845f1b61011e01681e7000200b4158801109ae30344288a4f1ad2125a019c9f3052100b6008800100d60c0c0168d7100c200cc4e489cb12be24b448889fb249621444248a4f144e085c04e85e91b6100ce030802d0002011c019893b0376254a023c303002200b40308047001212ac0648d7117b5011e0648d710002125c02380b708de3a1c2fc840510a213fc27e8d0302121e0c3fe870a819335c4000806b13ba2594499891706fa1a1492588511092214c57a81090e66293c513880f042e027406487010e8a0392064c06b144e085c04e8aa508321d2c47787b71d9e0c62030c011005a35c4000806b00c2002453180c91392272c4af891113f6079442888490212293c513870b1b62085c04e85fa81930324030800914c6004406a802d0192018400484ab002235c468240c980c200245318011005a35c4000806b13ba2594290868710962144424885315aa293c513880f14a22684300817880c300440168d71000201ac24b80611cee49f44a540618002125c0c98011005a35c4035830300c2392c4e489cb06b627ec249813310a221240848d03154a02642ea81e516d501860008497032600440168d7106060184343884b10922b545528a51019a0d8c064896311424bec71e40c98d0e212455288511a0601ac2fc80c8819b0004008802d1ae20184343806b00c503263fe8098805b00b40648a63002203dc52b40c9805a032407b8974819303240168a630012004406680d5922a171c18940cd805a032400484ab1a09032601680c7800207ca016c001092e00b405cc919129500b601680c70002125c05c802d018e0044172800f0002125c1088303019225e448a846f191a0a3c14b84bb1b0d032617285f90926069c1ad40c780220b9400084971f822772053c00112f6003c646828f0cda0ec414b402d8002125c008802d0496245c17f8914805b000424b80a7005a02e617f89c8805b029c0078211002201ac18182ff122a22bc23781db005a25e2053c00f04220044000806b0606272c48b837d1d0e076c4bd802d85ae037c953851907460dcc70e8a4a80230004008802d05b206cc3428851149e0aec0358a310561) (q (ReplayFast.packedGroup 6 0xb4008806f00d619b43bf8687109621244298ad5154a1dac034895312762504481894307d6022448f801f013202bc38584c5168e105204cc34710f10226000801100de00ec336877f0d0e21240358aa500d2254c029884b15aa250c1f588511a060c0c0c9808901321314922408980023f72034c01100de00ec336877f0d0e212c581802d00a601a448e816312d501a63bf868710962b544248a27154a21446818b03005614a4181808900d2123422480b701aa06543c1835b0b8e0f6a05bc77f121a24a44cb801f015e1c2c2ea840d093a0ee456040af8d0e2124552885116aa01ac0ca878301920d6a034c68710962b544ad80d500d102263bf802b0a52064c343884b1092289c55288511a062c0c56a806b060602bc05e80d5077601a4246808880d301ac3438849154a212c56a83bb0ef2070c3ff88530ed6241404080bf00d20394098832f0a0902be035895512e2123422480888077014c008806f060600ec05789410d0a07944258ad50cda250c21284b11ee6119438a8298815f0044037803b00a600b4057868510962b54336906b136d02be03286851096212456a8aa5144e1394057848d01d902be56a906b12b5029e094868503ca29dc4248aa5144e1c2c246878281471a14084884901da2a94513834c807700ac23d803b0021014e000802d00a502860f58ca080a72594029801100de19b40f58ca11361014e000894d002201bc01589a10072245c3368471069100e6283847b244100b6008806f00560c0c10893cb005a00cc0298953123e1a144258ad50072079403bc001248a08841f340398d0a214c3b58849154a21445aa89030a5201ac85a8941003e00e41d980c90ead00e61ad84db0bfa00e2029c011005601bc019802d27960844294806b0606014c0328077003226dc49486851096212442981e50efe265c56a8aa50ed6007c27287410e8e1d7c3be81c30186028428187f909b501de48684b117b5019600880638cda01ba029c011005601bc019802d27960844294806b06061a14425884910a62b545818aa50ed6014c336877f00c60194040848f01aa1de403b893900d2033469c4077810206d45b840698ef21a14429876b10922a9403581c306b6136c05f812f03290196000801100de00ac342866d10962b540168529136e37ac2e38cab1bee21ec7a04063924e21644cb405380660844181891d0cda243480780d516d203343fd4033a7962a7a016c01100de0004015894d12f63f4448b82d7279624cc33689a11362020457c809b01ba2f8c12f402b80c600240088053003a01bc2b5802d05b20bd400082bb055e160403284d705aa133c42588511092214c5578d0316aa289c4078f4900660a4421d81550056039c00f8069080631da034cc7519cd00ae0358009052200cc2c0802b09ee1d443e68e9b1c1a121c210402b852200240aa8e3103260c0c01585f70e3101960318009005a0b6402982f5003a000415d82af00d60c0c05a829108d623ec21d884b1092214c5578a27101e019415e84a7026a102403b853e80cb0a4447d8849144e0024035830308ee019427a8d0108a9019647d8853101e2124513846b016a01ac7188c8f13e612b431a88aa80c7000424b802d00a60bd4008801d05760abc2c0806b0606018c26b82d5099e21444248d0316aa2a94513836311421d443e6829108763a7474d8217042602ec14d8b0c80c7000424b801100a60074037802d05ea0aec15782d9052211ac47d843b055e212455288a106c61e0c05a83030cda040c15e4053805a0b64008805305aa092c03782d527961112029c02d1fa24e02016c02d14c6019400e8053002201bc00480631222006405b40638002019400e8053002200b43318687109601bc004806b0cda018c37a40679b7631ec25889aa80a70044032801d00de00b453180090606014c0338063133619b41ab89aa80c7007403140678002002400e806f00a61a1c4258ad509ca214c4078849144e02d403589cb12ca26842558dbb18e204ac0514065802214bc0164063815e002201cc7f9141500b601c802d00360072016c0390002125c0168947129a24f448f8685109621244298ad5154a203c1b180631206250400f813b119213fc0804063800225343428853101e2124552884b15aa251c7e8893b128222842358411020213045428414805b018c04880630072000424b884b10a221244298ad51a062a94513876b101e019c0168065092e01ac03486b7063e20c2032c065091a0442032c363120a01944ac402d80ce0004016849680cf018c331884b15aa029c0338975191a0a3c6fb406780c621245528663014e214c000880f10962b54008806f092e019c646866d051e0e2a033c363120e25bc032c11109fe2322031c001092e1a1405a801100de01ac181884b1092214c56a8aa5144e203c031806500ce1234088866d1356035402ec19500ba20c2033c95f12b206b415c813302210196000806b139625940338a511142230425f81e30656312a031c849154a212c56a80b500020c0c7e8818f12f625bc4a784e109fe044201cc011007200743dc9267134500e60c980110002125c181806f279600e44a3894d1276018c4cc868710a221246818aa511420d8c3a58789128210447ee91a880c700044a681930b0202d44a0846b11f61044428884916aa2a9445083630e96) (ReplayFast.packedGroup 6 0x46a6861a80330bcc00886fd00020aac6c240178022005c00c829512a626549de896a8033004400b889b003214a4016802f006200a40198029002e004444d802f005a006429486e502be0a4c008889b0bf24434249802b06b6105442884c3098a293c46585828067004444d898d12ae2614053806080570a4c008889b221a10544258ad5005617547bb4029802e004444d802f005a1b946158028802f00040088017052a254c4f18995221a212c56a8cd11eed005e00c86e5000200440188017056211b415e817500220b9c16c910d10a2293c27a803305aa02ac23d8b0b08b100ce00882e705b2000415d910d10a2293c681884b1606137c2498e55006628941838fa48067232c64840178022005c0188033000200444a5893f129a250c3428493109621444248ad5149e2a941f58046806700c400c86e5002200cc028868510962144424885515ea2b546818aa50e6e010c4c689af1262236414981a307d603540ef88e1032a0c7c31540518062014434389fb03d10146019803100321b940088043131a25e4149833906a9010e4258ad510922a944288a4f042214a42498043198a3ddc1de802b008f10644704043892600444258ad510922a944c280d5013900ce0188001006607ac3434033800200444c78031136200644258ad5160632941ac93cd122d00c600c86e50002004401884df056211b44fd817510a213d45278473014900c6000801b017100ae043805e8037004412280468033006400084970022034c00d802b005f0044000843300b100ae00084970022034c00d802b005b0044070402b8022006c000849701a61a144248aa5076e212c56a8af50dca06c427f81110053004400092e111b2263a00dc01b0022000424b802905ce0abc16a81bd072d00a600080291282251c4a581c7129900a6000801101a6006c0488849154a214452784970dca03ac5b4835b035604cc00880d301222124552884b15aa0444331801101a600040488853101e212c56a898f0aba0a7a00dc01b0022034c00084970dca011c01482d905ce0abc15882bb08da0af46fc849302ea11844258323059613f458182ee805302ac00880d300021a144288d030052251c4a68e7704c100a600880d300021a1442588511a062b5457a802d1ed600ac2ea80291312392c4cd89ab1e7e101c472402980221a144288a4f1a06212c56a802907120d6c27a8b0b08b500a6008800100523972016c011124a24b4494829308c212ec226402b802200044e5898f14be26c200dc01101a6000424b86851096212456a8aa50036440c1628e5708da392c72e8e770053297c745401b9c7231e41fc844a802300b400d8029003a00440178033279600aa017c029003a00b400d822b006210bc1b8402d8052007400881a1002200a401780430cbe148c00086e500360074115854b005a0b5c06f81050856143c1b985a50efe114c040821906e6143c10483a309da491a00dc011003600a400e802f00860812017c029003a00441d3402b8086197a014c02b005e2d7401580090002004430d854b05e60c0c31e82ab1b76218443287eb101e01442d287bd0b5212ac2128bcd025210446348b230a7e13ec01440518cda067a017c02b0036004434e8106805700442a582f300020214015802f0dd21b9402893cb0066197c291802d0cda169404082ab00aa3f1c147805b0efe439202dc2d70a460bcc28385a90efe035c8c0801f0eca03c4060809b0439014601786e50dd200ac0008011010a186c179803108fa10bc2e891fd020e37047f9402f802200bc00082f305560144029c0570b4901463368050805f00ac0178051002200040428055005a0bcc15585290c36152c28380530cbe016c03280631a720b343ab83db01ae20d2032cc2300c7035c436405b8b5214a417983030c4600cc33685230efe1694040801f00b6018c437886d0ece2b5406283b30776035477440639a7204cc06680d510c21f540648a0a80b7308c5b9886f098a130c3b3870b1dba0312029c5070b461ee4029805b012a02b408f40538b4621fc1bb8097158500be00080110c36146c01785a5010a17e401582f30606014c25880630556080c140836f01f5018e21280850bf212e2029c0010022186c2fc82f30a0e0aac0f0403b89ea035a017c011000219b41c9402d8022041a015c0110c7a00b42d28085005e004417984bb0002186c2d48411005500be008800100a900b6336802e80570aac874401b8022006617980010c360b0c31e4011802200645ae802a8033006416c801b0456007401681b28037000400c82bb0d0a2124552829500760bd416c8a27091a006c53b878300ca0af44258aaf0522119459c81350e15006e00c80650d0a00ec4258b030022006c015403b8022006401d80e70d0a214c3b582d9270201bc015803305ae0b541488471003e018c15e8b710702052c04d82290312316c13d83770232349201dc0190522019415e835700320044015806f00ca4f2c342884b1606006e01c843880330064115801d003600b6008802b279604840c3803108e610bc07f91fd000a10ac0f683772212114c88588070a9e0cea00cc30300a601a400c86851096079456a8076803301a401d8053005a00440378089123a00640b24089814601ac000868503ca212c4248ad5154a493c6c28c23025a34e2034c03b00a6)))) (q (q (ReplayFast.packedGroup 6 0xac00d80110456027400e805b13a2276c1fa89a7055223da02dc5a72492016a023c04704c5016e9c0802b0b4e002c02d82d100d601e41bb93d908b617c427a851d045a080c4d540798002022c03c883300ce21843f5839080b7169c5a9401b8002006c01680110456020c2738e2b03aa0bf46b980ab15b6016a041c00115723c9404b82fd11ad006e01680110456006c034c00106e218241bc850f010601a491e839d2295006e4c0802d002208ac8bd8099015e00b48bd8011003a0c0c11580990efe028424186830036028c162917f1b4a136a051c00101a22b2c051923c813300047158ba500da02ac04c82c509b613d48a740af81ce094c16a402d805a02bc06240c9a61608e40b940c785ce08e417a40c5836e0042061c367132902be01680af066a004205dc24f125102be00080af005a004405d82e704a22cd416a40bb800219bc057801d017502fe4c28469121102ee0318001166a1dfa05cc2f1132902de173824f01cd02be9c0801d064a00ac031d33520c100b6016938080c324bc1298912805b0004031871b002208ac035802d00c2377c639847b02de009c06d80a9046a07c41a18341051e0acc16283850cf1018601680630022007455e80af00c200ac3bf8683091602da057c93904a62472030c001003a00ac0058abd0efe118c28380f50e36004411586831096212456a8aa51a823614252828f0aca01840f88327031a1202030c65307c60cea016c0010cde00b400e8060815b256c11f890c813b000423d816f1d96240404e814706020acc20f820f0cf100b6000802d0cde018c008822b0a0e027400e800b1ca60004031877f0cde1c6c056409d8002209c480402d800219bc031801d157a002c3bf80af13b626dc154891d134e15b440d8735005a10942588b8c805b00044e2809d04f62af400e802d0172129426682fb1ab902e601682ad000226f403a849e815f02bc03140b790962b548638970815f000400e866f00162af438d877f015b1a0c425884915fa2b545528d85051e2e1c1628b69247e4d645df925e814f0044483823f12a9006e57a801a814b257c11f8910814714646cb40a1925a094c488409d800231944e140998002198c19280ab22d638e41fc8b6080c700ac4a789790606018c606401180224e02044c6350111025e00081871e4a461c91e4095803e0ecc23f4091952e1dfa044c7490efa2d8a008c0010cde0042041c00104aa0894565845b05c23492040c2a7065101de8d2900880df0aa445f4069a2fe40aa032c8d51cad018e4258afd15aa002c2508d85021625dc7c6803080c3259c4b78971169e25da02fc4b101050176795896f12e22efc4bb405b80022f9c0368811011648d202cc1eb0099014625b8030809b1cbc4d8404789920a42021c00103f209a40b78ecb158a240201fc84b15aa019a01ec0010e0a0b8c4618b290a6202c40c08cf480672b546c28031801e0a62017c00102de09ac23d80da805b000438d8255007e05b4268914b050e47f200dc00f003500ae33780008053003c7b988051eb900763388000803712ac5664017a03e0002008d24d0d09003e0ff80018022005c000854b0c62003c00e86730079003e00082f3002213ca000c017002207d4007868510a2340c00d891f0002003c4a68011127e013416c90cf1fba30c200dc017001e0004008804d02b201ac4a68953127e1a144248aa510962b5416c801b1c4a2da40bd832f217a17c49d4852722ae048c08080ed0ead006e0078017006224f2007c02900360af40078295001210940088245067d003e014800f05ea0044173824504b5003e014801b057a0044122806b0d0a003c14a8023907a0022007c02900360af400082bb00220b9c122800f00d6005c342884b10a221245578733154a4e0401880e703be00ac53b89e5084a1d2c3c1873b033600b409a870b167212bc62a8022805b119423480228057004401482e700020aec00b8245001e1a149c0803101ce077c4288733052200646db82d480530044122802b003600441228001136200a44f480a1001100ae24a802a805300a40158001183a2592014c02900560a4c0088245003600b400b8415096214bc4db402d805e00b4014403193f23cea017c01b005200ac00089b1096207ac1f2402d80560a4c008824500d61a1420a884910aa12dc5528737034603b2014c02b00220914342884b15aa4b64008824500560a4c000868515ea105400d8009001e01ac4f489b1076223640148359058a24cc4d0827f122e088c040809b15f100ae0008011131e0914342884b15aa006c01680110056255c12280010d0a212c56a898f0036261406a8849144e2a940358009132a123402e402b80220914000898f0d0a212c56a801b005600b62098caa805700441228685109625b400d8b03002e00642d940298012005c00081d88033033c55a82e91445005e00b82c7003200a400082f3002218c438e889b05563ddc1068860805300b401582b1002e00a4163402d802e0b1c00c802f005a258a017c017058e00ac3ce8017058e000400c8965005b4ef4015c011131a00044c7801912ae226c4fd8c2d10a1006600c81a1002d00a68868851149e0ac4000845f07dd006600b80f72702005c07b89790052005c163879d003100a606380168033005c00880f712d9005e00b80850a361b9400c886118ba) (ReplayFast.packedGroup 6 0x73404c8011003200040358090802f000412c8e7c802748840d7400d805e006c00689f50d0a212c57e801d00de0074017800d003627d4342884b15aa128400d89f50d0a21245138aa510962b5457e806b0016361408580970986004c4c58961078a0b2437186f11ce22352009c01b13ea2212006c059005e018c00e808100360074013809d002e003439780b900250036000825908ba003403680ab03aa023a04ec01b003a12c425b8413096a02e43428849154a0a0a047cd2518b5021e2588413096a02e404389ae80e3276c56a8afd001607140384077883205f2020cbb121d500a6341884b10922a944288a4f15aa01ac4c289ad017226ac4d781cd040e00a4047402f8002006c05a806b008200bc173829500ee19c415e829108ca1a0c4248aa5144e279402d809c813310cc17a832f116d01de000802f052a006c02082af052211ac13682c517ce10ca017c001008200bc33880770103269c0ae89b680ef000433881930c42016c03b868310922a94040872f0002169c338801b130a256c0c1861c81031a0c425801b00d642844c289ad12b626bc11c804a80ef000402d8671003603249858c9b1096212456a8aa5094212dc040405b966a0002017c001008200bc4e889a708d61cbc8ce402f805e0074024402f8036010402d801d064a1cbc01789b68083000400d8077052a026433882bd052211943418849154a0d642198bdd00820ac204cc29500360b9c05a806b055e0a4447d8849154a289c0e68099013b031c21982f5065e114204cc001055e0a4447d8851149e01ac02d809181c60ac203bc00100360164338806301220aa44db80c300ee269a048c0410121025e2b789ac8083169c02040918002002c338801b0a0e11ec048868310962b5425084a50219024606481e9193617fc06b884a80e7141c00a406386b2016202dc00104de169c6bf821b1e490126192806b0d06212c4248afd15aa289c02484a11a7a3dba02cc01d064a1a0c4258ad5094236a4875402f864a1a0c4258849154a21445278ad500d626144d68997135626bc85d8605039a166c014c8dd07ad006e000866f00020044338801b005200f4017843f00b6065a01ec35f000100be000801b005200443388303087e00bc02c803d0962018c232809d149a267201ec00f136e26b404c820a805f00040148011005e10fc00d867100e600f4341884b15aa1284000800f00520044017843f003619c41818073007a1a0c4258ad5012227541f584c505320ffa048c001003600a4008802f087e19c4039803d1da101ce4d68099169a26c2030c43f000100a600080110ce202f401482910802006c87d884b15fa0e3a014c001002219c405e801b05420c0c030800905ba00a4383887480530c94993803f00b2212c2ea802880c300040088671017a01ac030800b00ad018e25884250d062a2c67e884b133a0d3c014caaf15aa00a2030c001001e00bc00d80110ce202f418180610d06212c56a84a107fe1314261829880c300040088671017a00f600d845d08ca141c910808c805f0184000401b8022006c01e802f1fa2016a017c001002200f40bf826b0ce20a84031802e807b0004008867104d60a84480803d04c60a44157804311f500f60008011054209ac480803d00c319c4017c3250d060184425401b800219c400d8263057a0a44021900880370004008801b02fe19c413582a1004e00bc343884b00c2018e0b7871b15da0cf416d823480c32b5457e83030093003c03784a1172e43ac2bd810b18120a62017c001002219c4150832502de1c6c0178aed015208d200dc001002219c413582a112020c9401e801b0d0e098c021c84b15fa124201ec00103f20a8456982dd0e0a47b200dc011017a0c94343884b15aa2bf4037800b09422a1c875884f0ad90046000866f0086006c01e801105ce094416a4043803600743bf806280370004337803d003600240088043016e012400e80b909620f2c4308af50d0643ec985824f124d0126008803d008627d400d80490e062c72024c01d002200f402180b3016d010e0088043007a06da023c073007d010e0008b350036002400e83250d06212c5579335008d00f6000866f0002006c02180110092377c17180af045600f438389c1039e122c19d828f011619c4048403d8022010c02480611bbe02bc00d80090142198c255803d1516025a024c011008602ec4b940438092029c000866f00864e0202ec425046e0aba021c05d0002007400d80430cde4e04059c32500c500fe01f8682809300043379381001e000400d804916520b8c52e845d016602ec15a801d0012033438381cf0189033602f83d4818b2a24147808a817700048dd801a817302ec4c240ad817210a41288440814724a4129890c813b249c11e895881331dbc4944097922e094c499401ba7020004337801b00bb007402e801d12cd0176341884b15fa0172046c41b134d022e2338682805b0f4411f84408037004400d81b70022006c016897280b7039c11e82f4805b000401680110456169c01581f900b6022c38d8025027202340df86530caa09ec6a4833303924c92045c0110036016c03c802d005608ac2d380250016023400e8483015a025c002808b119e427204bc06b06f2114c02b8a228117120c33187d108ae288c1bb91570006050444f407985ea08fc16a405b805a)) (q (ReplayFast.packedGroup 6 0x39ca00bc00105aa0b9c128829500d6064c00280452179003e001800d05ce000416a801d057a03a4626400d8006000416a801d057a11a4131800d00f2010c343400d8022020400d4005858a0274219400380160004001801d0efe00340028011001200fc5ae80f7034a12742589276801b001400480030002004409b8b95001603dc00b91d6800b0004006801d0efe1a0c4258ad5000a128401084b1001d00860008003003a1dfc341884b15aa1284006800510922a943a68011094a01ac013850700e6172c23c8020804f129424b83b1043e43aa00dcc8d0021003e05189b7135a003c4d84005800200743bf868310922a94006806b000a006c16f8001003a1dfc139401b801a000400e877f0d06212c56a8011060602f401683fe800b000c000801d0efe1a0c4248aa510962bf40088063014e02746bc8037058a00141bc86770be2395c037401790962b546d48092801b0004006800b003a1dfc341808b1096212456a8aa50942042c00b84b5082612c414189b6802f002c000801d0efe1a0c4258afd15aa128404580590a52025c261810b002e00c4378870b0fc6214c3b58849154a21445aa862100de2ec4489892f133a221c21b8af90c66049c1848064802f0004001801d0efe1a0c4258ad50942129457e80110082004e2d3804e801b000400e877f0016022c341884b15aa12840858afd0606009c04b4003801a000c00080110026002c07b8ddf0d0a212c4288afd1a06005c2b78214802f0c0c00b4013801a002400180010022002c07b8ddf093a004c09b805e802f002c00180010022003407b8ddf0d0a212c56a8d850012006c24e4013801a002c0018001002203dc6ef868510962b546c2828f15fa0024145856f16622b24049400d8016000c0008017003a0034181920900261272006c00d0052005a006c01d002e002c001830b0066003456b90c68053002c341808b10962b54250801b896a014200bc0030016007402480010076139c3438849154a212c57e849d00363e340148017088d00a6001800b003a0124000803b09ce1a1c4248aa51096006c57e8507012e2efc92f80d6802f000c00084e70d0e21245528851149e2bd40058017093a00a403b83868077000c00e80490606011c019c00101460be200dc00b13a6276c8d1803b1a41005e001800109ce262c343884b15fa002c24e808b1f1a042c0184013810e3912006c0010065000e0008011003a000c004800d001603dc0d2801323ae127442884b1149e26c44d7934b12b5004e00e8003001a004407b8009026e005a006c03d0021000e000801b0016000c31080ad0d96004a001c0030016006c00e8193000206948eb8849154a00340258c168007006c00e81930022018c01b80491af20014341884b15aa128400184a5096203e2025c003000202fc234891d1226012c48a4003800224344c289b7135a000c4d7404980021dfa023c00b0d06022c4258ad5005b12842628027898600c200dc00b0022007405e8001003612c4023401b8606004400e80bd003602040008027191a00b2013c011001600740008061004e011e63d886115ea00ce3bf8682804f004405e80810002129425d80a50152141c03985cb268205b424f800500ea0e7c059401b80161a1424e884b098a130c019400d93a600344ed401393aa055c4e9400d86fe262a001c2510095000601580bb0036000c00080c70d0a212c5da8262800300ac00180110036003401380f7052a011c15d806d1c5602ac0008037058a007400980b709260ac404780b8804f009c004800d00060aec008835900320abc23682410521009e01580ba8027000c15e80030022003407b829504c6016c933805d0835000e01580bb0006012400e801b002631ec4308af50c8e1a0c87d930b245a2562009c01b0962104c4ad81711359000e024801d002611ec0068011008e016c0368e2b0156000401b802705da204406c827b00f611641bc83cf011a22d423280028093004c23d85072442006c006801301fa0d6400483d10092127411c842901850126006801306b200241e8801d079e006c18e8507002211ec03584a500e6157c1df80991f3a050c916884b10a221245278aa5169219f4038401380560074024804d003602ec009404980560074006801b0012200402680488177003407e404d809a007405cc04700360034008806d1c5602ac01b8d25058a0bb422d8801064a13d426d404d8056006c008801d0172013407b8016809b017c006801b00d620041e783cd177213e4230868309b60f5c026844d045e0c1407640b9803a003400483cf079a12ec23083d4801f003c105409f801e027a000c1d5000102d609c8000816726f400040af82ee0002054d3030001029e792800081430acc000409d95720002036c06d000102667e9800081230954000408185420002033c2690001018e12b8000808f0964000402f84d60002006c02b0022003409b8001005e0abc006826300120a4447d884b155e19c4264402f80020034005801101ee002400d86710025005e005801380ce218457a80470d090036000866f003600bc0068263016e0a54342884b10a221245578a4f003a009c0318017086601ac00d80b70d0a212455290bd09ea2144527847b0025005e15e829108ca0d64207807b08f6005a031c291144e2a9414a801b05ce02d403582af0992) (q (ReplayFast.packedGroup 5 0x3f241a8886d1026129403e40058056003c001800d0002021423e8005003a1694863801190c228a47e485a8800b002c00780050002003400180ef003a1694008863108fa021402a80190efe006c32f80a7013a005c162851906f2035c33b886d07ee34dc00a85a90cb212947c7401b801a000423e80850e62319a00bc00500021c8404e4013803a014a008c00100c2041a007c00b00060004155400d8016000430d400b8056000c000801d0b4a002c258800f08f9002e000801d00221dfc291800d0a5200240058631010a11f42d285a9002e188c3748717034a004c32f80cb177e204c40d8aa50ed6025430e40138002000c0058011002e069400487170dd2188c00680050a4614a4042810700261294250886110b61e845528fdb08fd005e0008003003a003401a85a900221dfc29185290012002c318808508fa169431080cb002e197c126801f177e04f440d876b0fb239cc3f2401780020014053809d010602c41b287208023003401c8004801f032c2508861145200d42ba400b8002002c2948009001e1ba4311830308fa00742d285070b5200d400885230efe005c32f823b003e032c5df88131036289c3b587d91d5e39441b583d90706116c04d80c100fe022200bc00500220094283871b0b4e019c0fc80b5015e195432981d71a92059c68840118a0e1c6c017816f08f62f942b1841f03ae02840fb92b68017000c000801d006a18f4004808508fa1694005908c801f00140488069001b000c000801d006a18f423e8cc10b4900160008005019600742d28009001a1c7402b8002801b00040d08004800f000400185a509762ef4140400580560004042801d0002000c28d847d006a49fa001c2f3000300ac000800305aa007415e84690022001407b80790d0e01ac01140058002000c16a801d057a11a41e9800304c6007415e800105aa00341738c4d10962bf46008007000a1bc2003c621000e000c14a800d05ce007415e800105aa31344248aa510a22d54128826311aa1d2c1868290800b000431080050006039c00e82bd05aa00341738c4d10a61dac12884691ce6007c14840078006001407380070a52007415e800105aa00341738c4d10a61dac4248aa504a20a54234806b13ca0b2c85e8095052100160078003052a0034173801d057a000416a8c4d10922a94131884b15fa300442a873710a61dac128846900d6064c002832f217a005c3a587890de2054c1884017829a04c497c809e800f000c14a800d05ce007415e800105aa31344248aa504c6212c57e8c0110aa1cdc429880f0ed60944234806b055e10d400781cd000e005c073874b0f061f8437888c50f5a) (ReplayFast.packedGroup 2 0x5600340018001000a11f400e85a5096200442504005801200040078003000e00143748012800f00ac000800b001e0014042805508fa001c60f81d2800f002c000800f000600340838081010a00143748055003a001c31e85a508fa141c2d4803501ae))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477701 : (runProg 6 (evenMask 217) (s2477701,get4 s2477701 0) p2477701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h52 h53 h58 h64 h100 h107 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477701 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1290 u18 18) u25 25),Z2011,(R u53 Z2818 53)⟩,⟨⟨Z437,Z3908,Z437,Z437⟩,Z1457,Z2268,Z3052⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1586,Z2396,Z3297⟩,⟨⟨(R Z896 u81 81),(R Z4089 u29 29),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1803,Z2594,Z3509⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3786,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R Z1370 u89 89) u123 123),(R Z2059 u100 100),Z2859⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z3944,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1508,(R (R Z2327 u105 105) u125 125),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,Z1617,Z2424,Z3313⟩,⟨⟨Z980,(R Z4109 u100 100),Z980,Z980⟩,Z1883,Z2675,Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1386,(R Z2143 u58 58),Z2900⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,Z1532,Z2345,Z3198⟩,⟨⟨(R u71 Z727 71),(R Z4051 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1638,Z2462,Z3372⟩,⟨⟨(R u70 Z1095 70),Z4137,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1938 70),(R u53 (R Z2721 u49 49) 53),Z3619⟩⟩,⟨⟨⟨Z315,Z3876,Z315,Z315⟩,Z1408,Z2235,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3997,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1566,Z2368,Z3245⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,(R Z1741 u100 100),Z2483,Z3427⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4156,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R u7 Z1973 7),Z2794,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),Z2019,Z2838⟩,⟨⟨Z448,(R Z3916 u100 100),Z448,Z448⟩,(R (R Z1478 u85 85) u125 125),Z2278,(R (R Z3076 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1590,Z2410,Z3301⟩,⟨⟨Z942,Z4094,Z942,Z942⟩,Z1812,(R (R Z2619 u19 19) u52 52),Z3545⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3801,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1374 u89 89) u123 123),Z2121,(R Z2883 u64 64)⟩,⟨⟨(R u107 Z507 107),(R Z3952 u29 29),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1512,Z2331,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1622,Z2435,Z3318⟩,⟨⟨Z984,Z4114,Z984,Z984⟩,(R (R Z1903 u69 69) u117 117),Z2682,Z3599⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3858,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1390,(R Z2165 u105 105),Z2904⟩,⟨⟨Z560,Z3983,Z560,Z560⟩,Z1541,Z2353,(R u122 Z3203 122)⟩,⟨⟨Z735,Z4056,Z735,Z735⟩,(R u65 Z1679 65),Z2466,Z3378⟩,⟨⟨(R u70 Z1102 70),Z4141,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),(R u53 Z2756 53),Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3880,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1412,Z2239,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z613,Z4001,Z613,Z613⟩,Z1571,Z2376,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z777,Z4075,Z777,Z777⟩,(R Z1745 u100 100),Z2487,Z3436⟩,⟨⟨Z1191,Z4164,Z1191,Z1191⟩,(R u7 Z1978 7),(R Z2801 u117 117),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1322,Z2028,Z2849⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,Z1493,Z2300,(R u122 Z3091 122)⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1601,(R u107 Z2414 107),Z3305⟩,⟨⟨(R Z950 u81 81),Z4099,(R Z950 u81 81),(R Z950 u81 81)⟩,(R Z1824 u52 52),Z2630,Z3563⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3823,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1378,Z2128,Z2888⟩,⟨⟨(R u107 Z519 107),Z3962,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1517,Z2335,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1626,Z2446,Z3333⟩,⟨⟨Z992,Z4119,Z992,Z992⟩,(R u6 Z1914 6),Z2691,Z3608⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3862,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1394,(R u107 Z2214 107),Z2909⟩,⟨⟨Z572,(R Z3987 u29 29),Z572,Z572⟩,(R Z1557 u29 29),Z2359,Z3226⟩,⟨⟨Z749,Z4061,Z749,Z749⟩,Z1705,Z2472,Z3385⟩,⟨⟨(R u71 Z1144 71),Z4146,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1951 70),Z2764,Z3652⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3884,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1416,Z2243,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z622,Z4007,Z622,Z622⟩,Z1576,Z2380,(R Z3262 u123 123)⟩,⟨⟨Z786,(R Z4079 u29 29),Z786,Z786⟩,(R (R (R Z1772 u3 3) u33 33) u43 43),(R (R (R Z2564 u18 18) u49 49) u52 52),Z3443⟩,⟨Z1198,(R u71 Z1994 71),Z2806,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1347 u19 19),Z2039,(R Z2855 u117 117)⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R (R Z1502 u22 22) u29 29),Z2317,Z3095⟩,⟨⟨(R u70 Z673 70),Z4029,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1612 u64 64),(R u107 Z2419 107),Z3309⟩,⟨⟨(R (R Z976 u19 19) u52 52),(R Z4104 u100 100),(R (R Z976 u19 19) u52 52),(R (R Z976 u19 19) u52 52)⟩,(R u53 Z1866 53),(R Z2643 u113 113),Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3829,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1382,(R Z2138 u58 58),Z2895⟩,⟨⟨Z529,Z3972,Z529,Z529⟩,Z1522,Z2340,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1634,(R Z2458 u64 64),Z3341⟩,⟨⟨Z1000,Z4132,Z1000,Z1000⟩,(R u6 Z1923 6),(R Z2698 u100 100),Z3614⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1404,(R (R u107 Z2221 107) u123 123),(R u57 Z2921 57)⟩,⟨⟨Z577,(R Z3991 u100 100),Z577,Z577⟩,Z1562,Z2363,(R Z3234 u64 64)⟩,⟨⟨Z758,(R Z4065 u100 100),Z758,Z758⟩,(R (R Z1718 u2 2) u33 33),Z2477,Z3415⟩,⟨⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2790,Z3658⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1420,(R u107 Z2255 107),(R u57 Z3003 57)⟩,⟨⟨Z633,Z4011,Z633,Z633⟩,Z1582,Z2385,Z3293⟩,⟨⟨Z884,(R Z4084 u29 29),Z884,Z884⟩,(R u107 Z1789 107),(R u122 Z2581 122),Z3470⟩,⟨Z1207,(R u71 Z2002 71),Z2811,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),Z2013,(R u53 Z2820 53)⟩,⟨⟨Z440,Z3910,Z440,Z440⟩,(R (R Z1475 u85 85) u89 89),(R Z2275 u100 100),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1587,Z2398,Z3298⟩,⟨⟨Z929,(R Z4090 u100 100),Z929,Z929⟩,Z1804,(R (R Z2615 u49 49) u52 52),Z3510⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3787,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z1371 u89 89) u123 123),(R Z2060 u100 100),Z2869⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,Z1509,(R (R Z2328 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z686,(R Z4034 u29 29),Z686,Z686⟩,Z1618,(R u107 Z2425 107),Z3314⟩,⟨⟨Z981,(R Z4110 u100 100),Z981,Z981⟩,Z1889,Z2677,Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1387,(R u122 Z2155 122),Z2901⟩,⟨⟨Z552,Z3980,Z552,Z552⟩,Z1533,Z2346,Z3200⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1639,Z2463,Z3373⟩,⟨⟨(R u70 Z1097 70),Z4138,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1940 70),Z2753,Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1409,Z2236,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z3998,(R (R (R Z606 u5 5) u9 9) u29 29),(R (R (R Z606 u5 5) u9 9) u29 29)⟩,Z1567,Z2369,Z3246⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,(R Z1742 u100 100),Z2484,Z3432⟩,⟨⟨(R (R Z1186 u22 22) u23 23),Z4157,(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,(R u7 Z1974 7),Z2796,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3759,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1295 u18 18) u58 58),Z2022,Z2839⟩,⟨⟨Z450,Z3918,Z450,Z450⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2287,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z4020 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1593,Z2411,Z3302⟩,⟨⟨(R Z945 u81 81),Z4095,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1820 u52 52),(R (R Z2620 u19 19) u49 49),Z3546⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3803,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1375,Z2122,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u107 Z510 107),Z3954,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1513,Z2332,Z3158⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1623,Z2436,Z3320⟩,⟨⟨Z986,Z4115,Z986,Z986⟩,(R (R Z1904 u69 69) u117 117),Z2684,Z3602⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3859,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1391,(R u107 Z2201 107),Z2906⟩,⟨⟨Z562,Z3984,Z562,Z562⟩,Z1544,Z2356,Z3204⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,(R (R Z1687 u105 105) u113 113),Z2467,Z3380⟩,⟨⟨(R u70 Z1103 70),Z4143,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),(R u53 Z2758 53),Z3642⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3881,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1413,Z2240,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z616,Z4002,Z616,Z616⟩,Z1572,Z2377,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z778,Z4076,Z778,Z778⟩,Z1746,Z2541,Z3437⟩,⟨⟨Z1193,Z4165,Z1193,Z1193⟩,(R u71 Z1988 71),(R Z2802 u117 117),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3775,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1344 u19 19) u25 25),Z2033,Z2850⟩,⟨⟨Z468,Z3928,Z468,Z468⟩,Z1494,Z2301,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z667 70),Z4025,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1609 u64 64),(R u107 Z2415 107),Z3306⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,(R Z1825 u52 52),Z2639,Z3564⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3826,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1379,Z2130,Z2889⟩,⟨⟨Z521,Z3964,Z521,Z521⟩,Z1518,Z2336,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4044,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1627,Z2448,Z3335⟩,⟨⟨Z995,Z4120,Z995,Z995⟩,(R u6 Z1918 6),(R Z2694 u100 100),Z3610⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3863,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1395,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2910⟩,⟨⟨Z574,(R Z3988 u29 29),Z574,Z574⟩,(R (R Z1558 u23 23) u29 29),Z2360,Z3231⟩,⟨⟨Z751,Z4062,Z751,Z751⟩,Z1707,Z2473,Z3386⟩,⟨⟨(R u71 Z1146 71),Z4147,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1952,Z2765,Z3653⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3885,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1417,(R u107 Z2250 107),(R u122 Z2998 122)⟩,⟨⟨Z625,Z4008,Z625,Z625⟩,Z1578,Z2381,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z787,(R Z4081 u29 29),Z787,Z787⟩,(R u107 Z1783 107),(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58),Z3446⟩,⟨Z1200,(R u71 Z1997 71),(R u53 Z2807 53),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1354,Z2040,(R Z2856 u117 117)⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R (R Z1503 u22 22) u29 29),(R (R Z2323 u105 105) u125 125),Z3097⟩,⟨⟨(R u70 Z674 70),Z4030,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1613 u64 64),(R u107 Z2420 107),Z3310⟩,⟨⟨(R (R Z977 u18 18) u52 52),(R Z4105 u100 100),(R (R Z977 u18 18) u52 52),(R (R Z977 u18 18) u52 52)⟩,(R (R Z1874 u5 5) u33 33),(R (R Z2644 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1383,(R Z2140 u58 58),Z2896⟩,⟨⟨Z532,Z3974,Z532,Z532⟩,Z1523,Z2341,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4048,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1635,(R Z2459 u64 64),Z3351⟩,⟨⟨Z1001,Z4133,Z1001,Z1001⟩,(R u6 Z1924 6),(R Z2699 u100 100),Z3615⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1405,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z578,(R Z3992 u100 100),Z578,Z578⟩,Z1563,Z2365,(R Z3235 u64 64)⟩,⟨⟨Z760,Z4066,Z760,Z760⟩,Z1724,Z2479,Z3417⟩,⟨⟨(R Z1158 u85 85),Z4152,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u7 Z1967 7),Z2791,Z3661⟩⟩,⟨⟨⟨Z421,Z3902,Z421,Z421⟩,Z1421,(R u107 Z2256 107),(R u57 Z3010 57)⟩,⟨⟨(R u6 Z635 6),Z4012,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1583,Z2386,Z3294⟩,⟨⟨Z886,(R Z4086 u29 29),Z886,Z886⟩,(R Z1795 u100 100),(R u122 Z2582 122),Z3471⟩,⟨Z1210,(R u71 Z2003 71),Z2812,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1292 u25 25) u58 58),Z2016,Z2823⟩,⟨⟨(R (R Z442 u2 2) u9 9),(R Z3912 u29 29),(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2276,(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4017,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1588,(R Z2404 u43 43),Z3299⟩,⟨⟨Z931,Z4091,Z931,Z931⟩,Z1806,(R (R (R Z2616 u19 19) u49 49) u52 52),Z3512⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3789,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u107 Z504 107),Z3948,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1510,Z2329,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1620,(R u107 Z2427 107),Z3315⟩,⟨⟨Z982,(R Z4111 u100 100),Z982,Z982⟩,(R (R Z1901 u69 69) u117 117),Z2678,Z3579⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3840,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1388,(R u122 Z2157 122),Z2902⟩,⟨⟨Z553,Z3981,Z553,Z553⟩,Z1534,Z2348,(R u122 Z3201 122)⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1670 65),Z2464,Z3375⟩,⟨⟨(R u70 Z1099 70),Z4139,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1941 70),(R u53 Z2754 53),Z3633⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3878,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1410,Z2237,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z609,Z3999,Z609,Z609⟩,Z1569,Z2371,Z3247⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,(R Z1743 u100 100),Z2485,Z3433⟩,⟨⟨(R (R Z1187 u22 22) u23 23),Z4162,(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,(R u7 Z1976 7),Z2797,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u122 Z1308 122),Z2023,Z2840⟩,⟨⟨Z451,Z3922,Z451,Z451⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2297,(R u122 Z3089 122)⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,Z1595,Z2412,Z3303⟩,⟨⟨(R Z947 u81 81),Z4096,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1822 u52 52),Z2626,Z3548⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3805,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1376,Z2124,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u107 Z513 107),(R Z3956 u100 100),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1514,Z2333,Z3167⟩,⟨⟨(R u7 Z700 7),Z4040,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1624,Z2440,Z3328⟩,⟨⟨Z987,Z4116,Z987,Z987⟩,Z1905,Z2686,Z3603⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3860,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1392,(R u107 Z2203 107),Z2907⟩,⟨⟨Z563,Z3985,Z563,Z563⟩,Z1553,Z2357,(R Z3208 u125 125)⟩,⟨⟨Z745,Z4059,Z745,Z745⟩,Z1693,Z2470,Z3382⟩,⟨⟨(R Z1105 u85 85),Z4144,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u70 Z1949 70),(R u53 Z2759 53),Z3645⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3882,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1414,Z2241,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1573,Z2378,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z781,(R Z4077 u29 29),Z781,Z781⟩,Z1752,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3439⟩,⟨⟨Z1194,Z4166,Z1194,Z1194⟩,(R u71 Z1991 71),(R Z2803 u117 117),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1345 u25 25),Z2034,(R Z2853 u117 117)⟩,⟨⟨Z469,Z3932,Z469,Z469⟩,Z1497,Z2306,(R u122 Z3093 122)⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1610 u64 64),Z2416,Z3307⟩,⟨⟨(R (R (R Z973 u18 18) u19 19) u52 52),Z4101,(R (R (R Z973 u18 18) u19 19) u52 52),(R (R (R Z973 u18 18) u19 19) u52 52)⟩,Z1852,(R (R Z2641 u113 113) u123 123),Z3566⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3827,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1380,Z2132,Z2890⟩,⟨⟨Z527,Z3966,Z527,Z527⟩,Z1519,Z2337,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1628,Z2453,Z3337⟩,⟨⟨Z998,Z4121,Z998,Z998⟩,(R u6 Z1920 6),(R Z2696 u100 100),Z3611⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3864,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1402,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2911⟩,⟨⟨Z575,Z3989,Z575,Z575⟩,(R (R Z1560 u23 23) u29 29),Z2361,(R Z3232 u64 64)⟩,⟨⟨Z752,(R Z4063 u29 29),Z752,Z752⟩,Z1710,Z2474,Z3388⟩,⟨⟨(R u71 Z1153 71),Z4149,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2767,Z3654⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3886,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1418,(R u107 Z2252 107),(R u57 Z3000 57)⟩,⟨⟨(R Z627 u69 69),Z4009,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1579,Z2382,Z3291⟩,⟨⟨Z789,(R Z4082 u29 29),Z789,Z789⟩,Z1784,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3454⟩,⟨Z1202,(R u71 Z1999 71),(R u53 Z2808 53),Z3735⟩⟩⟩,⟨⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z1356,Z2045,Z2857⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,(R (R Z1505 u22 22) u29 29),(R Z2324 u105 105),(R Z3103 u123 123)⟩,⟨⟨(R u70 Z676 70),Z4031,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1615,(R u107 Z2421 107),Z3311⟩,⟨⟨Z978,(R Z4106 u100 100),Z978,Z978⟩,Z1879,(R (R Z2646 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1384,(R Z2141 u58 58),Z2897⟩,⟨⟨Z538,Z3976,Z538,Z538⟩,Z1528,Z2342,(R u122 Z3196 122)⟩,⟨⟨(R u71 Z723 71),(R Z4049 u29 29),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1636,(R Z2460 u64 64),Z3352⟩,⟨⟨Z1002,Z4134,Z1002,Z1002⟩,(R u6 Z1925 6),(R u53 Z2703 53),Z3616⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1406,Z2223,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,Z1564,Z2366,(R Z3236 u64 64)⟩,⟨⟨Z761,Z4068,Z761,Z761⟩,Z1725,Z2480,Z3422⟩,⟨⟨Z1163,Z4154,Z1163,Z1163⟩,(R u7 Z1968 7),Z2792,Z3663⟩⟩,⟨⟨⟨Z433,Z3904,Z433,Z433⟩,Z1425,(R u107 Z2259 107),(R u57 Z3012 57)⟩,⟨⟨(R u6 Z638 6),Z4013,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1584,Z2390,Z3295⟩,⟨⟨(R Z892 u81 81),(R Z4087 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1800,Z2583,Z3472⟩,⟨Z1213,(R u71 Z2004 71),Z2814,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),Z2017,Z2837⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3914,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R (R Z1477 u89 89) u125 125),Z2277,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4018 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1589,(R u107 Z2409 107),Z3300⟩,⟨⟨Z933,Z4093,Z933,Z933⟩,Z1810,(R (R (R Z2618 u19 19) u49 49) u52 52),Z3515⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3792,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1373 u123 123),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z506,Z3950,Z506,Z506⟩,Z1511,Z2330,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z691 7),(R Z4036 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1621,Z2432,Z3316⟩,⟨⟨Z983,(R Z4112 u100 100),Z983,Z983⟩,(R (R Z1902 u69 69) u117 117),Z2680,Z3598⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1389,(R u122 Z2160 122),Z2903⟩,⟨⟨Z559,Z3982,Z559,Z559⟩,Z1540,Z2351,(R u122 Z3202 122)⟩,⟨⟨(R u71 Z732 71),Z4055,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1673 65),Z2465,Z3376⟩,⟨⟨(R u70 Z1100 70),Z4140,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),(R u53 Z2755 53),Z3635⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3879,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1411,Z2238,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,Z1570,Z2374,Z3257⟩,⟨⟨Z775,Z4074,Z775,Z775⟩,Z1744,Z2486,Z3434⟩,⟨⟨Z1190,Z4163,Z1190,Z1190⟩,(R u7 Z1977 7),(R Z2800 u117 117),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1316 u89 89),Z2025,Z2841⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1481,Z2299,(R u122 Z3090 122)⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1599,(R u107 Z2413 107),Z3304⟩,⟨⟨(R Z948 u81 81),Z4098,(R Z948 u81 81),(R Z948 u81 81)⟩,(R Z1823 u52 52),Z2627,Z3550⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3806,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1377,Z2126,Z2887⟩,⟨⟨(R u107 Z516 107),Z3958,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1516,Z2334,Z3178⟩,⟨⟨(R u7 Z703 7),Z4041,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1625,Z2444,Z3331⟩,⟨⟨Z988,Z4117,Z988,Z988⟩,(R u6 Z1912 6),Z2688,Z3606⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3861,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1393,(R u107 Z2205 107),Z2908⟩,⟨⟨Z569,Z3986,Z569,Z569⟩,(R (R Z1555 u23 23) u29 29),Z2358,Z3211⟩,⟨⟨Z746,Z4060,Z746,Z746⟩,Z1704,Z2471,Z3384⟩,⟨⟨(R u71 Z1142 71),Z4145,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1950 70),(R u53 Z2761 53),Z3651⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3883,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1415,Z2242,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z619,Z4004,Z619,Z619⟩,Z1575,Z2379,(R Z3261 u125 125)⟩,⟨⟨Z784,(R (R Z4078 u29 29) u100 100),Z784,Z784⟩,(R (R (R Z1768 u3 3) u33 33) u43 43),(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3441⟩,⟨⟨Z1196,Z4167,Z1196,Z1196⟩,(R u71 Z1993 71),(R Z2804 u117 117),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1346 u19 19) u25 25),Z2035,(R Z2854 u117 117)⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,Z1500,Z2311,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z670 70),Z4028,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1611 u64 64),Z2418,Z3308⟩,⟨⟨(R (R (R Z975 u18 18) u19 19) u52 52),(R Z4102 u100 100),(R (R (R Z975 u18 18) u19 19) u52 52),(R (R (R Z975 u18 18) u19 19) u52 52)⟩,(R u53 Z1860 53),(R (R Z2642 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3828,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1381,Z2135,Z2892⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,Z1520,Z2339,(R Z3182 u64 64)⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1629,(R Z2456 u64 64),Z3339⟩,⟨⟨Z999,Z4122,Z999,Z999⟩,(R u6 Z1921 6),(R Z2697 u100 100),Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1403,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u57 Z2919 57)⟩,⟨⟨Z576,Z3990,Z576,Z576⟩,Z1561,Z2362,(R Z3233 u64 64)⟩,⟨⟨Z755,Z4064,Z755,Z755⟩,(R (R Z1715 u2 2) u33 33),Z2476,Z3390⟩,⟨⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2770,Z3656⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3898,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1419,(R u107 Z2253 107),(R u57 Z3001 57)⟩,⟨⟨(R Z628 u69 69),Z4010,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1581,Z2384,Z3292⟩,⟨⟨Z882,(R Z4083 u29 29),Z882,Z882⟩,(R u107 Z1786 107),(R u122 Z2578 122),Z3469⟩,⟨Z1204,(R u71 Z2000 71),(R u53 Z2809 53),Z3737⟩⟩⟩,⟨⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z1365,Z2051,(R Z2858 u117 117)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z3942,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,(R (R Z1506 u22 22) u29 29),(R (R Z2325 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1616,Z2422,Z3312⟩,⟨⟨Z979,(R Z4107 u100 100),Z979,Z979⟩,Z1880,Z2674,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1385,(R Z2142 u58 58),Z2898⟩,⟨⟨Z550,Z3978,Z550,Z550⟩,Z1531,Z2343,(R u122 Z3197 122)⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1637,(R Z2461 u64 64),Z3353⟩,⟨⟨Z1003,Z4136,Z1003,Z1003⟩,(R u70 Z1935 70),(R u53 (R u21 Z2704 21) 53),Z3617⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1407,Z2234,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,Z1565,Z2367,Z3237⟩,⟨⟨Z763,Z4069,Z763,Z763⟩,Z1727,Z2482,Z3425⟩,⟨⟨Z1181,Z4155,Z1181,Z1181⟩,(R u7 Z1971 7),Z2793,Z3670⟩⟩,⟨⟨⟨Z434,Z3906,Z434,Z434⟩,Z1427,Z2262,(R u57 Z3014 57)⟩,⟨⟨(R u6 Z641 6),Z4014,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1585,Z2392,Z3296⟩,⟨⟨(R Z894 u81 81),(R Z4088 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1801,(R Z2590 u113 113),Z3473⟩,⟨Z1269,Z2005,(R u53 Z2817 53),Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477701 ok2477701)
