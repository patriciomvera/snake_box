import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014928) (lf 155653) (lf 155653)) (node (lf 25841275035683) (lf 3359079) (lf 25841275035683) (lf 25841275035683)) (node (lf 140200551866551) (lf 139653681234026) (lf 140200551866551) (lf 140200551866551)) (lf 1794139)) (node (node (lf 1695903) (lf 1720445434923302974) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 15301910628) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369576645) (lf 140202699612375)) (node (node (lf 48932092846103) (lf 3244301) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751766697) (lf 15033573472) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 128655343566906) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353741) (lf 13429720636300764741676))) (node (node (node (lf 172037) (lf 8120901689) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3342709) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228421268288241696) (lf 68725987057755)) (node (node (lf 1234000593027235859) (lf 70927023808577) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703013) (lf 10201653272) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 106390194929471084095537184)) (node (node (lf 7969822186296669536392) (lf 3277077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3408193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 110512261243017) (lf 2089179) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 3539325) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 10537345173) (lf 141304224751857) (lf 10537345173) (lf 10537345173)) (node (lf 15906349229) (lf 15033491552) (lf 15906349229) (lf 15906349229)) (lf 57729796874311) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3359007) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167352037526) (lf 105564391079976) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 123705863938201) (lf 3490121) (lf 123705863938201) (lf 123705863938201)) (node (lf 16980123837) (lf 136353804124246) (lf 16980123837) (lf 16980123837)) (lf 1777753) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 17249050813) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 11275378728) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 69825364451415)) (node (node (lf 118207768879251) (lf 3162371) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 10201735192) (lf 12819226795) (lf 12819226795)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 12416639145) (lf 119858981978166) (lf 12416639145) (lf 12416639145)) (lf 16040714443) (lf 59930564976683)) (node (node (lf 24741763391523) (lf 3391835) (lf 24741763391523) (lf 24741763391523)) (node (lf 34638576148511) (lf 138553498501216) (lf 34638576148511) (lf 34638576148511)) (lf 136904298930391) (lf 9372026984762365821102)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 3506535) (lf 56628003282983) (lf 56628003282983)) (node (lf 9371810785588751548590) (lf 138555109113976) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1558297154291458122)) (node (node (lf 139273) (lf 17249067231) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 43435608825923) (lf 9371954918371161194702)) (node (node (lf 84628054252196339615170568) (lf 3162383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 15436226662) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 130857454854310)) (node (node (lf 6375858207) (lf 3506487) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (lf 8855446076609906966672) (lf 132507057873101))) (node (node (node (lf 1220741) (lf 141303956054201) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 3424633) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 84672462880915) (lf 70926889394241) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 12214919222) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103861798) (lf 117657945423896) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 53330676293663) (lf 3424579) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 126457259802696) (lf 68723839311931) (lf 68723839311931)) (lf 1540279456911376406) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 1794235) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 3441023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 9298167940976811278492)) (node (node (lf 17044108140563) (lf 141304224686273) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (lf 99135754491495030974873608) (lf 8302034753247350751392)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 8264866511433774596240) (lf 3342667) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16980091037) (lf 125358956118106) (lf 16980091037) (lf 16980091037)) (lf 66526426882121) (lf 132507192058063))) (node (node (node (lf 253969) (lf 141304224653533) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 12483338298) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 69825364418639)) (node (node (lf 100615985488019) (lf 3227907) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 12215001142) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 128655075131446) (lf 106115288719513) (lf 106115288719513)) (lf 8781650092566125297862) (lf 1630362445917274154)) (node (node (lf 95119098552483) (lf 3178845) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216672815) (lf 16107995236) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043033) (lf 141303419363561)))) (node (node (node (node (lf 1335431) (lf 1024101) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 3441003) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 1558297154224209946)) (node (node (lf 1187977) (lf 17114587327) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 16644087928) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685090965) (lf 1966225) (lf 12685090965) (lf 12685090965)) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 12819112095) (lf 3391803) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881812010) (lf 123158187999296) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14832836757) (lf 130307900350637))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 3539321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389105) (lf 139103322218715)) (node (node (lf 1243008891927830532) (lf 141304359002337) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 11611234469) (lf 12886007872) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3473689) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973036613654) (lf 126454038577176) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 53330676293657) (lf 3162439) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 138551887888456) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881943) (lf 61030076833839))) (node (node (node (lf 368645) (lf 8658067549) (lf 368645) (lf 368645)) (node (lf 92919941079177) (lf 57349) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 69825498701915)) (node (node (lf 47830836387863) (lf 141303956119745) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 1966215) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 1946378261) (lf 3522851) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136297) (lf 16107503656) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 136354072559706) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073) (lf 140203773485287))) (node (node (node (lf 9961593105864873607174) (lf 1153060608667254972) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 13422862408) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 12886089792) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 61029942616103)) (node (node (lf 14832345237) (lf 3440941) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 139650191573046) (lf 136901614297241) (lf 136901614297241)) (lf 12396576851988690042896) (lf 15906726059)) (node (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691405471) (lf 128658296356966) (lf 106115691405471) (lf 106115691405471)) (lf 16711885001) (lf 132507191877809)))) (node (node (node (node (lf 1597603) (lf 8658034777) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3309935) (lf 100616656707747) (lf 100616656707747)) (lf 35738221944865) (lf 14967070875)) (node (node (lf 1204243) (lf 70927023841401) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 17046741118) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 53332689952801)) (node (node (lf 101715631349909) (lf 3490067) (lf 101715631349909) (lf 101715631349909)) (node (lf 12617973908) (lf 16912621692) (lf 12617973908) (lf 12617973908)) (lf 5167996997) (lf 66527500755017)) (node (node (lf 14966579355) (lf 3522875) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814563866) (lf 16107700288) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14765719700) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 2072811) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 3391869) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 14832853149)) (node (node (lf 10537312403) (lf 141304358969537) (lf 10537312403) (lf 10537312403)) (node (lf 12685025453) (lf 14362402902) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 138548666662936) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 123705863954589) (lf 3375433) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107357) (lf 125358687682646) (lf 12685107357) (lf 12685107357)) (lf 122060287959190) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 8389369917) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 1187973) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 53332690001951)) (node (node (lf 47832447049751) (lf 9482770506747171569856) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 16912539772) (lf 11879702695) (lf 11879702695)) (lf 128107132035271) (lf 6778560549)) (node (node (lf 4093878293) (lf 3227943) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 102266795671606) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 11476967587) (lf 3473751) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956087) (lf 126458870415456) (lf 69823350956087) (lf 69823350956087)) (lf 14564384969) (lf 140203773452463))) (node (node (node (lf 1302663) (lf 70927023595583) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 14362484822) (lf 132503030849709) (lf 132503030849709)) (lf 58829979639883) (lf 1612345848116068390)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (node (lf 12416524441) (lf 119859250413626) (lf 12416524441) (lf 12416524441)) (lf 132505178595529) (lf 59930565189709)) (node (node (lf 15369314469) (lf 3539297) (lf 15369314469) (lf 15369314469)) (node (lf 140200686117039) (lf 139653412798566) (lf 140200686117039) (lf 140200686117039)) (lf 123709622395033) (lf 132507057660081))))) (node (node (node (node (node (lf 286725) (lf 9445818464107210014896) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 3408231) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551833775) (lf 16644964472) (lf 140200551833775) (lf 140200551833775)) (lf 52233044189259)) (node (node (lf 1695919) (lf 14093889002892771967038) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 15435874309) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 122610245099679)) (node (node (lf 84626873552489231146975240) (lf 3260685) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 15301640209) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 4228112411) (lf 3408183) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 16107651130) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353737) (lf 13429788191944442740780))) (node (node (node (lf 303109) (lf 13872528070709319761976) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3252619) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288176160) (lf 53332555816989)) (node (node (lf 10134659219) (lf 70927023611969) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 106390194929471084095471648)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930775) (lf 102264782405656) (lf 34638441930775) (lf 34638441930775)) (lf 7315529805) (lf 57731139051561)) (node (node (lf 1318945) (lf 3440961) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 119860189937736) (lf 1548349) (lf 1548349)) (lf 1540282755513507910) (lf 9298240007368016167084))) (node (node (node (lf 6198790635083801870468) (lf 2089147) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 3359103) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 1253525) (lf 141304224751841) (lf 1253525) (lf 1253525)) (node (lf 8707709976289488486564) (lf 15301640199) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 837756402579759250) (lf 3408159) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552431766) (lf 109962437656616) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 123708011454621) (lf 3539273) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 138552827412566) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348809) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 16980484317) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 12214255621) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 11274616849) (lf 16040452267) (lf 16040452267)) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 12416639129) (lf 123157516910646) (lf 12416639129) (lf 12416639129)) (lf 14966972615) (lf 61030076604459)) (node (node (lf 55528088969251) (lf 3440987) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823216705591) (lf 139653010145376) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509721) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 3539303) (lf 56628540153895) (lf 56628540153895)) (node (lf 9371810785588751548574) (lf 139654620758136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1558297154291458074)) (node (node (lf 270353) (lf 17249067199) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 1966085) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 84628054252200188107210760) (lf 3211535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855234388183685070992) (lf 15704342545) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 86441664369572614550798358) (lf 3522871) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399003) (lf 109964048269376) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906933904) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 136904835801273) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3449251) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 12839492374438441746460)) (node (node (lf 1220629) (lf 70926620958785) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 12482723847) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 123710025212113)) (node (node (lf 50029859659795) (lf 3375385) (lf 50029859659795) (lf 50029859659795)) (node (lf 1396149973103861782) (lf 119856968712216) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 35736342732825) (lf 3457347) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 128656283091016) (lf 68723839311917) (lf 68723839311917)) (lf 12617996333166656798742) (lf 1957999))) (node (node (node (lf 368657) (lf 1144052859522465978) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 3473791) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197695649) (lf 1826911)) (node (node (lf 30238247673875) (lf 141304224555201) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 15704342535) (lf 7449485359) (lf 7449485359)) (lf 99135754527523827993837576) (lf 9445746397716005191840)) (node (node (lf 981886983952621714) (lf 3211553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558553) (lf 125355600674856) (lf 35737953558553) (lf 35737953558553)) (lf 7449731147) (lf 132506789159081)) (node (node (lf 8265006124671624773776) (lf 3359055) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401632412) (lf 126458467762266) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 48934106505241) (lf 132507192058031))) (node (node (node (lf 385041) (lf 141304224653501) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 12885426181) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 12482723857) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262138234951729288) (lf 129757741613220)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 16107618358) (lf 136902151184567) (lf 136902151184567)) (lf 1712209) (lf 1630363545428901930)) (node (node (lf 11342749859) (lf 3318163) (lf 11342749859) (lf 11342749859)) (node (lf 69823216672799) (lf 136354743648356) (lf 69823216672799) (lf 69823216672799)) (lf 15101272265) (lf 132507192074449)))) (node (node (node (node (lf 1597575) (lf 204517485248612) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 3457387) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 14967087323)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 16912449541) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 101715631349911) (lf 3326223) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416491669) (lf 16643981329) (lf 12416491669) (lf 12416491669)) (lf 1053962173263995074) (lf 66527500755045)) (node (node (lf 14966595743) (lf 3440955) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371881811994) (lf 125357211287616) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14564237461) (lf 139104396091621))) (node (node (node (lf 319495) (lf 136904768684216) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 86321931657363) (lf 141304359002305) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 13422362631) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091751) (lf 128653061865496) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 87045020344130017658339344) (lf 3227975) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557187741) (lf 139651399532616) (lf 106115557187741) (lf 106115557187741)) (lf 119311441649815) (lf 69826438324303))) (node (node (node (lf 630789) (lf 8658067517) (lf 630789) (lf 630789)) (node (lf 128104447402149) (lf 1105925) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 53332690034719)) (node (node (lf 47832447000599) (lf 141303419248833) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 16643981319) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 1876069)) (node (node (lf 4093878299) (lf 3195173) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136281) (lf 136350717116456) (lf 66524279136281) (lf 66524279136281)) (lf 100949364644900102929465414) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3359063) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244511) (lf 138553095848026) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369) (lf 131407411994831))) (node (node (node (lf 1302673) (lf 2089087) (lf 1302673) (lf 1302673)) (node (lf 58827026571307) (lf 14362001413) (lf 58827026571307) (lf 58827026571307)) (lf 13490495683) (lf 123710025195679)) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215841098488869093392) (lf 13422362641) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50032947060803) (lf 61029808136231)) (node (node (lf 14832607389) (lf 3457325) (lf 14832607389) (lf 14832607389)) (node (lf 12953526441) (lf 105565599039546) (lf 12953526441) (lf 12953526441)) (lf 12396644407632502292496) (lf 1071986469458493610)) (node (node (lf 15369281699) (lf 3440993) (lf 15369281699) (lf 15369281699)) (node (lf 106115691372719) (lf 16108011622) (lf 106115691372719) (lf 106115691372719)) (lf 14564270233) (lf 141303419347177)))) (node (node (node (node (lf 873787397950718084) (lf 8658034745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3342703) (lf 127004935774371) (lf 127004935774371)) (lf 70922862567473) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 70927023841377) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 1187847) (lf 1417261) (lf 1417261)) (lf 98531217821732469624815622) (lf 70925010329633)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12349374612) (lf 17046683665) (lf 12349374612) (lf 12349374612)) (lf 6241755211) (lf 66527500754985)) (node (node (lf 12819095703) (lf 3277117) (lf 12819095703) (lf 12819095703)) (node (lf 12819341499) (lf 136352327729216) (lf 12819341499) (lf 12819341499)) (lf 14497120404) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 2072795) (lf 1368199) (lf 1368199)) (node (lf 57728185999399) (lf 3416479) (lf 57728185999399) (lf 57728185999399)) (lf 141300197744801) (lf 15101305037)) (node (node (lf 10537312403) (lf 141304358904033) (lf 10537312403) (lf 10537312403)) (node (lf 15906250925) (lf 14630469639) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 141302345474265)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 139648178307096) (lf 855785096552431766) (lf 855785096552431766)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 123705863954585) (lf 3408201) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (lf 118761685827734) (lf 13503584176538449985582))) (node (node (node (lf 1286289) (lf 14020102025498287898684) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 10200743941) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 84022336846697872777953286) (lf 9482770506746634698944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 17046683655) (lf 12819243183) (lf 12819243183)) (lf 119311039013061) (lf 13134568226422339960868)) (node (node (lf 6241361941) (lf 3260711) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 105565330604086) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 1925227)) (node (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956079) (lf 128657893703776) (lf 69823350956079) (lf 69823350956079)) (lf 16711885015) (lf 9372026984762366017742))) (node (node (node (lf 1433735) (lf 69826438225983) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 15033171973) (lf 58827831894059) (lf 58827831894059)) (lf 15369543875) (lf 140202833862863)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 14630469649) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 13208364209916567142438)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (node (lf 16711622825) (lf 123157785346106) (lf 16711622825) (lf 16711622825)) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 15369347237) (lf 3375461) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117023) (lf 16108044394) (lf 140200686117023) (lf 140200686117023)) (lf 136904298930329) (lf 141303419314385))))) (node (node (node (node (node (lf 548869) (lf 8892402629997261095088) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 3424615) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200551833759) (lf 16913399932) (lf 140200551833759) (lf 140200551833759)) (lf 51133398212635)) (node (node (lf 927837191354318982) (lf 1720444884026638398) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 84628054144109948558278664) (lf 3293453) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607917) (lf 15302008932) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3424567) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 136351925076026) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 132507057873125))) (node (node (node (lf 565253) (lf 141303956185305) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3375481) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268019740704) (lf 68725718605853)) (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 11275395112) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 106390194929471083827036192)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (lf 7315628109) (lf 66527500509225)) (node (node (lf 35736342749209) (lf 3522881) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 123158724870216) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 8855504637150434525356))) (node (node (node (lf 7379382255801213173892) (lf 1925339) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347790445215167578120) (lf 3383707) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728433) (lf 16980353229)) (node (node (lf 1286293) (lf 141304224751809) (lf 1286293) (lf 1286293)) (node (lf 1433647) (lf 15301927012) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877828) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3440927) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465886920854) (lf 117659019165736) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 128108474212521)) (node (node (lf 123708011454617) (lf 3162443) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 139652339056726) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769431) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 16980484285) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12214902838) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 3195139) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 11275477032) (lf 12819226791) (lf 12819226791)) (lf 128106595131529) (lf 129757943210180)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 16711622839) (lf 125356540198966) (lf 16711622839) (lf 16711622839)) (lf 16040714439) (lf 1630363545496281162)) (node (node (lf 55528357437477) (lf 3473755) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043081) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597573) (lf 1024121) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 3359083) (lf 30239724199971) (lf 30239724199971)) (node (lf 9371810785588751483038) (lf 139654889193596) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 1966213) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 9371954918371161194654)) (node (node (lf 84628054252200188107194376) (lf 3244303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497320592) (lf 15704662122) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 3178809) (lf 10805829787) (lf 10805829787)) (node (lf 33539064422427) (lf 117660629778496) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609772716176) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 140754200363224) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3473785) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 15101305051)) (node (node (lf 15944596496403) (lf 141304359002361) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318390292645) (lf 12483354682) (lf 97318390292645) (lf 97318390292645)) (lf 127008023044291) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3408153) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396146674501730326) (lf 123155503644696) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658900734477227884572) (lf 16107765832) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 3506559) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 141303956250849) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 15704580202) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877768) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 126455112319016) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 8265006124671490523280) (lf 3178833) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1564735) (lf 128657491050586) (lf 1564735) (lf 1564735)) (lf 66526426882073) (lf 140203907735759))) (node (node (node (lf 647185) (lf 141304224522429) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 12885991488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 105784551419033653416149022)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 12483436602) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 101717107875993) (lf 136351656640566) (lf 101717107875993) (lf 101717107875993)) (lf 53331750412361) (lf 16040960235)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691405495) (lf 138553766936676) (lf 106115691405495) (lf 106115691405495)) (lf 16711950553) (lf 132507192074417)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 3342701) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356228129) (lf 14832853147)) (node (node (lf 1450129) (lf 1153061708313116862) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 16912523388) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 1843297)) (node (node (lf 119307817394327) (lf 3391763) (lf 119307817394327) (lf 119307817394327)) (node (lf 12684927125) (lf 16644186232) (lf 12684927125) (lf 12684927125)) (lf 1679437) (lf 57731273498697)) (node (node (lf 10671579287) (lf 3473723) (lf 10671579287) (lf 10671579287)) (node (lf 11584834534455803985946) (lf 126456722931776) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832672917) (lf 132507057823949))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 14832853197)) (node (node (lf 10268876947) (lf 141304358969585) (lf 10268876947) (lf 10268876947)) (node (lf 15906218155) (lf 13422878792) (lf 15906218155) (lf 15906218155)) (lf 8486466154191170060422) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3522841) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 16107372568) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 87046200935750735069642768) (lf 3260743) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139101174472891) (lf 119861129461846) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 69826438324271))) (node (node (node (lf 368669) (lf 8389501021) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 139269) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 53332690001999)) (node (node (lf 47830836371475) (lf 9482770506747171700960) (lf 47830836371475) (lf 47830836371475)) (node (lf 91277957943850287122169894) (lf 16644104312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 7315726437)) (node (node (lf 6241361947) (lf 3162407) (lf 6241361947) (lf 6241361947)) (node (lf 35737953443865) (lf 138549740404776) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 1306066984232058915) (lf 3408215) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 69823350956091) (lf 139652607492186) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385) (lf 131407411994799))) (node (node (node (lf 1433745) (lf 70927023726687) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 14362386518) (lf 32438613270563) (lf 32438613270563)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11215908654132681342992) (lf 13422960712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 58829979623499) (lf 1612349146718330950)) (node (node (lf 8117414157133615939732) (lf 3440943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526425) (lf 109963645616186) (lf 12953526425) (lf 12953526425)) (lf 123709085573325) (lf 1941613)) (node (node (lf 11611218085) (lf 3490145) (lf 11611218085) (lf 11611218085)) (node (lf 106115691372703) (lf 136354877866086) (lf 106115691372703) (lf 106115691372703)) (lf 16711884953) (lf 132507057856721)))) (node (node (node (node (lf 1089541) (lf 8121032793) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3482023) (lf 100617059377319) (lf 100617059377319)) (lf 70922862469153) (lf 1810525)) (node (node (lf 1812111379) (lf 70927023841345) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 1187975) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 70925010313249)) (node (node (lf 7969714099905612644488) (lf 3195157) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12617810068) (lf 17046839422) (lf 12617810068) (lf 12617810068)) (lf 7315497035) (lf 57731273269289)) (node (node (lf 14966579351) (lf 3350935) (lf 14966579351) (lf 14966579351)) (node (lf 12819325099) (lf 138551351017536) (lf 12819325099) (lf 12819325099)) (lf 14765555860) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 2072763) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 3441021) (lf 57727112241161) (lf 57727112241161)) (lf 106115557171377) (lf 16980386013)) (node (node (lf 1220755) (lf 141304358904001) (lf 1220755) (lf 1220755)) (node (lf 12684992677) (lf 14630838362) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 141302345474257)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954168998) (lf 100066832859176) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 132506789388489)) (node (node (lf 123708011454623) (lf 3424585) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559213) (lf 128657222615126) (lf 12953559213) (lf 12953559213)) (lf 999917878962077846) (lf 13503584176538181550126))) (node (node (node (lf 1417361) (lf 17249050861) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 10201636888) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 84023517546408279781031942) (lf 9482770504547611443392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040468655) (lf 17046757502) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 6241624093) (lf 3309863) (lf 6241624093) (lf 6241624093)) (node (lf 11511308765289750265880) (lf 109963377180726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 93469629776035) (lf 3539287) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823350956063) (lf 16107962464) (lf 69823350956063) (lf 69823350956063)) (lf 14564384921) (lf 9372026984762366017710))) (node (node (node (lf 1695879) (lf 1720445434923434078) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 15033475168) (lf 58827831861283) (lf 58827831861283)) (lf 13758963909) (lf 140202833862815)) (node (node (lf 31338296188951) (lf 3178765) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849705) (lf 14630920282) (lf 132503030849705) (lf 132503030849705)) (lf 12175256455500821782594) (lf 1612349146650951718)) (node (node (lf 4228128799) (lf 3260721) (lf 4228128799) (lf 4228128799)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 8412490009117514285188) (lf 3391845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911309487) (lf 136355146301546) (lf 105015911309487) (lf 105015911309487)) (lf 136903761928345) (lf 141303419314353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 3457383) (lf 30239724216359) (lf 30239724216359)) (node (lf 7084410014100092207262) (lf 17047617662) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 52232909840411)) (node (node (lf 1187857) (lf 17249067247) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 140202699579551)) (node (node (lf 84628054252200188107210772) (lf 3326221) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 15435874321) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 6375596055) (lf 3473719) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433495704) (lf 138550948364346) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855378520966094717072) (lf 139104396091627))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3408249) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228420168508112928) (lf 68725987057741)) (node (node (lf 10403111059) (lf 70926889590849) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 12214255623) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 106390194929469984315408416)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 109961363914776) (lf 34638307581975) (lf 34638307581975)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 125357748158536) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507862) (lf 9298240007368015970476))) (node (node (node (lf 7379454313395251101828) (lf 1925307) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826474012186542088) (lf 3408255) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 16980353181)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 99135164195684672269221896) (lf 9445746397716005191888)) (node (node (lf 981886983952629915) (lf 3522847) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 7084274890716363292816) (lf 3195211) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16980091053) (lf 123159932829786) (lf 16980091053) (lf 16980091053)) (lf 53332287348761) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 16980353213) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 12482723845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 111063963566275) (lf 69825364451359)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 12214255633) (lf 16040452263) (lf 16040452263)) (lf 7969930299079227113608) (lf 129757943210148)) (node (node (lf 14832345243) (lf 3506473) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719529) (lf 126456051843126) (lf 106115288719529) (lf 106115288719529)) (lf 16040845519) (lf 1630363545496281130)) (node (node (lf 10773348923200854310916) (lf 3490139) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216705567) (lf 128658162139236) (lf 69823216705567) (lf 69823216705567)) (lf 119311441666201) (lf 141303419363565)))) (node (node (node (node (lf 1204359) (lf 991333) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3391851) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588483047582) (lf 1558296054712582170)) (node (node (lf 663569) (lf 17114718399) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685090981) (lf 1966097) (lf 12685090981) (lf 12685090981)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3359035) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 119859653066816) (lf 34638576050203) (lf 34638576050203)) (lf 14832836805) (lf 130307900350669))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 3506553) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744829) (lf 123709890977997)) (node (node (lf 1243008891726479364) (lf 141304359002353) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11879686315) (lf 12885426183) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3424537) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 125354526933016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 53330676293661) (lf 3195205) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (lf 122610110881991) (lf 61030076833871))) (node (node (node (lf 237573) (lf 8658067565) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 3539327) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 53332690034767)) (node (node (lf 30238650343447) (lf 141303956250817) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 1966087) (lf 4228243495) (lf 4228243495)) (lf 99135754527527676485861384) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3391779) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 128654135607336) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 1335331) (lf 3211601) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 16107913306) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417) (lf 140203907735727))) (node (node (node (lf 647215) (lf 139104127525053) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 13422362629) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416622121) (lf 12885426193) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 12684861589) (lf 3260715) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 138550679928886) (lf 136901614297257) (lf 136901614297257)) (lf 53331750395977) (lf 131407546245291)) (node (node (lf 11611185315) (lf 3375457) (lf 11611185315) (lf 11611185315)) (node (lf 106115691405487) (lf 139653278580836) (lf 106115691405487) (lf 106115691405487)) (lf 15101272217) (lf 141303419363505)))) (node (node (node (node (lf 1597587) (lf 8658034793) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 3285391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356162593) (lf 14967070923)) (node (node (lf 1712273) (lf 2105473) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 17046683653) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 53332690051105)) (node (node (lf 119309428007063) (lf 3424531) (lf 119309428007063) (lf 119309428007063)) (node (lf 12617973924) (lf 16912449553) (lf 12617973924) (lf 12617973924)) (lf 5436448843) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3506491) (lf 12819095707) (lf 12819095707)) (node (lf 1414163272302936090) (lf 128655746220096) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14765719748) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 2089213) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 3375485) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 16980353243)) (node (node (lf 10268876947) (lf 141304358969569) (lf 10268876947) (lf 10268876947)) (node (lf 11879686309) (lf 14362001415) (lf 11879686309) (lf 11879686309)) (lf 8486466157489772093574) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107859607) (lf 136349643374616) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 87046201075363972919820304) (lf 3342663) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (lf 122060287959238) (lf 69826438291535))) (node (node (node (lf 630813) (lf 8389500989) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 1187845) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 47832446984211) (lf 9482770506747171700928) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 16912449543) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 7315693605)) (node (node (lf 4093911069) (lf 3211559) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023593) (lf 139649252048936) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 11208532131) (lf 3424599) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 125359358771296) (lf 35738356211759) (lf 35738356211759)) (lf 15101272279) (lf 140203773452495))) (node (node (node (lf 1695889) (lf 70927023726655) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 14630469637) (lf 58826892337187) (lf 58826892337187)) (lf 13758931139) (lf 140202833862871)) (node (node (lf 7896026205551489900678) (lf 3514795) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 14362001425) (lf 106114751783085) (lf 106114751783085)) (lf 50033081278531) (lf 1612349146718330918)) (node (node (lf 1302559) (lf 3522863) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 117660227125306) (lf 16711688377) (lf 16711688377)) (lf 132505178595533) (lf 68726792478821)) (node (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117047) (lf 138553901154406) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930377) (lf 141303419347153)))) (node (node (node (node (lf 73733) (lf 8121032761) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3277173) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228421268288241712) (lf 53332555817037)) (node (node (lf 1812127763) (lf 70927023808609) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 10200743943) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 106390194929471084095537232)) (node (node (lf 7969822190145161576596) (lf 3227925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442385556) (lf 92369177608216) (lf 103366442385556) (lf 103366442385556)) (lf 5436448837) (lf 66527500738633)) (node (node (lf 14966841503) (lf 3375425) (lf 14966841503) (lf 14966841503)) (node (lf 12819325083) (lf 139650862661696) (lf 12819325083) (lf 12819325083)) (lf 120960776175764) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 2089195) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 3473789) (lf 57727649128457) (lf 57727649128457)) (lf 106115557171361) (lf 15101304989)) (node (node (lf 10537345173) (lf 141304358772929) (lf 10537345173) (lf 10537345173)) (node (lf 15906218149) (lf 15033171975) (lf 15906218149) (lf 15906218149)) (lf 48933703852103) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3522845) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168982) (lf 102265856147496) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 3457353) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559197) (lf 16107880534) (lf 12953559197) (lf 12953559197)) (lf 122060220711062) (lf 132507192090855))) (node (node (node (lf 1679505) (lf 17249050845) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 11274616837) (lf 128105521160357) (lf 128105521160357)) (lf 1450199766641705027) (lf 52232909938767)) (node (node (lf 100615582834835) (lf 9482761497348356702400) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 10200743953) (lf 11745452199) (lf 11745452199)) (lf 114912455598217) (lf 130307766132901)) (node (node (lf 85837127663781805736280084) (lf 3375401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 1351717) (lf 3359067) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (lf 123709622509769) (lf 8855513644349823500462))) (node (node (node (lf 1433759) (lf 1720445434923434046) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 15301640197) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 48930482233367) (lf 3195149) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607919) (lf 15033171985) (lf 132504104607919) (lf 132504104607919)) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 126456320278586) (lf 106115288604825) (lf 106115288604825)) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 1368103) (lf 3424613) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 138554169589866) (lf 105015911309471) (lf 105015911309471)) (lf 9150593986187843141784) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242448688e311d631744d98823093a28bc4f4c4cb0aa723dc4e0449b840e0c9c07f80fd0302013c0008c5b137e23d4516882318ba20344718a93126e04c4099849b10722a1a140c1ff018e0b342a98c750416298c140871b18d918ae2f8882c8503298c0c080ff01fa031c0278a550046007c528824b12be259447d88f513a6277c5008a2d18d62a3c411880d15260a0431580711212238c4a489cb14d606dc1af889f06760fdc54b49cb914225b641b8a968c57125c2d185510de90a065318181018e014c028804f14aa000c0008a5114e603744918925124e0d0447188e711d60d7c4f4893912da24345358133050201c40d884f9139618ac3044c758aa60604166827f071e07fc07f80fd018e01440278a55000600045288a8318ea298c10b895512ae25644ad88e311ce23ac47689e9127225b4486892902660a0403880dd09f2197c6418c7e990b29ac0d88a7a99071c4454587090e161eac3e38487152e168c4428c8193ae28ac5244c7f80a6013c011801f0496257c4b288fb11ea277c516860918d62a3c411869d101a18aa63aca8303fe03fc07e81a3018e295c529805314aa009400f8a5101a629cc4be871118ae2a3c34dcc5914de2a2c384870b0f561f1c3e58487152e1a6c3e48085148623ec4dc84c718ea01c448488e3139a15cc0d88a6b18f30ddc467882e8d3721fc44288970d3620b42f08a7a98eb15ac2b68a7b0bc2233433c86ce98af1c443928a6f094e1c2a4beca73150629540128023003e0014528824b12ce23dc4e0896b14de316c2658071093a24344b7ca231365154e0c082cd04fe0e3c0ff80ff01fa031c0278001047225bc099855314c6315c539897d18ea23ec4e98c7718f231b263eca6f0926132a63cca5514a201c448488e3139a31744118a2d11ea26fc407880d14fe2a4c63c834098f71eb443f4c7980a62954012801f06be29ac0d88a7b151615cc31e8793118e133c4388a6f061e12043754c778cbe125c2d14c7585da068c5128c6b151e208c44b841d101a29ac5498c7386be31524beca63059a07fc52a800314a2085c4aa895911c623ac48680710a7a197c4be8c6c98e3121c385497d94ae294c62e8823144a0d1447d8a43110225f262bca63059a07fc063805114aa000c0008a510b4203744918925124e24a447188e711d623b44b6890d12b60a0403882170a7a1ebc62b8c6d98d62a3a631c4870de9318630e860898af295c5298c5d104628941a288fb148621fc4beca97080a100c0424553809e060400082cd04fe25bc0998239071e07fc07f80fd018e2954012801f000a2944069820b14e62a0c4be8a8f0aa601c4484890d11c623ac62e89b31046127451688f5137e132c4d8ca6f12d7129c3e8c5d90b75154e0698a7304162a0c11c82cd03fe03fc07e80c700a2000c24d8a87050225ac4718c5d1046289451688fb11ea290c4df8c5b14de129c636870f11021f4454b449b8a7a034c539820b047207fc07f80fd0346031c52b84f918c6238c4d8849b112e1074535855314de316c4dc88fb13be203c4068a7f15260f044e586090c3a1a744388a7b0f261e742eb85870da1272e325864f0b72175c53d455394e62a0c253880f14fe1cac385449b89f229cc54182ed000a29444118a25145a23ec47a89cb148626fc62d8a6f0936129c6368881152e31842a98c7118ae29aa638c56b151622f43988c6f8f8e2022636c64b0c9e16f42ef8a7a92fb29cc541827f071e014452a8a5118b229bc4be80711212238c4bc8c6905e925f60288a55000625f4634828112d6238c4bc82f498b7009400f8c5a92fb13e417681a3009e2954012801f18d229ac62f897d11da25340db856d0c9e133c4dc89bd11f623cc4ef8a4313e631b434e860898db0ddc34f88810c422a5c54988b918ab0f0422b496f84720b340ff80ff01fa031c0288a550006294449b8939127a238c47388ed121624944ab896f00e20a046318a6318aa280447d8a2518d62a3c62e882298d70d941a04c6392f208e40ff80ff01fa031c012801f01a6082c5398a8318c629bc6358a8f18ba208c51688f5137e316a635cc5f18d306c453d8a8b0bc2319e3978c65919a20b2631c979094e31645478c5d1046289447d8a4318be315c630ca8b0f561cc43864c5f80a2295417a4c5d92f2014452a841d05e9316e2658541099d316625387350e15315e0d8841d14f630b42ef8a970cee16f262ac0030002294406e8217092e1ebc37a427f80a2013c0018001026209fc49e8a1712dd314e5228a0098a322dc2fd8830989f02f42cc4c4d8906164c18e83bf18970ef40334c498bb616e24e2c9c5146626b2623c6e90dce14dc3cb8066988315946204c4585d21f240424c438eee1d92506ca45141931061748084987f2804522895e987b0ca437b8c3b930e30e650e8a06842308441098c299852001a61bc0d3065530d610583289867242c47fc05911ce23fa470c8e1000d30c6003805911c228cc47e4c2f948a2602616c3e310fd30ae25385b68a1314242334c2980e2239451a890a984f242c0384c25948a2892611c0e70b753086110870a983f02f42cd4c1d83d60c6a60dc0c30b3530465cc8b6b17e60d34411871118221c643728481175930665ad8c1786ae2cf260acc15176e173c5d04c158b8a17245d24c13980630465f4871317e5303e5dc85c517ad) (q (ReplayFast.packedGroup 6 0x3216468882c92931cdc64f43fd80de2a3c539800301fa0604063804f000229443778c8514c603744918925124e238c47388eb129224e4486813102660ff46518a7b036233945354ca38bc233821fec38914e6337c54b8a5714a6013c52a836f195a29ac0db8651194614f41fe821d010a0fd46614ca394aa294403887b9110a29244798a0519461bda656c4130362336453d4c858046007c194898111f6257c6568a5f190a091a674c5db1065339e165824099cb0dac5298c6b19860b9411681d7062e10bc671c5db106133861b28c8d1061337e65c8a7b036233765358cdb86d60fdc19f4cd98bc20dbc635833f043a103433c85b899471c446514cd78bb63356394883299a7008c00f898111f6257c1238c690e2229ac1bb8ca299a322e4667c377105d3216388871d151629bc2f2882d119a233c6424ccd8362332e63a8a6a998332ac64b4cb98bc23302037ca73000603fc07e8181018e013c52a800114a201bc53180dd1246249447188e7129224e4099880d197e2a4c52f8cb911f620dc5218a97191606dc664c89f198f19444404c8b836222846458a7a998b192c2dc4cc386be0cfa660c6770b7132fe52b801d101e203453f8a9306c207e418b83c70792019c241879d0dd532f61238cbb12bd01be0378a5f197232ee47d8981065132e6011801f12be091c65bc71b0e4a26c45414cb58d0616fa64ec8a1152d01be52b801d065226044c288fb11e62894524806f0e223274535880f101a29fc54981f906e60f04373831f0f3a1e7c062806699670c1c22b4c9d836229ec4ab8a971142322e440864b126d272e3d5870892af19dc49bc5d70b7101be411880f101a29fc54981f9139629ac1e0800586e60c5a001c0c7000a000c0698a6314be07fc6574003800a297c0ff80c7000632bc5314003991629cc0028a5f01fe06040638321064e000c0378a8e842b1784632406f8e22327a001c71114be07fc07d8c9d1966068c0d88a7b08262a0c38881ff024e295c5298053009e2954012801f00060004528870b0e12121c25384af0f5629bc54587cb0f8e021454b86791142068443f840914860e2447d8131137224dc49c84c711c6239c4e689570ae601bc10a4c9d8e2207fc07d87130e3229fc5378c9d196732445354cb18786019a657c3610681322e539800514be03fc07e80c719162a3c656cc9f19571d245454ca9918a20c2653c8c31061329624385ba993f327c5358381194731d44174c9f836229ec2f08c9786f620ca646c8cd1515322e52f8a7301f632340d88a7b191607fc64b880f14fe327c529880d1526175c31e85b90b7619d42598ca188f6165a64fca73101e29fc64ec1b114f6326e2ef880d15263266240863d0b2d325e4b58a6f004a007c3858709090e132c4df88f5145a208c4508a970f8e2a2a64aca25192729145214c8d94d6297c0ff8c8d1923295c529801d101e323c53f804503f23222647c80f14fe07e41b9826a991b297c645c80f14fe1cfc5454c8989021ba2636ca2d10451a6e24886f48503203c53f400583fe03fc07e8181018e001434d80d314c60a046364c8383fe31aa62fc83d152525562f6882c8503298c11c871103fe068c52b8a530e361c945458a8314de1c2c38484a50f561f1c3e58281010a2a5c533895518ba0b3c1a283f514d606c44508a7b10fe160c52188fb133e107c1d48a93118e18f42f586d098bb29540018a5100e2085c4868959944625624aac71b15062a2c531871103fe1c243e38a970e4a29bc38584a50502299c52b8a530f9602142d081a3024e013c52a8003000229440378669042e25544ab88e311ce252449c81330c02320c1e683d5034206dc34a86888d3700140ff8181018e29cc0288a8f0d3631ac5314c57918a26d61b5882e8d3707fc0288a8f0e2203fc0d18a5714a6014c52a8025003e2944193820b040e1a6c54149b3919e256e2ed882c80a31c6c62b8a82800b07fc063800501a6298c0288c6c91db23ec4c7428185020d121feca5714a60dac1a183f507e60212028c00501a6298c0ff80ff01fa031c011801f1366001406980ff01fa06040278a550006000452882c700a2299c09889371272238c4738c5d1216255c4118071042e289447d89d318ee212453b428194ae294c1ff83fd0109014600280d3050203fc07e8051082e106420e8823144a23ec4c7839080a3298c0ff80c714d60d7c1a04005850207fc07f80fd0302031c027800114a2014453180dd1246249449488e311ce23b449c895b136a04c40028c6c98b723144bec36b1061001653181ff0046007c002820912fa26ce125896511ea28b4411880d15260d044e5835f14d525f64bc8c5d1046289447d898f18be105c20c839089371204277400594e60094011801f000a000c5288a83042e25ac03782c714de127412584cb0aa6259a028ca73050207fc07f80fd0302031c193820b040e2a0c4be849b151e31645378a73150601440278a55004a007c002800114a2316c03889091216243447188e711d625e449c89b30262127426589b911f6263c1c8841905e9316e17681a318b626e447d898f19160e445338c6914d631d41d78c8899170bb40d183a3083229ac63a8c8986ee115a643c5db18ff1ca44164c75919e2a2a24dc0c7030203f407f8207041625f45418a7312d629bc24d8a55004a007c0028a5100e2) (ReplayFast.packedGroup 6 0x32f662c8003197a32ec1a3834f06a6297c5478cab995620ba684ca3b13f932f662c80c70b82040465e8a8f1a1234c454b4d098b8232f454788191a11356e3cd8066997b008c00f8831105a0e043888cbd14bd3436617895e98b3000c0c080c70042007c44b8d5b064a3164086892b11f6290c6868a7b1ad635360278a5500022944440887f0cb619441688d2898b309fc53785c11a9a1f442538a830416297c62c83811065356e0018d5b1ac135ae54b88b311722a4c6b4c80d151d359e0868d65945e358e4fb89329ac332ec1a98c75151d357e012801f0bb6312464b85bb0c961c443a684871abb220453789e9149932ee010801f021a32ec4954d5b818e04046ad8a97117234c45474d5b8b82225c6844d4d951e174c6868a7a9a1335342dc427f8ba2175453d88d1151d03fe5318a730006031c684827f01fe25241e78d359a6a2a5a6a0cc5313dd03fe5318a7301fe35046a9ca971a622a3c2e08957105a29ec2e88d5314dd35062098d5b1a822a3a6adc5c1069635426accd5514dd355e3a3882c9aab20b46a9c747151535465298c49105a192c2dd85631a9622046a1c89d11462a4c5458a7b0e8e1cbc31e84b308c2165a07fca6301fe29ca4d8c5d1136103fe6a18a970696225c07f8a8f1a9f31246a6c64b1102352e52488f3130a0ca237ec7ad0df9350e1a580ff151e352454988971a6e350a6a4c8c11515351e23e85969a870ca42108d3d930229144cf427f94e6342453180030302031c193827e98b307fc62c8d3c9a83350c6884d3f91e628a2485c5c1111a16e213fc5c10696242c6a08a971a7e09fc5494d45945228ac4d1427f913a09fc2dc899f0c96342a69fc5c10826350c69f4d3b8e5e1d2469d8a829a87170407d8a570ba6175453d8a6f0c7a165c2cc87d10b72134433c86d102d2071a6a0c5c11a6234fe6928a8e9a7b2a0c3a68d3b8416297a485c5c10696225c69e8a9701fe2a3c69d8a9304fe267c47d8a431102192c624427f809e29540008a51084210941d482c714ce04c413f893911ce2124423890b0b7229dc54380710c961ecc27c8881148e23c4507876a9a7707fc2e088c31a7503fe2e98a7b01fe344269ec1ff0b8234c454788b71a7729ec2e88a6f18b22a0c1058a5f1a671d3464b4d318ba6255c53d4d0994c60d2c0018021003e34240864d2f9102154443f4d09925623ec4c080c71a1234cc5498d31125e23cc4d18d371a5e10841e78d349a5f229c4548d2f151d34e645a8a8a9a6f0ea469ac84314cd34ce41b8d31952e34ae1ec832899c30b2c6704d098302031c1938d09152634ac453889d11522a3c54b8d2f997229ea696c5e10b7134ae49788f3134624ac47d8a43009e29540008a51084210941d482c714ce04c449c88e71086211c4858a97150e01c43d9887e9a1324cc47b8a2f125e23cc4d1892b11f6290c0278a55000229446848837152e34845478d250bc229ec4518425110221fc16385510ca234a603881331216349e51a89389a4b20c44168d2506f6297a692c20b1a472a0c3978a8a9a432284212887f10460bb43d58711101e2a2c53f87931005342644b8425058e3384037c06f152d338644b804f14aa0004528888110fe1544038890b11ce24e40998651067729ec07fc8c7151501be4578a8a8007031c07e80ff000601bc0698ce114d6298c0d18a5714a6008c00f8d0914f60cec1e683f707e60fd454b80850cae346c547836b1a3a2a4c44d8881148623ec4af8c75102220bc53f87110e8633d268fc2471956297a68ec36b118a20bc52b801d078231ac18b845703ae094c15b830b0e7607f268dc65714ae294c00e889f1102292447989d7101e20342d18a7f1526121c1e0835f06320c5c05e80c503f607cc00d80671a3311ec68ac50108cd0cee5358a6306762a3c1b5833e867729ac5318d1114ae0f041af8d07089a0c5c19d88c905b20adc126830a9a2723245454d0994d6298c0d18d091a2634546884d17992a220268ac1a31196295c52983f307ea021400e83c106be115c18b8341056e075c12681fd061608b43c9857b0e4e31144004d0994d6298c6848d13951e33f61b588d119f934266848d11901a2a4a687c5a30a9e21f2686c8d31515342e47d8a43110134265358a631196341e1e08d0586be1142681c30708a933ee5338401152d33860d88a7b00de034c5318cfb19c22a3a680c365106133fe1b28cfd8bda20c2670c5ed19c133ee0d88a7b14ae0074407880d14fe2a4c31e8a8b118e1e4c43883c70792019c67cc4830b3a33de18a86ea99eb091c52f4cf3991a29ea678c4cb14be124c1108a8299df30e437b4ced8906165a66cc48300cd32b61b2833e947323d44b242ad901a33b2037ca730346049c063806f079a32b45478a3914d6337c54b82ad19b1337e45c8cde99db20dc5494ceb88ee165a66fc37719c532b603783cd018e20345498cad14d620dc54b883d19b3299c1f18cc314c5334e3cf8066995b29cc06381b1129229ec4ab8a9699470e0441742ad86ee0ebc22683a1062e211c15682d718d307641494a3994e6031c0d88a7b129232e454b49498302013c0008a5107aa0f6409880dd127228d449243fd947628e2037ca73000603f4063806f151e0ff454189490652298c6348a6b14ae294c6358cc304520fd404284af0bb616ea64fc7290e0d25264a48cd314bd))) (q (q (ReplayFast.packedGroup 6 0x225c5398003018e008400f8c490c9603fa4d8cd0b125503fe4408a4311f624ac08681b119e5000e07f800292d31e540334325864a28c2001c0031ac22a3a192c247009f23e44b440038b82000c5358c75191d000e0278a6300060c924b1ca2b12c5242e4408c9313f50c962e08d008007013c5318a730202031c6af800312162a5a001cc6b06ca1704419871103fe225c011801f0006297c123895f11f6290c6628880809f29cc0278325079e0f6469a4325818e354c08085c1018e20b45458d3b1aa1013e5398101018e013c1ec8050809f013c028cd39152d013e0278a83136233ca027c00314be225c1058d4e80071704660400180060604063805101a6298c07f8001151e013c192828186b60d6452f8a6b068e0a02192c01f0042043449888f512ca0f3465f8a5f064a008c00f82470e221c943908a6f151629fc4068a930f26239e24086e4809f013c5358c9111cd34463cc880a988b1e5440548e7809e29ac4738021003e043449888f512ca344452f835f14ae294c011801f19860d041f983f707ea07fc54b8085048e090468d87110e360bb453d8a83151615ec62288089a230d9c1404cdd8f32356a473c8e719230d1c1ad828114bd31f61fb8cc285030a041e08d1085030c5c0fc828091cf225c010801f021a24ac47d8a43055a203454b8a931102232c648404f8042007c1ac810d125624bc49988fb11e623dc52189a3145e013c6908cf4809f225c40688e700de2a4a000c05101a6298c0638d5f00a2034c531800301fe0604063804f00022a5c69c8cdd14ab0d1c012801f06aa297c6358221105e2a0c388874d14de27a66948493048b27a45044001818e0604001805101a6298c07f804f068e29546988a6b19c223ec5008a430302031c6358cad1a020fcc41787111a52348c52f81ff14a6008c00f86ef18fa08b44e081d711ee0c5c4b383c1048a2a4c000889b1a6f17b453d4d298e2207fc110874d150629bc678c4930df133861a389b91a0220bc3888c8d9a4631f6012801f0be231f252acccb112e013c1aa8a5f18d629544408c8d1923195c53d4a55882625241108a83191a213452488f313ae21cc53d88db0cae1d2464b85f114de294624985a292933524549404f8042007c086892b125e24c447d88f311ea290c4d18965137e013c475493987da0cfa492c2210e1123ae0128023003e31ac1b281ff105e1c44648824719e229ba473c0010849013e44b804f14d6234445c8a7b152e09fe32b8880809f225c210842500022a5c4568d37152500060278a5500022944440887f0cd219841658d2881ff17042e685c70b962a3c53d8a6f191a3552028c0030302031c027800114a229cc07f832101ba248c492892711c6239c47589cd12722434098813304fe35b46708051079a031c6618a6b055a252454b40519ade0142673c5651011014607d8021003e0434495892f126224cc47d88f311ea23dc52189a312ca26fc5178d7514d6330c1fb8a9700a2227c6734d759a422a5c41b8a93114e0ea42104ce794f6295c529805314aa009400f8cc307e60fd4042853d0cea15cc2df84870946131c537405194aa008c00f8a5110fe22040288cbf0cca07fc52f8ce700e134866908d1099c335b413f804f0302000452880ff0642037449288e7127204cc0988003018e225c67083cd1aea0d1c19f4d75879a29cc00180c70042007c086893311ee330c517833f14d6208c1b089490e22297c54b871b0e4a2a0c5378a8b0f8e35ce253870699c333846b7c35b197e297a670c021003e0434495892f11f623cc52189a319c229ac67a8897110220343288a93119629ea670c897084210941d48a9300de225c670887e9adb09fc6b0cd6114e509fe07f80c7151e09fc6afc3cd1959223664989ee864b07fc1a2427f951e013c0c0800114a203fc19080dd124a239c49c8133026229cc00180c704fe0c941a3888d19c5353617280849a630d1c1aa8cab14bd349647989f2911b0c9463a889714d60d5452f8cad1abe2a5c4468c48864b008400f810d125e23cc4d189f318d632b417283251a3f176c6804325912e0c941fb88d1118a2a5c53d8a930ca2316631086a0864b225c1c48a6b08420ea454988ad064909fe547804f0302000452880ff0642037449288e7127204cc300813114e6031c2e08c5906d620c41b588d1117209fc53787d11892158c34783f5067d31662e08a8f14e631646804cbd8e5e20b262fc6650f66221262cc90b18b22a5a485c90b19593166439838918d632b41728325881a0c8e0cf8c4881ff29cc0018a6301fe29ac1928323064e316465e8a8f18be33d61568a9698bf0f8c533880d18bd15162a2887c997b008c010801f197a043449888f512ca256c3888d1e997b29ac2e08c8e9923008c00f87110e9a33d2647c3771061316663a8a8f101a2a4c459883d152e0f8c53343258006060407d8021003e316465e83251a620434495893311f623dc5218a2f191e2a5c69282ad151d014652b8a53003a208c02887111922010a647cd25151e353453d81ff14ae294c00e8d6d008a014444c8a931516203c53f87930c7a0f04438405190461c440288c8f14bd353644f8d4c9adb35bc44f8d6c9ae319bc2dc4d6f9a9a35b664d8a7a9a4b176c6924d6b890e132a698cd31151e35862e985d514f629bc64dc80f193629fa698c5c11a49) (ReplayFast.packedGroup 6 0x4326c1c8cf162136063978b109aff0d9418b4d7d8f5a1bda6bdc35f08ad26fe4df8d79901e2c526bbc0d31aeb0f3c1954d6f8e020d126b6c61d1aa711a42ce4c6f84161be24dfcd5315ca077c36c8c6f1aba17042f885ed0bea2bd45808ae10e4600fc4088b19063602ac18b83c115e20d540d8810d126223d44df84cb09262c245888d698e5e23044174d61821626064c08a451255357e055831a98df31bc6aec5db15f131be1be8ae106ee2bc41b28ae910560d1c36985c101a617c42f68af5160200fc0d8810b125623ec4e985a70b52195c2498b1d161231bc58848e5946a23926adc1b1084d06be0d78c33986601c2637c097012a017c02e87c718de1ea63d488049ab30a9c15084269aa7354c5884d5591d613126a9c1df1aa529563d68a549aa70254048880f162a1d246a8c37b04dd31be04b8095115e31ba47ec8fd00b1353e32588849a93114c471c8c91621238647188e09a870fdc22a4d3b84f209f43058609025204bc27d84f5186131162c08c449a7308841364cb1878a32c269bc5330a5e1b9269ac7cb044a1c22698c367067932362578c8c9a5314e403386430f51348e09c861a9a3b006425687070e161f2c1154d1b8f96202268cc093012e2be458085e10d9d344e5d9872317dd33ce6798be899f700fc0864cf58bb62f12679cbad0e462d42672cce517521c8c5a64ce58e2a1c5c5a14ce1906e20ec605865117a133360c7819b08a5332e1e08318998312943834cbf8f8e1c1a65dc5dd0b7532de33a86c699671cc4384411f818617bc08f4cab879e108264ec307089d326e10c8340992328744df4c8d8f921c1a645c1ff0e1d3176240859e987f1f1c3844a7b83fe0ca2533c3e304fd297e543877714fd29561ec887e94a70df4418498f86fa20ba122c2450de925960ff8340926723ec4e985a291ef195c478c3d9110115d632b827f083332042d142819456275a037cc3f048d014652289d2803b0af418d400180a22a3c1408000800707e439f86e6800301bc0698a6300a22a3c00180c7000229ac00e8c7d152d00765358a5714a60074407880d14fe2a4c661835f07820f341f983f506820c6418b8085018a02f40eb81fb1a36006c0338a7b08f21e7432285010aea14ea000c06f01a6298c0688051151e000c000880d197e2a4c52f8cf51142008c010801f107620e441e8a77150e299c33083d51102290c52388fb11e224ac4af8a2513222784086882307320e4c308871b04f6106427c8c5d04811bc61e483c70de10ab624986f480df29cc0288a8f018e295c529801d00de298c1568a6b19860d7c1f983f5010a203c4068a7f15260f0418c8317018a02f40fd81f30036019c2548d188a8b07e439f87850dcd0ab60378a6314e6014454780030002031c0118021003e0d6465f8a5f196e0ab45128a2d145e23ec47a88f7131e290c4b289330496091c0868417083207fc645839319f60d12156c823055a327219dc5430a8901be0288a8f0006031c52b801d00de0cec535880f101a29fc54983c114aa1e7c3ce80670c8e03142cc859d0dc6313252aca57003a21c4322864700ce27b60fd86eb13d3165418e49c186e6340a4b6c37319651bc63cc8066867729cc4068a9312da009400f83d90de2068c0d88c8b14f6290c64d85d70c7a23ec53785bb0da226e419d46f191420d4c010801f021a1bc449a882311f228c219dc4870ad6131a037c06f14d60cec6898a9292930ebc18b433b80a235a2037c0511ad22a4c19d889700a22a3c1a980030042007c086893311ee28bc411806f0de31c4400f8021021a24ac47d8a4307b232ec43f81ff0de21eac3848a82867706c419d48ef93da100603888ef12250146063805101a6298c20083470006252452a8a6b19c223ec41880fb148634dc65683f7152e0fd41f983cd14ae1a5413f889b15260f0468e831902d207224a4c9c1195a31ac66582e5068e03ec1aa8a5f082620944a48a5714a600744088a7f0be207e4022831b062e09bc2c980c505721bb40338795061927061a3883318d6270452f8355199527063888025003e34cc39b8a6f13d22a0a475ca01148a26e2200c05101a6298c0638003080232444758a6b06d620bc388801f004631ac0ff8cab14be091c4b388f713823232475c8eb036234da475c021003e043449888f512ca26fc4754c919a02298a200ccf314c632444148ccd1996007c010810d125e23cc4d1892b11f6290c19f8897079a108413f8a97115a100454983a914cd32466668ccb003e0084086893111ea259449788f31346225c5318023003e32b46358365079a07fc41984210e220e8c123831704a6297a028ca73018e01446488347105e34c45358a8b0e921cbc52f8ce5069e298a648c5db1996295c529834b06aa298c52f8cad18d608742dd85b90ac6067c042405194e6176c0288c91191e29aa648c05114e6000c0638021003e31242dd864b1062158c69188f5126204340d88a7b12ae2a5c66083d91921348e41687110b76121c012801f137e132c6ac4cc1890e20b45298d431981348623084b2998320b43888025003e35546ae4c9186ca298a028cccb112e29cc00180c70042007c0288a97116e22b453d8a930362043449788f313e6312432586810d42188453b405180a20f3406383d9195a298a07fc7b710f9014666580ff00a131d61b2883281ff)) (q (ReplayFast.packedGroup 6 0x2a6c0438dd50e22208c5138a25147629144f089d30c12182c2d18547013e124c0388b09121e12f450b88c912522bc447880da937f29245218a2b148a275c51489ef0b46208c260c4c10d3d12f644f85c1012e025461287110e4e208c5828a271452289451d8a2b148a27f44f98a4913a61a7c43e85a3097a1eac40387750f0e26fc36d4c25812e025440588090f261eac582887d0e3e281e5218c25104521be5808097012a21bc58a85f10bb62bd457c864d106e2c444608a070e5e218c4054a0791822c742e08097012a2c2424985a313b2276c50e89f7140e29346398dd5100e1e1c6d18b0c98e7230458e8097012a024c03a80770f561f9443e88850f0e228c1e6880b15e220ac22a486f90de224e41b8b1c90df2b842c78b010b821874328889f10de176457a8893145628a46c989f513ee29346394d93812a024c3508b1103622bc446483c108ae25b41a38ae51a931c944114c73913e19444498a2b145221f43d58b111baa1c44411880f06b62c1439f8ae49127227c04b8095012618744f98a490d4221f44408b1103621eac1e68af11192364a437cb01113e194440a8ae10b822be42ff8893145627cc524886e9127025c04889d71452168c24384e90e22208c407835b160a1d14572486f8ca2227c35081b115e209fc1e6809501260f046a44869818e20dc58e8869082b19442e08a9b010e187407d85dd0bea2be458a889f0b4e27544e989db147629144fb89e113de2894526860b0d421a7c13f887d1622053c0bc833b0f560b4c6ea80710e22243c4118a17082a25340d94869906e2c7432880c70b82025c04a809300e62a7430e8ae110d22be407b85a713a6276c52289f713de29346398b151126225c4518b1115e20dac22a8457079a21bc4428db58f56201a449c095012609fc35083cd03622bc4462889298e70254049889f04fe1a841e681b115e20f041af844c90d32b842c785c10c3a17642ed8af5162a31cc43488e315e2377c692880f0e221c9458286ed03f22b92639cb1d162a2b8430e8c73107a219c6dd8319063a37641c34d939b6a201a639c89f18e62bc40d88d931be322343504def8f26201a692c1b111561a8469288229bb307e46ec4de593ee27d26a0c47b0dca1bfc23346818d022c42500c09301220df42fa8df491f706c46d588f399e21a82449c36b08a91a066f88b1911e61a0445a8df28d0337946f88b1911e61a0457c864b0c3a224c57888fb15d237dc58a8ded012e0254416882f101217042fa85f10bda0dbc3d587c715c22bd45808ae5161206c4249871d0d42350437a48fb8c3a1a0457c88f31be237944498af11632192c6f98b1911f61f1c5848a0115ca1d2441685c10bea17c42f68ae115ea2c0406981b109261a842d58cf180a227ba500c20b1bda20b42e085f50be217b45708af5160206c4249871d0d42350437c48fb9632025c04a8ded1011224e58c8097012a024c6f78ae91bf2115422b88930746202440387110eea216c51b88fb1402203458a872f0e921d1c5848ae515ea082c6784df986ee37ca6f7cb19012a024c1fb845506d637ca6f2cdf1163237cc44b8df1163237946f7882e9bcb37c458c8de50bda2c04454837715e137c6340807700e618dc31e868a9bcb225c6f848f38d0201dc03986910c5a1a4a340c681163a379458c88f3112e226c44c889d16022c5457885ed191d23ce47986811bca2c646f985db1be337bc416498580e62a7408880a301e123ce6f88ae90d022c746f28b190c9618743568b011bf22c542ed8811160a36cc419834706ee0dec1be8af115ca2b841ec88f10362290c52488fb11e627bc4c286a106520cac2e8820b018e2bd44b58b089bf31a046f28df7901a2c626fac0c3024937c63408de5163237c46f9c80d162937c63408de51632176c1b288331bdf2c446f6c73b1bd720445824de9812602440738de786e2048a6f2c07700e618dc31e868e9bc7031c6524da7890e369a6f0c0bd0639377e0498091068e0d341ac8ae915c2039c2ee81228d03016c02f86770d0220dc3244cbb81ce32ea6eec0c3070d376e234859a91eb281c47a8987065137664078b049baf17a45294dd5812e025440488691009374e04b80951182374639788089b9f129c39a85e509d937362f288329b9706c43504dc984161bda6e3ca491b8b28ac4c24dc3949237065158a049b7f1e1c3f24dbd81ce0da40914dbb812a024c03a807318e610442294c73812a024c6394db993b627dc4c44db784162b926dac86f08a534966928a289b671cec5884db180a228926d7c36515d136b65748dab81a6169a6d4c3cd195a2ba26d3c7ab0de9369604a809106de34e247bc8a311ed365e6cb8ae10bea35e26cbcd971b0d36861bd882e9b37069c3524d97906e03ec58685c1012e025403b8073153a017c58e8d971622366c580883b15fa14443288593101e2c542f885db017a2bd457c80f31b42275c4ec88f311ea29245038da3101220bc3d5837710fa228c5784da38e221cbc6c78b089b432a7452c85a30b4e121c24980d308ce2c24574801b044e31aa6cfc2270e1d3676113870a9b3717b46bc4d99918e2c426cbc80f1b162c526cac8c11af1364e41e883b15da2bf46c8c3d5198d2696527842111f323e44d24d8f892636363d686f49b1723045884d898cae21f26c3c811163136160d8803f06aa) (ReplayFast.packedGroup 6 0x8ce01d8232845b00ec1164485805a12120fec02b03f9385e0498e3a948714a45214e159c2e3852733c743106539962e68daa9cc712bc3874e61838a1b4272fc8030ab6202a72ec88d0d49284e50e8a1298e307fc6384a0f9476283a72dc47f0dd939662c086cc8f131e243c58066921324240384e57856a0a4a72ac67b1129394e16982d10651394632e8880920b01644f589049c9f19842d14e4d900614cc4044e4b8386114a472c8e5000d392616482c7065126be51a89ae9c8f18743504e45990236aa721c1ff065939063d6887c9c7f1d344194e3d9256042a71dc18d02c2072271cc749105d38de3a1882e8a17142c2334e3591a6160c4044e3383f225224b4c47f0dc91e8e3cb89688f431e8403287a29c63088419e4e2f87c60e4a716cc2d10fe38ae1ea8b5a9c53089c1a249bf80c601843d2440b81a626fc712432383360c8a204c40b00fe1022713c66b1101389606985cb0b51388e37d8a05940a28ac524887e9c43042408381b1169200fc5d24e1f8962155c2b288049c3b191c32280668c87190432180668cab195435285410b451106220842f0679386e0cf840c9c330fd4071833e9c2f21044248b889c2b2f544218b789c2714cc2c24e118692382e1e783289bdb1d246d04deb83da1b9a6d6c20b187923d610588f50de9353601d8d4c9b5300a4016859a9b1717946ab4d198bb61662484ca331211290e231850e93eb2f442f88ba293af00a40b78cdc8de32a043784929918a24a235dc4150c6e105458c862d16022c4435d889711522bc44088b050e76333a35dcb11082a18b45808b191a321aec584861d148617042fa85f115c22bd46f684931632210458e86571b16233c57881b10d4227cc4fa8a2b13ee275c52685ab04fe23c40638da89b17025c04a880b1b1637aa521cb111b5a1cec5218b1d1bdf22d44164a439622187420a8d190d7618b45808dad0e762c242d08d8115ea124c2e18097012a024c04886571b16202c40288cf0f562bc46c48a4914861b945158a450b2a275c4f785ab0d42031c0d88dee9b17195c3c28b0d0f5a10646c44d818e8e362a24dc5f109351aee6c086bb1a32105430e882d112e2c4446688b5119e2c0458e8af10cae382c5218a4513de280457085c71b95382e4668b01116a2c744678af1112e382c13f4dad9b0e2c1235dcdfd16321aec3948dea8d77170468c84150c3a36b444b86bb160217d45708b11116a233c58e8af10cae06c435089f513ee29344408e0b87aa383a6d6cdfd1b5a2c42702c24f0e1527fe51589fe9b5b20bc20a8097012a20243e38b1d1b5a18b45804dad9a32025404b88090f562c642e08657113621f42fa8a4915c228ac1b289d71b5937f631b84149a33105431b8d189bf72924497ca2b125d35766fe8a4a9a3337ec58a84150d022c646ae8e05112e346444d8e0a9abb37ec6ae8b149c1322e44184e05882a18b45808dfb162a1a0457c8e0514022b847058ae91c120f8c707c84915d938262dc80c716322c447048e0d919e323a704cae915e206c41a5884915da0ea42108d3d065538166fd8b150d02381434a8db71a31381657c8dfb162a10547028e091c17210458e4e098bb62c644398811160a34041b288db1c0f1cec4194e058bb60dac6c18830937b28ac4de4e038bb230aa700cdc5065537fe05e83189317269c4c54dfd98721bd26fdc4150c6e37da6efc487018e16fa3e0c595023910563e08b05082a35e26eac5a30dea36fe61c89d89b17025c0488a9d00ee13b427784730971244e04b80950f561eb44038787161910566ef88931bbe18f45808afd0ca221cc6c584150c3a2c446fd8cbd161237f457888a310fa29245218a2b148a28144f78dbf12262ba46ff88309b7f025c04a807500ee37546df880a92271c443a489129bff0dc44168ae10e8e06c457a85d10d4137f66c589291bbd37ee04b80950f56201c6e9878716121eb45864d8b9b16377a6fccdc310f937be08e8ae09bbf2c643e08dea9b77175441147c180b6017c3e086490d02025c20a80930d9e36ec58c449b8e82126a6ecc73d162136ee4068b151b6f233458847c190be1f02639cdb110451f063e08c731621126e04b8091093531ce04b80951bdd244e6db86f68f832c443d5841515fa1a0404b80930c3a1e4c639875b0f821efc58e8b0915362c546c98b011226173c57a8da38e7a239a6c9c8c70d9d2a6e3c98097012a2304514c73b1015244e3288a9b012a0244043889f10fa29245238a43145628ec5228a05145227844f7869f0d42364c41183470dee1bd4304860b03fe150422e851702f213fc4e4899d122601c41048ae50e7e09b26c9c7110e321b942408af498e71e4c3d5841515fa025c04a80930122187463987270f8e1b944058b1d112e230446488c7162a2bc458086510902165443e8af51492290c2e78a2b148a28a44f786a103622b84092834710461c941bc8ae498e701d403b88370fc9315624385b6984b07e439686e8897b0f5443f4415882a12f42f68b1493fb374c58849d381a60d2c6d583d9137f36e41954929812a024c1bb8c54897b12f420a490d921a01c2437c4930b5121a639386e4897b203431e8b18882b2bf4049809100b6017c58086490b2221a4437811b068e224c2fa8b150bba2be42f98af501f61054588889f0c3a170432689bf04fe061443e82d30f56)))) (q (q (ReplayFast.packedGroup 6 0x260c523832b1102031c6624f11973e0f3c5b845e781ce179c25385ba9e1f089c2578efc9e1b0224046824a9e1711a43754f0986761a7a6f4cae915c237a457c4f078bca3a7a782cb930e762e62781c793159d3bbe1c18eee9e03034c58f4eff8326114a77ec013001e00ea77dc03f04913be63c886ea9def00fc2674ef58e4e1b9a779c7bf0e0d3bc64a88a4e9ddf17a44184eed8e762f72775c73b179d3ba632580c718912c1e5838ac718653b9e3928ba69dcb1744771c03f0362042a770c5dd1dbf039c2dc4edd841208146144edb91fa3b6630f8ed78ade1a7a76acd370b093b4e073833e842f092c12481d1042d3b465e78ecf8ca22f72766c20b1af93b2e6f2869e9d93264c4f18d3b07213b1e640887c9d8b124c5d64ec38e521cec5f94ec191f2293a75fc73b18093af62498dd49d771cec3734eb984162e5275bc7290e822ea275ac38310693ace1f1832a9d63291c43e4eaf8aca12c2756c47b08cd3aae2ab85849d530f9c1f28c329d4f1cbc41742ab83ca0e94178827905553a962fa8ea386e220c2618c12f1861349e2fa8d269d431cbc6024e9f8e6a20b274ec08f01161a9274dcbd7177219345e44afd95fa004c00780110109349e1c18830941b25c45068d3b0ecd04c6693813085571dec1554e9986e220ba693cd27184d3a4e7498e95178e3a5e3308bb69d2b194432b8bb49d272f8c5e2864d17a933866708bde9d232f7c3108bd09d1f1a1434380129d1b15642b184ec9d170f3c1d4841e9d1320344ef4e87818a0efc18c4e8581a616aa741ce83167a0d6c5904e8386a60d4458f4e8196d21ddc5b24e7f86b600fc1254e7d97c618845ea4e7b8f46019c73cc4830dd539de17182e703b939d6112870e9ce71cc43834e718ac6157c2334e6f807a00e42dd4e6d8ab2162a735c5cb1b5539a60d886a295bb365c56e4e2b87aa0f8c5ad4d9791022b547154cab98021ddc5f74c6f9b2e2c1256ecb7311e22d6256ccbfb0eee2fa256ac3e311012b465ab8bf918de2dc2566c07f0d211a36015802906351a2634680810d112b2603e80790d212b160ce80f2958336e41964ab995722af655e85cf0baa2cb255ecba50ba62c9a55ccbdf166e17445d74ab588fa139a54ac47309cd29e654a8a78808f02440234ab195622cf41a58b1e95630d541a48b20955b2f5c2e98b2e95532f5c3108bc8954b2cac0698b60952b2a545db85cd16592a862cd81710b2d2a76076833e952b17142e98b28951327842e28a16950b021431089e094bb005452e4a7997be2f042e38b3694e300f401d870e94d30d1c1be8365166a2dac0d88caa94bb02f4522c31b06320af40fe4a3b8be228d639a883294670f3c1a4841e945717c4511c741106528860d88355084d287e1e7834904160ca469e841e943b226c6c4401b951a006a50bca75143d27de5368a1c93d7299450b49e7952a27da4f0ca7d13d5277e54889e693b72a644f049c79512277a4d5ca7113b526a652e89c6934f2a144d5499d950226a24ccca61134d2646534899c810b29e44cc403794b22642013c027006d011e01380468087009c0214045804e0112009c013010900460088084801f003c042401b95a2006a50fcab900352876558801a942f2aa400d49f795b2006a4f5cac10035279e56a801a93c32b7400d49df959a006a4edcab50035271e550801a93572b2400d49a9958a006a4d3caa500352676556801a93332af400d4991953a006a03dc07b003501e603c801a807b00f400d403b8076006a01bc037003501f603e801a807300e400d4059933a0162038c9eb00e1240e50b890291d3285c47440079446001a493ca23124d247e511891e92ef28d44e34953946a254a48eca351239248e5198922928728ac4a1490f9456243a0eaca3b03a9028651d80a092eb28ec4f049739476264248bca45122d25c652289de85ab269c16a4919934e24620c5c9a70315057e4d3815e92a3269c4cc4935934e24d2483c9f7120d253e4fb89e6928f27dc4ed445f943a117a155ca1d0555204e50f8812928b2884409445f9356117a4a1c9a908bd0b564bb82d4928325d416a42ab92e60aaa49fc971055507564a781d4923325440ea418b928e062a48bc941031524564a1818a922325140c5415f927e057a050c9150141243e48b80a0920f24640504071922201c2481c90f00e1016648380589203240402c48e992060162003c8e9000d31360168c4c9a3b004c68e42118066084270fc03d1c3d1bc63c986f09b0317c46c0449d8e86328a17ac3691c310bce04682f483cf023417941b3811606ca0dbc08b036d06d604581b4815f008405740238046079a06ec03101b9036e01880da842f00cc10b4499806a1272237c03509310096012846e816300840584573811e15ca2b8c08f0ae137363a08dcc9c770ddc4a44e3386e638ca709c0971c2537a62f48de89a4300f46904da58e6e36922c5c0970b1512e601e84b8896300f425844b5807a12d225bc03d096d12ce01e84b2808f00dc023458d812e16322c2c0970b09162604b85888b0f025c2c3430b812a0c2a184c0950611071e04981c6808700dc02141cd81260732022c0370089072604981c8988300f462040f1807203c2079c03901e503de01c80f681eb00e407a4231807608c2115c03b045503e601c80f8861b025418641cb8126072a117c03b045d) (q (ReplayFast.packedGroup 6 0xdec0fe504b8cae1a7a823c0d3020d1bc63a386f0a08b17dc74f50438bee40aa817c749106940560ca80f295031ccc49246f18bee20b2346c64d0b4500a609683d30315003617881e50485002e01f901480130024006800b0d1a00a454086f106ca29f2813c0ef068940860c7845492cb031c4b2501b8cc2169a80cc57b1001405624684ca9d1319844404da98c9a169a54cc4931fdd2a4645c882e951b23144174a7582fa05fc4404a6d838e1b3a532c22d00fe03ca530cdbf0b5100b6172822c805300b40148a9080570b9c11640298de200a40158365063500b6006800b0012006c006800b001200b401586eb0f26406a52cc1bd0d911bc652c8029001a002c004802b14ea277c5468a9915020c745328a6120321bc480d4a65801a00240058e89134e2a64540904514ca29d44ef8da90b82410c8138a6d104628946178c349d132a645408a8d005a00ac700c7270dd129b6006800b001229d44ef8e8914da229c450902f13cd2a66006800b001229d453ec80f13bd15062a0857294eb0034004800b005200ac18d837d135236a42e090431d1229b45328e0115320f6453e89e7202a29d47fd86611076021253ec00d0012002c8108a7d1b52195c8234a7d9d1229b444e8a6507b20034004800b005200ac18d837d13520c741d18da90b82410c4788a49149e0a0447c8421036229f42f08dab14e938066d48e01208f17b453e4e0194ca410c014802b0636405453a800d0012002c1be89a901a6411c70089a3063a0e8c7448a6d036210844549049906e279a823ce8914da2994006800b00120f3c4218990a08b0024006800b14ca3a2453683cf13220f644218a98a0870d1c3465041918232f281ac0c7206940fe150841ea07b17742cd503b8e661c222a6c54d0de940e60638e009a8b351421050378cd2123c2d1503583460472819c18f01f140c639b88328cdb2204697866ca05f20dc54c502d82122604196502b919e1d1c41a50298f662422813c02d00561c4437443eb87d60cac0c38880a04b0fac067832aa04736c42d45019805a00ac39f86ec933723a44cd4c9d91923272744c00900160034744901913cd408650b90158bb636a2744c00d0016002480a8e8888530c6c214831ca03f262c196501d81b2169a80dc80d13cd4056014802b20294066014802b202f0f0418e501586ee0c6a809c3e71ca140462128157083d0fa61f48e5310fd403e0d1811aa01b1784805c8d1191d402638390078e161f2c115500581ca072a801c26b04de0b641865001870a20c27ffc08109653ff60928121031e072a7b6c4eb1eda13ba7fdc0d3065626244a38daa9ff3228c32b8adc9fef175c2cc4ff58f221e3c0334ff386fa3fc606183189fdf16a47f6cdbf0df13fae10580d309261c7401f8e2513b2277451c8935131609240858417065d3fa624a849718513f9e1e383c900cd3f962c184ec8973118425c4fe381a62cea7f0c1f90dcd064e0c981c69fbf0d94635833d01460ffc0794fdd86ca0d8c53c4fdb83f21e443c78317063605bc03349e19602004400789e09fb30d9419e4fd7832a03c20c4c189184d0b3e19582cf06593f5624585a89e5f233c7974cd98b32166c0b98cd898973a1c6254fd38dbe1b8429d4fd188fa3df27e7c011002600e265bc57b196d3f362dd85631a413f2e2ea85cb17813f263938bf49f8f120c4344fc5811e02242678af29f87199443e4fc188d23dfa7dfc66117713ef62c086d09f77159c3f24fb9860a201a7dbc79317913ed631e862d17a53ece0858fb1926a27727d7c8d112f93eb604080f29f5707143654fa989aa118424248ef8c5a1662336c8ef0cd93e9e6e082ac9f4b19e433a8efc99a71e746694fa182d21b42340cfa10126025c34086d09f4718f42cc4dbd838a178c6de4fa18126025c3674f9f8ad61b427cec63d0902239c2cf879d0f3e03040334f9b8bbe32627ccc5eb0c5a3c7a7cbc72f10653e561aa8f4285a30b2c16882489f27092412382a105e53e461aa81b108493e3e10286f69f1b165c7c5c4630a5212127c4c91d015d3e1e1ea8f3c9f0b1cac4734f838916168a7c0c4811ef93dfe055859c9efb17642cb4f7b8bba1662164c2c90491240e31b8598836b240c0da4f798bfa288a7bbc73b172535763db84911aba03fa7bac4810b353dce06385a6946b17f451a4de781ce17a46f34c2b8bca30aa7b8c97113dd3dbe1ea88809edb155c2c44f6b8ca22f3a7b4c5f11e3d3d9e2ae850e9ecb1e143724f6391ca3d1a7b0c7270f261b9a7afc6230252182a7aec03f099525360cc80a8836706cc481c9031299148635285210d413d6e114870e9eb3088c19e4f5787263d564b989a09ea72e2c4648bac9ea31cac6b94f4f91922f727a6c92f13e53d2e61c86fa9e9323245df4f4787ce0f946134f458ada123c2664f4387aa3cfa7a0c5f31e3d3cfe1d48f3d8362108279dc16d02493ce60c2817d02153cde00889989e6b00444ef4f2796da3c9c59b4f3392e60e4a76bc6271dad3cc63a38b6a9e5f1cec4da4f2d860a202a795c7ad17e93ca62b686a49e4f192c32b8ee117813c960558d188043176c2fa8b28803f008400f800102113c8e24086ec9e432bcc78fc4810b2d027e04f85a69e3b1d1c5ee4d0f8cd2343a78dc71916993c2632d8f089e331cc46b94f178f5a2f6a78ac74718093c4e0ed8290998b) (ReplayFast.packedGroup 6 0x37445884de9917220b26e8c05b160a025c04a807500ee37bc6e88af1119e31fc40588090f0a1f926e8cb1d01262c0444d834715ca016c582849b15ea2b8401f807500e601dc0d8836515d23654495892f1926268c8678f431b4b383c57e4d9581262c0402d8b0509362bd42e886bb021a042c05580d31a322be26c3c8cf1d6935e645c8d269a1b17146d4499b83b207f21d6c99b075932ce061859c94af030c18e489384320cf202dcd8700b6224a043c0931602021c52b86270c5224864748921015d31be5888b0d916a37424fec3f71a6124a63e38cb280b7016c6bc48e391c621c202dc05b15e220444948b1892270cb43d4cd0d048d016e4fe8c6f1af236546bc89fd0f522be463784130da6176c1b2805b16123e5c588405b86ca21cc3d68913161a211c02d47a98f5235e463789fd1b2b369458489131b0d1ea66bc8d9515ea024c58090db15c206c432b85a113fa31bc6f486bb0f56104c43986d315ca0d5401f872316221ea458484931f8324cc49589b9021a3f0426547a98d76025c04a807500e601dc39788090f521c1c2588461002e211c0798597081a20a419f4d958b4235e44fe90d51b294376079909ea1b728046bc50d98bea3e5a6f4c093160237a42d085c30b8e2bd45708371147636526f4c5c10642024c5808de90ba22bd458890d78e8e31d2152c2a50552109a794c5250a461a9a6c0c0ed0151196e32d8f2898df35e44fe8c6f1b023694572872315ea43561b28a3a9b0327f463790d516121c545888d8115e9435638880950122435458a87210e262b9458483611a71435638883651066179457a87150e462c246d28ae498df31bc1ea90d715d936566c08b1098df203c58a8c6f161227f46ca8a491b821bdc0ff90d521af20f46c350d5882621cc03a8073081a3f62637c9fd18de2b946d28d7898df31bc6c3405b80ea01cc02e805b0796103418b833d1bef075c0fe4c6f8da627f411a880f162a21cc209807500e6017441c883d081a0d9419e822703fa291418b8c6f10c220c26cac0931602228c43f49fd95d237dc57289fd21a62c246ca8d78a1a70d2438b820b0dee282c868c98b1a5536566c389fd15d237dc572834907b2024c58088a3140221fc5708a491b8a30dc57c85db20822c42489cb111182244a4fecd951612361c3d589fd1af136566c38b111b2a244a867c8a30ca223c2859c465096537de6bc8b11216637b26dbc9ef0d491a0632b85c7186e36e474240938d022c540498df68d0336dc34050cd8cc22942340c09316321a042f68df2a1970d341974dd1812e02543e38dd0a1931ca441750c7926626e2862c0c71959430e068866b0b4d43061b38e309a1f01446498d0e9b3307cc18e4c2183be091a1d5c3ab083d024e6cc80928c630f6461b44158e5a3082049c837082a025c04986cd0d0201cc03b883b0bae1a4a20ac631082942fe1ed83dd205142f60d386a0a1770d1412c833ea173273c2b850b78b923af26e9cc39149628723d4c097012a017402f8dd30f5142d63f28804a16723046c350b1836237c2857c0ab021942b61e68880a15715c435250a98186166225cc4ed097213ba634c3ed06be0184853816302d20e84226884705ae31a418b50a786be0c62852c3071005428e3a4836f105d42865ac8b891d9a2e0284fc341005a0cfa84ec3cf14663d567aa8390a12b0c6c18b816f2129426e18b9099876e0ee4033509786360c5c37386e902de14dc84ac2c100cd424e39b8c96a123314c37a508f86f60df4021508d929e2932845c5cb1d7942262ed8596a10f14e40b9806682c3186c424818d02c2050a842c7c90cea15a2098c6110c12060c0aa8130a10721c4840c59d0dc60c7283fc5830bd61b1a83ec73320f7087c3845079919e0c14227507795d20044007801313d541d6701896b20e7067407850718c5a3fda837d06d173a2284606506d9132229c5cf506b973a2e1c7058b6ea0d3160c46986d08f03016450a8780a0cf0f8c616832920cb1eac64549a995c20044009800f1351418e0cd80f2a0c3312c194832b0416034c5984c4b986a2eea004c00918953f9e0048fe69f4b00247d24fcf80123f3a669c00919a53fd60048ff49f3b00247ce4fdb80123f6a66cc00919b13c3e0048f0e9dfb002477e4e7b801239ea03dc00900f52b260048ac880f3002403c4039801200e203ec00900f900ee004803a9cdf0024737403d801200f2538c00914e138760048e1c8f4700243d146438012190a3c4c0090f1134a60048d2899bb002466e4cb1801232c2623c009188d019e0048066a0bf203c4ce505d8a6e121282dc66110f941662f9811ca0af0ae4186505585da09a2828c1650285052e0a5801a8a870ac41484433878210cc828414b80120f0403c807b1192150c0a5837506be4154030879b10e2413c229863d03914156004854306be0dcc0a588c9078201e403d803720aa21c466e8793106e20f40fe8411063a05a42295055801200dc70e504f906e20f4208444982da07220a5c543107623241e08305089220f40048079006e052c82a8cdd209e03140ba5055801200dc82b4543801200dc46483c100f200ec01c807b0a860c1c182905520af387443850558f26414e0fe83168a8723241e0883d0a86113a828c1690631150e41b8341082106262a18188a09f002401b864719ba006a826c319063a))) (q (q (ReplayFast.packedGroup 6 0x1e2601b878893af00dc4eb4d29806e34a266ec03719b932c601b8cb0989b00dc6264c47806e311a021c0370085011601b8044988300dc6204067806e019a891cbd31d123032890c0370c7218d4033511f8c9a294288ec16b1fe1446e1ac85cd104521be2e4886ea2330d8c87fc0c321fd445e41b883b17a9445615f831c9e6b00dc0098f34a227158c2b38d9ea22300dc88886870d0a003a888c0370d0e1a140088e8f13bd443e01b8e1d0f4d443601b81f91fc21ba429b9094a217301c1ec8b98a213314c86a510796c6082c5ec510587b20caa881c6cb0d9e14c42c35101919a362a84cc037213143fe01b8ff10636002487ec2bd21f705cc1e550f985820afc18f4f37806e004c79b4d59806e0d043858d590e1143de0fc831aa1eb300c4528bdca1e7229c5cc50f18b7243be05180f0a1db0f641f18b9d1c762e1a875c4910ada1332874c2e70455439e2cc859d0bd61212872c0370c7618fc03350e39b861bda870c3d911050a461708290a1bf41bc60450db806e120478f86e50dd22a8429c82bf00cd4356105871d0df140be1c088cf205d36fe6df85aaa18f1574232850ca16f1cdc38450b381da0d12842c1ed1ced41f600b80f29be706546f95015895e15ec8424ff982d2071a7f5c7270e113fa625185b69faf223413f4fcf8e96202a7e3c2f9100d3f060cf86cc9f2b00dc4018801060a16043218cb110e13e1e07580789e8b0f8c1984f438b0e1b1a79fc1bd0d953c4e174833c9dfb06740cf833e9a6308746984edd843609aa73fc5e10b6d383e11487089c0f158c0494dfd8f5a434a6f9c0a7028537661a583cf160d374638a8bac9b6700dc0078fce9b4b1c5c5a84d95843a0cf26c1c0370022004c00789e69ab3066c6204d558e922daa6a8c2e70121353607785b8812300dc0484d258b963492586c4131ff118c61a586308fbb174c58647db8fb6020c3ee4d2586923faa660c0351fd131be0198edc963b1c6485b4b1991463e5258ac8a31f0d2c464548f42960f22a479f41b3811606ca541ca83160d2c361ac8d2496131e547e34b058b863d12580c7251cfd2be63e5907c8313023c0c44af58bae3e8a578c2df1e252bb62ae90b28a8707642a14ae5814e3f5a4d3c0370022003c00989a693ef00dc008800f002627da54dccc1140128a60539014940300dc0078013002229c204acb5304422fd2049c0371a9902460088efc80ef0dc47bc407586be0fdc19e405b87c60ca201bc05b160a00dc57a84811402016c582803715ea37643724073925e258c0858965048d00de01b809316020254578805b160a2c4454d8b151156024403a807300ee20dc41d883d163a2bf457686511ede292469f8a290e221c947f08ae49453024c580809515e222ac2e78b110122016c582882306ae000c57248e390c2236a0d7c1a9035d025e2498d54812b28044718d8311c6016c5828097012a28a458848e394022c544068b19078237f44714ae98ca2188434f4ae1807e0d541254a0181222c424e5c5c314a1261632b86bb8b56320413f449b81ce0d8c1a0409180b62c143c98037806e2c6202ec73b18f100de4068b15006e016c5828743012a024402e40878186017e1bc831a80bb07e46a8400583f2001201bcdf315ca00dc02f8b090e22016c5828b11161a2c740438ae91e5e2bc402e8cd506e2374202ec0931602226c02d8b0509362b9403a807300ee17042fa85db15c22be41aa81b10cae1aec25887070f5621f45268a4f1bca23e43508f4300b91aee572805b160a126c57a8ae1007e2be435d8093160201cc00b847b01e6167465680ab079a04346fd827e810f00dc3888ae500be2c2402d8b0509362c445868b1d0642261403a8077010e1eac64f87090456006425885db1b65261635d80931602192c32b8af91a32176c41989851891021e572803700be2c245888b0d163a024c580889b10fa29241408db30b8217d42ed8ae11b562be202fc05b160a1c6c38e8b1509362bd201bc0371be501763108da4806f2b9402d8b05109a024c580807500ba017c24d8af514022b842e88db30bb62be46ca8b090e52272c243870b0e0e1eac703847b006e2ba411581d70dce1db43d38b0d163a195c7228a1c806f016c58287290e0e1eac38581ff01262c0424d8af514022b842e8803f1b3a00dc04c8c6f163a226c32b8a1d162229245268a4f1e5e24bc4b18de511f22bc40d88355021a1a841238d59010d381e02d8b0515ca36cc6ca8b090e52272c243870b00ea1ba40eb822b1c1e2c424e5cae51b663654584805b160a1ca42ed8af901262c0424d8af514022b842e8803f16222c3458e86571c0e132c23486e903be383c574834f1d0a27641408a391492091c50e81ff1395383e02d8b050e521b945008ae11e5e2bc470787e71d6b0d944174e0f86aa024c58081b100b62c1439486e903be126c57a85d1007e1aec38481ff048e16744b380ab1ac60432703c0931602195c8634d959622016c582849b15ea176c57c849314022b8404b80950e76365457888cf1e5e20bc4048ae9068e1eac10580d30df636be80f8a0a9b2b016c582873b09362bd42498a0115c200fc35d80931602025c04a81b106aa381c58e88b5105e20243d586f51412358c6ca8dae9c0f024c58083550362124c2e8803f0cae3f026d9c05b160a36cc7038b109b67016c5828db31402) (ReplayFast.packedGroup 6 0x77c41d87110ea6201c0618313119e03c4925881116fa2f945c98be717ae2d2c597924f98f649367608b18a4972ec45ff8bf716aa2e745f08b3918f617441aa81b1007e01cc524524990764852923c811181949160f587548eb30ba43ac84d51ce91d668898a4310820ba403f8019002a0f342348711090a018c29792330286077c30d883b0c9639d4258866f0b5e16643ac872f062620c444b8c072486242c68bc6db17d11d6641d8d1703d61d6268bc2db05d20f343888733100e225c46c842f21be0fcc55c8d1723f90a3614681dca3bb4774602524395b23012920d1df180948169028bf6a47f2d2c5f28be716ca31ec91ecdc31d9948ee4228a42a47347a4440523791a6201a919d233246b067c0cb861aa467004404982e103b9444e42488412226138423e80810106104420685992463488406281ef00cd48be0b18142a227020442480831082104420691130dc2120c910522d8ac2201a915cc15175e2f042e18bdea43b47e4605921d181948166498c7aa22702044248083108210442068019002a0f3424280630a5214bc0a1861b108a20ec325867f0ce2159c889920523ea48244678807106210ac2c98318a45330345ff8df917ed4816388920123f222049028a491b82203c9075227901a3012912cc05101a300a911d107169148868a3921f86be0c5a90ec8a517c5486e249834f081548666e092179022483a90acc0d242720445f7521197622f0c5ff8d8f17ed483e5f38bb917ca363c5d3520da40a482e40691fea41310d42188806a3f3481c8fc8c08a40f226444f8be09a2f345c90250df86ea3fc268bce831a2e208a293c52721bd48165f5881118113cae7958bfca4072f9c3d68be4a403302c4068c0ca3ff203c5f651fd981647ee4078beea3f3226c5ef51f78612236440351f5a3de30128f9c37b226147c61bd8316a3df20445f451ed981a2f0c32b8be0a3b347645dc51eb97b2195c5dd51e9980e2efc32b8bdca3cf2efc6038bf317f63b148f2c7ad1ba9478e6038bf31bf22fea8f0c0d316693b167628bf2a3bf301c44d8bdca3bb301c44e8b98a3b72f0432b8bde981f303c5f551d98cae2f5a8ebcbe9101e300a87ad0f5180947567fc86c8a3a7084419451d1901a360a8e7c6391a3132fe3978cbea39b04947338046a3970f7c1f08c26a39307e41b9831ea38f069c35081870215471610487b10ded463e008918e9f7b234c7de51c38a5e14d436851c187e611528dfc44f08a60da40e4506d8f861f146d94527a0da2e6c44e8c0a88e311c4274852708cd452e033914722953b760f58edca37b14d48a351bb8e7e44328dcc64d0b8a168a8dbc5eb233145460789151002a1c1c387872d045546d607585bea367177485451b18bba46b406185990a6a38747f391af83ea0c7a46fc895106e237a8d6c0c3207946ae3968708986304a461851a985ca08aa8d3c10f21dd466639590daa30322548cc8345230245ba8d2cbdd0c422f3a8d1c229068a465c2da8e74a343039c2f185b89fd317647f4519f8d661ab42cb519da32a465c201888f22f21c3a747c01309523a3a81dc7c72075466e256803ca33303bc8a85197a32a0d148599151232200e28cac405204d464e0d88be2a31312bc1fa83f323114646256870e952f32c4438492185b6201a0adcbb3167636ec5178de51ac6170458d8a9717c606c43ee810d0a42056c490518f801e004c4ed42a7854e0bc4125518d81da16fa8c5c3f501260d7c1f98db3068146260089178a30f1f543e98db2a30b1f243e58db2a307202440082bb0611460634380ef0e0a16fa8bfc7a3100945f63e388bd112945ee1b08e30a2f312b4257800f0079398e11380110fae398a8bbc16b038d285e009800f0022285a8bac361229145ce0078011003545c65c688ab176d395611480910fae39528b7c2291e1e16fa8b6c09b01b945ae3e68d50a2d314042b4852f08cd459e1df81c88a83132c2a084ce861b09b413582b7061936561b08d94a2c743948b18ced99da019a8b1c06302d2458a8b2c3cb00c605ac0b991638b0e1b228b0c35b007e208c6b28108a2bf0d6c01f83251045457615b830aa2b7155c25851598612387a8abc5ef21ca16628aac1f30635454e1148403067945463eb87d91b65453e0fd90950dd53a3e74785bea29b0b6418550298f6a40a258ec7ad1639452e05f8318a29308841a047f38ffa1fcc1615147877e0ef403351459a3242240b7853700cd450e0608066a283263c52985fd0ea544fe32885c713a544f62ed85b6a2771d342f8836f106544e61b09094a26f44dc592834d164144de1ac835316b5064e36881930d8d44d62f887471bdd44ce1598294a1c7438c43e4df98f5a37e46be513183d60c5a757c7091d5e1c2a147c28f002144be1af8e86a25b089c10c875687671fec36543b187660ec4033512b8e562a6a894c4f5186539e66698e78a07f0c5c6ee831c854f0a9c81f51278692080c6955125868e0c6a843d08716961c6c5f250878e261c845a64037806e421a847c037211d425601b9094a13700dc84d5097806e425a004c03700113f9e01b8fe69f4b00dc7d24cd3806e334a7fac0371fe93e7601b8f9c9fb700dc7ed4cd9806e3362787c0371e1d39ee01b8e7a802300dc008400f806e003a009c03700253a3e01b8e8e9c3b00dc70e47a3806e1e8a321c0370c85)) (q (ReplayFast.packedGroup 6 0x1eb461652c18c361b240c69208a57f175c6b852bd96fa0f545c952bb970e0f545ce52b98f5a12f295bcb8107aa2e5a95ac38706314ace17f8806a5630f3c5c9433590920cd2957cbf30f5a2fea956c37706314aae3388568a5531cec3a38484a54f1f342b44a7d94fa2672952d2a317c230244558b9ca5474a8c5cd88a917bd4a8e45288a717214a860cd8db2866b211419a529f943a2dda30cc8b9191d0cd630c861306694a766038bdd2537228c5cc527da4fa301a319c8a1173110d63198066866b10d423d8334a4f70b6c13250dd82e205cc18e4335886a1b8430c85350c5a16542c786371082437419a929b0dc2488493d528b81024a2a94cc36106350cd62ca86e12536165437091210636185418e8333066a02a415981dd2532277a86ec8410c32165421a86e10e221c9c39d90dd253710a420450dd8a6a48843168637243a12042c78595079a43742db92832533448431b831b063a0ccc19a82b303ba185440680a913cd437625980810aae437294bd147239143ce60190f318094a561b1831aa527066c948c197015201e221ac4350c261862947d14706310c7e8a3831ea1bb103446c892185d2248221ac8410c32448431b858f0b2a18b429a90dd086a11cc3a3874d24f60ddc8a38a5d063e07bc00d527ba51a102221ad0dd086a186429a858f108218dc242801923ea1d24397802d1c1a1034204819b18d549de93b8be111462e7293bc89d11362e4286ec6190c6e483221ac6190a6a3ea431c858f108216dc31b91210b2a18b4041807f05d20b9416d925d086a005c00c84730e1e483486e92770ea607d42145277919e3ee286ec409039643743a988db24ed43763a48807008e209c93d90dc886b186431685350b1e21048908637090a48343a3874d251e1024647840905b60b842178435058607bc52e807aa51f0fcc946c8db1a014a2e0418410a5132f842e28bc2a4b30c1492c527d973222846014619908a18623acd0990639186642486188e9f370c63d46198e9e120c23d88410c3249f437087592512104403d8de1a28e3782944c74f0906186437092208013002418b424597fa2ebc5fa8b5317822cdc3d68493007e0912902cbab169e2fc45de920516654a1e3af8390a50b2ffc5b78bf71d9a2d52850cb7f21422cfa500c7e1140141c66f9861a98972d7c6258b448d67451c18e4619a0e249f4420840d01061d6416d82e505d210243a786e108f6120403d80bd0b32492c30c80a9066a16c406f870f0d22011435982650bda1d5a934c0b9015148162498f5ca0e349f4420840d0106290c3ac82db05ca0ba4204874f079a1c4430d883b245e166423d84810b8249a403d8527014e0d041a3907124ea1c3c9418823101a28945ff920518194a0e6058bfd175e2f045fa8c7b09264a066e18d8c803f007c52d5071a0e24994912527d8102290c91a527b823a0cd40925273972e31ec5ca52718106101a3a7c8490e9d49be3d68884a4af290c231807c8e9f20ec3a791f4a477175c9375209a4e6186a3a7c74f108248ec904927108220ba416d92570d66402c90652718e9e482467e920ca4131d3c420923b2412104404182e905b6497440388cf241948263a7884124761d64938927b0b2649f434885670ab2482490688cf100e10ac18c527f8f5a22147d38a48a4fb0fcc33f85db001e360c4068f34a4f7483493cc8cf12f949c691d920d0e8e1d2439788cf1f1600b44be861b0b2649a2937c5b90b6e36cc07684a900791d3e420923b0eb2103420482e905ca495c93792710cde1d3c2f6859918d642a405e80f28e9f020c93a870f0e9e13842398599017a01ea93ac4d524d549c604188db0d2249c493a874f0ea6176c93bc36f106149d626a84730fa203b403d5271a4e216bc3875273a45e1662938c70f0b32118405e803ca4df48ec420840d24ae0b6c174808308120f3493686b3241a233468046b38d621acc403526d8c9649743489265100e225c46c8d190e8e1d2439780ab1a4216ec06380e724da2ffc5ce8c0d17ee2d545f08b39176231ec1aa85d11bf63882936c81116fa2e4c5f78b4b17ae2cbc926d24d1edd48ee040923aa4af020c521861b24ae47d2935c461096149a668c85f510560d0405380f2a4af01fc917859909c20b6c17282e90106495c93485ed246e234c29786c5090a005c23081430e1e05944b68754a4d349744039209085e0c6292bc07f245e166416d82e505d2020c42087590812495c932526797fe1eb45fb525780fe48bc2cc85ef0bae17b42709257002e1184079870f195e1d5292bc07f245e01ec873813d00ca494c92b5265a4ba201c41288d8a4c720444ce5261973222a45ee525f86f20c6292ec4dd0a5e1612564ce6f1591496e6038c03113e2f7292cc8c9100d48be052922ea4af050c6f980a5195e07f418e525582c21b22929c06300ca0f2a3acc8490eb1444e0f782c28eb3444c91d801105c2024c3ac86e103b949466018c051132301a925c5af096148ee0cf81972476186a3acc8450eb248443a39249907647d2922c811180948ce46d8830a42320ec90647598eb2444c521884105b60ba403f8019002a121425980630a5e050c30d9233248a484444b88070ea6097c41885db0bda1a42908d2450c9620ec16d82e900fe0f343889249249622045248dc124324842925c0150cde176c68c85bb03d6) (ReplayFast.packedGroup 6 0xcd411888410dc21cec39487411f5a1d0c3888aed108a290c040855f0aaa44f491292cb8b2620ac18d5225a3ba166485480c5038e1b24908c8db10620d1c813cc07255e36245248dc51b82312c8508b6b1c5630dc59a4fad995a0d9418d8593018602f44228d0111b63eb4538902701e53eb6422861715da290c2db8faca0e341c42dc504ba4c23012118c2310c6e484491287272596300a7ebcbdf24562f047eb904aa59748449128727244d48961188841244a18b490e5225908208c42c7853524221b8438892250e7a1cfc2ca91210c5a4b2c5c28bf518162d4c3598b9b07aa4c3418e831b05664c6c5b6820b1c22261c61c88451afa2ff298dc6130b7203b419b81dd13bd4c365ef8baf181648ac5e091db04fe320452852cb8c5a480440686b317ee2d545f08bb1173a4aec2e78357104628946498c7b108a2ffa963ce11261a261a708c20b1c214246138909c846320ec11842459ede2e62118c841242211a438888450462489439e87270e7e42441229027243a48049328469048a409c90e92012587203488dd2851b864b0a122d201048a47e488d92ca848b48049638b8517fa2ebc5a98bf516da2f0496584930f5a0f8c44b852711ea09141a785c121522cda963d201101a4afc5fb8bff0f5a4b1a932cb8517fa2d4c5fa8b6d0f5a46367668dc3185942464209211108a08c484886e1244a1c9c39f9027243a120c3889221240246345c28bfd16a630245fa8bdf17361eb425e8a49149e370447c8d7d163207fc24d8b36a31b1c4442088452422489439e873f21221b84118902709064884900921d23662ae48c68823101a2e741ab8b54a31b120c37092210e7e1c9c5168a25146230e464988f926264ae48c68b7f17ee2d345ca8b191661463624186e124421c443d68d8d1afa21f424381ff0c9616dc2df918d0b2600e497281dd052a0b8c04182d724c94ae65ec8b7b25722e42989cb8117fe2f6c5cb8b4f16322cca848c84124224894393873d108a1b8438884832122488490e93132506302a989d201223720345f08bf717862ec45ff8657163909165fe8bf517822ebc2498d8d1412154c12284c50bde07147cf50918e221b8439e872709064884293920125064afc4068b9d17ee2f0c5d88bff1672446c3d69090a5a34b447e585cd17414c065ba83d517154afe2f790a8a177220485d92b6a4bb02446d98342a1771eb485d52058ac612ca8fbd30110fd409e33785d72412290c2ae85b6996b0c6c21e831c91af3fe436540a7814e00e2118c8451082484437083350e22020403f8a4314e2235c39e87270e7e12cc65a8483240a08c48fb925d243a48ac90090272595497633988d3228e4c828fbc07f2422235c39f8727108221140408a4314e21cf42598cb50dc248143f292bf0c3619cc92e91f711b2201c15c903ea57f01fc118814100f20774899903e9e233c445c4520589061b84910807f0e4e1cfc0408a4314e20cd41a2822d002a0cfc1a381ff0e7a11a43888527240a48ac900931325072e1495f9282a627208c5168a251872324c98992d8a40b149c393873f0e7a1c44339816126361fec90286caa63719cc293871124aa48162e085ef240209144118a2d192230e490293139afa4a7a95fc3d5173542ee5bf83d51729235e4228081148629c44209211066a1c44928848111ae1cb425990bb196a301c91392ca94e3067499148d7908a020452183352422210424084830dc21d5c46b922114e21a0c30d8d230282065403380790b7e4afc38188d526420acc0ee4a7189024944370871114e248ac9008c03204f20348138be117864b2451286571a1529c604084810906161c626931291af484419a8841108a12043ab80811486120c2c3807f0fc21c4446b931b14e24c94341861b1a4605040ca806700f216fc2dc87030b264b92993c3d916e54c968f49324a3b7476c6055325a45649449008add149234fc6019027901a208c5aa835116dd29c60408a7109621c0c8134a7194e2050407480bd01514b2e5c292cb25054c8e0ca861aa63719cc98d861aa643186c6918141031a019c03c8453055e077298fc6b908a54a7e4068bf69b13362425e8b87253e2dea98ec17500cd4c6e0c686cc85ef03048ab4287850e0bdc161531987aa2dec32b8b76a62f0d8418b5315a2ae0e1a989c67314b14c465ec82ad17494c3e5dd8dab16614246249909114494c3661c90d4a6170e4c1cb83cf07be0f8413e8a6b155e30a2625cb7716be2e341e78c4aa6132d745288b66a60f3a7457f530597320f3c5b55303814600e2980cb6b07c62e0a97fc38714894bf65be8c2d16c94bee5cc92f99ede2e0a97bca4715a94bd65128c93180e4bce5b58ad517054bc60f481dca5df01fc3f152ed828201e2975c1f5062d4ba60ff91e2a5cf158452152e583de0774159831c94e3367c5384e7594e239d492a86730ce20042971cb7307b22d62970c1bd20d14b7e2dd80a31cdd36265cf8b8d1b122e4296ecbc317ee29445d852db879e2dba96ccbbd17b64adc13f52d7867e0cf401c82231b654b567608b14a5a7203c95e52d19652172459352cf8f960bfc91b52cd8cfe1a0c2dd8a9d1b663d6473752cb87c62db2964cb8707c62dba819c12514ba40cc09052c7970e2ec45fb8c0916de2f0c59c83e3055a0d4c61d8c36a58b138426e86c6a5872e1c5fb8bff16de))))) (q (q (q (ReplayFast.packedGroup 6 0x1bda503ca0726b944e689c9253262d4d7641d9226a6b70d5c1ac8b1e940f0024388873f140e1bac3cb933f0f45281e41d8849108a07ec406912117ee2ffc95d8b9d16aa165c63d83570b82281a9accb7f0f5a2e029abc0bd0b394d565098a4a9983033466053538be6306a9a8cb390ba64cea7edc1f91fb61baa06fc0df00711e3e36f878f21294cfe062933e8a3f10044e8851e82ff061c0bf42c984120b220bfc17f0215147e26584cd0a3e15ca942cb5517ee4a145b792c914160d44105898b0651047e5c28b5317fa2fd45b68ecd04160f8c505898b06520cc41a3834f018e2cdc0e2811ea69f17240689160a69b06ac619534b8c5a4afa9a4cc951b754996406926480131b740045347a55e21fa974d2e918154d165d8849317854d0e3e68806a6831f3444a533fa24216728a5c37522953cd60078f348c5f0044009800f142e17244d544358c5e10d299ec62d0b2d4cee411880d16aa0d6c59c53398b2e167406185fea66f07ec3ac42f3921225e417953358a0a277a999cb4917b63b345b1528591324a12965cbf51b1a2ff2340c377148905860b0800925961ca431b8680a663063c88152a99c563c42500c2f524b91afe5a28bbb1b922d7a19ac6bf08a50026420816100120cd431b91f4866b4b2c0b0862d0c6e16542c783350a6a1c4439d874925523ea400c913d108a21247069215148a0d9450052dba5b62e1a997c77717254cb601e80390b79002623d8008a6532d445f98b6b0416478a6dfc2ad092636fa88dc453104e11327e3ce2317c120ae5ba8b4317522d747088b8a8fd31f3c7e343358c26058619a80092596211441d87e902c220aa3fec5ed24aa1b220b0c72f0e921cec23188410032212400b816108c21c4489e847722361ff490a932900fe29c4116834514014cae2fa90a8a6531cec936c61b028648bc82880612099446e2f683b28fd31fa44158008a0f30ddc18b50538ace1f82813c74323e920ae23d91f48fd320ec88d92cb00120cd43f4884124fe006423b87fd8e921cec8a3837720f2414a3f4c3350012005c00c92cb108a446c424882b0e5e1d2439d87110fd217d42ed8ac5108248546568a008fd34b2c19a80090032118c422911b109220ac39787490e76192c3888841242a409c6808fd9195a1fa43fe822d14e2020c93692bd10224aea813d215204e2b72415c7490e76233c647882b0b26291293fd277181a2f8c4548b9ea23720ec42292cb0cde192c424911b10821cbc39d88cd0e8e1c442f68c8f242a49fc44e932590222e4a93fcbff17622fdc5e192bb24fd446e337864b1082233439d85ed191e485439787490e8e1cec38890bb1492370490788111a02446a93ac87d0f5a49d2991c36106310ece1d986c8a59720ec96552b1a5622df285dd0bb10f918ce3198c06a6434c6c6058b9b11462f7a98dd31b1142227c5c8531b97c622ac5cf52fd84622202974cb6d07b22e6a96ccb9311e22d92966c9f30d414b2e004847b2419306660c92b3869a0d445a052ab8ab2159c4035275972e23c45b4523f8612201a912d2af10f948663e788bd256548465b483d9172d47ce14481dca2172e541ec8b66801321240044e7596ca2e4c1ec923e9bfb0ebc86f4d1797261ddc5cb4aed8022088c08c428d97762d145c68bbd1bfa2d7a118d10b16d504661468010801320ec004823102321a0639791f48c2f29c40794119823208c40048841066a1a0430b4acd81062b32340c747255201943a4871115da233c1bb88310b2617d42ed831b1bee3f6442292151a2e2fdc5d88b5516de4b245e18b3917c2124c3404d179a2e226c711c81117ad345e90c8a491022480c97e4aed8a6a01940318f8b24a62bb42c9882b06312bb67f98599017a2bb483886830cfe12cc2dd80f106ca4b32576c8450e222bb46809215140349dc5004aed908a1c4444b8827242a0c5c6fb8fd91403409c6c492d915ba1eb48f54617801247d208cc2310012210419a84690e2218b42f681190e6a1cbc39b8f8b090a14bc9608aed0ce249d430b47db84520cf230bc5ed11de211496086710ce6280432592431c4602f48058e7500f6477473b81df242a2b7452489ff1a2d046611885ed11de18b430b92a9119a018c29786d1106204641bb81928c2f08c42f688ef001218b430b8f8b090a1d4c29792c10ce219cc8b985ed017a402c03d925323e5185e11885ed201608c42f688ef017a0314004862d21521d3426e84d510820cd438891dd0326209c60388450fb64abc30b92ab2582192c339887d25ae409e524911b1b8242844088fad96ca0f8c91f4e2380ca0d947ec900b1bee494c18b40099076002218fcec5177d002611887430e521cec3708841090600242c785950e22388c1bb831e9c4718b492088db1a02294c4188347108a3eb4309913d0b72121c0638c07255e409c59f8b7f16e62d6410583d91c45409e9578e2d149237147598b6a9f5b49048134aed8cde4b0230bca430c2e02042aa91d48013120c11886e115da0ddc0044681869e1a02576c2310e821ca439d86e110820cd47d68aed108a4b2c3a087290b3242a4062921120e21a0c33f90ef096616ea908c73b0e82120c92a90a90e5247743a18711244a484292ac587010215649045225890616640628067017a42a4394873b23ba1b8438892550326192c41383170566006c97481dc95db) (q (ReplayFast.packedGroup 6 0x4b0e38b92c295d3226c5744f9591a63e52586c38916193b7e1b18ede86030c049b752598f3649628a2c2c12289503633b91a0a21f14e4887511f8b86447a787c2291e1d4aa61c492a8878723241e1538f917a4e3a698c3f31a61502e1af8ccaa5a32054968524b8ac6492a01bc2c1006d5026045808d084d501e3c686e6841f083c37b540584261bdaa01c6571c8150060f38422a7ff17f44194e5b90d6396c7f3530fa61e2d9a9fec5e91065473660391cd17e54fee4058e5f0b094fe65c688a3176d4fde61d8ecca7eb371c75953f383f24c5c9f8c44504dd4fbe5d6871d16a14fb65b78e1116a94fae5b18e1116914fa60fc9316a7cf07cc84b53e59902299a9f0c5fb27c1486e5ca8b8d16b62c945c5921b16814f8e0fc837b212d4f861c28834a7bf0adc40553dd827a02a29edc36522194f661be8f78a7af34f46bbc34b1aed4f5636786c702da063c0e3478b901620243c587e4a7a7290447c8dd8a7a30af403353cf870a20ca784cb571d662cf2715c1b11c56268c4f98a49162a109478486a7202638b41d283a7059615bc61952c18a7214c440547f58e3a2d2a0a1c83b0fea050c5f95255a4aa4b02862c3cd21894f360b08596a5df0204977414390821c440a193b3279e1d0c3fa80092792490442293cca1f307ec87c86eaa79b301c8e6d2af2399050e9d98365279e00243a1933f229e4484033908926ae165c41285f502860f2c18b81f3213e00e4282861682870d948a791210b2e17d49ab9089267e019c9e681f30dd614b40a153cd86ca427c9e680f2a79f1fd48fa53cd80fe0fd49e5c22d1fb14f2631685ed0b2d47365fd8b5116d648f48fb41c186fa17ec05f81c123994f1e9818a44a78b0adc15c831c933b003c4ce4d5f83be357a80fca0b069e034c80f47f5908a1fd29e1cd3d1c2140ce061837d0bea40ca940cdc7065d3a8e2fd8ea29f5b075c01d4575892615d23fad3b30e764edc9d987f5119e209444b88410e8e1c447d68b87181a2ffc5d89267173a12f45248dc11b1a0ab424385b717853eb63fa93b3119e225c420873b0e8e1c447d69212a41f06c40864fada41e20445d38fad09262ee2907d13d090e20447d6cbe725024f0a3fad3b30e764edc3fa884127661d1c3888fad170e30345ff8bb117c2499c90791ed1786124c2e18dd4a41f30342ed8c49227a20c40638487068e3634505898b1d6634045b74fad8e224ecc3a3873b0e9221043fa88111f59050e75292210c6a186c30b8143032e32b27d6cbef17ce2df45eb889b1f5a34042ed91d9241e370c72053c397ce4af463d53c18a2e15ca3fad3b30c5a17b436385970fea05829dfc81117854ef6259819b2777005c07853b9978a1eb45de5203a4062fba9dbcbe5276b20445fb538d970e2ec45aa8b9d271a2dba9d9c841023d4ec615b82bd08a54ebe5bd88ab16e54eb64558b94a757034c1a7832ca7530fe41fd8f34a74f07ec37553a597062fcc9d1cb9916d638445a853a1977a30dc599539f83f24a62938c08124e14e760fa9316a73715942b0846700f91f7e040807f0fbd4e6615a8294a72f0dcc7ed53958322066c091528f86e64a3a9c9c3f907f6360a8b9c01322e54e4637c8a09128e29429c5d38b17e94e3e3e783f911294e3624992c698db43541a88c3918d91fce1db87f2a71738445b6499d8022004c4ce53898b3a291418d81ef22414e1e5ce8be116de2f0c9c38b38880f020404187cd080e22529c3c1b1208d4e1601f81e6a707070c366533f80c24cfa9c0c0e1007126964d28c7aa6ff23940c4537d85be076c119537b857a0ae41324edf9dbe126c769867f0d06024a9bcd0f922414dde5f085d3167146f68d69373237a437a9bac16902d60c629b9c5f321514dc624386f88fe70a240f787f29dff067c77f43c38f360f0c43849e1802627829b7c37303ea09929b5c3cd07aa0f8c5cd936b16d94db65d0865717494dae658836719394da61bc8b36a6cf0c1c1b988d3228e113a99ec5c1267a170460d8ab8a6cb0dfc0e28456a6c7234c0de896c823f20ec08f536186aa2c52351c9cf0d45366e02c88ff13a2366a24bc7b7092e1bd26cdcc270ae2366a351cc270ae206a435151138516444a631cc3918c54d7e045808d08493cde0078f36a66b15fc29d52d7818e041a965c35f0946127c8c58a9d25ad4b0e10487b90ded4a1601a80330df10eae17883aa93370ac44cd5283918e21c2932c5830bbe1b1a08fc11f2419281e316907e823f047c41d920093bf031c6614435818e042a08fc83b10922114004871113be487492885270e7e281c08f935f06be453c21a8e8726ae1e8c0338e7b0a7607cc99a4a078e7e00243888899250a0d7c9af914f086a3a1c9ab87a300ce39ec29d81f30a0a279a4efca0718062124503883b108a0024388873f0e7a2d4c932928306be453c743912126ae16740338e7b018607cc84f89df1be61414756861b0b6a185a941cbf5108a2ff43d68849170a20ec6048b9b250612f45248a4f1b8223e496586f7090e07fc24d8b3716322f7c337929f8bae16da932d2651811281e41d9227140e20ec424884500121c4439f880d2586499c1af929f229e44842cb859d0b82030c99d535f91a60d7c2c087ff0af6451c8c5844ea6bb462c19f514f80ca453a94fc845109220ec961835f145a289461c8c9310fe0f3494f833d03fe) (ReplayFast.packedGroup 6 0x59405480e9295e46140419159193d549602e8b9f0362168434a80c50eea1e4c606927f2a4a1b8c99f8bd51d261884a8e86a116e227c41b283fd06320e8c42d5525818a018c3ac8b89212a0d949eb8b70aa475124023911ca7bb2ecc24985c30dca3f843738469090611ec5ab804703e6019c4ed871d018a447459d81b106aa00fc26589b91386014449a911f02162f5406393dca23b03141be85f5223a049226dd5210dca020c16e84db100154863728e5f1016136e26d8ed4aa3f0afc033551d8d2a16845ea8e930c4223ea7d8c0ab1c2a041c7d88da8aa3719843288b770bae2deaa8cc8c720fd047e420811f29a24222a8bc1ff0e19395ea4b8e5682f705f40bd832aaa2b0d2c59b551383f61b9a0dac72d1fc105e60bc814f036954463be877f1201271e009800f0022271aa87cb4106b62c92a86c1df15c122c645d88b11809542e39b8da0aa13089c6ce88270679541e3cb8804aa0b1c9c383505583fe4154212503b843640eaa81c1ff207554069f58bd8a9ff348437254fd83b608aaa7dc1d704650ac61588292a35708848d5536981c64da2958d2b116c953ae60194eb17d153e66018be90e3e2eb280ecc4703ee019a32cc6592039305e1a68c16a9ef0e9447f54f58e52522aa79cbd90e322e92a78d4d9175253be38f8be4a9db2c7ca0f8b3ca99f533c5bd44c3970a130c5cd4929845224a2a75c72116a1356e5bd8b231ab62dca88ac037222953a637a8bf6a96b52d45c954e78e5651faa72c1f30dd539964068bc3167239945b754e38942119a907cb631642483c5ad54e183f63be2a6fcbb728222f5aa6eced51009536e4078be8a6d30d8c19f4fab8bde3eaa261cb6d271635dc9b48b52886b121c261843483e307c437354d98e261c645d354d786f24432a6ad1790e0d534e2ae8a430dca50eca4054d18dba0582a67cb631c162e42a66c99d101e3cd2a65cbfd17d61ddc60454c98e3e1c845a154c7843e46aaa62c1b1165d530e2328706a98312c438354bf916a3a9a186c221061936966d28bf2a89317d4a2454bd915a47d20b4c1cb02d205b42cc40b7816e166a9bcc5f52152030c1be93790bea0df460d8161106552e660294b9173152ee2f88d32a9732cd45b58bdd177e2e0c9ebd3d71bb134f69d28d3d1bb140062fa9000a96f407c79b54b597ae2cbc5b28b7d208e2ee2a59cb95164a2e345c58b41203e2d6aa58cbd911522e529c6d38d17ed41ee3a0862aa03f124c86a820b203d1f563ea907aa95f12c4a4554ad84420dbc6ac8e30a957230c4164a3586fa28d2a54d3750395529e3eb94a589561c1aa51c8cf1369528669a8010a93f2e741ec8b6ea93b158c2b38706a9370b7416c8708a9331ac435b882ca92f0b7c1718708a92b0e0c51a5493a916024c6208708a9231d949aa887ea91f00ec01e870a8a1312ac284548d8e161c1c17387e0a1c3195c20c90e0a9171c2c6a887068abb15842ae8706a9131c242b2870a98a30df462853e1919a1d249f0506da0da1e243b954878a0a14ea672c57d03251fd66728ba70fea2f92997cb93113a39d2908ce8124220f6499754858572202aa41c5fb20021d4c4165481a8fe1b942968066a8ff1ba415f86e49a4b2f0c5fb8bb116722d546928b6ea8fb07ec18e5449870a399a619c2ff07e65122543ca8715962c2c619547b94fe2b0c5818c32a8f314e43d35477807a00e42df4e398702233c71c54758bca38fa92ec40d24b951ce1058b40a8e330349f6946f9b8e2b729f5cb7b27d62e429f6cb8727da2e72a36c74928b951ae405880105ba0c22a34cbd916921c74999474f97ee2e745aa8bb124ce2ffc5b7871d1b920f643a7546781de36caa32d27522162202a31c1ff1a951fbe3f7826ca8c313b4275852f0b11517e6e293a4a7fb0df49fe532786563acc993545d870a4ff2a2dc74306f65092a2ccc6b012632b2a2bc36f1c6d10d621a85bea8ab2e546fc8b96a8a72f946fc8be6a8a31d3c6c650d3a1a62d42a27c6a5111a39029f7d3ef17e551360fb86e6a89700e401d8340a8931154227816b0391352e6a5887e9ef30e0c7bc544790222ee28f8c1f923e150fe6069267287d511645a8deca88749fc43e544187fe03a4656543f97ee2e745f68c0d16aa434c5b7543d8f2a25a2a1dc06300c21e9aa1cc06103f6311aa1bc37d28694f8e3a193e2a86b426484d831903f6450aa19c6eb02c21b9a870c65721c1125624a86f4a8632eac38e8b4ea85f1cec7b2542d835a1a82a15c5fd0e9a4f3a9ffc74727fd50a66408ad489731d1c25c54278e863f8225cc8cd0bee160c41a908f097150960fc93e7284709bc13582d90465411e0d8834b1aee26048235421965e2d94a0fcdab1b7235da9c6d38d178550760ff8fd8a8372024709ce13100550661c185fd205526ae0078013002226aa9fcd3f91789505e59688a3167550562998588a8272cb44548b249a2315fc6884e2b882638aa9f9c8732471362693b8d8888c7118c9f951a38806468a8b0c5d522c1457e392915e9f3b1cac7ce54118e2a0ab28d8c3792361451601b914498d30ee463451d38656036406b91d29b373a746cd47fd8c5a1ff2a07c87325f936264398d88a7e71184756536f86be4fca2bac5c30ae9493644d924c85e70234179534f8e4a4d3a8d1c7d9234545863929160a2bf17548af400b8e3a002a7cec5f31f39))) (q (q (ReplayFast.packedGroup 6 0x43ec05491b527b22a6c07b82e50fb546d6258924b0106157430d830910961e1470f517f8e5e523c64692e722fe522c00794931aa2129ca4d9497236a1e4c3d1878501720854a0d88b5289620a42d9831902ca02a2a25c72f042a02e478793fd28962b94a6e91cf1095552e1d4885aa9bb0ee41d0544b815216e409e868ea36b201440188cd1da945fe3978c8d27c650e463c807f01d60c248da8d2d24d23d4476a917ea5cf1cbca4787090e161f2c8bc80eb1a5a49a43d192e6a4d304d49344d2d8cf234b2973c72f0bb653747cb51b581d61c1411591b5033e32b26a0d5050f921cbc3858d511de62edcaa5954d16c63ad411387e70dca4b9c6a08365289603a4656954f8b264a4a0a0c0e9028232b40549235017214d4033554daa0a1f1c5f1872f2a9a2d2463c8b910e1607fc3e587ab06420f641a4822b03e64f9c77a837d0f262cb493f80d3250221faaa6cded0fce3f82aa5c82d119a31d45b1883306fa2cb45db8def17c60ddc5c883d9068e225c3d5887f1492371461b5549905a23348208fc6a9bb3bd464681f30626523c4a6948b001e129c3e5949b29b92536075894d0b71551e3848805293608aaaa2c749192d53f633b86c6a3e33f34690808121dd3c1610e89fc82d705ac0c681ca947b28f44f1832115ba18843058127101a20445cd8b931e0a47c41d1909910b6120c3ba86e4a3e30c8456e8881079a21f43d591f10742211ca0794651fd6525ca7e554396c619445b055398bb654e464b553f933e324c4d18dc515ba3ba499355338b7616dc0ce9532aa7b54dc877553b833a43ba716ce2d25c621faa9cd1b12a7654e442f9088aa731cdca9d88270e9a1d0c7e695392a7a387443692eaaa7b176ca9d88ad118a1d3441387371f9a03b4077953d0b6e230c68c80c52a7e3f9caa0d2eb00cd54fe29b847702c220f4a25868f1126020c70d553d88c2348401e8083112620f42064fcd8bb63f32a9dc5db06f620c27e6cfcd189154e62ed95332a6f02040ce95359a4244f2a99d0ef01e2166400b86450909481662492050b7554c606985c71b5102de2fa80b68877379c21d8ed2aa5b17b4a55542d93b64e560fd8066a48b507c5b8501180323f8e0eb8eae904b1b9441288709a131e4c6d144918bea3f8c67a448d891a12446144495919e355a220c6232859003632c80d7000e24341eb820705de0034808890084c30dc47f98ea5018617d4043883304a6098419e8441272a0492095d24502562fec32684950bea294c44b88ad118a301c5cc8d0914920a04a9691499fe6030c4368fe7217f11f42cf4d099ede211c5c144958bea125224bc73729591256a158bad06e220cc52990310e22225c4568bf31d8a301c8a489d90aea30e41e6941d0df104ae1b8864d0b421d6c2fa883314a61c444088c05115a04ac5a8942b20622eb42e191e6825742fc2fa8a53112e0dc468488330e222044602849702561b6c2348ff3018621b42cf412ba17e17d4529889706e220cc3888811180a22b44628975092a077c0f28317025614547f350bfa17e301c92288ad1d4942fe52389d50eb6193434a8873229242fc9208881244a0f3451a8cad175a031c2e185a6a2930dc4a158bad223e170c5f98da9018e452285fd0bf2a5f0f0486f50bf8eb64a6c2fa90be892b193424a50bf8c9a2754523952d146a489224bc6d30eb6490c3bc877b0c9a25d42fa8a53118a22b409584959ebe062e41e8b828257301c5cc83650c9a2a2c5678b0f046a1d6c47e8901025628d4a9682811492220485f887c8257301c3268a8b159e2c3c91292af23c62fcc5248a4f03fe08141048dc1067a0d0424b8495079a031c4848007035204ac0c5552d86ca1a540238bad0b8636a40638cad02464e569ca94a8aa53134c25885931fed54962ae850ea69b107c21082ef269946160ce868a89d3128423a84e892d3019c66989688d23030c090468b8d16210434843018602019a17dc5f30186166c9b98535251d087e10f82fb04d944265e78bdd1b522efa119c2e7046511c625084709c6338c41108d58a18b0bbc1e88f90a107156c2b386ce93b7276c2f884811541276e06280611766548c59d9529173e43149ee8b710696549418e91f103e62d5c01f85990c3a3874872912102ce2f8c84185d103622a8423d86e10dc6276c41680a911b6031c085892b125e27cc35086a70c963a4c2b585b701d6121c8848bf9230a45e4a95d49b1009549686280c500c233629eec0c506ca31d418d83190dc205cc2cf50c5aa522e7ca918b3b1766031403185c10bda176c5f181b1210654945b8939f06ca2d5c18c93dd06aa00fc7f3909917aa3a4c6068b890c421a844f989f9125e23e408590c5160d5496a9485ed21065494a955083818a0184031889724fe3f9c70e9082aa4b548c59d8cf501a654a45cf834b0bda2f8c0d885c1176618049ee837b16ae00fc085892b185e35dc70a53dd90764cfca6885ed17c633d4a948b9f2a462cec062831b105e1b8c46d952527b954ae2f68be319ea176c2e09529173e548c59d80c500c63a4ca8e88fb181a18747f3908310520c62a94c05d180d549e1bb8e86a7bb239c5fc806127b954962d08bb30ba21cec062805d173e06c4a9286e51fc21b9c23d8b5703e6276c1aa803f2a4e2dc4069810b125630bc0288d771b523852a93c73b1fc2017403083650632) (ReplayFast.packedGroup 6 0x40245ce862110922e3a838cb390c4221245955041978618844248bb4a013189c3108f4519eb21245ea4627981a47b431347ef81724aa411b837b1ad23f1c3978c970b8237b41bd8d69288a02e463c94bb008a1fbc67a8c0d178a2cec7d8d3d7171133d63148cf516ee3d1680488f699eb33d474ed3bf177133d647b8dc71aed1fbe44b8b25173e2e345b9865701a6299c5248dc505023d1474281ff090e1fbc3864629965e204459c4627a01223c211bc61d255202e43978c79208208dc42094bf116a37bc89a834706fa256c2e084910c4e2e445b18b2d174a2edc31489dd131635dc4218b7a8c5338942438cbe8c4f21043108cf489232ce45aa8be1173a2dbc5e98bb1178606c4a98803f01a63eca11bc61d20824aa405c872f18f249fc2488f97068e0df43138e9d16722d545ce8b6f181a06c411b8d1d1a32422405580bd018a39bc83a8d3517623e2c6468d830ba200fc314810d17a624ac64990ce846f30340d883d923da2f0c68585c701a609fc4cf892b149210940858dc5046e0cba74ec61d0922189c7cb837d0e5e31e4954904124fe188474e8fb11d262f545b08bb516562e3c1398881201329246e286309f63187424886271d3a3e5c1be872f18f24aa405c8599015621244088b2f1772171ca5a4ac9a4ae2b2403c884924113a7630e84910c4e18847cb837d0e5e02e468e8d19211202f40628e6f20ea3e2c64694a10c5233d64088bc88c53212434190708c4f1cbc05c954889231cbc63c92a90c3a410493f80b90b8217d42ed85f1270e402471e8fc70be217d42e08627173e2dc45ab8cf516762ecc2488ab1036200fc085892b185e35dc7d8831c8c4f18842ed85f50c4e2c945ad8b41171a2e3c1a780d30cae212456e93f516e5189e31085db0bea2ac43138b5f167a2c845b08657249a21245ac46278c4e18a42f885db0bea1704a2380b187b223dc32b8a49149a293c4978dc50502379447c801f1d3a18c458f8a9f164e449c1d58f831202247c00380b101ae027c4874e3da4fe2ce45aa8be1173a2dbc60691ed17862ec487681b1069600fc0698d0b1c7940262ed85f10b821cbc63c92a90c3a410493f80b92896006480481fd090e11842558065057e16742c280ab2a8e1eac7e39555173a2dbc60690e1178555562fa85db1f8e205431095551d262a92aaac5c10bea176caaa544b9d5e37dc0eb82b7057e387c80453878be2176c05c872f289620a49c38315057a29146fb955780323aba9c3c72f18f24aa430e90410b8217d42ed944b105202e418d80ab270e3f1c31095572aaa3a4aaabc5db0bea170440a8aa52aab2124aa9c8112969553659d904717112a965ea8b6116562e3c139834b15494e1e59c8b9d16de30341a59386a89717c495480b90e5e31e441783112a9a512c82e955180321184804544ba89601949e293faaa9b18742ce544ba8d614bc9fd949b0611410605c872f18f235a482088c10be241341e3831110ca3f9ca35852f0b39413646088710f3633743cc80c50b3a4134a16c01909092a962e089f517aa2ed45958b8f168e2a9401f88a31a1606c471e4df19be2433a51ec281149228f2971cb9116c6507c5bd52a98e5e255646689549e234024740c4b122b6020ca254d419e224aa49714d2396fa32ae4088b8693933a045b747e79956303227ecbc917a61ddc5e6447f8b0251aa139cb6107b22e3a05cc72f017207cc77a942d2a0a1f9c41685ed285a54143e3872f01724f9c1b2801903e63bd43f3895b105a17043c98785236a05dc3d587952a4a311c0a6877506fa0d1c86e86e927c631e493f8d412a9a00d42c989db063a1d6442583a31c5a18046918a49148e2934527864b125e0ff45078de511f2007c983931308fe216c31387650ece11742a384fd139201641398400a70f49fc5b790ed23da26c49c3554d8e5e31e4a1695050f8e02e40f98ef50f2649fc3f3882d0f0a1eac8da87950032549437493e706fa0d941a38c471a8217040f990dd0b26276c18e87591c5a212c1d18a49149e348c14088f90c96168c5948b8d162a2ddaa16d42d0e5e02e40f986e927c634d400c8c79105a134c4ad915b0962512e3e49182a85b02e40f9872f27ce311c41490dd200f03142cc447588ea12846129006817350b405c872f28722c2423d80670dca2a8406288292883167401b8318a85b02e43978c791d6a3684416882f131e347480385c1090e118425084ab0dd21b9418987930f461e542f6859d267e3b5430e8d1b23061eac3e3927f285a3a4c43e8a49149a0a046f285a326c32ca45db8dcb171949a65e1889d171945fe954832881731cbc9f1917f01723ad441690070be2456c2588d1b0456522268dd49b1a35401e803950488ff2ce45aa8b9d26c22e1a0a0cc0d173e2f8c5b88bc52a3a2cea05cd17f0e5e523c9f180b9010201fc0a0926901d208ac384870b0fce239c2584141817201fc04088b5118245fc397948f27c650e43d180670dca11fc29484b11de61c2c11594410282212a05cd17f0e5e523c9f1943918f246d4a2580b90f46019c372847f24d6387ca7ac0830611512e38494890f96003a8dad5050f9253d205cc72f291e02e403188b5118245fc9f18705236a0d941be822b01ee020ca4b80a9027604f4286884b25cf1e143b951b58e0a02e403188b511824f8c397943918f2335418c909902ca)) (q (ReplayFast.packedGroup 6 0x4c008800f0f1639bc544478b8022004c007878b135217546ee89aa8f171f043c54ddd8e7a417a3e0c63d23a11e2e2e090a88c5f3cd42e080110026003c01e80271b660244a4789ab0c5e173c2ea932d0e1627844d4867719761e2c85486af0f811e2e2cb859b233e1abc87286ab02461e2c18183051bb9523e2e080110026003c01e802709d61204a6654779a12006a64cc5eb193151c641e8990a8b3203479a544380260044007888104fe192ca3b8a16a87f26f41408b051f0630a23f7c48721a91d3e1bd8020816350fc3a78c050e5e3e5c05887ef0b3150fe1bd9233aa8a48ca83ac73b285e436c7e6474f97ee2f84a21927f20ea50fc2ed8c0d180a1cec86d874ea87f49fc5f0884728e221140a0507597ee49fc5f6943f108e41d29b8c59b0a6a346283acb550e2e2dbc105947127da192c4c3913d18724dc2058cbe12886176c4198b390c3a49fc6068b9d16de0dec83a80431a3a166c05c8535090a380c6e7864b0ad602c473450758e5e0dec3f7c0bd0fdd38ae0ff8eae8fdf0d1c3f78841226a37bc2e085db0bda0ddc24847ef96de30345aa8347167202ac58b8ad715261fbc9548c7917c249fc5ce9443036241d45d885d1007e0434495892f192638ac8678b8710922f4aa25c4871d09511ea7d826ea8871a54313cbc324fe189a627c19d189e03caa0ec52f0a6a1b329faccdd018a2bd26b4c99f192622048fe40e5a83635a48c140e181ca0384a5080389c27346ca4d87cb1c2516d62da819d29154e26a4e948b033a16ea96cc3cd283940162ed837d223a030c71e8121024a23148024de786fa379c7698191295149b64088bd2a1d3327c859d0e90e15421620a84ad04421cb4a4491ab2166523c714908528cd495e4518b7706523714524827ea4971b1c367923582da071a909cf25021943b61b78e66a1c313e43d78764a0e32bec4208b1aa0a3195c3268b7110822d827d8cd190b36120c3244fad982e3e2e2e788229d973b2c5264f7fa9a24f226e9cdd3055938f62fa911d26f246b48548e218a6a19226c4c5ed11dd35a62c280650611344e3f3884109f933d60308648988706c45b9478984f60e422aec3a729ed0506606865117a500866b492a901723f1c01090d90e5e3e5c2ed8d69297e4aa405c8c7902823a4c8f68601288e195c5cf8b71167633d47d8414180423e5c2ed90d90e5e20bc44b85c11ad252fc01d92a9017231e40a086270aba484a313c627167115763978c79255200eca5f8d691f2e1704417889721b2176c010814101721574350878914920a0451ec8110b4e2cbc0698b648f132b7413f8789109209ca3c4c789219e28f22aec0b90e5e31e44f78c9310224b620a0cbc5171a2d7c9b080b1911a23c2010d0711ad24aa405c8fc7102a1cbc63c80b9255200ec7cb94bf1ad220bc44b90d91476176c2ae80b11d2617046218bb9171a2d140108ba126c20d5401f81b10e460502621c72f18f202e46b48c43264a2e72621c8150e5e31e405c92a900763e5ca5f8d69105e225c86c8a3b0bb615740588e930b82310c68986a1036218a2689c9f313de24bc1408c9311020f347ec8cad044e031c522901b01564e1a621cb571a262cec5d983550362053e01f86a1028327cc49780731abe0432058c5c102823f1c74985c1154a02c45c68b5f26c2223486740b19d261e24558849118860a042d184871b12291c52689751bca182430586a10d3e145c0a781b101622c826c4d4430f561c1a621c9f314921a8447b8a3d83622c823c4cb9d164a2d6c51e8daa8c2f2e445b18b2d1aee2dea2aecf9721b21cbc41788971ad252fc95480b918f215743c487ab0f921f2c6c480190c2e004a313cb9d0c4e2dba30bca5d0bb628ec2e08a450156164442486171a8252d47e38c4310fe292449788111c41362651d85db14ba1704a478eaf044e404418d88491c7a02acaa9478994ba176c51d87890e121c1c7d6924b09620c5c040831b109241442c8861a8f13176c00c87070e12118425587890d1629749c48591109249b23c4ca5d0bb601fc11586170b224e222aecf970bb628ec397878929861574a60478981723e5c86c872f1ad252fc9548c790f7e1e22621cb9f16e255345e247898f5628ec7c584f1271202ac4248c4280774aa405c872f18f218743f78c7506ca52fc6b490d91476176c8708a5d21da02043c48849108a185c278803b0f56310c5218f7e988748542ed85c1188500ee3848707044e119401d4c439b1229245238a4f125e283c47c93131c42310c5eb8b93165e2d2c73ecb1916f9388659c8b5517c22e746c28bb08c2f185c91a8cac8f131fbc1b280b921c22974876872f18ea176c51d90d91ad252fc9548c791d26495c73e8e211ab20ffc113803b148a03144258ef30f7e1e24232877313362bc415983169c433ad444b8c750b820d947ec8cad044e031c52280ab1c4224ac649805110fa16ac3d584870e0d38869c393bf0c422ce45aa8e2117394efe5c88b491c422cb29c3cb2b171e2d1c710c3551c4139f673e8c0ca4af2edc5e18621176943b63f783650172438452e872f18ea176c86c80f328b20d043e48227294a00ea870c7ef20e31cbca5647ef8e5e08dc64b85db046e1cbc64b85f5046e0dec6b480b90fde41065b2900990222dba3f7c72f18f202e49548237288a0dec6b48ded112e3f1c3f7904120e2) (ReplayFast.packedGroup 6 0x17246c9cc951a911ea67d081928c67225c79a8b5b102a3cdc59287a920be2d041c38db3173e18cc98d906f107620f45c78d411b262e342e680d3186e36e480d4d938b06177c8c790ff0cf2364c0c785b8a1ff003c33a90fea31f20e45cb883d16e601fc8b986d10c86218c17c880710161f2c3888c41172945ce9ba81c6a1ff364c842d2350d8d417e6d9905ea0ef16e4367818f001d417e319905920dd1ea679b8897171636cc5cf8633263641bc44f87a920b33084824c79300051ea641c8b97107a35045b98b9f164a2d6c40a8b41070e1c946208b950f52412418b88651dea3082824c83d16e61eac8248c9120b22d6c41c8b970e4a31045ca87c90f96003c0bb803f10762e3c79a81df1602091c163905f1d6630dc0638b8d0cf224da82fc7250baa2bbc5578dc51492221432586650cc231cc5c685d718a941265ad8f35130e292c824505996b63cd44af8c93185e41264428eb3186e192c063893717193f960eb822a8f532d6c5cf8b4110722e5c41e8b730e4a31045ca8b25007e20541c38f351fca077c82481ff0f5245fa824cfeb18413f9641d831b062e0f1c0b78fe710ce21942c08193100e0c24041807f05b245dc38786cd0b5e1a4a79bcdb31e6d3da606389569e6f4c6c763906e9e6b2d6c9599137010e07e46104ec7818617bc7d14ddd9d12320480d4db7a2424dca6d9c8371b0720345ce4d0ba15246b429a90fe9a07031c2dc4c419d9a30ec57e4c21901e2e4a564cb9f10822e3a53ec74529ad10568d5908504421054620819b0681285e343868518411066330841893ef00c4019832d154d0b4e43e82d3110127ae1bf8d0293cf171435049c78e862a424d5c8c316e22d9c4d5883b16ca2d8441c8ded16d22cf438b89c70e8e17b431e8fa310622786188904c938f20b410a85c10bee2d7c4d3849316b926ae4618b6b0e761e4ca1c86e7105e190c187887093531cec5b549a78cc2479235ec7411456120483d908f09de1af47b4499d916e20b247dc5e129551a9e202800e8c5f2ee45c9942116f902461bb8ca8810b14dc2cb403d86ca0c62013c5c711f5006e2ed84a70e6a380c009ce8d28c100460d885d10d4d003e008800f0026006c048918f0022004c007803d010a269c0138f350f8e541482f4091804e3cd404888a1159102460138f3523a22b2400780910022004c6d98085134e009c79a89e71e6e0d5c3178a25192600f44d487ab0e1a45cc3938a7c8c5f279c79b80271e6a18bc0098011001e203c6a4899d28ee26aa4d4c87f079a0f641a289ea810b004c0078011184227ac0488085079a36cc1a240859352463c0138f3513ce3cdc0a589f706ae1c6c31788a11046289464980130022003c440944313c2285c63d89c71d12211404249e193c2192c009800f0022308491d89ea98e700fc28f4c21804e3cd44f38f37029627dc1ab871b0c5e26a48c788a110462894617820b1a552bf61a8820b00b52b260a589f6950b1c64639886e93cf279c8c789a98026004400789a9209104c633081310b46117427f49e7950a004c008800f0036052c4fb80130022003c4f383d528e1279e4f38a251926009c79a814b13ee228456489a718f620e44e34ac993ce289464980271e6a052c4fb88a10022004c007803d01221ccc38687ab10fd279e0138f35029627dc45088730c5e004c008800f101a279c57e834d10462b244078711133a07e4a0387e51ec21f8257ec0110026003c0138f35029620344f3887313d60d8441e925c95930044009800f004e3cd4317880d13ce00f40488823101e1c444ce870d28ee269c38c89aa95130abc1344a859b0626a601394588297009c79a80130022003c406814b13cd2666183874b1c6926464a385a68f83358c4a3810b0b4e068c32591028f17406c3308ec6804f00440078013004e006a0b4ca391841009e0098011001e1f040088013001e00f4013899113561e2c4f087471bba27dc5449077142e17c489a84eb231e266404281691352211456449a98026004400780271b66165482c8f45135126660098011001e26444d58747004e00f42f884eb09021e2c4f08ddd13ee44d48c78a1713322a2483b90cf14920a04a989033135126660088013001e00f4013899113561e2c4f087471bba27dc54490770c5e17c489a87c109da463c50b856b07b2228c32b942b135206c46858db69323004c008800f15fa267454289a9132251244cc4991950a26a42fa800f0022004c3e08a17007a2bf44ce91b5134e124c54490771bba27dc96389911836120ca1b4a858022004c007803d15fa26748da89a70f82285c5449077150a52da57eca8920ee003c00880130f82285c57e89a9150a3cdc80f89a70e5e00f4048870a950b1d24542918f1bba27dc54490771e8a2784737c8cd0bda0dec41a4afd8da617d457e8749279d2bf60078011002617d47378a89004e40ca542c0130022003c824884115fa003c00880130f82285c6ee89f7151241dc3178811133a1cec6f785ed0bea278454289a91152193447d4ddd80260044007814b1b0631e439d9262892b17c424a4a899b66024463547c18bb639ba3c5c5f70f1518be31787c113520df43e089a90b82004c008800f004e36cc34847c1a2e6003c00880130b8218bc7378a17007a009c2e585c7135627843c5c7471fc918be0098011001e006c3178f350b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1c13a88e89d973b2c7b74db981a60d3c6d58db91d6555062439540a0070dec0fc81b504de0aec80155478bc2267279dc0bf1e75400e0fc90028027004c2db5387a77e19449c355418f56327aa76cb3f16822d1c32694ec94c3124c530551d94924a6e497810ca1634a6c5cc90b11edd53ee0699531069e082c56052cd80e64b3226dc4db29ef0adc18454cd890e4b1aa61c20905de0b52a60ca491b8a4e2aa5bc309100952b641d8bd0a9531874305548f817e523aa52c8c70c8651ac43885811fcd523e1b18318a91328543c1479f8f3e544aa3bcd3728d5510e33d9442a8eb1cec75a547186f6399aa30d395062d1aee32b80c70d753aee3c28eba89c71d0ca128e670dd2138c02254598c9a507aa23c1df00e5510e33e800ea86f150c3b9542b855a370c82d4ce78962456c67354298ac606740075421906620c43a388daa80f22a42e3951c8f8b042c086809b015d1f0e3e187c5001d11b6472846d11fd30ee61d8dc8a7e3067c00753e5818205cc2cc46918bea0df434853cf895e527489e53cb8102020c20653838cc22f3a9bad47500894d5e4a38da88d0f1a1c007533d8bda33b42cc8ca1017702ec03c532d97f22e7c5b88b571c222e22978c365213e01fc0cd93caa5a34dd40e4519f91a64e0a8cdc845218e1dca544c42d22ed07a60f48a8925e1296633c8a58a0e7089473b87089bc312b42db86751b01307e2428c1f00f136062dd85b50b6d25369688bc1166e172c5d746df8b821b7c58487272872019c8cc926315711b7e36f8b370b82466455c8baf24c63f2c676806503f625346c0859b0dd21bac99e80bd2335360636f8b370b8246645d78fcb129a2ae49318ced03f6019423d8d8125664c6c15a82bb0582425405e919f00f2255c0ee822704360e1c07888bf1999360623d86df166e17048cc8baf1f96253455c926319da07ec032872d29a24d5a4a6c5c123322ae49318ced03f6019442288471fea3be40da894d0dcd1b7e2e0932d0e561cb455c92d124c633b403281fb0dbe21144238ef9129b11ec83980bd1bc2253418d8387028e3602839c079051641ca676d0e519d91b7e36f932d0e564b4455c872d00ca07ec375816108f64d5e9ab8af50d661d6418d831d10960e1c1598957066e07748ce535780ca2ae42e080bd0b2a01e483981db05064d5c2578587001e4d8e33c85b9031e1b229abc5b70e1e19dc82946df8b824cb439592d10dba1b7c98d8597267a02f4887853923370ad483980792336119c2db855f0a2141ce0ee82270e0616ec83985b6a65b17048cc8ab925a2498c9598ff5263602f48cf867712ae16dc8cd84af03e6458c37480650b2a161c36486c7031e22fc0e3531b8b32445488752b38dce1b940fd848300cd498e062863f0b31467e2e091991572467c03c81f327ce1ba424187e10e0e1c242578227043608940078587070e19e435981bd0b2a1b223f0ce7720a61f842b285b6a33f006423d919ea4bb0afc0fe5235a93a522a8f2c72d2219475e5d28651176547465f78bd70ca22f228dac21b03b9469e1f8800ea33f466c383939b2919463e6058bc10f162f427e0c70929121f823b7cb6b06a62cd203dc37300fa14dc29685330a7230949ab807b0f320f0418b8ff103d601e4a718467008a12ac8cd876f043e003c7e09339216f23146674fc1919606f47e084508edf1cdc8eb407b80fa14dc29c9357184a0dcc03d821b03d607748c787a10ede42dc906518f8e660c1c133407b80f601f429b8c250a5a01e4a71918f01860c54022920d06e61cdc9f88cce80f701f429b8c2506e60c6418b80bd03d601e48cf8737241901e603c807aa33f0dcc18b81eb063202f47f8807d0a6e309429c852d29c6119c2cb8045090e12ac8cd85c1043e003c8cf87a1107e469c66785ed295a225c42388451d26301c5df91b5165a2d8c5bd94291d0946d62d18281149222049648a3d902228f45b293e516f9469e03e8537184a48328cfc37300424d8c2ff407d86e63a1c8a3954080f701f403d800e9c8b302c59b8bd116da2e145e086611c8a2b528c7c37306324a3c01b85370b3943fe1d883f108a509b63a485f521460114a23826ca0df1f2c3e4800e9f4b3e942df50678cc22f4a82cc4a51ce53cd65bf8b9516ce35dc598430b917226d2157c2af061536ce1b18ed29b074a9441b932094db53f44ab86770c7e03bc53649378b2e166423e8633818a019a075c0eb17310fae2f58f1e81d7360c4068b9d01d62e2c4078d09172503ae5ad880d173a20f45b98837173e20e45cb80eb172a1c6462083ea81d72d6c4068b9d107a2dcc41b8b9f0c663cd407587ab185a292469f906707d741645a040eb901a2e7441b8b9f107a35045b98db3171a18cc79a8b5b07d6419c5a08af90e6632343848707001e07fc10d917f233637140758a4915ba332432589371721419e3928d491b76173c5928ec717210fae5ad880d173a20f45b98837173e350441c8b971b662e343198f3515de2abc5168a251922324c6178e2d07d62b748338d2f199245fc75987b50c96121c5c881ff018e16e42f187090b822c94388873318e62d0280ac96b1c061cc480a85b4a0bf175c45d89570cee1b2c0c791a69f431f1c78c4f37917619dc44a4db39b66360e5c7883b1b0536ce3198f35101a203c5ce8b93107a20dc8248d091a822e7c5a08b8b1d12) (ReplayFast.packedGroup 6 0x166c2f4812b01f202dc34846c1a23a019a348c0c306fa17d40438ff1183a07d403c847727ca019a05bc5f5002a005c05b893d215207e429a8c1e81f3030c1be8047223a03e4348903309063fc49e8831a8d231b046eb40f98d220df42fa8df5031e02dc8d680f8825717d460d85f506e220cc09586e127b3030c94a412b825617a42fa837110663a943a991f5118609828d2c0e71f99452642088b7234917a69ec91ef0bd117f652388808bd330142fe91490bfa294a095c12b0bf653b446193f882572f741be8a350bd22efc2fa8d7326f233540238bcf17d204ac81954ed86fa521e2fa8830a7f30df466a91f48bd330ac2f45005915a20b2615c735185517a62f48a532126011c360c37d0bd242a480286c11be936062568d809e4b187479253f78f56518a9f5c19f29251426a9c8508a72328ac41994d10b2e448441d884110624e4439d88db1cce225c38883bd03f635fc4a491cca7233dfc99988cd0ea54dd60618ffca5c717c4a1052478dde2104901883b25c6491a9accf1717b14cce2f692490e92319278bcf1717c509b63a48381205e233c18385f104da020ca0d52e39082087c41d8edda4ce37fe4089202947b176caa244399c8210e46c645098bb6256c419838111b510e632584872279087e41d88410e6e35cc84985c10bb617c42f680450e9e36841bd8edd0f42490446d821f08724b8c1378509075e301c602881117ae2ee48ec8a3c8a1337fc0fa807906324484062859300ce14242c59486a5c721042228fc1049a0c5a21ccd39087245ea828cb6320a22d7a6b9c5f5070a40c2615cc2b1ae54a6e258948ca48b115c2278191089130761bd8c1ca27f12b43834cf18d4a33c46d551298e7637ba842c081037a19e4881508396d2420c2ad9084a0c72da40c8910296d3440c7a181c695a312cc2ab808124952a963a1945d28b60dec9ba4a65801a2f7252ec6511c8126ae27c9128918320e45fd400d954a26ac4608d1f0019096e59185d116f5003641e8ad104b623044d58ea5164600343978b7f16ee20ec3888d010bda20dc41c8e9317124d64845425b95a223044d58ea51076003439787490e22096c1b28d0114ba17042f688371072418c74981ff14ca075c6bf831b074602ac5b48b0d178a4fe49994b69969a2cc45ca8bd917f200fc1aa8b1503624a6c4d14b0d89264e42568c9ab107600343a3872f0e921c4412d88c117522e2c75283651a0229742f688371072418c5d28e9317662eac0ff88a31bf127865a3866116ad26ae006874904b61d1c02389ab20664b8c4d5c83b001a1d1c39789ab17522d9c5988aa5106e2e545fc89e11776556c2e589d293c326ac006872f118220e45f8883717f22a945ca8b67107a2dfc41d8bcb0e922d34598834f0e8e2ea412d8be50bb620c44f08bd90ca2174486788a3036229245238a4b149a54fc6e289750556379486290251ebe49124d5c83d107600343a3872f0e921c4412d883710722a946a08ad116b62d744d58b2116e22da45b195430f5a228c8459451161a121c2ed904c95a32a94006872f106e20e441e87470e921c44568882b16862ecc9fb8baa95a320dc41e8aa51a82003439787470e921c4456894b3161a2ac4249840b163e4b1c5914aa5918200343a3825b06ee0f046658aa5191d2b46006872f04b6230441c8837107a20ec3a387490e22176c1468831209a35041a389e1090e2b4499693eb186a44fa562c33f067a2b1400a822ca82f19046584e199c32003a999cbbb1bf22ef2971c8c11bad491676c865b15052786006874704b618f44f08af4a27f2d045a788a328a12b464c38dc51872292486a8ad126662d1c8678b40a09b16dc2dd9533033a43bc2cd4b0d971a2d7c5a28bbb16ee38444c38c391b9220dc41c93b8954b1644826428d8bb6383211bcb43168a29445a6400d918237b441d8837118220b42ed85ed1d2617d42f885c1105e0d1c41c883d04b620541b283770c5e2a940068bc527f22e345af828d11e208dc5268de501d1003600692e316590036586800d29d92c365c48b3b248a2e7a006cd41001a2d6c5908b5d16b206c44518b0d0aea29345b38de5046e1a82006c00d16e644fc591400d9b72296c54f8adf164e2c943919417219e29245268a4f12c637141408de511f20cac89390371f063b640064aa59d262a945e3556587c630daab1c08100fe1f92ab0cb8f07aa2de26c7cb4f1686363c5a240a9815201e2a8bc4872a2d557e1fd845281d34fe49b0403981d200e2aaec3e324dd556e5dd866117953efe7df8bc884b71cec460882d0bda556c39d87930dce1b94460882f04b6136c21e858f10e1556e3c9873b118220b42f69520aab31984a0f555585ce0b6440144dbaa42136c3734c2b8bca1cd42538c2b0ace3602aa9c55d184d3d0e881806302da3d0a619c07f186550f639e943caa9b0cfc683818f25a1313e1fb833d189e510c44a917d0f9a354411681bd03ae115491087f10c761b32627cc7d271e470433b86b50d5e313aaa4c805088a2002a8ecb4f0eee2d2a8e0c2ff23812996532909ea0c73f648318c6aa70f301c5c18bcf177e4a0e3308f6e9a0742ec32593871a063a4a11fc1b11d82364411f951ca16718f49414f91a1661c1a760c3d51b223b047c8493d816a017a49dc3c104eb232c43841339d3618ba04fc3930722027c099893b127a)) (q (ReplayFast.packedGroup 6 0x557c4e4834724861dd45aa8b3906aa0d6c5ce94cb119e3404abe918b07ea10aeac195851afe10a4910842b0aee16442c9922d0a7556160fe8df718d6176c0795583919e0ef41828d7b19fa4b42abed55f13922d5459c835b299632b40638fd903fe490c1aa8b9d119e3ad43a38bb11a021704388834700422fdc2ed8a991785557eaaf8b55069e2ce2aafd51d069e55565998777165d50be469914708a2113c0e1830500cd4fe6a218894a4af1f1c3938ef5117a42867f595551fc925261d78c6906be0fb449c833d20ea0e8416f81db0562252283ad075032a55aa83ac0a7032a05126a1c8bf1a8540c62eb84af0b6d3a7e0de955e8a9b0c0c7e745238f2e368a0d7c69f0d42148c0d740ff81fe1edc2a64df59ab20cf2611c5e3184527ae33383dd110123460e288d313d5004e2f28f07094e23440098043070240c2642c5ed1909348e2f6831303f61b8c223d0e50b3d072e37392b303f607cc9fc407780ee2e0c00680b91a4504861b28a3b1ae617d475280c327b23fcc0238121057a44746fa80e300ce111c0e588c324a538de1b2833d18d6066c83e4dcf86ca089c6e74e1ba792439442581ef051607726e7c33d18d635860cd80f29a6717b463386b6995717b4805908924c6064c297956c98cb17c474f45fb8bf6294a621c8d12089096e8e28e1a80ef32ac12d80771e5e2e0a5bfc74111cd01de65580770bda2e0c3fbc73b18c901de5b9825b19562dec699807706ca2e0c39d8c751d6a17d445a8c43164501de12d8e37195601dc2f8907b09021d0402184ef09d6155c5ac87f711cd2d66a0a88e684b72e0c5ac8e37167e32ac5bf873b04b622d489a8def12b62dd42fa957d16ed096eac188971c6e2cfc5ac9583119e2dcc1a488cd16f635045c48cab0e762dfc105825b0be228ac240908f285e13ac92b8b81090e373c37e425b9c6e2cfc5ac9583119e2dcc1a488cd16f635045c48b7f041632ac5ba80f904b61c745919257007e06c42ed8dcf214241d40638d61065d560e655873b16fe38dc59f8b5912b641ec5bb8b7501f255f680f8b229b0f17d46c34e3786f655f4655874316fe28ac5ba8e37112e33a45bb8b83116a233c4668b891a8215d45bd4e379c6e32aaabeccab21da0dbc89d94572892225c591957d188717b45bd85db16ee2e2432b8b7f16ea124c2e08cab2b022e0441c8b87108a2de45c1957f1e5e310aac0ce4114920a046e085ab12ca1bf2abfc62111e555f65c19575916a428aa6ac10b021a031c05592099f9a166a479c64d11e6447a70dc5cb092626ec4ea85a918ee034428f4d33915234ca566cacd1c362b128b3c36f246532ae5be8b83001a32aa6e7ca0b1872262c525832f1dd22b72699d209170d34a62fa883291af161c040855911ad27060e2836908a915462a882cb12111ade2f28d3300863c1c6e78735094e004c35b8e7e93330c1c45e83f718fa26644e0818f22cd26661fb8367089d052e18385830e96266440587870f261e6c66e8d29233e070c2b38eff08a60ba40a54e2787ba389a53ac65d14ea1a8285ec65d217948260068b829ae33fd49594a718bae35c4337862d14e248228dac0c119a61b94241847b29aa019a6c0c6e7256607ec06285990c8e448442547d58e5a1f54aba8d8083db07b48da557b8bb2436a22fc48708bd55e603d8fe08f13001c472890d23961e22abbc1f300f13e8e7d1863d018232846698ced29ab07c405a4d819b02461ca6a4d81810236047c3557583da086c373877103b955ce01c9571826a02a2ab7c36d1c6155b62c385570cea16daa9fc4872a33192c2db4d0390e6340a9a6c355269908fe451823ea80f0c84a9f4491a70e1242984c5a1261133c62e38cf09d83228c7604ecb91463b2a23ac01908e94dae7a29406950b17245424fad91563eb28bfc32122fd411e006936a98831c6c6204d919146364225cc5c7208d052695484b8817b18f4a8c4079817a01e209dc13b00f104d609a8078827f04fc03c40ed81da01e2059c0b300f102d605a8078814b029403c4099813201e200bc0170291051600b814481eb005c07a4015802a0522ab5c015028903c600a80f081e70054079556996aa457c5d8556796722d548b08bb084cf07b413282670e8a0112a99c83f24a13176060863f18b9548e5e98be10c9a2f0aa76c0b7166926463308990a93f527c606545f97c22e740d88b38a83b22e44be530f9a4a2e72984d30f2612169c52880d3164d4fe631f933ca7bb4e1c6e282811896294479a538795622c945a0834f16b51e365bd8b6317222cb4a0f8bb6838320fc0e046dd83e60772271c66116be0f645c641c1908e3fd4a9388451fea1e343c281c106ca4f743c785ed11b620ba0e0c1c111b641eca9194b90bb6256c36e8aa083834774062863f0bda1af427181c11fee4e1ca5953d18b96507a9c3d45f14924e1a271c37b03f2138c2fd8e66a7372d243288b46a15730345c38b6f17862d546dc8b38983b115c60e845084b7096c5ba4a9d953a224c03c413d827a01e2654d3e701760c62051cca9228e0ef419e8c7d08860b648a6944322f6224c1268895283a20fc3ef8d512736028c18d4ca9867a113c16c8317049a4572095c5a10d2a193409591e8983f14848554c1d85b6457260dc07b036924f63268b0c8d2320dc60245e9870617d4654412b90822f3a05bc5f50186) (ReplayFast.packedGroup 6 0x2b64aa284bb1a26506442680e709fa053c7fe821515d218743108d19211256148f88fcd2a7639fa10ad16b15d212ec3fa951d109a053c4e480e709fa344ca0c842b1a2e2fc452f877715862c0c99787e7108601dc9588e1107524b1c6e2953f1d91053e10a814e8aef018c2c085350325085668985db2831053e42680e709fa344ca0c84bb0856345c5748ad906ca3404aa28897116a2334a8e8577008e1fd43f395851bce19443109555036217440a740e79a2650642158d1715b21dd442688410fce176c10a958501ce28f42cd951d0aee02ac7e78edf2aaa06c42e8803f021a24bc4d18b1121b3212403b502b8bb631d27e7cae91a26506425d8ad9147a1fd4215884d10821f9c6f1c811265d039e3ba8ad91a2650645748215109a21043f3842b1a2e22740738de324223b7443f4de38bb61dd40b08c74842b08540b093c881cf29246f1892f1a26506457485db108212ec2158d17109a56148b3951d0aee3f3c8d28fcd2aaa17440734fcf909a10ac68994191082176c5248de322ce15dca8e9585125e345c2cd80ab1dbe55540d885d119f5378e689941915b228f4215884d10821f9c90889c91b8237145f88d132832176ca8e8577041643546f1832e9a2710ac68b8bf1109a124c7e789c91a2613f442087e7242240ac5248dc121aa547499995851e8a491caaa941121b140ae2158d17109a21043f3889d0eea23dc440958520564f242f681611059344e4268fcf13922fc4689951d203e40beaaa8ffd90224362689cd132b0a21347e789c917e2124c56c93e12aaa38941408a491ffa10ac68b9211113a3a22689c84d1f9e27245f884930856345c56c85c31152344c34689d9050230e452490d511e254747fed4450fcd3f3e5f884bb0856345c56c884d1f9e0d94817958511524d0c27e957f036255547fe8261008d4d0e426902f2b0a344c2158d1711520d947e78bf1092621043f3958122d720445f34d138cae1934689502f95b233fe4668cfea0572b6442688b5119a56243f34fcf95b2170c2e595852aaa2334752442b909a2034a658ad906ee10ac5d585f1205510ae56c884d101a532c14694190976361caaa85cb109a2034a6583771f9e213c574902f13b20a0461c8a4908562a443f38edd10f910ae56c884d101a532c25d8d8717e20a34a0c849306ee1dd438887490df254740ff820b139210ac7ec4d87919e3a946c3874901f140be56c884d101a532c14694191f9e29445f84fcf909a2034a65902f1f9e5612817c84d101a532c81787e715b2195c1469418a05f213440694cb108213f481795850c9a337ca0c502f909a2034a658fcf902240ba343c6850d0d3cf646983070b063f3a5f8cae917e1350e2bd9342997b0dcc18383f71a62350c9fc833d037a45aa574cad9109a2034a65872f15d21f1c3f38cbd11362274ac28c851a2d32f6426880d299632f4ac68d16997b2ba43d5884d15b21f1c3f3880d2996567c4e483d910fe293c47c802125520d1c1be958510ae3cf4aaa4ae9909a2034a65959f13922b64aca87e715d2225c46788cd1a2e4844ac28cbd2aaa06c41a5959909fa433c52788f910ae1082acccad9109a2034a658ae9119a56144678d172b2a1f9cacf89c9197a55547a29419069606c4908889710ae10844249406997b213440694cb15b21cbc632c37d1a512ba6426959515b22034a65872f0eea20042b595a500ee568c5748ad9109a2034a6585f519792ba642687e72aaa2ba4426880d18ca532a574d585109a2eac2e88ae9109213f2574cad9109a2034a65872f2b3e272457489f3050254c4acc55a5ab4a568cac255a5909a2b6440694cb0e5e567c4e48c79131e256c68b955527ae3a72acacad9109a2034a65872f116a210c03b898f2aaa2b64426880d29961cbcacf8c792b2a5662ad1cad9109a203495494ca87f719f41fd49df879a277c80d55a186721c3a771c6750cf2003a073c0c701ce3b8caaa559f909a2b644069597299553bea6c94eea68722f49a1559d80fa34c41b38cc3112603bc076800f095211dc68a559b9006397c3f2559992b650625f8cbe50eee2fc2acbc3650041565600689c9255256149eb8d16ab275594ac8cdc714cd563656c90438e5e31e2817cad9205e1cbc642502fa1b255545f28ad9109a33f42f689c9205e547480683772832410c80f8baaa1b3205442694cb06fa2134a658ad921b22134a438d2927fe225c45a88cf0e221d243f3955f1ce94066469906f203256321fdc3fb22f9563e46986750cf25636837800f05fe200aac5c5310b09038625684af01c15616ac28bd6ab13168432b958523b115de2bb920cab0b1ddc5ed55838bf241a2a0ccbbd0eee2ee22bbd5830aee490ca0c958501f1561e4a48c7d10952eae5d58777174d3a9e4678ea6ab0b233c75255838aee0d1c921958516aa560c5ce55858aee0d1c921951d10222e4cac1c3570692532c4e4957da7fe557e0238ffca45b374c5dc4ffd818617d4752911d119a3ff22bbc5772a3a55541aa8d172abe27242bb95552a3a0d6ca65834724861dd446789b524f23a9c38887470b8210ac7ec8cad03fe031c91687770bb62fc45de8a99175548b62bb951d2aaa0d6ca6592432abe272446789b50e8e2e9c1a38ea717ca1dd42158cad018e3f640ff92790b821c442ed8a99177110ae1f983f5001e233c21592788aef))) (q (q (ReplayFast.packedGroup 6 0x2efc1b28d3d213e031c085892d125e0ff44ba89a313e6552c58380110d421df43bf875d031245ac3074d3d83e645542ed8d7f015634048a2810d11121bac49885b708d232446b54cdfa55e301c0898bdd180a2dac66f9027046a210c5cc8b6b29da34f403b5027a04e2d4266fd083180a337c5a8874323dd337e9578c0717e62eb4a76901f19be2efa8b5c12911fd420e3a091f4a103252442549c5938a13fa83bc675001d27061fb8369038a270422882b9229a0cf2831c3c1183a0c5a7e7cfcf21e53f0e4f5890920523f0a810c31b03f6336418c500d901a203c5ce800b17252b26326865715913f3e42691dd022649825acc65f0cc62432275c4810e8217c427784eb0aae2d626c5c36518ea1d4c535c845272105262f8814916b631d4503c747173105265ca8841064205245248dc526f252ec9c38b41041645fc86c4149907621045cf8b9914d6225c93b8d8b140e19c40a44f638926172c7424a6b908a5192005c00b104b38741e38fce8017002c19dccd3018a0f24840400b801602ac0618b250676165c37586e503be07e418983151682209443888371736225c07589651716326439e88dc92cb45844b2915e8677002c0618b25018a02ac41e8b73155e29ac57784690906120423d85931fce019c5c58079107620dc43881fb0f3e0c5c0e78b8f173e225c3888347104e2e6c07585d51b760d845168a2516823244649803f1dee4584265833b018e121c2dd8b8d09163a240668f62801720f45578a6b0b3216742e084690906120423d8fe7171620dc18c883910e20c745cf83471052225c0ef81f903e61b845cd8b41013203ac6a48725042a28b45128b2514723244649803f1dee457c58084cb03fe0b1c243870b172a42ec939800b040a4dfa7e7ce1d03f63f3c18e500988f61baa7e7ce1d03f6191c66985950dd539fe66988709c3703ec00694ec99734a0486741e9843607a20fbc1f704d1314605b85e121123fdc7fc86d1238655b245bc0b70bc2044c45b895b106232ac680837b0c76439431e875316d23ea425687030b3601e418991f31c352da62f08e7f0b7619e44ced0ef277612142cd48b7918647d241ac2b507411f068ee92fd14923714196832b07b251cc885411382261f042f687f7016d1f062f6900b107e044c2f6899d0e8222dc63f87f70f8219dc42188351f9e1f7c84148358cee044c2f6899d0e8222dc3fb87771cfe2da42ab924a8f8322dc2f6811318fe1fdc5f981130bda1fdc5cc81130bda26743a187f716a2044c2f687f7177e044c2f6899d0e821fdc5d687c1108601da3e0c493022617b445b87f7258e1a466808b6a822720d440888b7201232e462886910bda402c3eb92a9106e210c03b883106f60d1c680811317622d545ce8bc316de2ce401f85cb01a635dc3e089889ffb019c87286c70a5e165a65cc8b70bda20c41bd899d1a02402c3488113106a1d4c00688431ff92eae5ce8b6f17ee2d5461d8e108acb0ba495041138cee17b42dc85652a8e1cd445b85ed20124084418867720c639fc26c86cf022640349254565916e17b48049547204219dc2b287d90fae32e4998800e8acb22dc2f690092a8e408433b8e7f0aca2eac831c83f0fbd408633b87cf0f9a1fac83b50098bda22dc421900b18a2340434890090cee225473f8fcf080e16e495493bca01320d481088b70bda340441b9008a04317b480588352042204441b8b9ca04320d445b88430bda402c680899d10620dec348902120c64aa45df8c5122d622dc42180770bda3404348900b106a2674418837b2042418c9548fcf0c9620dc8d2cbb127a22ce28b5c8111069418e3a9902f801a4ed2810c6ef0ea600347fec81127191a4641a88b70de220443484fcf912a49c48314f43868e20c276fc1bd001d20d65f488b70bda20c41bd8b4b1a022d946288b2f2016319c3788be5174e407c41a8bb88b0f34dc2c34d57801a2fca68bce0f27f1336e5e18bf1801a2efa5d5c8b7106226743a994831e86440c1c081c6924b1cdc492442b89fa10ac67e94a324f2125471c87110e5e176c3f68ae990222b665f29203174e2fbc9168bd68fdb1cbc467836b18660fdc66d833d158a08b444a80f30fda40824e4c1ff018e3fba12dc03f04b520d62f68def226a4aa4466884312ae19dc203913d09664eec191818f1e6e1fac367425b9406096a3f3c8cd0bda20d2215c42b09fb20445b2442b8bea0dc493c883327fe1d24aaf414f909a2034a65902f029e2eac56c884d101a532c21591350fcd10ae426880d299610ac68b8ad909fa2724908834b1aae2334ac281b110ae10ac68b889d17e226948b544fd829e2eac56c884d101a532c3a384fd0b8231d227ec14f17562b64426880d29961d1c2f88c75109a2034a658ad9029e2eac89a87e71aae2334ac2842b1a2e06c476f8ae90ca213f42f8874710660d1c44e89c9109201dca038dd895d3053c5d5884d101a532c2f88ad92b0a10ac68b91350fce227457488550d412ba62158d17113a053c5d58ad9109a2034a65874715d227bc6498c7528c93b7e426880d29962b640a78bab226a355c46695850856345c3f394191e8a27243a385f118e9355e426880d29962b640a78bab0be2355a728c66301a2169a6a6c37926e9344e1ee8e5094bf19d47f447778cf235320a7c84d029e483210ac3631fe1053e68994190bb6) (ReplayFast.packedGroup 6 0x23e45128c93145a28e401f8d6302ae154c02b805502b221fc440817f269a0b445128c2f145a28e401f872500ae01541798c2712121004038851f160209244a989cd136e25740e886f30a82008c10b846b2aca12620acc725104628b451c803f07ce0f541f28f4705e6254c580824903a2203c011415782ae05640865273857a05bc033527187b23a22271c87d09c621fa502d2c30f720f6c50250638782418c18b92d100fe4572930cb3517322dac6bb8bbe89c7138c13947e38fc650da923cb51166a2dac6dc8bbe99833e1cab8468d8b8e27cc4fc828111f21a347288da9218a3302916c53109cd420607993c693b742044ed8c07242b1cec908c7a3256545ae8b5927ea3e3030c810516b801a4a72088c1111f9945160d88355021543fe0ce90ef26e126762ed913d0b7606744ce5081980e003490a4d398b0234e2839c0b50b313a160de90fe9adb07bc0ee4d398c76064a64fc0790639320673b87e298af23343784a8d810601fc34944eba0f613ac7bc88da89d741ec51588db0702010c275492581a20334614430d918a0ddc1e0844f08ae064421981c885bb249469c82dd061928d651a80f8936b020c935485b8be246623fec0ab1ad909de1b88d2883170e0c69441898316301c4208bcf02262f740c48bfb106e301431094ed19a23f3c5cc81b104ee31d42e0885b177e193435089f107fa25d4304875d2a961ff242dc189205609de0c4818b180e33445fd8837180a3f3c4208bcf02262f7431094ed04ee1ff64218b82804f19340134587818e142609380a884ef2dac5cc9305075237644d083fd12e64a1c42d418b831253b42c38c0510762f3c13b8b6b0ffa14245df80d30cc2169c4ee898b2a5a2f747a28b99151a0d1c759818a8a13161c602883b179e21cc0c492af11f62f7432887fd04ee2dac5fd87b30f6a53b405b8b0f15162b3c4ad8ce90a12225c462834700862e64a07801b107a29245268a4f175a01dc6e28de511f23b6453490252aa51ff62c38c0529da02dc957887303121704a558bdd0ba2171c5d68bbf0a12010c00d42778b0e301441d8bcf255e0624a968bdd0ca2315c5cc87fd17f61ecc3da94ed161e2a2c567883d18ea01dc2e085db0be20f546c890b1177e2eb45248a4f0c46187c6ee82810d22031c0668f831212309c8ba8c6b11ca23f45a881ff04ee078448c47fd8b0e30144398189112e26d4a96929c8b0f213443994ed016e4abc0c487ab0b0e2e646428bdd0ffa2efc8f485c706ee32041408e8516d6373ca9391ef193e425c95981fb090e1b8ca3c85ab0b3a031c03c84ab26b93a16a76887317ba2efc2e391e9255e1eac0698e852212121c64f924899030624957858717320ddca768873190a2f743fe8bbf0b8e47a442692410f5627cc5248881079a32049798e3b075e1c244248bcf0c421a848fa81a32af207ec8a6844c990321cc4268189255e161c5cc8c8524821ff48f48a4911020f341bb80b7198628a43ed91ef2a4e4abc0c4837710e61eac64f94d3212e4acca1481fb28f2186c84047fd8312161c5cc837719d1161e42680b7255e21cc0c487ab08263204419882d11b61ff45df913f1a66498c45b8c9f039633b42578d23263651fc2c38e278b2a01e49b19073001d1ff643984130312320463a823116d64abc4198347113a53b43d580d30ffa2f3c3308e8914923714140832f2a2e16b23fec84910e6213420992af0312320441688db279231d41188b6b10660d1c44e807707523acc6e28811134629245f484211b2e534c35e84830346192c3fe4c8190e6104c42694ed0312176c2f68bbf17ba236c7a28eb516d51a467138c8121850626a7681890d222e648a285db012145168a292af0e6a2eb40c4872910762f3c3488b990e6e2d448b588c51a4e47c41b59082a3e32efc8a292af0e6a2eb40c4872910762f3c3488b990e6e2d448b58bdd0ba219445b58db9031545ae67e88b7107a2dac5df80771e4b1984641c5cb1b711a460c4883b228a2f3c9578735175a1ca439b94ed16a2320c46185ed116e20f45df80770cc2172c6dc869099074514957873716a253b41aa8735175a00fc4398413031220ec5e78bdd253a19442e881b11906503c5b58a49149a3d144978de5177e043479286a0990745145fd94ed10e62f740d892af0e6a2eb42e8818910762f3c3288413253a1cdc5a88355007e2c3c56787b30f6a45ac5df917f01a2242448d8c8312ce358c6f291c388821f12641d14517f61ed456787b3161e53b40c4883b179e4abc39b8b510e6a2eb401f83550ba206c48bf80d100e2257406680c706421944545872917d21bbc38882171db650fc0f18c83048d3b6e4f98a491db545fe7d9901aa2d74514a7692af0e6a2eb45ee85d10e6e2d4401f818910762f3c38885db03620d542098873107a34041b2807711c6364418b944714913b6e32885d111460bc47e184411db54516603883703114476068802899bf2eb466f8bf2a107553483183f525a1409e2e5901a9ad717b4805418983121ca48fa4d3d86fa17d488e9374831306248fa4cdf961a2efa0c4d2af19be301c08980b70f561d0c0c4941d06d60fdc45c8895067e06742d8868b01062b120c4d4ed21062eb43a18b51007e30149578c0719be210c03b811317ba17444208bcf0c422fcc5fd87b1161e2a2c567871120962e640d8835511e6)) (q (ReplayFast.packedGroup 6 0x1f9e5438b13114a2a1c589802d15c632cc5778b0f07021d243f38aff11362a4458d47e7950e2c4c0168ae319662bbc587874907021f9a6bec02d15c62a1c589874f161d229e54388a69acf022c04789671cba09fa69bc793196242ca66cd05f0b3132d62bd800e989f18ec7de4b038bde3e8a543c02d15c620344078b17160641245874a01904a16742418fe7063925a60fc831682973cf40a587991961259e326865720e10bd61b08745221909060fc8a54816b22fc1fb8f0527f10236061808703ea455a016c241162602341a8835706b62b9c5778adf005a2bdc05a85c10b9217149e88af315fe50dc10a40b5805a2bdc1208b1305ea01a4035804b00da012402680b51506022c047896715fe227c32b944f1616203441c8b1692cf0904589808d06b62b7c4068ec7162d00b61208b13011a0d6c56f835115ce0d1c05a8235093600b40eb8969283102361208b13161e506417a8241162601a4035804b00da012402680b5150620f441c8aeb150e1eb40468aef114212f464a8a00811b0bd4025806d009a01ac0248069011a2bfc41c8a8704822c4c05a8a83107a2bac6208ae70f5a20ec57d871b0112022ca05835f14aa02ac0ef8f0d12be259c6498c531ac635f40ff833d06820f3406388850206192c3308adf23422bda500c08d15fe01a4035804b00da012402680b515060904589871b101e208c5818a011d8e2b7a046c2f500d201ac025806d0092013405a8a8304822c4c38d889f011a28e4516880f10462c0c2e085cf104a3c82046c2f504822c4c44f806900d6012c0368049009a02d4541871b011a02241248f0d0416077c5738a5515de313c65a83bb133e2bac64983d5101e364463d8b0315f64b0c5854c4f80d201ac025806d0092013405a8a83011a02241208b130e3609241058ae71e1a077c17a889f01160c5c18e836301562b7c2e98d67104529561e0921e940317542e68af31f362bda17acb1b05ea09049f5489986be313c5009443038a4702120c24111490b7e02385f51a7a316c07c4241961e0904577805d19b1090611a841304820d1c1aa834915be55f45734241996602d411a824128124d7c1d183a9079a2bac16f8ae707b2210c58d42df9afe00f47ec8cad03ae08b4978930305be0e84424816302890906659806900d6012c0368049009a02d4541808d0112268c4cf896319262264388871d0e2e2bcc58185f11bde2c6c52a8c7503be2b9c105824094ab01a4035804b00da012402680b515063aec5438a9714aa2b9a54bc365212d22664b1892f00d201ac025806d0092013405a8a83011a02240458f0d0492077c0ff820b15ce0d94635831b018e02ac08193bc90b711ec0ab43fb88e6165a05ac04b009a01a4035806d009202d4a3d93e500960134034806b00da012405a947b1022229205acb0f016a02e458940b5816a2c3c58483fb161e225c450889f11322bbc57f8b170c7a1e4c54b40b5816a0fee58d880d05eb20dc58b40b590e62c3c42d8af30e4a0fec0ef90c70e4e02d47868a39101a28b458b88230f2620f42e08d80816b1c9c1fd834706a20d5c1ad8ae715de2b7c0fd81f305ea452c8378d370f2a1c1caa486e50632118405a485b961e393442d8b129c9b3424a0c48a5914a2c5a66cc04b009a01a4035806d00924f82659c8a9113a32ca453cb13114b0034587479f878241e21fdc3fb16262c3c0068ef3162d0feea0c83fb0f3e225c4538aef0782203c58180c5104a39fa3cfc96907f61e7c025806d009a01ac0248069114a4ed265ac3a3078250245774969868e0d5c18b83c115dd22960558089011622945168a2f1922358c0868adf017e334c37586e708d21c443958fc4914b35245798d09161d0fee3cf8cd915be0d6c1fd880d162e405c18e8aef07460f1c1e49409134634fc40788231a922c0c388896915e50fee4538aef07f6405c58b43fb914e2bbc44b804b00da0134035804900d222644528b1b161e2bfc1fd906f0d6632d47268727276933663cf8cd915de0d5c453880d162e0c741d19409134634fc40788231a922c0c3888af31cb6015a453c8a7287e2c5a66cc37506351e7e40a804b00da0134035804900d23364a238af3101a2c5c9da86df0e5602fc3cf8968a88f17549de543f914220dc58d4cd98b82203458b831d078e203c66c8b02a86f451c31d90bea833203458b50c790722c5c86393eb901a2c4a863c839162e2c3c779c06d00d601a40268049009602e49f045298f0a3d943df88450ee614a48638ef2a7cb203c58953e1902251ea9e8c5cd277b030c56f53b5901e51ea9bfcabb20b62ada9bacbcf1c9e2efa9a1cc0d24ce53a26a3c06721ca351a998c5ed0fed38861c280c31fe242a49bc859b27ca3882997c74322194c1646d950a85ef1e8c3cb82f6a5fb11a42cf52c38f0a50ca950c7750dcd48b63e794430f9a003c373922d0dd530a65698a8f18514a061fd9018a45b22ec0de87eb0d9a163c36750a58e7e42927a3c33d16d928061b483f7271e22543e68a009ccf52749f54cf78702399a659cb1b02262bfa4dbc8411575257639284ca805b126c0168ed292a716542c790208de71c9c9d944998e664eca0e8ce0312d60674078417f8bb246b47be859b1542010c03c8067093e48b20acc72b2765055e4128cb280af120441280558b3a03146698cf710e1008e39288231462) (ReplayFast.packedGroup 6 0x25540178aaf119618f40188f0310e100c64aa8055158e00bc5578cb116122b3a017c11f15a6259c01a811f15a6022c553834d00aa2b1c019802f0062203c5618acf1ec234240ef8ab30e4a244a01ac32515ae2a8c01a8a9f023e2b4c0458aa7069a01545638033005e00c4407832d1586262436f81f91ac604240558a00806b047c5698967011e2b6c4208abb023e2b4c0458aa7069a00cc01880351d8e46c455f8ab7158246e2047c0c301162a9c08f8ad3006600c41ec90cb131237144a38a4904da2afc8678abb064a2b5c8d88903156e17040474325823e2292136c11f01860de42f78ec720424832045c08b15b6047c569880d106e2b5a045c11f15a600bc018803511421054551835701162adc1928abf0bae25a454f826d15661c948b085d51b7602ac5168c911bb62572136c5d700aa2b1c08f8ad3233209b24b4c5d70eee01545638cbb1e1e126a192c11f15a6022c55b8055158e0c942e785d31566179c54f4325823e2b4c0458ab7082a2a8c1ab88a1005e00c41928a9f228a203c6b18ac3145e270c4118ab30e2255ea192c11f15a6022c55b841515460d5c4508055158e00bc01a89550bce2acc6a489b70649022e08f8ad3082a2a8c450802f0062022c55f85c5011e195c4ee8281126a29248a28f6f101a2a7c5558ad70e9b0eec10a408b823e2b4c20a8aa3011609b408f8ad3114225a454f89c3156617ac3a649c380aa2b1c08f8ad306ae00cc01780351a92457c4dbca2d03be32444ae8acf08d238024b4c11f15a60d5c018803512d22acc8118d4892d3047c5698055158e3e744b34325823e2b4c019802f0e4a0c946a4474d80aa4664563408b823e2b4c136811f15a6173454f85c91566170402a808b158d105602a8ac712aa1cb420a8a9f06da443220ac955023e2b4c1ac8415023e2b4c495874c882b047c5698955082a168402a8ac723561eac4508c93097a4dfc4248aaa882b01545638ab706c210524aac11f04da2b4a39ac367082916ae1828642811f00c401a85ab1b52195c047411f959e003456b811f10222b0a08fc05501722b1a047c9b715b5004e39a94950025015602a811f011e2adc019803112b6338c3888347250a282c4c5832d06ca2a9a02ac11f011e2adc017803515a620344078ad71586209402b91b315662a7c38c85d5250a28242a984cb08d20152342c36907ee3b4a263c6852681047e08f8ad3098e2b3c46489668fcf0dcc4b4873f03f20efc62344c7823e2b4c3f38ad7101e2b0c26387110e321c6c5678ab315461e4c0fc8f22898f2abc08f8ad3098e2a9c1a68033006200d4457cdaf0df1131e3f38ad7098e1f9c56b88af107a2aaa457c11f15b62b4c4578aa30e361f9c56b8aaf112e00d41ea945110722b2a457c8af15861f9c56b81f910c24c5a457c11f101e2b4a3f3c11f11491d36017803103f20bd49cf8087156602ac54f85d50211131e4578ace823f1f9c08f89c315ad047e08f874d15b5047e08f8abf119a2b3a08fc08f156e1bbc2638abb26f2176c54f8955023e209ca68912129c24e424aac08f156e176c0198031006a33a463a834706ee2a9c55783d9065e261c6e28c3913461bf45888acb0e27211c03b44c7811e2adc01980310bb6131c6748c75068e0ddc5538aaf07b232e2047c71315b62a1c047874d916a2b3a047ca870e262b6c4aa808f15861c54548408f8e9a2aec0188035150e2a0c2d689dd13161c4c56d8955011e27dc551871d15232b3c89a8ab293ef20bc1a3945713ed2a1e56989670e2620dc56d471392aa1d3455d8033006200d433085ad13b230e437e8acb150e2b4c38c8713159e2acc56187851b452a1e567800d15ae20443a68abb006200d433085ad13b230e401986fd159625543778ac303822dfc55994270e3a2a8a4aac74d157600cc018803512aa2b4c5418fed0b592a0e330864d13b6044c55f49c3801a2b3a4aac9550b922acc13685c1011e436a4b3c80d15ad25560198031006a3fba3a6c74d10762b5a453c9470b451d363a688a5901a2b4a3a6c08f0e9a2554567474d90822b6c01980350e9a276461c86fd108a2b2a3a6c84115b62afc32b8031006a16b2047c08f15a61d343f3cac3159e00344088ad68e9b023c56984c78e762b3a047c711006600c401a8fef011e09b64078ac2811f1724559873d159d022e7c28c5d0f462b3a044c60b07162202036c13d015101ae110917b06c23562034cbcf001a2f42026d0671785012e5c88e3917b90126a5d8bac805b00b45718a87162609b40248af30e9a2c6a024c8a515f62a1c5898d7d04da4f242348d89015617b456f88a7162e2a4457b806900d6012c0368049009a2a0c0168ae30112022c04784930b96131c4e18935020a034c57390ed27c109b65438b131afa22944538b1720e22b7c5488af70fce01a4035804b00da01240268a83005a2b8c045808f15fe259c2e39307289e359c4f78b0b192628743d58b0f04da2bbc1ea884715d5229656f88a7162e2a4457b87e700d201ac025806d009201346be8a83150e2c4c0168ae30116023c4528aff12ce33c431085c715ce23cc89d8af296372c3c5438b13005a39bc57148a5950e2c4c452802d15c639bc58748a5950e2c4c01688a515c52b7e56f8a87162600b45718385161e1d246944a91805a2b8c5438b1306f62a1c589802d15c633a4452c749161d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48820acd433256607eca6886f302b2019c2cb853b0d6239b26edc849079a4aec964835f1d0e50cc66181fb1be6448430d4daf908220344078bed102a48046d78dbf8f4630126d7c063018a4cfc37187590d664aea6cdd1d10bae2ee26c4cbc30bae2f82012c5190049112e3168d890a1e155404086c70d92112c7fc4d898c5a49526bec1891805359e0628a008ddb1e5437645cd965e17345dc4d5981a64582678c8bd07ee22524accf8701512246ab98f0e8ee31dfc3be88fc8c2b2f7c5e091db0c9a21045e8439d95962b1c4418a4712e60e621cdc959121904d625784ad026a01e40628d6103e6356437486eb00fe1c0c7fa86dd073a4e6209ac4af095a0e6c21494930e521cb409a80ed270216cc1cfd0210b360e1c24186e10d6504d6256839b085202a41cf81350b3a059c30a8146826b0e6c25784ad090604d444844299f0e4a421cdc4af03e645546ac831d140210a403f819b033e0c8c1cd92530b7222442ee90dd0b3a1dc40f686dd044e0e1a3b8d0dd00c20a543b881b51dea30144068cf1166d358603c85931ab2066c0cf85b89ab3003c04982e10db9224603381fb095a0c6c18e875914021acc15982c1036a4acca1987290e061bfc972919b1096467444883871a7717749c085b899e3120c25784ad01f6018406285990b6604d40f991550eb20e1c19986dd05c20a543b88ef5180504d60548165026a0c74370949299cb2e4c7a28bd699772f1c9b58b8e99731cec74e4cb3aa6253b2639cdab29d931be003890c98bb3cd45dd4c3f953e2e824f0c66113c22e8c80f8b2a98630a841794c2991c223f2613cbe9001a2fb25d5c90911f92dfe1a48c34961f2c3c5aa4b59974e20445d84b1b969620445aa4b178e9239ba589d01f174d2c3e5e18bb1203e2ce2585cba917762f2c59880d30b961e2a57fc20b21c52bee9c18bbe95ef2d5444d8b488f03034c1a7832e805b00b4614402f805a1e02011c02f005a008a579c02f005a2d62346c02d0d192496017802d124919b6017802d0cd906be017802d035d096e017802d04b52bbe017802d1f852bae016802f1db51e26017802d0f1126ae016802f13551546016802f0aa11576016855c813f00bc016809e891b00bc016848c826300b4017813095cf00bc016934c95c700bc0168c7282f300bc016817895bf00b4a884adb805a474a179c02f05e51a8e017802d0d452b5e0178d9a8a3f00b4017851e95a700b49854acf805a00bc8e54acb805e00b46184ac9805e00b481443ad805a0eb2506c02f005a2832563c02d005e3aa20d9c02f0365239601788e4958700b40178ec8800f00bc00348e1805e2382560c02f005a309a486c02f005a2432484c02d005e2422200c02f005a1002038c02f005a01c2474c02d11d12416016890480b300b402c4901805a240247fc02d11fd23f601688fc957f00b46374abb805e00b469d4211805a084255bcbf717862ec49338b391567034c6df414995560522557c34f16a12aae5c88ac917192a9e23d813d25652a8e6e19410953f2e2c7a28b26952300345b54a878e3a0ab247ac71d041623d46a5849324d12a0e2e090a914f127eea648ee7169514ce3b9852b23350c9604187cd0af648fa16bc32505ae14ca4fbc7cf1e6d17de403892106110b5e19289f7112e0b5c0f786430bee4fd4438831515e923ee1058b548bef0c942fb88fb13ef20dc93e48fb912e17dc41d82d703de439419281d703e6006441b883d1d8e21dc4a686330f3221c418788fb13870d046b0833c91f723ec4db8bd117822db45c28b372ab2302a4dbc8a123f523ee0758b9a8c67439431990e68aef15dc2cb4877a1ca17ac49b45f7864a14ce0f9920c864b0b5c44b81ef03ae07cc0f580190226276c299832523ba315c3fa804711f626dc93485f720664c3c44e8b8f172a2c9490d8b8b0cc221dc84549b7912e1784418831312d343947fb48fba6964f242f685778aee12122fbcc6b1fb23a8c6b043258226276c44b800d107a20ec03b8325177e17dc3a98bad1d6a259a2fbc8970bee190c41c800d0bf620c41878968864b190c41c800d1bae0c942f088fb061e1d4c4b4c871137e33943d2453385ae044c4ed889703de07cc0f592a9208a17ec8ee8bad107a20e43218077107625a42f08831061e21c44df87a50a66064a4b4cbbf1b9e259e5b5841ba9da2d447928bce882b19846dc42d783ae360c8b582d70d9e412c20d841529611b3e6c1883722d511b6a768bbf28b22f7220dd16b20962fdc20ac72f187d0b5e017802d1b0645ac42081f303d6077c0e786ef108620fc41b8077082a255416b8b9d17a62d545498bed27da2ffc36783cf0e2e082c1a48983130e2eac4b98a3905561ec43d7824308360e4c1c8812f025204b43af8c2708da1b6a16bc1f305ad10566c1916b112e075c20a495d98d63f6420280f292ab2d8c5ad88a912072dac0068b6e914b2f649d68bf48d9f360c4fd8c2f112e075c0f5916b106e4fb420acc6b06ca0cf4752840519c603ca192c82f106217943a942d7a64a22a471142af9ed64bca136c20b17ed047e16b82ae811f17cc06190df228e11f42cd408b838a560a02aceff0d9d00be08f8ad3005e259a019c1fb12a61baa018c0bb026a05d2017c02f155e01545638955006200cc7c28acf11922c243938cb1006b4fec43883051c3900ce78189548063) (q (ReplayFast.packedGroup 6 0xafc036881509e2168432685711b8a0a0469f85a3090e3ab402b86b5112e136424084830f96104c464878700fa3d4c553c347142b35245a847cb902a015c430883710721ad441e88970016237482487cb068e3fc49ad47cb902a208c3888d810dce17fc0f982151f2220ac6a4823680af209402b933909063f9c19dc33b10e11e1e1e08ccb2aee0c5a2b8c06d0c9a1a5415f84f1149215c480685a1102a20941e08837067621c441e84d9112e2324240848308f601f486f85ff0b3202ac03c923125e62ecc5ab8b3b1ab22dc22b8c2bf09e215c43c1cfe709061e7426c457180da15c430e88ab1492193434a82bf09e20cec41c84130b422054438883d106e23746d184d9209211ec3c18add2176085439385ff1b011e0e6d18bb316ae0d5c6a48a2500a2168c528848717f2541477a87270f9641bc0f992b30e1602ecab9822a8ae322ac52489f300da193415f86a1036215c441e8b231ede20dc59d4571915627cc32686a10346278c30581270ae117f6241853a8ae320940ab80c3090628047f381fb26390afe4078be9101e15c45c982bf0c7a2f5c41b8bef113e01b430091d11c3a0a6c30e8a7f101a20e441e8be716fa13d42fe8f6f074e291c47e805912ea283c50a860b15761e0c0968ac90ecd15c640782bf0c7a2f5c41b8bef113e01b430091d11c3a0a6c3228fe714fe0c144648839107a2f9c03e90df16fa13e427a8b4b165e2ab4922835b06be2d9456a8a49148e29346e28d3f12ea379402d8d491ebe081c56b42bf954e0afc2b894db0f32337406285990d664a3c2ce85d91b250eb615183ac8ae32b1c40782bf23662cbc553883717de536c3c393f517ce2f5c556883d0ae12b1e40782bf23662a9c0368601158e20dc32585a123a2366c7fb85970eee16dc7fc84610d92134482e4ac780da192c40782bf236616845538601106e21748e88d9b1fee16e4365818f21e10afe0368601101e205415f8fbf158d0afe41e8815057e2b1e41b91fc857f203c5dc8aa710ca36bc2e682bf018a33745f447a584f609f449242bf901e2a9c4328daf165e20e45f38b7d0b3a2b1c18e8537057e1e9458e887717ae15c4a05928f16ca36e45a54b1d974e417458e801908c22f9492e87331c0936be06193730b3a0c7492f8d93a0ba351615f801903f92a9e0368601101e20f441b8bef1b263efc5538bd71a8a227c0619373174e2b1c1bc836306ea27ec56e80eb192a3eb2563c80f106e2fbc41c8be70632332c1d185fc81ab23f4563839904f609f448480d511c12a9e0368601101e20dc5f78d931f7e20e45f3883d12762a9a6c9c80f107a46cc6a2893b0bae165c6c9864b0b6e11845f488c7017a15da6c9c80f106e2fbc41c8be7154f17f41d190b317d117f64078b7d172622847b78a4712ea25cc95e8a7f00da2a9c2fe4d45901e2cbc036883917ce20dc5f7883d0c022f5c8e88aad0ae20f0443888c917d1340e1c98aa78722181455d4571913e01b427a84f9101e2df453f8b93257a0d640d88d911492291c5268a4f1a7e25cc6f288f910461a843528421084a18141d2855d073225ec4e7827b03ce1c942b847fb8be6167a2c5c1b106b235146dd406d80da20ec2c545fd96fa2e4c95e83931de23dba2c5c5fd00da203c2788bc9104a13642418aa71fce225c43844d9904a165c2ce80c525661bac0fd81f3062a019c03c88710a763ab43fd84d90d86155c2c54aa780da17f44078bc9104a12042418ba31fce20e44389117154e019c95981fb0e22280418b80c30b260d1c5958dbb0baa28945178c931ac62f3c50080c3015620f477a88c9118e41246814aa7901e2f24036882509063f9c41c8bcd0bfa445c4388481174611ec41e8b79102a03146b38599063207e40f986e10b820d1c5a38d49144a324c5e788c9118e002cab08bc71ede12f463d8e950f562f2c8d98cc10e0e1c2478783868bfb17f403646b5904a0cea2fec83b101e2f3c0acc83b1f6d01b6407880d102a13c45f68bd3108201b435a815924a2149c3d1933f24c61b8c6264159901a205435a880f17da13c46d7806d02b221145ff8775108248042fe887f1492291c52782811a7e283c47c8767180a203440a934b1672203c5f6815907d62ec42ea8695108a2ffc42092010f461e54062933f24c621243718d89170e0c6c81b90c304f609e418e86b3068e24241d18b9d1a9225e40f3841e8bfb21145ff84f10bf91ad62788daf00da0564406880f17da21145ff88151082480490386b50bfb30143b187a30f2a031499f86e30eb20c745c383a302ca0e4430d89730c9617f235ac81510824804903880d17c205644078bed10fe29245278d3f11f2489c3d18795018a4cfc424859909021b8c5c385c117620c6c18e86b3068e0e8c5ce8d49162a2d5402f8b3882b320344078bed0c7236fa036cddb00da2054406880f17da186ca1981f302b21b943798c0482b35344553406d9b5e20344078bed102a192c6ed8e01286607e45aa806d0d6a03140ac46b5902a2104900880d101e2fb42cc859d0b8212042418bb100ce3a1c2938b9d11020d5c6c9406d83e60c4c18785990b3a1204241847b00ce04f403681750b62045c35a85fe9c03376c40a880d101e2fb403081589bb720344078bed224207eca194daf902a2104900880d101e2fb46d78ddb10924aec964835f1d0e056431a912103f6) (ReplayFast.packedGroup 6 0x7e440c818300da2dbc11990e5011a2ce491382f70906019c03e80c5173a0c747fb875907462f0c5c38aa7283e0f3c4e7c9830c0e3cca119c06100ca07e444b807d011a43cc022873f0f460c0c77a81f104d208cc40140238d2a015c40681831762203c5f6881500da008c0fc89cf090611ec03e8b9d011a2ce402285d506b2208c5138a2512e6324c6178051158e36245e1926319da2af49cf831d0eb24f145b783a3170e41ac1e78d7503fe0e4c06382690c0e255c39f92f324012af614d8057101a01f45ce880f17da07e4549806d00f2073c55e8b6f163a300436e91f304e20a2c5c38bff079e13ec27a8acb0731300612c943918092c7684d92eb20d607fc9bd4ac780ae203403e8b9d16720d640c18045101e2fb40fc8aa70156031403c8067039e028455ed31706c208649bd40a18b42015c406818317622ce42ea8a9300da2dbc73280d30c0e0b3c7ea80a1000e2bca553c1f9273e1d645b78d77170d273e02b880d101e2fb401182f7180924764068d890b2d0bde0fc873f0dd1008e02b880d101e2fb427882bf004606ac17b8797104343942ce42f7901a203c5f6859d274e43920bcc7950c7605e20d5c0c50f461bac0fd90e500ce05e62c0853a80470afc406805716aa060c5d8880f17da11a423d8179004602ac06180c50b2601e4ab38b3926761e8c0f980c7145a3bd46488bf71eba32949a24023857e05e440a8057101a203c5f6848308d2060c0238b550d2a2ec4549806d05ee2ce499d803f06b628b45128a2f146228e464880511ac623e477b8f5d0a2e14fc2b989cd139e274448e88210eb21acc5c38b9d154e0a6c3cb88ff1dea008c0d58bf72402042c7b49344954f2a4c4b4806717860534728805912120f441534821901a203c5f6847b09062d545d881df03f607ccab48b0112d2019c04c82c717860534057934f12110bde406880f17da17bc17b81fb22ad0bde4068b5527b21d6418e86b316de44945c383a3173a35241e78a25146230bc47c8d75206a10820bcc057101a203c5f6848316aa1a540c18bb10b8220842ea8b39215247c406182f706c60dd48728b6f173a07ec77a8759063a2fdc5c383a327da4b1c1e78a1f130637142a382ef12e6268c1c98179084128564068d890b351e262438f5c8f0f120c23d8067013205346144745818a1aca0c1c80d101e015c5f681830bd61d120c1c80d101e015c5f681830e8b1e1c86d418380ae20343a2880f17da12040c18c050b3a03143d1469f83f22d520c1c06d0c02015c40685d92a462f0c2f985c117c21e243a2880f17da13c430e85390b2200dc324814d02ce1a7c8e490a71d06060a34fc80d17c2203c5f6945f13ce27cc140831d237236a40f987828307203402b8b391786203c5f6806d23922d548538b6f1cca034c4ea89dd0502251c4ba8935131627cc517860b06560b3c196869f1046060c11e853f02122b0404e8f888f131d14406880f00ae2fb4240881500da180440d8a150b3a166c30e80370bb217ac2f990f5243a4a94a91878523922ffc5aa884309f613e45c390a7101a2ce45e18a9316de399406989d513ba25cc4ba898b0c160cac1c5c32d025a04bc1c582030f1128560628dbe927f03149d380668f0f1cf46024783890e031c75680a88e8b203402b880f17da368c15f44d983f21d1479142bfa44e015e27882bf00ae12040adc6b509b1015e15f84f10d6a13642418fe7055e225c15f84f10d6a13642418fe7055e209402b815b12763d3a0adc2bf09e21ad426c84831fce20dc02b815b17c642cc603415b857e002c27886b509b2120c7f38839107a056c02b806d0f0642cc8248bdb16f62e945a483d506ae35245138a2512e6324c25e8f6f0ec6181c1cc478380161ad426c84831fce0abc41b881511ba3b1c3c18a491a7e24fc3c38bac927f07e40da931718211e1e9ad8a148f071ad441b881509b2120c7f382af11ba3b1c005883908f611a45d687830f564abc0da8b5126b61c946a48a2d144a3244028878700ce07ec500903f00f2367c2438f5d16691e1e763847b24c6359c2eb81df0dc23abc38381ff090e457c7278b288f0721f4325905b001612f4412883d09b22ddc7168b7b2a36120c7fb956d0eee47522b8c06500c633b20adc2bf0b82205441290a91942165c2cc8abd129a1b7c24180c500f23f9c6698067256607cc8598757062e55b498b826326c60b0c878828320ed015e15f88150d2a015c0ad922b157a20948d9415b8b82209478f4057857e01b4278805702b50cee303839282b7056c3c182af904a0cea0adc6950c02225c35a883d09b211a4240848308f620dc2b8815b11921e1c03e835f175a24fc5128c93055e301a49fcaa70f0d056e41291b310c220dc41c86b5107a225c34a881500162374824935b158e28b45128a2f146234fc51c8c911926358c47c8ad702b6475c5d98f6f16e9056e00f86950e4a2c746008b89167606c401f8f5d1dee45140868487086a031c055809b0b76192c18e815b03be09e417883a5054a24fa58ec65105a622046c890bb256e2c8c77a8aeb2a192b5e5ab8d91167d2b1e40a88230e224acc37380c5195207cc1c38cc10f962b1c6a48f1a958f2ea438d8b428f9732348378e0f001d15c635a883709b2120441e8897102a2f147498b7717423d2400588dd1ede41245248b451a7e0d5c6a440578d2a))) (q (q (ReplayFast.packedGroup 6 0x28c3709147195103766028b091d0e1922050c80d00ae026c5b7880f17da030c050834706a21a7c18d40a1804601b43008057101a060c05095231786030c0378bb117c2173c4078bed09e2208c5138a2512ea01446d491b901ba031c243900d1d5a0dd47439155014602a42ce81272951037602b880d03062ec40118be10b9e01bc4118a2500a2324c03686010142026c5b7880f17da205486792010b5e0afa050c0c3101a203c5f6903d0bba46cc241847b204219241bc90dd02da011c0f993810239026e02b880d180a015c406806d0306008c03780a1173a0c845d88be10b9e203c5f68a9303562d541ab8823145a28945178a31147232440288d631bca23e417b85af0b421f7c59c945f007e451408680ab013603747ae84cf0a8e10d428b864b0d0e06cc22082c51236247c48089091e720a9a06ec46908b600942ce89ad0c3a248c8e380dc8fbf030c1b185dd204116be5d88be10b9e18045e1952325ba46e4218c7c7090e541217bc057101a060c5d8802317c2173c037806d01422e7440a880f17da06ac5aa8357104628bc6f28d63144a01446498601240205044f582d31b22332443e8b87079a152c484891b03660d8c769943516124b720d9cbe11672517c01f91c283571cfc0bec3612219028640a880d17622f842e7880f17da1804209835f1d0e09b424181ab273e429c18d83af03be2e1c2ce861d244e2c240509201028205f459c93512ad228940ff8c93067a0f34664417d97622fdc6ae80fb235a2f0c96e942b11e615d44ea87b902fa25d47af81b284db4e5491041ab901a2ec49138065101a030c59c880f17da02ac1af8e870f4639ec00181df12ca2d52037c023101a203c02b8bed102a225c87a921d254a01bc1af80751d0e1e8c05080c3186626649598727045a07cc0d5923081430d7c74387a300ea4e7c85391550146451c2ce8b090a624864116406f8046205402b92a521ea206c406818317622f842e7880f17da01b430084f1014201bc0f986b300c606ae0328e7a80df2dbc952921d21ea225c5d8806f1786548c0d580a30b3a19245848bf70fce23ec58641ab97862dbc952921d21ea2ec40318061252e2d5405a86b322961b8c59c9257203e2fda05ac06100c6166c8a585fe80df2dbc5d8806f00c64a5c5aa80b50b3a166c81e816702da2ce401f81ab1d5a12a42d985af27264e3c0d08e8e83574a5c5aa8b6f01521acc06385b11f0e16cc0ef8913271e454413640b580c611ec3598e870dc61b849fd82ff08623304263800e80df01bc051c483228e51f4033406f8f46167481e864916722c242988bf70fce48645aa8a17007e01bc75685bf1f0e4a9c007406f841601ba050c80d00ae2dbc0118815254a487487a881b03062ec45f085cf101e2fb4549806d09e202ac06180c516721e8c001925716aa2fdc01f901f04162f0c816883f018e033c0658bff09f613e405080791d5a11ec037c4870dd643540ef806e8143073c0f980070dd6313448685b9058a285a011c057101a060c5d8880f17da205401188971032206c05a8b5501462dbc0d5848308f60bdc3ef80ab018603142c980791672019c0e7803f01422f0c4fe8527228e2702050c80d00ae2ce45b780d3014204224feccd92ada53f24e0c815101a203c5f681f32402494418287a322260b0c77a8bff05122fdc6208b868fbf0bdc23d848316de2d545d88ff717861f7c359914703be1b8486f8b39007e407c0698bf71c56244a3efc2f71fee11ec44b90f3257e0e1c98791550e4e3c4217bc48316de2d545d885950b1e439488a81fb0eb21acc5c38527173a43cc77a8bf7271a4b1c33b8c54835702d440d8819112e1a540c1880d101e015c5f6881509e21f7c17b8d89178628548d681ab24a243cc84290ef12ad0bde02b880d16de2d540c18bb1138202ac06182f71671028649680a11255270640a880d101e2fb487281fb0c76166c87c85ef123b1acc1c347df901a015c05a8b551036206402b8695123a20345b7818317624afc2ce8b3901560bde01f80d3021240b4496892b0406028661780510141028e0118819112e1a5402b880d03062ec44078bed102a0bdc92890f306be31f403a83f7018e07fc051844f08aa0ef48a381bd21ca120c72a891d15322fda17bc81500ae203401180b516aa20640c1880f17da13c44e082f706be3a1c033848302f10bde2788815101a015c4078bed0306008c40c80b516aa270487282f7112e01b4293883f17fe13ec27c89fd0f561f3c3e387cd28862fdc25986a7001e4da459c8a6d08d24a7c3ef49fda1ca27f4536c1ab0b3927f687292bf16722d5434a84690906019c062926312d236244fe8bf70e4e3a04a8249fd97622a4c9a28f5d1372314c02886f90b5239440668abe9383225c5d8806500c207ec3cb93d924423bd459c852717ee00fc3758469287227044fe8807278a16542c9819293fb2ec42b5857b099e26e402886a71e6e225432592dc8d4f100c35349c196721eac3f587df11d7175c53647df97622f0c9a28a8711d63d7217bc47b05ee06ac2ce90e5222a4e9a17bc47b112e494487989c106be31f403a83f71d0e453c8a68ced08aa175c0de907c816b060c406880f00ae2fb440a81f905ee0d849ec9299221a1cb439f925121e654cc63e89fd016a0fdc89687df00f2567483e42f7902a015c406880f17da) (ReplayFast.packedGroup 6 0x1a7c40d871d164e27d440c8b5c90372cc45e58b671033188401347a79716206c5a041f7830617d42ed85ed0be2170403681f70f4e20645c5881b8e3a02e45ca48198b8217c42f685db0bea1e9c38880b9102e1a7c32b87bb26120a045248add108e51923ddc0b906ca4f9c978909f20fa01e43dd83188d3f1a7c5d2481797421c745dd47bb86ca02e484f80c70cae169c1408a491ede01dc1dcc3b924291e9e5a08b4916862c7c5a280b90362195c7a28b4d167a124cabf8365168e5604422943083ef1c442f885db27de17b443988db1d6a07dc118c6e50dce11ec0f98eaf1f2226d47f241f78e2207dc2fa87110bda21cc46d8eb50bb6120c2c986e30eb252e20fbc5ed10e6236c4178eb50bea176c374947f0626167488788472971060e0c1811313b61fdc3888c8510660d1c416889700da008c0fb848308f631d40e58d2304622d0459e83d9103235f43d38d4b05820ad40ff831d0dba01e2118c7111066072c6918c750226276c3fb8c85068e20b444b802304622e645b587bb00ee205c6be8819a4c635c240bcb6b23ee352c527823911f23a2a3ddc759018a01e46b880671afa518c8f941838e2220cc1a3882d00da060c63a837d06ee236c5ee83279082225c59a8bcf17322dac8a48027177e210c03b8889079e37642dc90391345060e0c180b9064e2e945a4869f8e3a2f62193c18303ee11ec388882d112e233c6f78c7510660df405c89db068e4854062859921ba18e40b381f30152031c3018a49064e442c6638bca864f1c44419834718ea0df43018a49105a225c19389891ac6133c34f939b11e22d0234fc71d04162e8c17b8b8a864f1c4463a8833068e20b444b8327099a211caa194648c0724bc6e28427099a133e5908b5d16b63b9459e44cd865a4414a394427a2160cac5b3432780ee20ac9938f090e3a2d9a17bd0cf1b8e34aa0fbc71103ee20ca15fcaa1242107de38881858dd20c4c2cd41838e22436a036c711004630240368bf7030a07dc0c18b550e3a436c5d841838e222fdc0c2944921da060a0bdc82d119a05ea0fbc023181201b45fb81850be217d45d880450e3a2d5460281b38356516a0c2cbed0e2a1c5c8fa8bb116aa17c4aa2406d804630240368bed030a17c45d8872316aa1d3c8fa41858e2231d4419837d06ee47d4954817a80db008c0368c08830733dc60287f702f737bc05840a3857607da050c21b2aad026e19b80a880df0184a8382b7188d01b605c8c0480bf17c486d405783f2424c1bd8c250b260c6a011c80d101e01b402b8bed03062ec40118711102e207c40e87250e322d546028bf703f206ac5848ef50f2e1e146128b6f0f4601ec5ff847b018a2e7427d84f909ea017c3ac831d167201145c383a3079e01bc20f842105da517c134896903fe086c5e1906b0132507c4c1860712e62b4a037cb6f173a2e1c1e78a93134626846e2897320d60e441c9827903a62b2a011c057101a203c5f680a3018a05ec5aa80231b7e06d2011c80d00ae05ec5aa80a30156008c5f080a11672026c5b781831762173c0378353104628bc6b1880f17da2fdc0d980cf030906ce59c810728be1f9c6024185901a015c04d8b6f01422ce41a981831762008c5f085cf00de208c5168c39144a30bc15080a3101e2fb454984f1019606cc0c2854b0de90a8672994048367203402b809b16de028459c80cb0146060c5d8802317c2173c0378353104628946498a2d1872203c5f68a9300da13c40388a19030a1be437a83270422332427d87ba830b121c0c2417b814602ac02b880d03062ec40118be10b9e01bc04d8b6f01422ce41a98823145e358c5128c2f145a30e46488a39101e2fb4549806d09e200fc8b08427021a033c06581b102f62fdc86a8c35090e0b240c2cead091a073c03c417b819e20345f08bb10b9e0d4c4118a251926203c5f6881502f606cc1938cc9240105ee4068bb1007e08d42e78353104628946178a2d147255a41248e491861028e0368057101a008c5f080a11672026c5b781831762173c0378353104628945178de51ac630bc6498a2d192228e4549880f102a028c15f84411db20bdc5aa803f030a2fdc213817b099a55a41248e4905422eaa0bdcc2f238e3ce40bd80cf0c0a245a266c1ff17da06cc900887d0f563fac60244278a8e14fc26642f7901a203c5f681f906e62e743ee861d0b3a120c3ac8b87063a0f3c1d1858a830b015c40681831762008c5f085cf00de026c5b780a116720d4c4118a25185e28b46488a39102a08d401f820b186a0e1c8759569065a09240c282c9082630c215fc0a300ae2034036802317c2028459c809b16de060c5d885cf00de0d4c4118a2500a254c45e18a3111f228bc6f28d63185e28b461c880f17da2054300864b0c06050415f8bf705ee2d5410590d51bbe0cb217bc04516722f845d881f906e62e74a2f8c0500221cfc21a86f903fe09a4176842707460c7215fc843057e2d541b98c052a0641aa15fcb6f046a0e1c0d98329079a45f460241b383fe06ca051c057101a01b40118be101422ce404d8b6f03062ec42e7806f06a6208c5178de51ac628b451c880f17da180418d81df03f255a45aa81ff04162c045fb80a3028206ce602811d8f8e3faa051c31b03f22d5459c8be1152618042208ed901462e740d982f101bb247c48040a3863603742ce848308f6)) (q (ReplayFast.packedGroup 6 0x54c21044c18b32387443681f50639111670184a712d6067491a41ad909a1c4400681ad2a724ff467986b705bb369461341ad8e2242dca96800d035a11142f885f51ba233cc022837b1b4222b44ed94ed17ba2e645df8bf31e8a0b745b54445907a01dc388952d001a40144198c9718ea276c1be8bbf29da2f7409585c7248d06b64268c26816b33945b2406d8e2201b440880b5241a06b45b280e706f6325c6748d290bda3a7459791ef1c7251146728bee81cf20445f48811241a11141be8b2f06ee2e4c1a38b4b035a2d94388802717ca1fd41058c57226a2f5c5f7916b07b234ac6a58dc51dba268c4238e7c804f20441be8b2f06ee2e4c8478b4b16ca00ec9548bd71152009c5dc895b0bb622d45f780e71c0625ac325819d1d1a493486c868e81cf20441bb837d165e00ec9548b9317ae22a40138bb912b622d45f783470bb60f6466283fd03622e9c2e880e7179247446f840e780762e4c42280e71092552c5be402797ae2e4c672802713b621045e444458e2220cc2f887f5004233ca0d6d20d0e220d9463a8ce90be23a740d687f52b2e33ca0d6c8110e2231d42f88ba704ee2cbc2f685c11d6a225c5f4818390222f5c3a78e39288a2f945c98bef036215d4abf92bd10922f2205ac711016a05f40c180b50e22008c2788b53035a2ebc38e8c0317ea2c24a1c8067018a0cc44b490e50b3a11ec7578227045255cca57906f0af65274a82919f0612387c371831b063a059404d4331961250e403380c5066211ec19d8ef503e655cc3e594af20de020ca82915b1c3e20041848445214d0cee23d8b092872019c06286e30f0a4f6486e87590b3217fc3e5807f2ae60a5411381dc86632c24a1c8067018a0afc37486e50b3a07cc01b948f0bfe1f2cab982cf895a3ab20d6c02303061c440d680c511ce1e8c60141ad8046060c036871121b617cc59b85eb0bb218545e085c1090202d42ce81ad03f607cc89086e5046718740118bdf09e200dc29c90a70c922e6c951816703621a844f982810b461e0c2d341ad890216747918037063902d638881ad046202d42f990da8463030c1bc90f6816b008c0c18baf00da06b4061871116a61c746018bf5161250e411981f322ae02d4372847b229608ec46c8231111234ea11dd46b27f653d42c240b5835a1c440118183175e2d4c601806d0e3a2fd4a1c80c30466455c5848067008e2db43718785057e4cfc8d68bfd0b822f445e0861509f613e405a8b851bfa50d442192a3068e480497482391b8e220205ad1ad0c2a2f04061859d02da4cfc7488bd117be2ebc5b6823b079e02d45cd423b81862a3c11d89891b8a251c6f28ac30b46214c260423b84720d1c11d811b018e0cc211cc3290656080c10380d701b200b2119cbaf16a61c745fa8c0316121c44a1c8067029a030c5b68a8f0dd23bd43ac831b08f61dd45c2834706ea2e6c81f90dd079e0ea40b2915717be4a8c85485c10bba045c5e08615015208cc19481ff0472424436e423387520f3c4c1898907fa25cc4a38de52a9619647c18ed70c42027a0d6c02303062db43888b3704662d4c0d68baf0e3a300c5fa8b092872019c062823d123a0c6a11ecb092872019c06281f3047a11ec37182cf0b320cec2eb8230867717fc6468f910b0a33048bc906f2a550b3e0f9823d08f61b8c584943900ce03144a9863f02ce0e1c0548231191a3e1c7c8858522f241bc17f8804847b2c24a1c8067018a0afc2ce863f02ce17fc68e8f910b6602a20d6c34f00462a3c38884f10902436c2ec85eb0b822f045ef861501a636ac4ee8935131630dc19682cf0416080c11e8bf51e72042c08494e70dd2538c0d680ab03e6167404c9121015e2f4448d890909ee2382119c71103f232240c181f900462cdc5b6871109e201141198c250dbe55e42418b9b0a2e2f0448b86ed2872311c3ac831d21f605945c283a3079e507c6bb864b1306186c4b9833b17a1245e0c180231805145e3888c03184a11ec24181b503f21bb457c9439188e1e146468759052a003c0f68cc08467008c0c18baf00da07e45b6871117ea50941a3837318062e6c35186ed0eb22e141e789651782145c951823312d1145e0118b6d175e2fd4a12834706e62e6c0fc8c030d461bb43ac8b85079e25945e0851717be245c30e8ff692cb124c2054917804650941b98b9b03f2300c35186ed0eb22e145b683cf068e259474582ed04d207fc1948917130525965c28373173626841fe954b0eea000a28bc0231736300c35186ed0eb22e145b686950362145c6ec89a1122f0ff4950954a8ddb031462346a389061bb228bcb9b1d22216442092c324024ba44d28bfc83074f8c0c1449d836239a435085170a7e174447f86a283ef51241c08a2b008a127402b936f28b5060e036871109e2060c2e085f10bda176c0fb8c7917ba4fbc4158bbf11f733444ed837727ce333c32b8a1d14920a042d185a7090e031c75690e900f2330c21790a690570ddc0c48e871ae1207e4c58e4283ef060c2f685f100da07dc7e787a711522d2405c869e83ef060c2f6806d004607dc4ed881d17ba2d445cc88410bea176c2f685f10b821c4440c8eb5111632b40638bad166a44240d8803f06aa3eca40ccb35177e2f3c40c8b6a903b21042f888b50f4e17d42ed85ed0be21c4405c8eb5103a2d2458f8b45168e206459e481d902e) (ReplayFast.packedGroup 6 0x151c1be8d290e9247d22a3c37d0bea294c8fa88cd1c1a4ffc0238d3c89ff0df4694847d09ca1b0218fc64b227a47a2166c00d2a7252ec18f41d38b8e4c22029c06d1492291c6e089730dee1bd41c883930a8e117416681d3025e04b4560897711ca014c27f4c01a5de103258ecba30c9a2e92580cbf316d62d4461d93a295f33f6471b819b21012b4e2f88090958f29246e08aa7157b53b45d685d123cd2a9e9888bb694331a3ca9a4a17825a04a456183d11355083e27a84fb00da04b4565812913561ec4107486d81863874436891c942b0e9c0948f570841283610582f693fb0fac53687570dc927a604187cd296d27060328cf492bf124c80f90d5166e28240618947223e2f7c2f7859a854300fc105834f00da244c12380cf019625844af8c53185e43546e482a10ec6075424649b58f5a50aa153c2a701bb03743e249ad83d64a62410c1fb0dc220820a9c3d902a524761bc91ae922f01e42cc48e980ca20e414a486b93b63a7403b886b10222ce45d891ed0b9642aa435cb2f16962d945d391d9190520a68ee81132095204e1be8377212631d4013817a8f07236c75a86268dab020c03f94ae8b0f3394597457d82562efa2a6cd4b16d514fe06191570c7e445495941538692008c5d78bc117be18547eb88f70a7e29246e2828102a50eb68a384830dd20aae18a859c847f030c86f859d035b120c8a341539f0608e204fc0c9166d01b60118153151e027c369806d109a1c4427886b502b6204c41d883d0902120c5e88839170a2ebc7f38fe125662ff41578b53029a13d444b871d11d2300c5fa8279119242cc5cd833105e20e9484e8b6c82a7027c036871109e21ad40ad883d090611ec41c88371fce4acc6c082af105232a204fc06d004606b404f88371815027e03681ad0046054c5f58a8f10e60eb45cd809f16a61c8c5d7823f0c3a18dc70e863d17a20a6c5ef93210c2a0aac41e8b851ede291c5268a4f12ea379447c8f5f0a9a4d4c59b454da18a1272155c153004601b40d6823f0c7a0eb470e809f1806191c66e84f117d62d4c3918baf02aa3f9c388871717ea2e6c2ca89e906324f140f7861517be187441e885f170a202c2b584d11d963f747c8423f80da13c401181ad013e300c5f58b530e462ebc0aa8fe70e2e2fd41d68b9b10e6054c5e08a8f0e2208fc2a6883b216620f45e88bdf2642185441c8b851b224dcc5418bfd148e292c5278b370d2225d415588f91ebe43144d5454d8f363374062831d1bee24dc269870a847f06b45f58b530e462ebc601823f19ba145e062859c847f20ec859883d17a22f7c5c293730b3a2a0c59b80ab06aa08fa0aac6450f3211f499a409f804601b40d683ad1736054c5f584f10a2e0e8c1dd8fe707920f1c5c285150c8a153404f815529f211f42f5857d032621ac29d415580462cdc036864517821c442788799107621dc2c08bd1175e253429d86610e2a11dc4e98bf516da0884757409f80462cdc5cd83d510e62f045478bdf2642185453c81b104fe1a445248a47149a0a044b98de50b460e4c350845d0c0a055404f454d81862e6c1ea864510e62f047638a830b3a2f7c990861508ee09fc5248a47010e0a044b981eb0b4e161c1c94517804601b40d683ad1736054c5f58517088a008c5e0806d0e222cdc2a68baf129a1c545fa806b16da274c33094ac8a9b008c278854d0bd62f7c7a28b6d06c24bac18c8e1d018a164c66e933500cd15362a690b317be3d145b6836125d6387449b454d8f36337470e90068a2f06b460144458186497a1d6c06d035a008c0a9883b17a220e40d683ad07822f043008661088a2d4c60190df09ee18f41e1887689ef2cdc41e8b8511920f045e08a791b722db4a05835f018a130666e88711c3a0c149224445835a0eb44398bc10e220bec59b8445112e23244658c131afa29e4035918f01a62db2222c37305f60f040d6815d182625b464e814b03224b420aec3c102b90eb61e08beb29f22ebc46487230e2a2d4c5fa815d80fa01ec322887082a7008c03681ad17d61c44601883723fa054c5d787230e2a2d4c5fa815d107620e45e88bfd09f213d41d683c100f60c1c03e92c110e10eb66468af9001e05dc41e8b8510762f448d88b37106e47f45478b9b00d62db41d68bdf0c7a175c6f08576875b0d2c1ea81b1114636445248a4f1b8a23e421284211c921574560415d80da46c40118b37175e20dc547884d0e22225c46388c917be338455c8b9b036201ac5b692e9069623c45248a4d149e37146f288f9204a0ca4350865b0a42109421082c702ba2b042ae83ac82a701b40d68023106e47f45f586d50e22054c5a98717088a2fd20a9c06d0046300c388844517ea054c2ec863d0b064fd4463854d126d054e01191b1166e17646018bdf19c2054c41c8bfd0f5a13047e889371fce1e6c43844c1907a2e1441c8bfd10762f445ef8837151e18743228e1d10c6283403e854d13de2e6c990856b1cd1054e0118c030bb213040628cdd23622cdc4648b9b0362225c54781531efa3f4441e84731fce019c5c28839107601e414d830303ea0b0c82392eb17fa2f440e78271068e26943d684fb09f213d41d3839c82a7008c8d88b37180623245cd81b1112e20dc547861d0c6e38744368bd1053607d498b8b6d25d20d2c66288f105ee25d45268a4f0426182c6f288f9093a)))) (q (q (q (ReplayFast.packedGroup 6 0xf6443988f5141a4ee44228bb4864f0024189815b10220c9c32b842727c6102c9c380b903a652cc2c388e521a22772213cce50c51102ea768f4517310c9e4398bd7165a2e945db8b9127c6034c2e58ab107b244144e989651b8a47ac52480b924710c4e408800902b60ddc18991f527c60c9c5968ba5176e2d2406985cb069e407c5ec872927ce20ac7c8878b090e2f1c20588490c050c9e0048bbf27c60ddc2788657064e292414081d30e52335441585c111f5074e0e993090b862c9a193ca1d14ce1c4c0c4431386ee38e402e802116262c6a0adc87302b6204444d889d062649048b5805d17ad0c4e44b85ed201620b47bb882882b7225c0ad85ed201620b45ce88290e5e1d24692415b912e21cc9208be122d637b44518c7916aa1cbc6084105a6623012004c4cd020a176c278854d001220e441e8837104a1ad40ad8d191b021ca43f14009884e176c0048897191e20a2004c791084e04142ed806d0012276c41f88430c32062403b8b01020a13343c885db0012276c30c9387084e044c2a68c7f17ba0c9c6024009884e04145b584270f222d4421394ed10e615342668427020a176c29e88131226236c63f895b00122a842cb859b06261bac29c86491092184c0a140098bb600243708fcd0e8243bc68c90dd1f61244e2a684270bb613c49318ced00ca07ecab68913059e1ca49e781cb1ae251fc713931a9227109c2ed854d24c633b4032956d020a1334439853d10260d3c3c8806d1226209c4b785b91f9a192ca70932892df21cc06387c10c964f52489c5db24c633b40e58d7128fe1f8c98d48138bb6335c671902111b60314676914f0fc754f47e6453d90e6176c6b58377191e204c01f854d0bb640840558ce919ae0d3c3c884cd084e041403684f117ba2fcc2e8820b205a031c2dc8fcd0b76192c2b1853d265201fc423878f0fc61baa474c96f1219204e2138bac8c070f8c03b454d884e176c2a6809123e9153630189db0a9a338c44b8105099a10ec2438427116e1e4403688db107220f442f81891c5a42245248469137a53b45a88bdd175a17447ae4603884e180a2a6c4270a9a180e41b91f48a9b109c8fa8427116e2f740828427099a22dc1a3837713b64a7441c8189107a01dc6a08e2d0a9a07fc5248dc5107610ec40984af095a176c5b58eb3018e16e4325868f00fe3f04301831300f2077447484850b2e1874a768bad0ba242c2409c105099a10ec24384270f2201b43a98ce912b60d1c1bb889708ba20e441e883723991e469f19539084e47d229ec53d0ac643c2301c5db1a3230dc2cd453d896634849dd85970b722224309868e899b02dc213c105084e51b407c4427947a003414681050bb64e1c213843b090e11747cb872f1025117658d904100da4edc10586f91416262c194845d1086211c4ed8de3293d11769f68811256110ee2ed85bb133a43fc2db4427820a0a349c385db26621cec89480b922d6276c90a82bf018a473c234847b1f9a1d0468c8a19018e03c430e90dd0a7a02640ef8427167a2d245a0939b0c0629244784427a70e10e42138b5d174a2e8c5c58a0d175110e65928b2d16422cc45068b2a884f4e1c036803f084e2d8c9118912884f00fc9c3806d0c0617444f990bd087224c44958a39192230bc1238f5d084e117455f84cd14c510e69c384cf228a3ae448941058bb610e487680470f2210ec082873b18e910ee6f38eef06e210ea082c791087204141b58ce90bb613c46639021018a03bc0e4826d0906165c29c86eb03e60c540768ead0952462c0078fd905b2446a082c79117ba10e4628879119b2176c0368cf5031253b45cc8bad06ca34046639021036200fc2e88cd711b6031c055810517e622244988c63227933d63c88c510bb620fc9464cd98bb643b45a847918bb610e499880b71f5e1ddc3c88d19211232847fc84832ada1b2433a800f06ca01e46b08f588f2310e4628811321ca18b431d87911096332e1b28cc583f6426a3c8c79106ca00ca628c5db001a316c662863d11861ddc6284cc58bb6316c21c90ed0da6003441b929d13b620f403b883b107221340118a8b29da01a45a88b9917f62f7476084f503620d541ea82f1142a01644a244398bb601b40118439001a20e441d883d106e54e462d88b700ee276c1b28d0110c20c5c0ef8a8b29da01a45a88b9917f62f745d68ec1007e17440d8835505de01cc5754439a3ea176c66380c71a02225c63a806d0e5e33fc1468a3d116a4edc58d804713b6379c6628811165e2e9c5eb8b93007e17441aa9145126224ac4978c391926268c21c8b110e262f9a663c5b918d632b42dd819f1c0d33162ed8b3917622f845ce945f007e17441aa94d500da24c44958c39192610e45ff8847108a01dc6c88bd2994b226c64ec6570aea4b645864c978aea55fc6a0884916c1322659c8bf717622f0ca91908a990b2fdc5d88bc32a462c32641c0ed213d31563a391f4987701e4978907c8e8354dc7e6405f8e82017a61bc5351f522672613cd19211202ac96b8fcc8b0f161c39d933100be01140d98b1f16aa2d345a08b4516922d0c4548f450362171c4ed957f10822d1a2c3c3211d3a2c6c58b944513b6189c408858696271254146805d276e2cbc5898e9c98232ce45ce8bf7092a2ec480f828d17852396190820b220e2cc47a28bba8d8317d41be91f08a8f) (ReplayFast.packedGroup 6 0x44c0958bad0b823af45f98bdd102200fc13083650256170406b89db108201b45f48bcf0e524324310830b152e225c5cc81df06aa06c49664261825617d42e080d713b620fc41b8113108201b41308cd1075a138c5ae8b27163a2d0c5ac8eb71b56017410589d9031233ba271c3ad01ae276c1308cd10256170441f88370226002403684e320a2410402e872903123af45b344e3875a09841bb812b0bea035c4ed883709c62c6c314901f276e3a9c8fa44e381ae276c668812b0bea170441f806d00ba1ca40c48bf323c2298415643ad81ae276c130883700120c4e74e805d177d098609585f50b82035c4ed884300ee20dc0898841001212449c38133075a09845948b5f176e2d146ec83cf134637145df80b920c109861d6800901ae276c089884300ee04ac2fa883710821704248826102660c4c5b08b6312aa2c840d8957f16ce02e45b543ad8012035c4ed8113108604ac2fa8837108204cca5980b929710c4e00480d713b6044c42180770bea20dc42085c109220984099883f07520f3c1898bc70c2e273c3c6431380ee0f3c1d485f5270e17049eb8a5b16562ccc310864d1586371414093dd0652168c3948c7084c32d745938ba1174a4f5c5c5412b81ae276c421883702262104004861902560c4c1308133225252e2099cfc71d3a2d642e18491102204ca130c3132a8a52e2095c0d713b620dc1b28d01116a04ac99791f482570d9406b89db1a02222c19f80c71fb207fc41f88b50312225c63a8619108601dc41b81131082002403680471a7a47d43949021191230ec0e7812b14de2c9c5d08ba5163a2ea45a18b8b17461a342e381b118b104ae5df806d04c2170c0958cde84c32cb45ec85cb1531056e83e807881af0024278887301ae0d940ad9597092e098439483ad107220ec41e81890242373c52280ab00f238dc38184670b2620c462d889711863a4c43e8a4917ba53b45d68bbf16a22e6449785c31b090eb606b815b075a0982205cff90322063c19f43ad8e52565c8fa426181ae056c24b959706ca21cc004827718ea3ad46e785ed04c2236c743840b09c61a0495980370759138e2c883ad23e9102e6e784972b2e0d9427892ad243e164c03c84671c6e12ac114935d2316003c8ae818f0899098606b8eb5112e31d42f685c10012056c13b8dcf2b2e0d9443984f1107220ec43081891d260c6443e859300f229242338281090e4dd20adc0d710e60024036815b18ea17042f68261001a20e441d8e9323cd098606b815b1d6a225c63a85ed0b8209dc1b28873001201b413093e708164f8c978909f11b641f49818e8704da0c6495985390759102e06b836502b601b40048c750b8217b475a889704c24f9c13b887309e2528c0d5921500c6031484f83192132031c514817300ee116c266840b17422e943dd8b8a899b2fdc5ec8b31169a49345ca445b8c96186c749440b98ea17b413b840b16522edc5c68bc3249a2d12205ceb5112e31d42e085a7161a0a040ff8a49215a3f62130ce9d1f8e4edc64e8b5882b7035c1b2800900da056c130840b0e761d2474e8fc7276e195c5ac89cb0b860a045868a4903fe3f6463583cd1102225ca438af8881709840ad80d7001201b48fa8c051dda2eb4a7685d11d8632945df42df88b614644e2802484c3056c06b8cff23ea1b049f185ed24c6035c67f8faf02b60d94439800909e21d4c6c5902119da019466581fb229e212c6bf909508f6254c15980790ee639dc9778c810ab6300456291d482b7035c1b2815b0bda329a0adc0d702b6098416f415b801221cc41d8e93107a01dc00688390312035c036815b064f00341b28a55118a0c3412e908282b745ac563824481af056c00680b701ad056e0ad80d7062717d471080f882b7035c06cc08d01f1035e189800901ae2edc5f88e9d26622efa06bc313081603642a6815b001a20e441e80d7031201dc5d28ba307c617b44618661106222141a38a491b8a55920adc54d01b2102c439800902b60c9c2f6900b0e26292427184cd108e3504301881122451c4e0698dc5050218c45c59027171d180e2f6900b01a621cc42586031f7e18bc2e58ba68c0717b4805926310e64f8c9988d71270e1ca43e089e12ab50c9e2058313064d153606c840b0626002441d88451092056c2a68327864e2f822a6c0770bda402c2668e2d14923714ab28347270e20cc3a19332899b17b443981892662319c76e40d988160c4c5938b2d01ae18a499894ec81af003441c883b107a062403b83e3099a296c5968b33165617b4461952d09f213ec3308831110a0d1c5248dc51d660ca456d80d901ae2cc439b8b1f0406081c63744cd9076008c2e584cd13a6198403444cd907a01dc0068839031220ec03684cd1ad6231418683770f3e42dc12e9062899b172c5c784cd0cc2422c5ca44cd97222e3c2f68661212636e45a0440b86262d8c548904126622daa189c8730626102c5908b5d0b8e2a445b7904111362dac02e80b916b62d9c0d88c968817102c266853d801a2eb2266c40b06261a541938bb088170c4c32b869510e6002403685c30816056c1938b390c4e36ac1bb82811492299c43e8077108e2adc01081888817170c32b800d107220f40c4807707c62214524828118e50c4e0048cdb00122e845af8695109a0c4c74e8b8d27c62ac45a2840b177602e45df440b971a)) (q (ReplayFast.packedGroup 6 0x8c4208bd10c9a272c2e18bf50862168a081c009106e483401181030bde4afc1008bc0841b008c0048bd118120ea409589511482264c6e2920d0712104c3d5875d013e2f0406885ef257e08068f8863b223214fc39384c281a3104c6c18e912a95027e0118009241a08c45a983890bba1f7c6858b6d27160d1c53d8fea800f008c0048029181621045e8883718120ea40958973134248342098c03166e08045ef88bb000e1eac04f8bc10bae19dc79b92630b6e1e8c67681351b4607ec8048ad0813f008c0048c030052302c0038837181248344208bd1075204ac4b989a104022f7c4c98dc11b8a258c6bb8b6d03562d4c1aa820f013e198c0d2812d01a2245204fc00900462f7c605884117a213e40368401041a286c14d87bd10ee027a107c00900da008c8e282d117ea00fc8db8bae841b008c0048c0b10822f4427c8837241a300c547806d135610040a68a1b0f461ef46d1809f84b62eba003c009004620dc604920d10822f441d4812b12e626841008bdf132e253c4ca8a13132637041408dc509ea13ec27c8a8f0206027c5e0884f10a21d9c13d827904fa2aec565892515e6198c00389ab015a243a100cb071bb20d545b681ab16a5027e0048837241a008c604884117a2040c04f8baf035317ac087c73d21b5040e0048837241a01b401185d70cee498c2db8ced090e50e437a8fc8813f0ea40118009151e2f047e58d771ca22db40d58b5306aa0eac57340298712104c011800918062a3c278887300521a5404f883b14e218b4604920d0a4e2f041d492bf14da1bcc7cc943909062cdc2348baf129a019c348814d020612f45248a4705020ff44b99037072209ec3b082791582552c28d88fe8207008c0048c0300da1eac2a587ad0ec62b245fa8391139a54144c98487137a4f04262409f805221cc1c4841300460024601875b17a2212c463809f0256264c4b9892f12c637144de8281148e043c7b788851d8e008c0048c030eb621cc1c4884b03522d4c3d68bf50f6a1eac31e88c717a213d427c8695082601b459b835502062f041008baf129a00fc8618e4f1592121c4e695050e1e15045f581ff0db2091a100d07f0e62160c54691828207008c0048b3717ea18f4463841300da13c42eb8af5202a165c0558baf08d200fc08180c70b7216ec33c84871ff23e7c264410386aa3acc081841d034a0e6c10b410f8c7a192c3308bc10bae2bd42dc86cb021e063c7fc41a98012008c3d587ad17ea1ccc540870916da07fc02d834b1d8e2cda095c02300122a3c1c98391025204b406ac27b04f226aa04fc63d0012008c1d190b30f261e6c3cc8cdd27ea36bc43b8633018a2f0459b894d00320c7433089d303fa4c8c5b64029804600246018a8f17be03545a9812b17a20e7427d84f50ca236445248a47149e37044b9897511f23d7c19883a51202080413d827d1356001c0d4802904c2027a100c02300122a3c27a88fd09f60e64096820f159626ac5648bf505aa0834399806b16d904ae011800901aa2d4c2098d8317be20ec0958c09075208021cec0230012300c06a84131b062f7c43983890eb62a3c5e8884b09f213ec27a86511b2221345238a4f12e625d45078f5f06620e942ae805912f625140f382cb058e09ec1ce87670dae2462198c02300122a3c681412b8012008c41d849918124834a6b910d166e0d1c58340d58012104c6c1802317be21cc06a8bd11076302490688d907521bcca1c912104022c640958b3705da36dc06190a92a4216742ee847b0dc64c34673929506362fd4383870b16da0d1c9fb42019342267c4b98c9307221d8c43f412b801220ec90686f32872008c60483a9046a104c6c18bdf10e613c458c8a33166e2db46db87df06624c345fa40d58012104c6c1802317be2a3c27c84fb09ea19446c88a47149e25cc4ba88f91ebe04ac59b80d504c2080413c83a50721080647e8909159209ec16a82010739098600484131b06008c5ef81a9084a108c1a383a31fe103563288d91148e25d47af8973149e13d427d84f90046002454782ef05e226ac0d4812d0052182c06a861d23662f02095c00900462f7c3288d91148e25d47af8a4f11f225cc27a84fb0826360c5478ec10362431417889ab11fa04b40148399019209f44704009804600242f8812b001a20e441d883d106e01dc4ed8ad3297600748b5806917ba53b45458b5117f62e6476881b11b220d5476083d5142a292452782ef05e226ac6e2911d005240945df80c7198e2daa00ec5f1106e2b4c006801d0c7a54b413084dd0b2d0986461863d0327498c0c9412b8012017c62a812a803b3fcc52980c306fa238c00e91568257002402f94bb0be220b463a8833068e0df48478377025630ac22e84870b7616dc2768e8d11120674a4c868f21de184c68c412b8012017c2f8883306ee0df463a812b02f647d2095ce9d208220448f78c57226a109c4ed40d78702271a004c0d713b620dc00493e3288a47d2004c0d713b620dc004826102563a745df83ad916a51d2095c26106ca04ac2fa85c101ae276c41b81131082002403683ad004222d475a87ed0e763f1c5ac8629276e153464281ff18d6257461d8a448a9b20445548b93179222a40d888f2875b035c4ed811300120eb428cc57d17b9138e595864d16590eb65a894ed01ae276c41b8c0500da035c4ed883f0312) (ReplayFast.packedGroup 6 0x8ce322858f1f52413210bc3c111920f0c438879919ba0314359859d285a07f2107c0230012054c6708007173608341e08837181620f45c28c03119201b45fa820f10e21e6466e807d018a2d4ca05817916d9083e46486451c3a218c03e83050eaa4fea106c153004600246018007173623240d74179a47a55720a9c02300122ebc04e80071736300c3ad8a8f09e2483404f8bf50fce2d4c0a9806300ca1e542418e7b256646b40bc81df03e64ecc59b82a116da0d7cac38949190603bc4258ead0952072445e91c1001d054e004920d0046001c5cd8217004600240038b9b228e437c59b8c03241a027c3f38b5317ea2ebc04e875b151e2db415081df0d66031437687a300ce4ecc3758305189a11ec161807905120a0c42591110b6e3ffc878409f80124834584872700fa451ca1c90df00ce031435990a7047902760118009000e2e6c601875b178202745c2809f02a608341078bf516121c9c03e91472872437c033912f0049083e004802317821f9c107914721be009410bc35f1d0e09b2107c02300121bbc3f38b53175e2f0403684f100c61e5424192b302f24ecc915861517a2212c586895f03fe01d45b6420d804600240038b9b013a2e1404f8153175e2f04601806d107620dc0348c0b006a2fd410085c1129a48ac0e28d370c7a3ef201ac79311922c243938cb11a6e00d2100c493134d06be1e082ae82a700240118bc11806483441d8837119201a41e08c0b21be19844a6815300fa19143cc887082a7008c004920d0782437c59b883718162f045a984f71b7218f48598b6d07861e64853923103fa295204fc00900462f040038b9b180613c404f920d107620dc03481550782302c03e90df0cc22d4c27b887702071e6c859409f8046002404e8b851782001c5cd8c03151e342439e848111ce148ca1e8c0921b61e8c8a5887700fa1704743933f166e3a4430a820d16a60d1c5e88b6d09f213ec0698dab13aa27744b989751316182c1c58238813b00240118bc1000e2e6c601875b107a210c424920d18162f446fe8949075e38cc59b8b6d01a6009439e848111ce06a437487a323f229e40f980c50f1637742ce87ad079a059c5fa8e5707410096011800916a62db459b920d175e407c5fa8b090e4e08f437686b2800f008c0048c0300da104c0038b85107a210c424920d0a4e302c5e88025178202745d7809f0e4e26d45fa409f804600242098bc1013a2ebc4248bd11086302c330883d241a13c4a1c809f21ca4afc5368b37129a120c23d89d300ce42646548b6d018a4c8c18e834716a607cc01f813b015205d406381a322fd027e209800900462f0404e884917a2210c605883d0a4e483460488d91d2248ac04f823116a6054c5b6836323e250d43ca84da813f0024915802317be50e45d78bc108262cdc2ff81b11e8a0afc4798b6d09062fd40d5833b04750276004883d241a212439e848111ce50f40d490db0dd21e8c84c820d0be607e406292b4804b002441e920d025600240118843181621245e88413004a2f7c328883d18123a4427a84fb0a4e483408187df013a027c44682d2820700240118843181621245e88bdf0ca220f46048e910826149c9068a8f16da4ba48678a49149a293c6e28de511f2027c11880c30bba46b48f890a916a614d41a389c1224e0eac3ac81f30f0d027e5ef8b371572372a04ec02300122ebc5ef865103561f7c5a98b3715720d540d8803f0d4227cc4f889ef125e25d4649810d0c162bbc04e8151123602ba012c009107a48342eb92630f4633b4959800300ca07ec1db87590dd640fc10a859508f61ddc03c81c715da1fcc2bd86d0800f008c0048c03000e0f341e983cf07a20f545b68c0b106e483404f88bb035200945e080d19e6e175c26387cf0eee003a012c5a10012008c00383d5181620dc90683cf16da2ebc01285c1129a025e1b191f0804b008c004800707aa302c4208bd109f20f4c1e88909139a13d460183cf013e1a542b988bb09f620dc6048811158226bc01283cd00da034432588950f561f1c5fa8097055903460118009000e0f54605884117a213e41e983d11212273427a8c03079e027c34a857309f620dc6048811158226bc012840114362db490681ab16a60e24209806d01a237144de82811b823bdc5288b370f7a040a068c0230012300c00383d5181620dc1e78b6d241a06ac5a983d307a221045e884f9158230241d484f5151e264c4f18a1101a206bc312860511fe09e41cb41af80460024605884117a213e42008a1b09f62a3c0368abb0c161d9c09787bd157e2c32068c9930752008c0048a8f0efe1d8442a8a17072d027e011800910822f4427c890d124e20dc9068c0916da104c5478bdf1b063a4404f85a10c9a08345d7922b0402275414083fd13e603443bf81ae841b008c0048bd117be19349068c090e7a120447390db0dd21e8c2e085f303e6031459b82330b39027e011800916da06ac5a98bc10fbe027c095c73d2af5027e004802317be2cdc0d88e910826360c1d48bd1175e2ae401f8029125a24bc1fe897313e6034435087610c0e0e5a014c1b106aa45148b6810c800f0e2420980230012300c0148c0b108220dc5e88c09241a0ea4095899312a237141408dc11482001c1188b53041a040c5ef80d10eea368c5d7820117821f7c04f87c7271508060048837241a))) (q (q (ReplayFast.packedGroup 6 0x2d5c5b8820b22bd0afe254850a85432e2c4508bb2853b02ac97e42918c8e3372144c36d01be0d02137c81514f2030c2e0859b04de171460a8481050f203c5eb426f902a29e460a85c10186166c240826e808301041bc8f3b1a9909d6493890c84e712942bc84ec84df203c5dc426ba7863762119d2370af61604742800e842f176c9464211907e0622085d0890fc6346204fc3851a51014e0298bc9179e0034936406986ee37343a1945d008a4dbcabc942480a7014c0348b8f119e2f3a034c05300d2276c45a8bce80db07fc3d58fea80d31b04029806900da21cc209805311b602e45958bcb0826014c036887311b61cec5e381b127c62d1c1aa8bd3013e2d841398cbb176a176c9f18b4704160d540858dc51b8238441978077018e211c2dd8bcd090e1bf2085d3e3168e0d540368bd300a6225c4d18a49162231ec1198076813f2f2c5a38873102a0d9463a8ce927ce427c2e089f5176a3a4c063803f0926042c499892a811307e43a1837b04d609bc16c900320ae35fca114069919a2f3a029c81500d2085c5e582111656027c044805317a62f3c39d882f06f62d1c13a8bb51976407c62b8ba284eb2f3c39d895a8467211c5e6421784222cac04f808913b6014c5c78c7f190e2ed47a285ed178d0846775898e813f2d84a3a8bce81132f3c39d808912b62ed2044c053171e2f3c0068bd3013e044c5e3808916564f5c1d68b60813f21cc70a4089979e1cec2fa8dee80db2054034405380ba2f3a01ac08300fe1a2a017cd5711490096684803480473f8c37340098e4e14a2003c02300da0024547800717fa20e441f8847108a30249068c0b170a2f444088217166e00945cd852707aa0ea404489bd00a61b7c04f8f6f148e0ff44b98393072204a4302954b0a3a0a7c017409f97fa21145e8883f1816192c2a486610ca20b7c5e08bdf0466380c2eb87d5175e16dc3c48b5280a7008c004800717fa211c5c2883f181600945cd83d51072149c4228bd1241a13c45fa809f16da014c6c88f6f1d122f7c3258bc10bae300c3bb823324c633b42db87851b4641b40fd94e105660a2c69084a9193d014e0118009000e2ff44238b85107230240128b9b075220fc60583d5108a2f4490684f1148e014c4b987ab0722300c13892e6813f027c0118009000e2ff44238b85107230240128b9b075220fc60583d50a4e085c59b884517a22a3c1a58d771c164c9c8128bc10426031c06582331ede291c527805312e623e42a583930722107c1088ac102520a7427988fe8467192c32885b90bae2f7a044c0230012001c5fe8847170a20e4604802517360ea441f8c0b07aa149c4228bd11326022204fc0230012001c5fe8847170a20e4604802517360ea441f8c0b07aa149c4228bd1130637144b9808994920e4c3038f6e804b008c0048217166e001c5fe884517a2211c5c2883f181620e49068c0900da13c411f8b530466027c5fa827516da0f8c10582391306261c6e2897312ea30e45248dc90df21eac2438c030f0a368c0128773178209c42eb85b70722192c42c8853011109d604f8233004600240038bfd1072483411f84f106be3a1c7fa826d090618ec4fe409f8466008c004800717fa20e4906823f09e246dc04f827506be3a1c6b88ff504da0194241863b19da1bac2ce8fd3062a1b0c3628c1c84eb008c004800717fa20fc41c920d046646dc04f9251042e1b7c11f8845108e39142eb926319da35c47fa806503f653841de839f2ada0a1c2ca8a5904c341dc8784233804600240038bfd1072483411f8b53042e2cdc4228bd1108e2e1441f8c0b17be4874328823316da0f8c56a8a491b8a0a04a988bc1069e08e41958bf5018e25ac04f8c02847f4e5c241807c84730d3c61a42338012008c0038bfd107e302c4228bd117be194441c921d042e211c5c2920d09e20d7c7438d711fea09b403284831fb61bac0f9802b067a0d041e683f5052222040e4906d0ee623543d59187183a2fd41d1805280572bc43b987010055085e0118009000e2ff44228bd1107e302c41c920d00da08c45a982170f0a368c5d782330e4e2fd411c90df047e0dd41de90e523e2254c5ef921d0b8217743288bc1261a2c344af83cd03fe3d1a11cc0230012085c0038bfd10724834119872717ea1e141188b530186211c5c2883f181613c45cd852707aa08e42f792bf22ae208431d91f122320c741a38b6d0566082c3b987ab1a9508e60118009000e2ff44238b85107e302c5cd83d51072149c10b920d04661c9c5fa87851b4608c45a9884517a22f7c9868d910fbe5302119c0090046001c5fe8839241a085c3c28da30462030c41f8d712872018c8ab914b11b208ea10bc0230012300a0c0c97513a905760c089aa82a73d7c7b88440813b32c413a40078012008c601809d02a604ac0118009180602740a9820f17ea17640038b9b00da13c4906883d106e23240aa83c1237a05745c28c0b00fa08344388b5319c238740bc830516da0d7c922420f9e32380c4b587310f9216d20aec79b10c624da0a9c09d004600240038b9b1806054c1e0815d041b4fd4859415d804600240038b9b041a054c1e090df1806232404e84f1041e057410b86451c3a218c18293fb248a0d7c119823d209a164435981ef047108f675586ff24b108e62338239276210a48d4906f0e1d08e62248e1712b1) (ReplayFast.packedGroup 6 0xd541fe8bf700762fb438b945f181a195c2d086a10c3a10a45d89345007e24cc49589b9021a0a747ae4429a1ae3012213cac911f90ff660283fd2b2e2dba200c40113a10ff6602872f064231e460292a90e5e013412a817b0bb6189a00dc36b0086006c45b85db198e03bc96883fd0b6e109c1f995a123161f4c82944278bb603bc1fe85b72a4e0dac674897d0fb6542400780ed1ce211dc910914700ce0adc88d43fda3123c3c7ec43998b6e16ec0ce83988037310c00d4371908e21240c4878b00a50dbeac88eb2820b17c471f404d809a027c3a48c04809b0ff45fb825506de0414752889706e217d401d8c0d26f2030c9ec8a4503de075c24d8c6b1fb22f0c02680c7079a448c52482810b5a4d1497184ff088d0ff60828ea104ed0dbe08285f524f23012082cc651e2a03e201dc105084e0ff45e1805f176209546068be123da49fc2e1842b0c4e00ec5fb93450852211c5ff92672b02500c1b78a4916aa1c747d3442980be0ff401d8bf7268a0954213842b0c4e2f0c5d88be10b8649fc75f8c0d25762614063817d06ca4f9c84f403b8852109c215945f04aa0ff45e1805f17622f842e1927f23da2e74606884900ee3dbc5268de50d4200ec6024429884e10aca2f83fd1786017c5d88be10b86095493f91ed181a014c21888f30d4210a45fb443184aa014c213842b28be0ff43138b391786017c5d88be10b863afc5ce8c0d02fa1e0c1b293e700762d5484f8355007e031c8bf442b9d7e10ac13b8b6e885709542138b9d181a0f6412a842724fe3afc5f083fd1786017c5d88c0d131e236c05c857517ed10a64f989ef0502324c727954120b5109e6028ebf18f10ff6602873b27fa301439d89b3180a1cec1fe8c050e7640aa1fec5db02f50e162ed926306ca33b4641847b229d08964ad86ad0cea19e4085800f292e089436e43838f46368a12ac2550be20e0c6f78c0487073c5412a430b83ae08b212ac11317c221045d88c05116a0954a918bc30b860e145aa830b0e221cbc5fb92dd161a27740ff820b126a2dbc680807518d62e74063838b0bea2ce2185c38516aa044c5f08bb104aa2f0c2e1884100a6548c60288b5105e0d1c1c18e9906162ce4a2f803f07fa2fdc96e93450e3a27544ec89dd12ea324449a80071eba04343fe860887fb0c2c45a81130f8e32fc70780e5073b12ac7404383980a22d441685f504aa2f0c5b78c05116a20bc1a3838502262f845d885c31082014c59c84912a62034c1c189dd0f8e207c3844385908601dc42082551786044ca918c05116a1d246519575105e2e745b7838523490e0e12a8c05116a2fdc41794a307062c3c5b7438b807e451212acc05116a256c602874916aa0e2c12a8bf7108601dc5ce88b51762347c5b794cd180a1cec45a8dd708750e6607893bb278d095645a81130e5e1f1ca5f8c8d0e12384ca0d825501c90e2e1468c04865f012c28c805d0732276c420832e86771ca44248142866313942cf404b80963a4c0298331116a0cec5df404b8662213442088db07160e7c0258331109a210446d8749013e08d41c5858720a1012e4248077071641444208aab13b60f54198884d11b6012c1ce8349073e47ac9bc820b1c22352c6e289a3108a1eb4989438b87fa21141c543fd87fa0e74555884113b6212403b83d50096192c213814323d609dc3d68c7b1492370440891d906ca28ac9f3936d213e4bc438e8a8720fa51447c791c514e62edc04c865d0919109e4208331109a565c46d43fd8662213442088db0e9221044ed881127b647621cfc72f0e9e009e013802086630cc41c5883f108a3a4a1ccc81123b10cc61cc83311556012c32583fd073a109c82884291d26210c03b8407105e20b42158431004e0e7a218c0770752287c1769135283510ae8288aab1d260e7440a804b0f561f1c1cf820b1c22261c61c88110dee207474d4429884e41441fe839d07320cc4555804b1082276c1ec882f105a009c8f58c7b1492370476685f10e3a4db2013c0b9004d109e1988eb4883b24243b843fd9bda0e621d5ceb529710e7e5ec836d17750e765a4836d16890e6e003949087332f741b68bbe87172f6c5de836d8cae19344ed884100a50cc61b6857d0716276c1b6865706610e2e1b6884d1082014c3268cb9071509d601f90c504ea00a21c5c57d06db2f7439d8e22865f204474d404b909a0cbc0258aab1f9e49fc4548843176e0db439d8fc686db22a4325836d296222a4426927f1082225c6d0898f1d6a2d24a098955203e2c741c4c05f1f8d0db6426927f1f9e225c3e3872f297e225465f8347105a1c2424385c103fe0ccc4aa94cf1312251c2d4898f01a6504a025c32f112e333c197804b13b6226c5db866b0cd221d443c884d24823a4c44b87110e5e1d1c3a4873b17b22e9457b94df1a4e124c5048a0b165a154c4c585cb15c608243c088450855012e1978cd100960cbc5df8331909a32e2025c3310c96012c8be832f1082014c19dc64d17b9012e197889706622104029864d17b2012c58e8f1d0c55012e42084130926012c828941d06d60c2c2e0833d067e1c444e4404b80a61934426804b1692407c27186c11f8d0cc6197884100a6193444b884d07ee41447e38d7901ae41ec02e8ccf09c62d245d28729203e2fca197c80d0c290b7e4078ba685b32e94a6f8bd885ab302c5d98bf91676)) (q (ReplayFast.packedGroup 6 0x17bc04b43e98baa33ea0acc05317a215245c7834d11420fac5d18695179e05b45e9883d1d8e2cac1f485d5144a208c40787110b8a2f240ac86e68c070c7418c81f9262917160298bd10e3e15bc5e481f9168d0fae0298bd1101a0faa1fdc3fb122d169e41b85788b3f3654061929506c6085415e833d23e237da1f5c05317a2203c7da83eb1791161e4698e59013915f62c1873d10010cd64698335196219042c087990d9a110c403433591a615f419a8cdd0ff2392a19ac58111a63e5404e87ff066915f6469847f10e2467c66e43ef87de469a2bcc80d17a515ce0b68bd28a9305b42a443f991a615ec2c0800f228e4e3c1fc82ff263d15be0298bd10e4a1c6c3908ba3179600dc5e4455b860e0dcc2274555827603da2a4cbd30a922f242a5c053101e2f422a4c839179a445c2a481fb0c8624ec3c98bce8a9320f45bc83c100a62f4452a831716c20dcc5a38c4117963d845e744dd9c0625ac7fb867921dd0fa66178c9300a62f441f484dc89ff203c5e444e9908e2522250c35f23161134968818f26b911d6675891688e307142f78c4f228e437a046c05317a20d5c1ac8b47011a2caa1f8c0471b79010617d85f300824dca0b6c053101a2f4201bc0370902309207bc517074100de39584810dd207cc238816d0e5655ec8db90db0be217cc24088e70f4603142ce803706320e1c27f8167267e1e143c994e70a2e11d4054884b01ee0fc4a6e44718e56239c0b687a308e213a43e389292a0a416400780c5094255ca238c72b11ce05b43c287a30f261204a73847109d2031499f859d1096059c28b94dd06660ffc8378fea8a2f525c14944e98e5612040f986e882db1cac24094e711ce05b46698e1d0a2d05b639590db0be6010c27485f1236e1204a7386e911ce07cc2a4883f1ae21db446a80c50b3a00dc0b68167063202a4384833723524534229838689d346dc240872b11ce13a4a7185552829152639584810dd207cca7388e7221e50ec2ce948129c601e2294d3e700f25102238c72b1bea1204a73872b11ce088411390db0be6010ca2080c500f211c4033452386e6443228eca010b261baa28dc80f16c913f648184fd0a922dc45488b6f0a3a146c44d8d6b16c5147628e85230a52017c5ae8b210a962d7c2e58b6709262cf438e803f16d61cec9988c7916c641445ad9387036224cc4f7892b13721a8490787fd1eb9152e4d485290a3a017c0c28fcd018e042c2ca8ce9068e176c416889706ee152c88a95128a972d6c30e851d0a46152402f8b5d16e22c84872912116c6550c0d885d1099e3d34350418599d2176c0c245498a92017c5ae454995222dbc0898b6310822d84310852916ce2dac39d88b512b62d7c828911f13aa15064ba853f800e1822294cb6b001a0e7c5b745238a461d3c5b54523a9762a4428e804516d61d241bd942520811476632851d1e6203e228ecd5518c9146e5ad8955003a044c44e8b708a1746d42cc409f8e92027a27fc7c71fd646a4115803522f913de241815685e7082c38e8239069e00fc4c1898712e628e461c8393072209248e2812d04f20bca279c7931ec21c9c0fd94a489db3b1c6c144e58e4e3bd43e390a087af454ca53800e86034d6ca87421384260f5c19440938af616044699367228e25b40c881c301260c02271c35b1df513765958b7906a655941f190250cd9136e2b786990aba1082264cbe5205e2fca262c0070ec9130e32689e6894b32f444c4499945e37945128c9314e912461af85810af6462ca17447fa4b2190a22ec30726c911260e2863d0bde313c1e191430b31111e2e594ec88774ccc08989db268e48941ec8afb16d644ec45b4431a03e2f920ddc06508fd048e00786752495038e0dd80e3024510ae021908f21ed10a68d1868687fb0064259429d86aa2d4212ac78b177d05ee97989da82832e4493f8f6e82131ea429788d6803b02c403b801d0076230c41d800d175a386c08989db0c7a17b465588311a022efc1bd8966816320f401d404d86562604084401d803a00ea009c01311b63c1a01dc03b0282301402685f1092a1d1c0bd403b828230140268bb1053a176c146817b0e922ec414e8c05051a2d540a08b6f07fa2fdc105804d16720d3c5d8829d0216176c01d8255181a2e740588d2b0c76261c5b48c390fdd0a760a08b6f07fa2fdc0268b3917860a7480f8b54853b0504602804d04aa38e43a4817b0bda189a0a0cc05028233fc5f04141980a013459c81410b82174486b8bb082831a541fe8bf704aa3014026803b0282225c93f90a324f2528c24a836b0bb61c449a291ed053a276461c86f903fe270c6358e37278d0a762d18bc282830a745e181410bb610a20a0c29d1786176c34a8255180a49e48b38b55173a013459c8bb1007e10ac3258141227a31240639145126230e424383fd17ee00ec5f68b550e2e095442293428857013459c8c05053a2f0c2ed9279173a1a5412a916716aa0d54a2f83fd17ee30342188e41110210ac5ff4431949229344978de51c8e309a215cc050bb649e412a842b18190a761fe8bf7053a17c412a8c0d0b424d1421d81ff086110ee6358fd9079a1aea218c3fd17ee00ec5f6829d0be22ec438a8255181a195c586429d84aa30341fe8bf7180a49e414e89ef1926500c13f8bff0857211c95d429d809a2ce46029279173a1a5412a916716aa) (ReplayFast.packedGroup 6 0x15e44ea911e81632054058821e81cf20dc01d40b181620c8c423814f00be104c1dc84fd07b20d2c5248323108e053c3608dc100ae0294022945b085606249f7854d154e1afc19786310b86039a215c3b9108e0c8c0a78057082613f4360804528b6029499886311092104c1dc84fd07b20d2c5248dc100ae0c8c423814f266251a436080a5002210ac303c81b177510ae6e0805726620ee442394690d820a0443980a509fa181c88f93b9085518c661f8ba48c0f3704140871d0b4e51a22a6c8490bda37046e283b909fa0f640528057108e1b04a3886bd16162dfc6c7432388260ee427e83d906460d2a215c41300ae0ee405284fd0d820894215945b00be1afc5538f45153e0ab4598434b90e6015c1dc80a5108e4d1c43f946524064cc41974323877213f41ec887300ae02944238a491b8a0c8c07d834b0c624e845dd93b907350c8e1dc84fd07b221cc02b884706460e6c90187ad0d822cc2191cbe70d822cca112c0c5242905ce40b8b4481cf0a0498440a580ae211c1dc80a502e6089400688430076276c30383230a9a039c73a4607844a003401d884313b62274052832317261536112840f801a204401d4323851a089605880a523dd063e8f7801c82e70294a9c8a3d23e903c64238189007619044ed40a58d82176c0528ca10c3a11ec2cd8aa100ae211c1dc883d1086485442489db002203c4878864b1ce21a3c6b5882928ca058e2a08a4681e3029423d85db1542166c0c28849107a328400c884700fe0c8c0788c491a5a06640b140f180fe0204424805f1542485441e859b108e0ee4572818f033a03c40b1c6491382021414986eb062a0e82078d0e52206209c8a740a580ae0ee4052805f154a03e405380f101020674259913c814f176c90240a5814a176c02b88470772029c9818f870b8a166c2cc816300c218e40b9863f1086286404182930742549c2074163814e4c0c2a6933700cd029e2ed8057189216ec2b1805f096502962ed805702c6029405385c52411058e0b1884920ea55ac0cc8c4883971b5411540578c26197441e86071ad64aa4414811313b60ee427e8657281e291c4ba853f0c3a015c0e58a491b8a2e6431894ec80af19a430392a90bda044c1dc8057146a211c6508729122e5274112929a8cd3181c41e92a923e9197641e803b0c0e4aa42f686bd23dd195e303811313b64aa41dc8057146a192c33081cb1a662efa0e5c60725522efc30392a90bda0ee402b8a35189244f445b926315ca1ca4676813503960edc41a4607907a00ec423860710860ddc4ed8ea70312477c42480110c832f74315c6510af23ac2303c83d00760ee41cf8bdd0c0e184e42480108c0f20f4421803b077249fc1cf89db0ca2503c302c579148d169e58f953116890dc61978e6b176d015e40a8057043f210c24c4057908e015c10f8011107a00ec84985ed0bb60cbc3a781890e6e368444b85c11ae60ee427e887d148e15e45db8b2d01a60dc22b7c0bb198114e62ed854d0b361214230899c810b14e404245518a7214ac3b9454d8bb64dc21dcc8490771060e01d86291d3a060c5ac43b990860ee2274c5c11f8e18a474e93b70a9a2d621dcc3b901610b7601d800d05b90ee627483b882c7058c0b38d1887730ee42a889db0ade00444238e230ca200444ed884d24ee15e45238dff10f915e64ba85738c4214fa275c5c30ba22ca21dcc847109a15442b783b909d6236ca2b8bf3042f2fec4268217109a276c93b801127de2f743289225149237046c6868909e90ee60d5873b20560ee21c5c5d107150ee639d82770ade0d949f3909f18760ee418c456f8aa200442b787290ae6565c42688db1d6915ce42389db06d63a9c49c818919ae33548ef80c70b8209522b7d59723dd1546408855125522fa42f6872918e9154642685510bda43b43fb8cfd00be4fbc414801113b60d9436088470ade439499e81f322aa426c24190891fbe2efc0ff866123c515be0328cca8aa3204467f8be889ff3b1420cc4191d1113d62438ec5227a2efa26dc077170912664ed8c0a87d713ec27a8c2882db2b5c5a0408d86060b0a043c2a311fe42e2029c52111f900460088b79107a15ca008c05317a215e45c7801106ae0d645a38b2b010e014c5e881f909fd00460b68bd300a62f440468bc70022173c2e98ba316564dcc41284fe85970d8c7f3948f28c100462a8816d17a615e45c7805317a202345e388ab07d60f544398a77101e15bc5e48823104a28945178a310932324c6f288f9097a3dbc6978e931f0246cc5d18b2b0362004421284db05962b022a8c16d17a615e45c7805317a202345e388ab07d60f54439861d101e2f242d3856f104628945178a311926358c47c8d13097a3dbc7498697236610842128b2b074a0e9c1658551123625e430287c48adf014c5e8880f17921ad4388856f1fc22d1a302cf81270a2e8a2e2c5d91ee9169e0468bc700a62f442e7826f1f022e8a237c8e908dd15e62b98bcf1192014c5e8880f035e2f222a5cc330d0d15261af833c89e7031c714415999160ca2046c08d02b20fae5ea80530b4e2f42046c549011a2e3a0accbcf0a962f240ac8b6107d606ac5a343eb979e152c5e4815916c215245c7805317a222841f58ba3046a1c9404b8b2b1b76289464985790a922e3c0298bd1114220f427988392ac22f2c63d8bcc812f))))) (q (q (q (ReplayFast.packedGroup 6 0x3504053820b01622e5a085c0330e7633a41be804900ee00cc006803b0bb644a44ed83d507521cec4ad889719d20d1c00e81851f9a031c0858b1f03622c444d289a3169e24bc0538c75099d042e00680330e76012403b85db2252276c1ea895b112e33a41a3801d06ca13f4053820b280e4c4c058c7ad1a9500ce00693b7001a00cc0588ce3116a276c024803b0216204495e410b93b6011c00e8e3d009201dc01d810b108a044e4088112845f04b41ca411397262f5c5a58b2f23a24932085c04900ee0074711881117262d2c597924f17cd02c63fa800d0076168400e836509fa02944ed80a71bc500ce006803b0b42007444b916b2962338c052836509f900760248113003a21340198897016220a49549331162e315c2f68b9516822e2c418834706fa0d9427e8d41186a52cc4c3810b187218ec86a848716d103c624984188067012403b801d0226276c2f6803325524cc44668b17105a20c41a38cff06fa13f46a080f1029237145248d970c96050c4088fbe8293012403b84fd20c23acc7808c4a806700cc0a485ed297651c445b8bbe829300cc2f694712666012403b811313b617b40199093173252ec5d68011088e04461ea84fe806700cc02480770226276c5cc83d5031e05242f68b5129da2eb40b4803f0b96044427e8c750e523dfc762841900210446a7685cb0226276c2f6804900ee106c06988ef01560132019c18f029200cc008822f177d00ce300818f029204440198bbe8223063c36086010092044c0a4801d109a4e1c5df8111109508be2f68f7f10664f24241862d194223bc02480b70cde21142254033816e17b400e884d022601249318ced00ca55b4019884a82d30a74a764149831e17b435e411182220074426811313b6178445b80b724c633b4032956d006635c4a7084fd0e523f34085896f104e254a019c5e124c633b40fd877706ca31d466a878f22e60e14019828b03ba1b241118ee28223178446680f11a0213f2078c8cd19c62c5c9989101255200744268321022218ec07c8b69090e4edc426804900ee204458d8b59258e2e4a053c321014e03e49c340a7a2d6276c19080f9014d03664228010814f003402494070642042c30e80a7163e10e431486392429029e024807707c6029c5c88b8b1682174438e820b047200fc6a5898713121ee43db8a391bca091c12490bd1861029e006803b0642012403b8dd916921a7c5d291072a023f1c01f898702d23aea052c83f014a029c06c85db01e238241c08b5081e30364078953916a104462ed85992112044408540f181b2044c420801110522e645ee803b0c4200ec5a880f106422a9492140f1809201dcaa58a4111f23764a7640d98bb600348948def0e922c6a053c0a5168a51145df40a582260294325883f01e222e4053820b0bb6312489e895b1e86031c2438711065a03644c381891e9503c641f80a50c96082c11a81130642012403b80a70bb6312489e80c7090e03640c493ef0df6282c4c593a281b3082c11a88b522523d0c3fa88ae814f0cbc66d40a5907e039c08980a5176e176c089884d17ba44a47e340a5809201dc05280f104d6029c38e80d881e3176c11a832101e20524117828d01f22c92117c7531bd22e620a4d12929d903c602480771082004470885791305029e024807701f60d3c13580d9007e029a06cc5db0c322e2a053c5db014e0624894828d2649029e089884d10820c8408589c10bb6082c11a80490dee282c027898b04920cb461a82ed018e0f3462480a70d0e006411782970c320bac3e78b98814b08d40248077064203e4594826b0149033e0d380cf07c204b41968dc5122102965c6884d0625015e01f8f92809301241dc80f10696029402b80d906fa281c69440a581e201241a58b171731015e024834b164a03c42f68057172a02945c681490226276c1dc884709fa2d0410588490022198480f945517161c5c35e8b92869735ac078414981e235ac07888970092015c1dc80a517321bc458b85fb296503c602480570772029427e80f10292225c1a58b8d172a45ac6f6913501f22d045c5901f16490d2e0a480a501e2003401d832f00ae211c1dc84fd1086383463c89db0b821c443a3889b1bfa2edc5ec9359165a2acc5d2414981e20524006803b014a015c423884300ba31e4388874715d1052605280f1001a00ec197804900ae211c1dc84fd171a2e541a588410292276c9bc8b8b24ea2c9452482811ec50d2e0248b9100ae2e540528b8d01e2003401d832f00220d2c10f8b8a887715e44ea434b801a00ec0248b9100ae2e544238b97226a276c191c7ad0c5503c60248b99107a210c1918e3b069607e4078924900210d2e1bb834b10660ee402b80a500760cbc42388430e224ca21a5c8430be2212442380a500ae00ec19789db03120ee427e80f916a22c2c9f78afe856307641584323907a210c92040498092104c058884322d502c6089801d113a276a024c049001a00ec40880b080930c8c05886d300ae029442381890696153421d8bbf154601222a6c0b10da6492405283b909fa20545df8bdd29da02dc40c8f45007610ae41b84988697211c0c4832301620ee427e834b0226434c4ed434b80ae02c46d2884703120c8c1dc80a509fa2f745df851916a253b49948dc90b8e034c420801126ae2822191c05717e6015c81780b0843f) (q (ReplayFast.packedGroup 6 0xd94058883b0172009c00693ef003a012403b8ce3173220dc4ed916b0d122fec1ea8bf309ea514205cc05f004e132408580b90021042e0588027003a0124420883b13b645aca5d803b25c6053c1a3836509fa3504085940726261eb41cd40b9817252ec2f88d0118ea225c3888747297a04ca0c2d1ef007504ce058818906ca1804013809f003a01244ed865125f629246e086f70dea07fc2438c6b1fb24f2c0cd868f227a03cc13540b9a976180409980b916a104ce30081330173003489a80b8826713f401380b1030a04cc8fa4185804e0124505898b274904ce426800d03120b746e44111a98a2e4a085c01d009200ec0749135297103e627e809f009201dc6e2828118ba169ca988e11164903a600e832f22d603e2058c0e900be02c407494bb107e20e442280b9817200ea074c839003a03a441f916a81d320fc00e81330216012403b802713b603a41bd92331bda2e645df85c102220362074c02713b600ec00e832f009201dc058809f01f2061426688451a024bec00885c101d104ce08580b1004e176c6718d0106f600cc5cc884502660042085c03b0162009c00e8897107e236c0a481e3021600ca0f1c03b112e20fc013801d11b602c402281850366052491985c10305061601d801d065e009c4ed804900ee02c404f84cd01f2211400881131b2205b45c68b2517161c742e38ca4822700ec04f8011004e276c0248077003a0cbc266814901d21704419873b022503a652788f9149a379452482810c4203a488f8237164e2c645c540f993b601246a0938701f105264ed8049004e00741a3837b06ca00cc6a0832f01f351bc0a440b1907e1b040588e1b01f10506800886d265503e61be801d0bea48ca058c0f9107202c207cc37d1c3605049ff80f88283009c00e88db2281029e024807704e2266c1c883a3062d009e0538027001a027c0248077016e2e64a768a8b0d6e06c45d685d12a7205a45a8803f1076004441c8bfb106e276c760865105de2bac858892f0c3a484a053c027001a029c5df40d58ece03543b24027814e009c0c28bbe8173276c0248077003a044a013c0b90e52009c8fa40b9a05602e41bd8ce881734ff401380b9108200446748b9902674e1c01d809f0c4213f4414804900ee0ea40038a69009201dc4d189a11b8a25d46ba8ee90c1102e600e88db12b5009e01d874f0e5e565c01340a7830a02e492480a68173029c42080490242168400e80b90e5220ec46d83aa814f012409085a1003a029c0998185107252e2099c0a70092048400e807706ca565c24b883f1072276c01d88db2192044a053c049014e04860908d731469029e04f80a70b8e0614a7640a78022168413b80a7092e0d94acb8dcf14762914055807908b238dc0ff94ed17d233cc04f8b99036205a45a88a8b175a00fc0868931125628e46488051048e09245828da903c60bbc49240a7813e0db42d0804900ee13f4099874f0516029a099c04904ee027c1b684fd00ee04cc51d814129da0a2ea0f8b98826701242d0801d05160034099428b89fa027c1b6828a84ef004404f836d017209dc27e828b98e61684024807713ba262c930427781720624394809f06da205475a889704ee32b40638da90f160a0424c89f3106e00ec31094ed0d4206c45cc4277912e01241e6888b13b64f2c20c8487291906160a08020814f2c94024807709fa004400e874f08d9027e00e8bdd003a029c006809f030a0e240194185830a0506006803b06ca0e7a04fc01d001a00ec0c2809f01f601245db832f04ee29240a09135174a0d942e5878c8283007402480770282276a13bc01d176e01240c2809f01f637141b28616830b007413b818517b909de00e8bdd003a0a745ec827713b60a2c5db916b1722012403b800d0e7600ec419832f0b823dbc9718a49174a0a04528429d803a00845ee428b803a09dc053828b17ba007400680330bca5082145c01d17ba1cbc6744277803a0a2c13b8ce28517007414594bf17b90a5e3948e371d5d0a2e00e8bb7014e2d2404f8bd9051628ac5d2901f09fa0eb45ee428b803a20dc7e34277916a2f72135ca451876427a085c01d2a72176c91940a786f600740538ce90e922f72053c09f01f6029c085837b020a09ac02281b284d700740858185801a3f1a053c0a7030a22b4a854185803a029c39b809f01f6012401d832f021655d46f785c10f19042e00e8bdc814f00745db809f01f6012403b89db014e00ec19781411492371430b95972609029e00e8a64813f029c00e8b2d013e53b2058c2770bea00740248d3d01864f64023803d21fa0cc2053c01d165a17d41be8d3d1066011c3a394ec80e700cc00e807322d620dc414407386ca00cc9f7801d009201dc5a88b9902d253b45d681b10ba200fc05389db07aa2c541d18d7f03be01cc52492fb268e211476840a780662e64a7681b1175a05a45a88365014e4fbc0588421079a338c7ec8cad03fe031c1c5883f111224c40c484f51e9502c602480770752039a053cbf30067011c00e804900ee003401d80330e76029c5ca94b117b2176c6749129068e276c81584fd280e376471e8b30814f00cc39d85db18ea0074058810b1692012403b80330bb644a44ed83d50e76256c44b8ce9068e13f488380a71e2e352a058c0330bb644a44ed873b12b6225c6748347009200745a0836509fa) (ReplayFast.packedGroup 6 0x4c00680210b42124c03485cb0e3a035a082c01300d2172c010803f09261c7400e8d6b0b42003425d82350dde02dc3a980f300760cbc07489331372132c2348377009201dc87c859d2242106c65284fc81e7007446281ae81d300746b5800d17b902de006801d1ad62f7400980b7003a35ac85b803b06ee33a41978cd110661704667889713b6008438e800d009203a45248ca525e503a600980b7092600741bb8ce91066170466889db00421c7400680d785023e9c9ba8845031102de00e837719d202da039c021046a1bbc0068013097600740c586c10ea500860108069801a53b2010c00d16a200741bb802100e602dc6718069017300348fa40b7801a2efa058c74303ed01ce006801d06ee231402ecce3177d008607d801d1ad60ddc009804900ee16842e5849300ba276c01083cd07c613f47ec833f03fe031c2d48281149202c401d832f002601cc38a8b0c816300746b58327216d01ce4ed86ef001a00746b5924117d2489411f8b5080bb004c2e5801d1ad6168441b803b065e29444ea8841002225d42b9801d1ad620dc5a480d71f8d0086006801d1ad62f74439800d003a35ac009836d139615d4140924111822924937400d803a0ddc010800d00ba4edc00e828d001a017474e8073003a38342e08c790e2235ac006803b051a0cbc1bb8021002612ec6c388cf1bda017405884fd04d6270c0ff8b0c8163004c00e828d1ad6003425d8d87119e37b402e8049064221aa039c01d06ee008400984bb1b0e233c6f68c7900ba0a346b587ed09fa01cc2078b2f08622d2a039c01d002612ec6c3828d1ad631e44678ded0fda13f41bb802100e502961b88b2c804f49144384013803a009c05284950be202c405b8013297635ac1bb8091237a490467480430e2202e40798fd9195a07fc07792cb227a0c7c8f1884501d103cea5d801d237a010c2f88c8f231610bc7f484a30ab24ab43e88ab5152a48c498140e98d1e020c2ac830b156a488205cc01d092a004c5f989db009201dc27e83e3003a12541bb8ce90e2217c40488d6b237a2cd492094bb16a2082c11c89871b8a30e452486f902f6121c18f4013803a310c78388c5002502de00e8495177d02c62f88619003902960138ba1003a0a345d640898bb600741bb8a6a80bf192c328833b0021009e00e802700be35ac5d2405f80be007424a818f17b9009e00e80270112125405b85a10d2a0294008801d0be20dac5118105147650744be889713b6125459a826b0b8e270c0eb81db244235fc032842f067e031c079878b25de06242a88936814b00742f8836b144601240828a3b12fa20cc9bc814304d600d456289c303ae10bc6bf40898a7a022204fc01d06d63a1c7538729052e09b454b92b30452120c8ae94410a5a14a418a8ead09561282044cb59003a009c7978bac804f00740138d27119e2eb400e85e91ef2151a013c01d0112009c2f880910be2007424a84fd0c321a54024807713b6490459a80d3155e0dba013c4fd01122d0c0138b2701a60d3c04f80111b5227744c5832d04162ea400e90431759027e0248077108220ec4ed803b11360dba044c01d1c720e040828bac80e702945dd404b90760042019c541134100be01380e91651009e2e181e2803b009c1be802f27fe0072017c0b7004d0076013801d1a7a17d402381411c41009e0198027005e0224a9c8184805f009c51e8032804f00cc05c8045004e0074017804b001a55142e081b30305012e01780b1004e01cc02489db0066012c85d8a49050202e404f810b00222eb42758bbf219a2fca044c03306f602e4022874327ce0222085c37b265e4922025c09f003a012c74a80f9907600ea039c02f006602e404f801d10820044a228b9900e600ec19786210af227c459a81b10d42171c074c5d1174101ce0588033288a0624013837b013e22b46d088310e2217045df8bf306da0b346ea402f806602e40588027003a225c6f68da1031220a45d694ed0e2200bc5df8519211500f64208010806702e4013809f021600ec0398033007a2104074811301f2181c5ca40f9803a027c01380b9021600ec039803301d213f401e88410022188419780a501f2278c29f4113915252ca074c027017201cc019810b007600f442088b5003a0eb42748d00807b042c01d801d004e02e40398033065e02c404f804900ee276c8b580e9217605242668a49149e370447c9313026631d42e0803d0fea1e9c0b9958109262c9c58c8b42807b009c05880b9021600ec039803313b600748b580e900920cbc85d8a491b82293c47c9313026601dc26687ad02261bdc40881ff15b231ac7ec8e37044a2a5c51493cb007a461487e92530a1e186a099c7110e76485a039c10b007602c404f801d009201dc0c4882900e6276c46d813302d2176c6718d01068e13f46a08d4b1732501c1058dd9163d05a6099801d021601cc46d8027009200ec05880b901d20d9410b8eb5159a050a099c02717e501ce0138bf3021600ec04f88410022188401380b9105204cc1b28b9929da2eb45a88169036200fc2e888f3177e01cc2ed8ce913461d4c49790af2041078e2e38b268267007402484fd014a1684a5c410b906e012408580b10172009c00693ef003a45ac8e6410b813e02c441d8011021622b44ed8651112e02e4013800d27de012403b8245149e23e40398abc8217))) (q (q (ReplayFast.packedGroup 6 0x1ebc34d45438f9a33c21a4cc1701e60d2409042e589360b946d9423d8e6208f2250c227094114f6a0688ea865f05041974447913618aa0d2c1a5088d14e633a90308a53180434945278c02192228cc6011095144e300868e802f180400b40158c0200520a2c6010289144630085128a1f1804288450d8c0214320a3c601028d1416300868880234bb4008413d827a0042281c635002113fe31c8010827304e400844fd8c6e004227ac505002113b6341801089d719cc00844e98ce20042271c66f0021133e3168010899b19fc00844c98a06004225fc019095a3e42252c2ef15d5096e38e825a886b12fc21a41098b2a042211ec06504791286256889080470064011449786da18ba24ace8109690cbe197936088db020c709444b82864efa0d9c1b329690cc61988d5a800300043d244478cc6447221cc349141910c6455858a885f4d44073432591760c9220dc0631a71103eab6858c87d355a407343b986d238621d6d56701cd0eae2309528873f10a48c043998bd6351a1cac73f20390e2639284e2870f0d6c1f44385800224921c0c37b13310df6771923a84e71cc4139437b917612921bbc8bf1d3d0dc61af935c8297232c0a5436fa6ee039a1b6c5cd01490dae3228fd085430a8406b4365897653ba1a5d28901cd0ceea79811e86634ebc26d432fa2e202da193caad014903ae075810a863f064454443138c360042186cda3090217cc55087a285d70224407945285c3201440082ff01d101769c0805c801b003479542dd801a13b216ac00d0c050b360068d82853b0034a754297801a1852146c00d25fd0a2e00682d484ef0034541402d801a00b2135c00d24f908fe00694f8847300344a64237801a1b7a112c00d1ad1085e00694ca842300349c541f7801a4ea20f1c00d25d1075e00690f28383003499c41b3801a303a0c7c00d24a1062e006921c8313003492d4185801a47f20c1c00d207d05ee00691f882e700349154169801a237a04ac00d012905860068526829300347934143801a2ae20a0c00d14f104ce0068ce0825f00341c34121801a2d4a08fc00d17bd044e0068a8e821700345cd4105801a237207cc00d17f903ce0068b6c81d3003446c40e7801a302206bc00d175d02e600685fe816f00345e040b3801a2cda058c00d0ead029e0068bf4814b00345f5409f801a1d42048c00d0ea902260068c128083003453c8041245501de006913716da54545cd4073801a2104008861518123a443044069801a483202fc00d1805017605980a8809322ec366403b97c2517c60f402f8356482a010c7c7150100760068a8f170a2ff4097812907d5006e006900d1735004e0068bc11f9636aa006c81500be003441f8498801b01a427e801d00be20e401d80490042048400d805d001a35ac009807710e60f8c920888114920a04052807300d213f4006801d00be20e46b5887324820174024807707c622045248281005e32cc0084073801a006c5df4069803a017c41c80210092048400d84971ad6004c25d809f0171017e010805f2a16017c034800d23ea01240108121001a00746b5837720c60c3202fc0e9001a06240178011003a225c46288b900be00ea034c0e9001a06240178011004200741bb80f30e52432401d8cd1112e017e31589da805f003400e8d6b17ba2114006801b177e2104a7680490042048400984bb005e007441d8d6b2482276c02e8377031221f4524828100be02c4394809f27ce3e44a2584fc80bf00349244021804200345f9401b804200345f9801d0bb618644ed837719c6225c0488ce900ba003400984bb009201dc0908cd72126006c27e853907320f8c56a80c50dfe12b43818a4700f225cc05381dd03de019c042805f109615447c6877280bf176c00984bb003a0ddc66b8049024218640069093003614e40628399095a01e4674870313b601dc27e83e300ba338c44b8ad5148e25cc05381dd03de019c042912127990176006801d06ee012403b864b01d201742ed8ce319d244f462486190122225c4ed865100be00449bc8143212612b4381801b108a4f1c27e81890f420f8c6168161148e42244b99121014e35b202ec01d1ad60cbc073801d1ad60cbc07c8e928043003400e8d6b002612ec3778021046a02dc3a9805d00d2017c5ee406980d2003400e8d6b00262f742e8800d002612ec01082350dde02dc3a9804900ba03cc00e8d6b10e649041bb80730bb6408406280d70f56062404489ef1926220497983cd04da3f64032848315e215448444089801a004c25d8021046a1bbc05b875301ae06240e0805d0f6e1ee43d580f3007601cc0448011003a35ac5ee862115160124439924106ee176c81080c500d23b5c22086a1217a068c48488fd0536019c24190890dd6154418a811f0a860b8488d40d7801a004c25d8021046a1bbc05b875301e600ec0398089002200746b58bdd00ba21cc920862a80e700340398bbe80bb01cc006801d06ee205424c88b900b901ce00680130976008411a86ef016e1d4c079803b00d21c7400e8d6b102a16842e5832f00e6126480f8a5109fa276403a8c3903fe084437b4073803a35ac2d0800d002612ec01082350dde02dc3a980f300760cbc24980690b9600fc039871d06ee01244399241126626e42658469020a035c52493f3244a4bcc1e681c1067e1bac0f98c3a81af) (ReplayFast.packedGroup 6 0x1c9c3e580ed00fe02a42c9851902b216e209bc02500be05240aa80a510e61dd4191803716121c9c77a83b10552122464683ef1daa072c09b84af027e1f2a09bcef50e4e07c40ec94a100ce04dc1d044af9f220b8409fc07f027e0ac41d042e1a0de0b848bc41cb8e4e072c1ca8deb0aa912267198023806e2c2439382a900461c9c3728ef5006e122493590111f21122604187c91fca1c22011c3b11dea1c9c1f686d500460ac41d0813f027641bca5780672a0a155c0374323804a03e4191861288f3082c9d54323814e05ec0738323023d0aa623d86e4804b20f40a48155014a0aa40124423816e1c4410042a981f20aa426d884d02aa029408f81130eea108c025829f853e291c52e4423912e122214fc651000e1eb44ba8a0f0a7e3d7c3b58525053e0162154c155104a0292012c0a7004a017a0e5c72d289905260aa80a501f2047c08582cd0846039c15480b30396029c0a48a49148e0a044ba8133009611e430e853e88f311e47a080d688f3447c8d980b68597149402c42ab8ca214fa0e5c2a90166108c0738155014a055e01b8231018613dc42d8157104a28047bd82cb03e61b840e58eae8553108c07382cd02aa0294439811f01f21dd407d883d104a122426d82ab020a0aa40538037036a3d84584872703e63f9c37292b31b0211ec65480b9025e15bc3e542a9814a118c08583d50362269463d83a7149a0aa46f28f288553044c23c82a900b112261578cf91fcd11e608583d5014a044c2318059162a0a7c7aa442390aa017c0aa80a50eea108c23c80b2829331ec72083d9029111e66d180d710e62134074810b023e08c40bf8121014e003438e8dd3016e1f7c07981e3069236b2211c0f900be055405287750722118c42b842288c703ec085807706aa06ac090442390e62134074817f014e042c08f81b1059a108c4d2417f806e06d40bf44238216047c0d882cd07aa136c21186a113e225d429f86128847042c1ea84db023e1944309439181f6368c0a142a5925e00a20bfcef516121c9c1c8415d8bb212047be94e5154220940bf80650a4d054638e803f06aa06c435089f313e227e44978dc112ea23e4086838b238a182c30482a502a20572201c4f705950e460fd823a80b30164a44437fa01201e20ebc7110e4e075a155c5c11e3e050a11ec483055639ea117d43d08f213d465081c11612119c2d9909e83af3b3405341c984fa00b20acc4ed099a003a0aac6d300be055410b88c90eea03e40eb81c9078221c470e83050c3a20f426d804b026612643bd8779023e044c86f8027068e0d7c07983e302b2058c442415987c60c1446487750f5608bc4018983047a05620e4c6d3042e017c0aa81d70eea0f0424c80a7107a136c09988c901f221c470e8645060a0724040807f2ac63334acd8fb90e2216143a5812102f20dc407941c9919221c470e83050c8e029c1c880831cbe1c441bf90df039235ea1bfc83d09b604cc079904f02f2114c227812106fe07221c8c8c910e2387418286470c3a029c41e84db009604cc1c880f302c655721c8d18b237d0556369821702aa012a19bc0f9014e0034551940282ab1b4c10b815503cf20f426d4155823e075c24c810b03ce075c24c811f022603e43bc877b02aa08be4ba86510f661ed43ae83910c4623fc560812d0c2105560aa86d3042e217c507897512e6075c24c810b07aa047c32882cd01f21dec3bc81131106292452788f9000e1dac304827b0c461844482838d12fe0cdc06b937301662c540d883552801055607c81d70da6017c10b8775107a04cc025815510e218742a0822e87231ecc3da875d0c1a04b40948baa845f126408584db03ce047a0aac499021620f426d804b02660b3408f83a310ce3f9c0aa81e7948e36420aac3d50ef61de40898973080623f40f381551105079e3af822f1591055652788f914921dec089877907aa100c482897f141e0e4406b937302aa02cc2788b1503621dac1aa842304f6079a201c9751ebd0e464b983378ef21dec47f839107261d8413d827d025a2b2c560846b0912250a0ebc6d3106e085a0b4c5d90b31053e3428cf106be22f41bd854a817720dc42180bb0b160e7c44380690b1645ec21487751ea2053c79b811d0e4e0e748be822928723b54a5b414f9ea2162c214814f03ae15248cb8345232a1c3c0b486dd03e616cc007828322ca458c18e41d78b1636cc8bd84290eea07fc114800f01de31f42df87030dce077c0eb805e829f162c2148081010612bc731870f0b7e0cdc076846322d214e48a780671d0e05a205dc837107e1dd40a780bb080601a41ce922684df09bc2c6c09704710e763eb839d2a09100e41b840300d1158e45d93f883af075c2b1457596a21c945d644038eea053c8bd8403107e20dc91380ba8ac720341f444038f8e0474a8287271c1e089c3729439001e1184935803909a231f4a5b40bb8eea085c02f87c7023a54143938e0f044e1b94a1c8461073a12c4007943d00ce02ecab9439d8ac6155c8be8574829f20dc41f877507ee1a9c201888b111e10140a7821700be06d4895839c829f1a9c202888f1116100c1fb8837107e1dd40a781b522560e7441b9226873b5414393839c829f053c8ff458b8d4e1f5c21484af2b4216fa2bac1b50e4e50e44f443e987d22ce22b9c55f0a1915462a089f08a9b0f4c09683928a8f)) (q (ReplayFast.packedGroup 6 0x15ec2b3847f1275013600880290eea038c124821308920132109c83711a63b8c1f982ff054a02744388581042608cc2d8833d087e3ef2152c6af10ce114a124c8d30b061cf4a1e880b0b560272026c8d3009602dc02688370c9608e412482e9050b462c29481bd1a0d038e008802906f6039c14287110e4e029c24c864b01f2038c0ff884f1bf1038e01482850e221cf439380a70e7e011c07183f30a91038e07c80d70022234c014877528863b8c24c80b701c6003c2bd84e90ace3ee410090e50b82398411c40e389d608042e0823906d2038a142c0290eea004446982e9050a0a9400782ff0922202a174c57b0ace2002152c0f9014e234c040807f0cfa13ac33c9563093202dc852857d0242035c38e8201077208e2142d0191cce067466142498e221c9c39e80a71d7a035a121c2430492462a121c243001e09262bd919f04d9090e46981bd1a09084e2c088d3067e0d1421e843f0466084c366423385fe0b9c403422f8e4e4062109c581188a201c95587270fc907de01f834f049106de39f81d7024104fe2328f66809b20dc24c87ab001a1c9c7ca402981e6004407c81130eea00a406b8213027e042c02f81ad01ce06dc58487271dea06d415492b3287207cc090834900f2053404c896905aa455c56f80b704724264059891f01a6136c01f80af079e01320dbc0f90eea00440798213027e017c0d680e7021600a406b81b709b60ea400180f3079e029c090834904221c741058983187a25cc94341b7814e042c06b80f3000604841a4871d0416210c05380f30932078c0068c3c835b042c41b863d216620f424c804b09b6069c2cb84831fcd04fe02f8213002204fc2b8813f0eea084c0d6893f0b3504fe3ba8213035a21a401480d701e600442eb85ef016e02cc053901f027d06b61098029002203e43ba84831a6e039c3bf877d035a451c2c9848301ae1acc2f780b30bae02dc2c785930b82120c07981130dc207dc18383050242019c1a7803f029a070c0ba88ff129606dc24c822f203e029a0dbc14d0dc203cc06984130d2a090c80c8177027206dc8bf41f781a617044698e5f1006202c52186b10d8a114c22b81f707de0ba41a3849909b6003cab281971312264418941ad8426120c00888d300521dd40d6823309320a946a18377050a003c37087cf10050a96469830505fe4394033944303861b2a142c8d31a860ddc0fb800f245a114c44a86b9243108ce24182a5014e234c06b80f301f221cc00682430646048438e820b1d9a282c61c898b14961b9c1b8839d00ce0b0c11985950d6508ce4698391037a0714059834f00b6136c1428233001e1fac95586c6873b070c31f839188a61b2c1e68d4e86e3234c18287ff21ca39ec0e186d08647234c22e873f060e4294022959b05ce09a2121c8730906234c3708243060e42941ca959b05d2392a121c6e103be21cc053848308f6234c07980f902421c741058ecd1416013c12188032b360ba422981c32565090e17683050486019c1a38ca8854b11ec3938ef5054a18fc95942a5a03206f403f88d30d961b4477f958f0fe20c1c8ad8fe50e1906b60d68212845f1c9c940421380221dd410b805f21660f040c0c83d09b6012c41b8499216603cc0858181034f17042eb85ef016e556405941818c7a231c2cc80c302b3106c7f3402980221dd42f58029042e017c31e90b30b2e055623e8fe6805300440d4805e8023017c01480f902aa004424c8159014e00f4052811f02261dd441b80e70efe1df43108007109e215c3f381211b46035c38e8073108600cc26d80b3028600fc0c089e312c626f46e090eb238a084c0a981a700b9084e06b8121007e029c38e8413007a192c329821300e203cc4bf820b069e3e4a0c0c84309b6035c09080070826029c01e81130a7e183c325864f0252084c47f80f3159e0bca039c03d023e02dc0398181223d084e9c78543001e4654077822d07fa16fa0d3c771034e24220aec12d083900a60ac80a70022126401e8155014a047c3ba883701ce188401480b7052e047c29f89e30502447c6d180d68053004424c803d02aa029441b80e701f2056405380330052054642184da80bb18247b886a0806746b423d805c8053001c2d0811f0c420b3408581130eea02cc1c8803308c60c840d5812102ba035c0a8803f0ca6193c10983d1121a24244938771005204a449689750c1d084e0d88857142a10843b889a312460a92019c10b016606c4310811301e60f3c03b8dd9134600cc50a8dc50ca6193c3b88213121101762ee91ad215214d429390dd02ce07cc02e41cb86320c740fc812e807300e41a2415982aa029400884990eea02ec02f8149836a1c9c77a811d0f8e1b940f991a9045654141ce949b100a134476a41378e4e554437240259f22522c0778370802321cc0aa80a5023e03e43ba8149004a039c0bd805f026e136c00880a7001a368c0e580d70e221cfc0ac8121016e4634079835f0a323a1c0ecc26d0906140ca72822f1905072e0538da301ae1f9c090871d25663a1c1a381cb06be03ca0e5c3e31b5905660538dd30e3a04fe3f3812080232c2403e8ef503e61c9c1548b0909b605ec439811f002202dc959943900f2451c743914b214e0d1c059959301e5004639382a90dca05643e5813f0a3200420acc0370e4e323476a82a91f220b842b792b2827f) (ReplayFast.packedGroup 6 0x29c25e8a491b822a1c071415b8eea02f4001801100521dd4026806f006202f40ca80e70372084c26d82210932048401e80b7014e042c34a80f9032e035c10a80b3047208a40ad80810af60c9410b86cc84530d5401f871d09262a1c8458a0914163704331865f0aa6013c571827b05920bbc1048940844302dc053810b001a227425e8a491b824fa40908a87032e035a10bc061038d084e05b8195014e210c24c8161001a06a406b84930c26416c5248dc1042e0ab20dcc0b7032a029c0dc84db108612640b0800d0426124c06b85830afa1b3436395630bf245da109c4db016e084c10bc711016e06a415480d70e3a04846f586130cc2416c52688a70b8241cc11c421389b61bd40ddcc391496416c30941b9816e065407c80a702161a540d481ab257e035c09080b30472124c38e8463007e06e401e81bb112a1eac5438dd51412282c331865f0aa6013c28f827b0592530a0ddc6a7063e15ec02441b9821612640b083d528a1065e00185830e7a50e4a354195906e231c4388499001a012c0ca88370932042c463883d09b60f5405381a90372175c0cb91a119422b420dcc0d7016e19844428a490502370486682ad04721c445814195906e1264085883d09b60f5402580a70c96221452482811b8206a406b8195016e0ab486687110b82142c11c41958cea06e205ec775002200a4026806f0062085c05e81158af6020c4638871106e20f47f383c7279604540dd830901224aac1098806822b15ec0418361067a0cfc0ca959b2556094c08a419586c215ec12b824d05d2045694c86cd0d8e045420540bd8eea01bc10b8011118e21c401488370062013405e800f0fca3f9c1e38581100e2004184826304ae32bc0cd833c817b01fc0148011042e20dc0528031014e01bc0268775009606e42948195017a1c5406b41b9918e21c42eb8af50b2e05bc0cb8d210732160c26a9484832f175c4638c2302b106560088217106e12640258031001a01bc05380b70a52198405e80d7257e422c0594139816e416c6e18a8681c706a406b40318452085c393943905f21dd40088029009a08a410b8727061e01fc158822100de038c3e388691612019c09c81b91b3a00c209cc08114861c1409c83ff032a0e8209cc51909d60c4c09c8df3032e0d12018c2a90061038e393830f00fe02045408309100620142c186c30eee038a187d06f1502383c007857b29ee201217cc229042e1dd477a4195832a0d12110c775002200a402682290442085a119c72720de2a04a828e0f153649ac255915884431c9c0d48b0905523bd415e927300ce25a48088eaf0daa55cc1108309001e41bc2bd8804845300a4037804d00221dd441b88c710e207c441e804b045208cc7f383c710ee160420d8b0903fa0adc188859d08ee49ac1718361007206ea171c00f20de3d6a01cc73300fe44cc18488070e020774aa78038856f0c6c20586cd1dfa14a20fec3c7061e0adc3998df7138607f215bce31294908ce76380108453175c1078777001e41bc142822923220b942bb41f1810615ec3e4880710020ae4399830880df004431e82b709320044119857b009a00a43ba821702c201bc053800d03e213a433a833505c501be04187c90e4e46ac402806f061107c615b804d02c2085c24c82330106020401480110eea029c00682f9066a133c87282e306fa07c43f98518866b085c0d4801086470d8ca1a42f982c212642bd8081099e06a41718ee10bae492a171c0d7016e416c3308a490502163452842b7802208cc2bd8083009a00a43ba803d117620dca2187cd042e4fe440388010afa1c9c39f85f700ca0adc29e9009096a14442b44233809a00a4008877504661ab435486ab099e18f431d90e5042e143c0d480d705c60c8c17c87e928850be605b864b0a52058417c43238e4e4f7c77a42f9893203e4053800d2ac639044008a490e223e9a171c64b01f219dc77186790932058417c8285100e202c053800d05c60b9c3888e411492370437a84871d5a16ec36e80ec854b0c2c3754233809a00a40088775099e18f431f863b21ca085c0d482330bae4a7c3bb8249050b1c9c3e54249896607ec80442438d4e27da119c1a902b6025c05b80d7016608e4119849902c2198443e8a490502433405381fb1de908ce353809d0f8e0e540538121092600fc543871d1412154c0fd8f0b0995056e3d580e3001a1264353809c81c721a49359504813b22ec44a404d8022013431e8217005218fc31d826c809b013400880290eea038c04e83f3231610b421b857b216648dc10b85610bfa090a04ec01101c606f40e188d3009a41fc06b80f90eea056c41b809d078621c419a849900961604221906f1ffa202c05385c10bae108a117c201016d056e00880e3037a234c026907f0eea085c117815b0bae16dc3638ca10af612ca0adc2330022038c0de88d30052056c00782ff06be113a0adc2330eea004410b80e3037a08bc02688d31f5600a4041835f243e156c853830b03e6056c1a142338022085c07181c3228e0ef411e40e3809a004401487750b0e085c07188d30d9a15ec8c5858108a60bfc1214213a58a158429d40e380220f048a383bf077a085c31d823c809b00440148775009a085c46980e31dc60fcc17f8d31054a0274438858110164b3c1198091067a177c21f906881c720dc02588d3050a)))) (q (q (q (ReplayFast.packedGroup 6 0x8860f5826282d70cfc6ca80ef001e224c23a80790b2616cc68a41478e2238c41b2406380c626b42ce847701da2a740549293028d02461a3804101b6046c1808091020205ac17a821d84360d6400d421b901e2cba0f3c3d51bb905ae32280b9059211d208dc1010c8a0244020834727b2030c10a81e703d6167423b80df015205ac08d82510511079e08080db09ee006c1ab880f1695045623e87fa81233b1c04880db022a0d645cc411581222cd2080c0db00820d1c7f3821506320c5c062806703ea0c02048c63d068e231c0488fe7063221c40628cdc812318f495f88371072012c4638041068e018c03285810f32106c1cc88710bae08f404882b703e20452048c8c710e220dc0fe811501221f941738f1281232004403825d0121036e02083470216036c16680f101660d5409082b1020220dc02083470216086c06d82cd01e202cc1aa81210562018c1cc81e702aa0c6c31e889704d6012c2c087990836102c2eb85930d9a0adc2af853a83cf18f444b8871106e33741354155859a18f416b84750bae02dc06b80f1016620e405283150b3a14dc41b826b0932012c0fe800d0cc2029c38a908a81e318f49ec82150bde0b5c23a8fe681b70104085821b068e079c06380f127b2085415e80db01f737dc1a040db81e2030c020821527b20af470e83c91fce1d3407d810b0436079c0638321046a07ac1ae859d131a11dc49180990152036c0bb8147009503c60858041068e02cc1aa8121056203c4080cfe701fb019c062831881e30d1c020810b01660d5409082b11c3a03f418c8155077603c207ec063068e010408580b306aa04841588e1d0436079c063917501fa0c5c41c81010732088441e8871106e0cfc1a0810527960874129824d0afe42d2110c0630441040608080b28443337402f4101907a03c641b80f109b503f6020810b01660d5409082b11c3a086c0f380c7068e040407e8593193611d2080c9d700bd03f61dd84db00c60d1c020810b01660d54090821b03ce0ac470e80fd020220dc24c80f107aa0dac05b8399023e0a5c13f8a49148e29341408a0f1bca1a942b5853b09e202dc0639175014e02cc16480791072012c22c80f9002231dc000876881e3042c020821b014a12641ea82210932035c020810b0436079c0638355024245d4053810101e2012a10dc40301660d54090939f03f24fa40628e791fcd079e08580410436079c090835501664f6406182150be60af47f38e1d217d079e1a380410216086c41b8499056238749b98155018a0e64033836b016e05040f3804a82ab0c640aa859c843720dc10d42c98432270a10dc0a50436088605b82210095099627a80788443010406b810b0442030c059804506aa04841588e1d107a0992158c3c727390996085849909b60f540208221018602cc1aa8121018a0d1c132831710724e740cb81eb01f2004403384750bae047c32882b1012a0cf49e58565232209ee006839a812b07fc13d8094856345d41a080a703fe09ee38a8df884cb042c0208221018602cc1aa812109320d1c7f3831504ca165c2eb811f0ca2098c03c827b22ea0d0405381ff0e2a37e441c80f884f7048424c80ef04f60cf46ca81ff012a003c38a8df9057e03e213dc33924f61032131c21904c6224a132c59308ee11d454e821904c70d04132819b05b61032110c34706360c6415e83bb1fce0f2470e8f7b0b321674059847706aa04844d68a9d01da553c0a380a88437126408585a10096079c0b98ec70471079e6ee83d503cd01061a38077044246c4763827b00820b7410d810b01e602dc26d82b1079e20dc24c8ddd0095086e10d8262856301dc0638ec7059a0ac421542c5878e2472131c26300350ac61a3807704f6088476391b10186086c117826301e60a5c4788a4712e6136c18c82ad87463f9c7178645024e167423b831b03d602a213dc3bb1fe1098e1a6851a845f3084085422186923064085421b80ee002c1188348842f332402542138a5614420ddc4db01f200443b2811301aa00741d38392814703140da872d184a120c23d806700f2086c05141b9a71216da0cbd13100f1038e07188d0832b2324216928b082221c4ac5892082b71f64a6340c199da03044b440e391a632c41e283b519ba505c2c0928b12424fc42c340bd8bb23df48d684a71c06010c27385310ab21622040c03717e50046008805e80df01e493186dd050633b2026c5c10bae08ba018c7db28ce0cfa014c70f2b42367c7ad8fa4802300a40088775009a01bc01880bd01c6056c0ae404991760204041857b0f9a01244038801038e1cfc030830882bb46840d485d71fee1ddc65085b71ff212cc2bd86c882b7065408cc4e30cea3b8c33c86770352175c7fb85971942348496f82230a3207cc08c40e38eea0044014804d00de00c405e819501ce03e40538113016e038c32581a901ae124c0ad8499007a22ec421867b2886136c35382c50f9e065c090871d03721d743d781bb0df207fc1a280c70b5a27544ba86090c2218940ae41bb816e28244a385a3257e08e20dcc0d70e3a02dc2498dd50b82167c11c41978e7e0bf4401415b816e029c0d480d70c96065407380f90216003444e8e411492370454380030241038e01880110052013405e80a70216056c44b88bb093200340d5812101c6136c05b81a901ae06ec54340e3816e) (ReplayFast.packedGroup 6 0x74020808715ea175c09980c50eee165c0e3810910ba0354364864b1dc6065c0b18c06832f4fa46508d8100de01e411380b082c72e0c1228a491a7e058a06ac52f081d0056025883d0146085400e80410472069c05c8599015603140cb8cdd002a2f8c59d8bb3173e06c44078bef27d22d5c6a48d65070d005610a8239032e02e42cc80c5038206dc65084831b0201e428887110e4e0054411845b01aa28920dbc239036e292469f81bb9046041c388806b13f506de9698116835b0f545bd8b3f164606c41c341a78146085411c804b107a00740208087032f04cc0c0c823144a324c0808c0682671c4411f817d0ae904065cc8bbf0cc24be206dc52d0a21028e00e8041003604cc06d883d257e011411c810116e22cec5d98bc51712034c6bb8a8513162fe45188d49030a2d5c05181ca820304cc06d92bf0472012c00e804103020abc0e588c710ba031495987110201060609980db257e08e441e8d4100960074020817f216633743cc879b018a18cc18c859d063a1184097824f04be1c2c0838a25192630bc7168e89277231720bfc23f0203208c5128c9302022efa0abd26117050406330940e81b704cc00d801d008205cc06d883d00963504080844513f6208c09bca25192647ec08bccc91d122eda080c0b9023616645b88be316762f145c480ab097103ee4078e7481b704cc0b9801d01b642a406181570462216c18c8d990096045c054812701f62dc45d98bf9178a2d5c38c849318d903ee0808e9701f504ce00e8041236604cc57a85d7041a165c09b823f107a413423084850a5e4d8c878864b25ea058e411880f165e17545d341378bae165c57a80c5041a32846768cd32566120c0fd8183062e103c12c936300de0982099c01d2366006c02080db107a012c0c2811b82860a1c6a08cc90ca229245238a4d044a24bc6e289751bca007c407853f165e2e9c5b2811116fa187c32d8e0b204a1084212855d058e2b0208ac143020e28946498185021b350466493591c59041ea7888228203194407dd465148e25d4003861081b7050c00e8041107a0abc6a081050f26012c82481cb030603140ef92b30e221c9c411828b144a324c6178cc92a0102461ea92d504fd014e0618114803b20e402f801d0c7a047c08580531c3a0f1c10a80b3036203e427e861d106e126432880910976036c05b81410d221a8402e89f313de13ec27c82811926393c52e82d308dd036e0208053003a187431e84fd1c3a0f1c41280a5042a4e74090811f021602cc0d8883709321944048829b107a136c107849907aa19440d880f90022044c053800d14ba28144d29491149a0e9c6f2849c8123047c0a185510d41007600e8ec70122017a064cfe70f3a33e204ac1eb262d0246059801d002203e4029810b008220dc463883d0096126426d83d5010e0e8c7f383c710ca160420d88770b82175c06b80b71d12079c20c8a47149e123c2458a0f11f2000420f876705da36d2043c8c721660abc3cd8cdd0f320314319831d2646351200ec053003a4f64061874d06c608542018f7b057a3f9c05b811501ae05cc05284db023e014c085883709320cdc02581e7018e45d407d401d80be024425d88370932047c08580b30362044c020883d09b6012c09983d5003a02dc0a0827f1492293452781530502379447c85210caa1a9458a808708490076085849909b60f5407c80110226083c2ec80a7001a42ec2cc83fb126e2694a488a47149a02ac0e7829b074e25cc50783eb003a06ec0648906812320dc24c811f021602cc020809107460eec26d8b15133e324c6c8804a8123050c06b80b30122029404a80b7017220dc24c811f066e042c0d88053008220f402584db03ce36442cc80c7149202ac8ba892f19f6048204ac091014a20dc029814301ae126408f810b016606c4020883d09b604cc1ea80db01560254090803f1362043204ac0ab093203e411a8361012a0cf41a08197279615940639191020e37ec85d40db81ae126400893230b3a0c74090846903be1c8c48586da8123050c06b88370932047c08580b30362014c020883d03561e4c26d8121026600fc06d8599012202e206dc0ab018a0434959892b0e4e035664990ba812320dc24c83d50266012c0d581210f26035c08f80b30362004407c8113140216746cc86e108f64acc2b78099029a0a14053800d134a1c747609491054637e410283ea80a720e4215805f01e6042c029883d0096136c0d3926319ba0602029c0f30216047c029861d09fa433c328816280a7047c07c809100220294079810b0226010402980b7052e3d1447b80b31492291c6e2828112ea283c41e804b04ee4dcc26d86590b46035c6958f5f01aa121c832833680a7036c08f80f901e6042c1ec8011022601048d980b3036220f4025813309b62b745248a47149a293c6e28a0f1bca23e419590250842031c1d283a70b7203542e08ac900a5036e08f80f901e6042c1ec88730022044c020864b110229245238a4f1b8a25d450788f9107a012c26d8505236602cc0d89025162a10941d283a71c9226ac3b4838d0c21024641c80f900be03cc0858041106e1e4c24c81ad023e012c82490cf05ee0484524820b1b82029c0db815702fe04dc959812f10c232a2020c83701b6046c18081010c8a01041a3883d01220dac022822108ea08743ce81f90a39)) (q (ReplayFast.packedGroup 6 0x12c3cc8581083617042eb809f144a28c464988f9012a026c02e409f9fce16043cc804b118e041c41181fd03e227ec1b082b68137107c21082ed0346202c40386cd0ace14a4ab1819f033a35ba04ac80f257a0612044cb2916464a0c59d406b87ba0f6c1ea8ac116ee25dc80d80cd026101765cf8e891719005e41b801680b33324143401780163f9c32280c9003a005c02c801700160eec6a08fe70c8a03241d1801d0082012c0a3806b00ba046c00d406b8286208c10d8a25192633245d98431173d01765d9871f17dd01661b58094802f002c1dd8fe70c8a032400e8017002a231c025841b0bae203c0c28bb90cc2125a00bc3c9078e0e6200ac00b1fce191400a8af50bae165c4308108802b002c7f3864501920eec00e8041009608e411f8180801720e441b800b003a005406182150be601642228a5700ba005c30e84fd1c3a07bc2cd847300d602249c0896b030a421c07d4089a3f602f408b406b907a350200bc01526e6002a00ac00b002a016402e808909fa387400b85d90b3611cc18e806b03de03b43e885b90152128c0cc851281130054005816900160054044805900ba0074020804b107a0c642cc859d09a613842398095264647ec04d8099192a02ba04dcd9d1ce61c2c3d5809b024e02345238975000e203c8ec8610811b416c43e8651176d022602c805d020a21c44df859d063a11f4a8f40598c7a17ac2cc40158016007402080c5002e0dac033805900ba022427e8595002a4e74021808d041e02bc5128c93107a02640c2408d8bb202ac04f8f6c802b022427e800b00b20174062801706d6019c00e8041002a0a44107883d10be02340578a25192630bc086932c811b083c0fa874b06060234acd88031cee02d205eca4712ea203c29f865117ad02d62ec80790532127c041807f21de144c2de40158016017400a40ab8bb2129c05e873903710226005805900ba031400b836b00ce176400e8041107a0fec02581ef01564e74044820f015e2894649809923f502be8438823101e0c9a04cc09925722f6a044c7e10112129c6cf40ab818a016400580171efa0dac03385d907f607bc025805d003a07440c1808919ba1d2c181808d03b60a0c13484df09ae20147dd85b6811304146038bdd10e2194415a82eb03fe077202cc0c50016005c1b580670bb218f41fd81ef107a01643bb8a5f001e088c14181dc80b30834020801d0016326431e8c070bb20fec26e8d4101124abc9a38a47141e001c4078be716ca2f9461e876b03fe09c40ee4017802e002c02c805d855e34240824059802e20f40a0801d008221340258007101e006c0c28a7f165e2f5c5f391d917722df495e8691012206c40a9827f074a0174523861f141e23f402c8ac90ec9028e85d811726322aaa04ac80f030a2cbc05a8bb8802f002c00e80410c7a17ac1fd883d0096326400b80a3010e025414e8180814718f400585eb126e040c41e804b180e04045248dc502ad005e407836c801720e441b800b104a387427e863d003a005c0618215058a27ec41e8287014608bc7d682de814735045128c931992061200bc00b1c3a209427e863d0c3a00740208143002e0c849ce89fb104628bc6f282870146130c05540a381460a1a055c83d146223e45178d63144a324c4fd8143050e05b40558bb3173e2cec5c487dd0ca6193c13a40ab944e25d415540a3901e044200bc00b104a387400b806b863a07bc055401780820074005863d09fa20940a1806b002e38742c8883d022a011482684ad00f207bc0c1873303d101ae11f8c07104628946498ecf281d005e005863d0c8e07340a188250c8a387427e861d003a0104282806b015e028c2ca8485003203d423081330812005c0d0906f028e0354383871104361f7400d40ab81560c720a3cbe302362e42099c759015707d414640a3803a002c31e88250172166c055883d014502be0a18107145a28945178c3900a2379405780d503a60cba06ac64d0ca22f12057d35905b1028e40781b280d705fc603400b907220dc0054015a9b60072005c01d0082028c10a883d0096005406a81430016301c5f18b3b17662e7c0d891fb27d21e4c5ab87251a9228b45178c911ac60e2c1c380c7015628046cc859d03be1b84234847b22be4acc77b8f5d198207fc21a83452796144a005c0a3042a03540a18015009620f400e8041026601ac3c9800b10461c4400386e51b024acc37382a90b2607cc66080ed050a02a419d81270ca2184484690ba8017028c41e804b01aa04cc020801d002a01ac3c98a251926002c38886e51b024acc37382a90b2607cc66082850676026632890ba8017012c00e8041014620f400a80d5026601ac0058a25192627ac5168c390f264fa410a8163015628046cc859d0dc211ec9598cc10132053414280af2176246c328866512122f6c5a491c517b101ae10a814300d6208c0358215028628bc6b1801f032e006a035c71113f653641b0806b028e2ea20cbca25192628b451c8d3f042a058c0559323063a077c1438d9102da2e045918b75094a2b820b1ca2f1ac628946498163217622041e6930122f606b20b1ca25192627ac5178d63145a32440a1864b0ca2475c3328bdb165a2dec25e87ab26b21ed45408b490896377c5714133842a050c00e80410266208c5128c9317322f746c88b8281ab005441e80a3042a) (ReplayFast.packedGroup 6 0x462039c00500e5049600282e080670014019411b800a0fa208bc0050a31045600285268223001496d410d800a0dba01dc005007500be002802e821300146c44107800a16ba082c005085d040e0029344820300141d640fb800a517a07ac0050c4d03c6002949e81db00141a540eb800a48a2074c0052719039e00293ec81c700149c940dd800a44e206ac00523d903360029266819300140c740bf800a062a05ec00525b902d600292c8815f001490540ab800a4aea052c00502f5028e0028160813f0014835409b800a2a4a04cc00517fd025600280e8812700145b74091800a039a046c0051739022e0028b38810f00145fb4081800a2f82036c005181901ae0028bb080d300145e1405b800a0f2a02ac00516a9014e0028b8680971a9c2bd853c8083175c00a402d8bd61cc42c1802d0082439416082bb101241bc0de80548083234c398802d0b063cb4872402d8e6217ac04592e1008641bc1398e35004f0bfc007401b800a3012005c069000b014c00583c1003600143c9893b13da190a002c00500be009c00d400580360014013c00b0782009c31e90b3078633743cc80c50c66351418e401b9072002c00d80411192014a00dc8370096020407c80a50022126402f811f0ca2009c090806d01e6002c1e0883d09b6437c00d8141028602441078179014d006e00583c100da03cc0138121107a136c86f806b068e001c05983e3023e19440898ffb016e02440bc80a7041e035c02d801b005a4bda02dc00b0782232414d81e504f238743b48871142233744ff80c51aa61b6a016c03f000e0f8c04686510226006c4968983148e021c02d8eb3204a221429f81ff040e080c06587ab13ca00b4387846b08bd006e003865112ea283c29f8f5f0c22131430f801a81231c5c39180a7041e035a046c7b309f2317c9aa87648103002c1e0806d004e001441b883d00d6437c1a380810309021e311861f0d3a0372040c287113e194428d880f16962f9c5be8327165e310456a8db917ca29245dc820f1a7e27ec411406d8016014c1af806b80160f0446490df1d0e1302031c71d0401009e0299049004e20dc0c2402780a6002c4398063004e052c0358045001623241e0896d0ab610cc04981bd19ba2484827406b80162324035402780c621cc029800b11920f041b9896d0ab610cc41e819119ba0654005830711921d2c68882fb1962009a031c05300c6002c1e0808680c7002c029836700c501ae0e280e308b9018e005830711920f0486f807d0f32009a02cc1bd07ea1152029c05f000b002c00288b30082536a002c005180d01361ba81bf017e0492018c47b02790016002952f0015001602594db001600141208a5503e6502c1af804d00b2062441c8041104a3a1c03c885d256609b46508031213e02c41b592af018e0952018c03701720b3c280918b006100165b58b3506a6013402c94db031220e45fd883d000a2e0c0298b51188229240408d3f0aea208a02ec2e50616126a02ccb350ba62f72029cb6b17ba2e0c1f18216800b002c1e08004809b002ca6d88cb008306bc005403986c2479200fc7bf1fd5007627487e4803704b42134017992630bc716806d0651005627185b6801720dc00586cf003e005c078801d112e20e413582a10096021c7f3841b003603e424c80a5002a029c38a804c802b007c00b801d00161b3c13580871fce006c0aa80f1112e106c2c08865078e0054025883d0c7a20e40f882b706220d842ce94a508ee49ac01c82e28037002c00e89b70035007e005801f106e09aa00fc00b0d9e17ac31e889705ba160c0c94017906e0074005826b05ba20f4025801501d608e44db8016803b002c367863d112e0324157401781e6126405984db2ab202da00ac00b05ba1b3c44b85d702b20832005c8370036010400e800b1fce1914064801500a646cc00b8173003e0164512805119260d8c1dd804b026e0f3402e80d500c62f147b78b7680c736a4063833e80bb2f8c1ea8b7a80b3041c41187112ade27ea00fc00b077635047f38645002a014c00e91b3002e05cc06180c90082012c0c281171492291c1408d3f12e6208c4fd880f06f22f5c5dc8b6516fa36a406382ac802f3b1c00ac837002a002c7f3801706d6191406483bb07460074020801b101e06145978bd7177202445be40178036002c00b805d009620e40208015028600747f38645019206ec5178d63003e28c447c8de5144a324c51389731a7e168419083bb074601641e6806b16762e245d98be303621534044827515ae0d840b58062811315b432786a480d70f3404c9301256e0f548bd8b7b16460cc4252816c80b328945188c9311f2108402c91931675017600a8143002e002c7f38645019214541dd83a3003a010405c8475039e012c04a8a251926014404d875b00ba2e2c5cf8b2517222dcc5c68aab022e0f946868d0f1f060e1202eca2500a2324c513897502860174044809f011a0f54035854f1c9e2dda04dca2500a2324c04d8b9f17222e3408b80a31a1a0f34279409b944a014464981cf02860174044809b013f2e245d98bc517c60f4432691b91a1a3e0c247838481370f3404680a307aa21ec7148f7316ed02560838823044e1c44aab405d944a28c464988f90112045c8c98420802b002c1e483c70732005c0058fe70c8a03241dd83a3003a010400a8839118e))) (q (q (ReplayFast.packedGroup 6 0x13411b401f9612451c393943900ce03146cc8c1b02ae13fc2ce83190b3211ec1ba813d017202a464685b300490026393943900122bc400f402d805a01ec79e409b8f8e0d7c63e8cf122a60674a149234809332340124015802a0116406801a8077030c2f98f74803b0dd4061831b03f63a1c8a592b30906510200ac015101a021c029801d0076011402a871b0136002c0d4804901ce03a44c38c3901550126045806b007e1754043871b0d2a023441f8099007a012c034810304521eac3d887af009226e428f81a513ba3942024c03d00d2021c081808b00d6175438d883f18a6014437c80bd10de07fc102864b018e0e141a284590d4e12d42bd85690426036c024409b901a011400a803b003a002c04d809701ea03a204dc5f9021d011601d880d003a0234043801501a2022c005873f0356024c08881a900d601144b28068808b22ec33b8407021100ee406801d011a005441f809900a6021c04d803d059a020402280550e3603fc04580fb021a04145168a25145e28c451c8c39185e01446b18de511f24714708800b007601ac01f8547223e0e2c13a818707a63b6422082a68077043407d808b01020b3425d873d2af601a43268e510caa100401d40ff901a011402a8081003a0b340438015007a002c08a806b0b9e35245128051223e03fc0344115861a002a022c80d01020074166808d010e0054068808b01f6043400581f90e7e045403580450e3236ec5128a31185e23e40d5811120aa027a08ac73f01160234029803d02fa024cabd945900d10346118800a803b20340438015003a0dec04984710116010c02a800b035201ac80f804f80de01a2021c7e700150076209880d010e005441f809900a600f4040801d00d61c642e7800b0da61f9c02a8043011600fc06880930416032c08a89870652013c1ef89611376046208ac03f0b9e1c6451c8c911872091c1c480cfa1d6471461840cb8ca6033a027c5cf203e01a4105803f0e320ca419683df07c2031c06581150df228245058553009e0466875824718620e2208aca0f12ea001c04d8487091a16fc13e864b03aa1da429f8f5f03c20b2a068c0810b9e021c38c803d00ea03b40ff80d0808701ac2e78719007a010c049820b027e034649e8068808701d463e868503fe031c03481031fdd00760408087007a023c045800b0fce0154021801d01260454a7d8068809722ec02580d08213175c2db92630f4653fa07fc033007903d607785ef117619dc8d685b7080e3482077c0c327b2085415e9156815722ec33b85d712ae16dc0558ad1033612a49dd8243024503b645e83f700ea31f40a780ef098e3542055c6770bae3cdc6d385b6802b203400d880d00da03b4055808d00a6021c051800b002a03fc03580f50126046402a80e701d210e49638dc50b4204242438a492a322b7208cc00b01da203404380150146014c03680ab01fe01ac07a87190a8a08c4066808b269238b207ac1ab01ea015207fc08701361b4c39e81a9090202047b280cd01320a7c1cd40f58e3601b405180f51b76056404b808a81eb1c6c055808d00a628b45128a39192230e464980ff026604647b78d911d121f7c32581090b6e022c24385d502610056406808701da002c00a81690e221c6438d806b00aa06a4abd8a7d01e905a64068015012601b407680ab00a6021c051800b01b2033404c8e2d18820e6c52480550eea34fc11884d902d10056406806d01da02ac0468053010e028c00581ab00aa1c6c06c80cd013212f4a288a491a7e208c2e0810f00d6040c00a815881db2034076801a82d301ac6dd808a82c70204328887d149234fc0b4882281db203400587e700aa021c076806f035211c4013806900d6022c80f809281db203400587e700aa058c0368053010e02fc040865101da024c57e8dc715a903b6406806d02c6020432880bf010e002c3f380550e3600ac076801d104636c405e4163901a058c00d416981da04fc0864163901a014c00580870fce015403680b10126310406c809882b302fc7c580808163058c0ac816080634acc37581f90161009e469835f09223a1c3d1826d090618eca72859d0a7601e428086eb23160c54228844f037a009a00ec35f1d0e0e0a007c8d3099e036401887a302ae53940f984831cf631348a3830505860a0c00e857b001e13ac79f401d91a63ee400e86c682af00c490887a302d2120c23d86e102ad05a626786eb0b3a24fc03c858109ea3f4a018c4cf03860efc06281750b3a3664018416389220d7c74384cf0f4609b424194e50a7609942ce416186be3a1c3d1826d0906140c6d181c080df175c9318ced00ca09b41de81fb11a61e8c182900905864df4359806f127e3b8c6238595196e3b7c1d9402b8fce0d7c743826d0f46019424194e519060aa408b8507057e00ac8c5854882b31f9c1af8e870f4607620abc0790d6504fe1ba85dd23e100562eb84cf0b32165c2718777002a48bc18980d91486132409f405d80ba4f620aac3f7218104661f3811882a71cd42f383f0829708641334147892a529c35341158e7a17642e284811f0205c4277857f022904de343917c826702ac744806882632b8c01f820905a21bea096c5d70b2e120c6508ff702ba19d40028d210a1a1e143e18773051e4b7a072c7ab01c9049e27f850300cd048e65a81228233199c4404005800a) (ReplayFast.packedGroup 6 0xc035872500a900a6005801d002a2034043871b0036000c02a4023818a484200ec01510862034005804f0052007402c801a803b2034005804f0036005471983af006e00743938b09108e50e4033805b018a008c18e86e30b36167431f80b88053203400d8029014620340278031013200740058039005e08dc4118a2519260054309806d011a0104577891b145e358c5168a39006e01ac0458055007e1c9c58494392132019c0a680c50f8a0c7407d81df00a6092c03484171d1100a6406801d009e002c01c802f00620054309803700da00a41af83ed008a0294584942e809f203400d805d003a2034045804f011a0d64051808700da002c0188099019a01840d4806b1b7617541008a2d144a01a461c8c930dea21f4243864b253d0186406806d003a04340408823192a2972027c80d010e01b400e808b001600547198055009e02940648027035201bc049806b203e01a2027c80d0036203400e800b002a38cc0178055010e01b402e80610126082c01880cd01d6058c330804e80c30174406801d00160054719802f00da009c0b188470199011660d83af06be0fb463490a7243e011449c87db03e645749818293089a0e840c6814480b70ebc39394391612019c0628d9918d2306c02484bf0a2e04d409d94dc80b3007400a872700062c24a1c812f213203f2029c5d724c6014a022c0651989000e0fc873f00061a8c3d180c50eb101061ed80f48063211c00a401d808a0054421801d002a002c020803100b20104406806d00160074051808700ea01ac02d80690206172420c809701e1016e020801500b6002a02cc0430083203403680150016016400e804100aa028c040805d0ca201840438727287201d403580e90e4a05643ca8a250646324c078888080eb00ec005406181021c6c01d803300d601a40ac8db1223d01763098014806300c4393943901862c2484c82d480631c9c1b18323212e1e54018830e80b7178c06191ad0182120c99b405986f246ea021c4cf257d00c61ff9368803b37f400ac015068e0074018830100ee002c0fc939f27d203740b7805b0572052c1bf4031802a00740688042805b01d4743826d0f462c2424182a4803b0054018801d101a00ba00ec031005a00541a3800b101a02240619155027e00ec0618c7d00ea017400e80df090601fc29584670e0608b404184b6806300c400a80af04621f9c3b74031805a01841c08015068e0fdc449815500ea31f4743807d015e4e7c17a817d006201e42c8825702d602e483e88bf00b1018611880ae80bb09b4030914a80a7175c676402d805a0112018c483010a00c2016c05d005a014c00a402d80ba0054016880d011301541a88092805b00b403d800a80bb00b400a805d068e010c3998e3080bb00b400a83471d0e002c584826c805f01541ad808a805b0054016802f00a72034046834d012500be0168015005e010e4068041811a0d5c02a402d802a2034016808b06b60d4c02a802f012500b64068015005a024c1a8804300a900b6238880d011e00bc03580810b9e017410a80d5228e002c00380bd02c2120c4ea81c112ea318200cc4e311a6175c267804124ca32dc6908596802f030c18d81fb024e01fc18c83bf24210056406801b005a20340298069002a005c44b87c7011201ac2e4809b059a002c08e87272a0a07fc24380210126027c4c489470b463894325808b080e2254a6b84b1003246a2010c7c70042345c24a840506660f5a04dc00b023a0134113809a811300dc0054053901a006c00b802d002a1f1c02982cd1e6e002c09a950480a700540168fa101da026c005402d802a00b400b80c90146002c0048117003d00b600b80c9014602fc44b802d0029005e406801b101a014c03480ff00d6172400b801500161f1c08e87272a0a07fc24380890126026c04f89891316251c5188e251a92022ca6b8054813701ec026925703e61e8c3ca874481131f1ca82872700d201ac2e4803d0072026c70780551a92289402881071176051c2b14053901a006c00a880d00a6005c0058101011201ac08e872703fe323405a80e100aa35245128c2f013e01340718d35026d03863e38727227e54140da903b02b61e8c2b79178816b1f1ca828727046e173c070895701010226035803d007210a42c580551b6602d43928237073e208c5178a311ac6379447c88b10111040600a8017101a0402044c08d22f601546d9808b007e1684190808101f6451404480c704ea0d140bb916e82033e8400d4017901a005c00d402980da00a4034826f0cc2208c5128c9300a2277c440402980720154035806d016a46240148a491a7e35240ac8153046d00a61e6887f19921eac0148080816b0d7c66185491b66031c0ff81011abe046a00bc0150016002408b880d001603fc0368109002a20340048093016a007c035872728722c2403380c509fe167406d847b0152005c69a8a25052a35240f680548213005400580ff020b002439394391612019c06284ff0b3a11ec05482271b3234d489986dc81ff002c01b801481eb1ed443f40bb8eea02ec0da814911761392074c09528ee08ea073c0950475036e2e090a9046d02a609e80a92a4a0c4ca4e85b5033a52ba055c3750bde47c203fc59d0b321b84626404d80f61c9c45e811d0136013203dc7270a450136115807f08da0fe468d40258b82)) (q (ReplayFast.packedGroup 6 0x8c24c80a30cc20024079927114920a04009915701650026003800b00021c9ca1c800321ca014c0028b0900ce008c01b859d08f63abc113957304661e143718759022d001e00580010e4e50e400190e500a600145848067004600dc02180070012167423d80a927ce0284097400380360054002810b0002002c58487272872019c0118037023e0b34006803d0f8e02ec08e86212a0a121c00180f3002200cc421800e8023005400d811f016e0a5c0b9843b0b45003e059801709b5000e00a801b090e047c31080370072128402380b7052e05cc2bc89d513e2169400186a1018e0d8c807400d802a006c002811f0216126400680f3001e433c3288604801f0054002800d03c6025424c82cd0002002c58487272872019c011803709fe167423d800901f2004430980a91b3205942369525052a0c4c0f6949d01ca0e6a004c0010016211c004400d8036005424c8005059a047c085800b00021c9ca1c8b09006e00e40738785000e188432881170af20c8c4f880b3046e372a003c001001600dc3098104800b0054000800b16121c9ca1c8067004600dc03d801f228e04840238d99214e009402680f309320014055805321ca070c05980b70b3a05d420a847b0276136a002c0150002002c01b872700462c248a38d99009a126485380f32872019c03d8047004a048400f80bf229602cc00280b70172034c20a85991bba136c0b383cd108e03da002c001001600dc39380231612451c6cc804d214e007c03d943900ce323425f80491daa15bc092878500b6045a001c0150036047c310801880030054005801d016e003c006810b014e06a406b800101e600140598077203e259409083cf0005001600a800101e6029c00e80b7001e002c0d480d7092600340858005108608c426d92c70241000e00184da8003005400d80a7003a02dc007800b0352035c2498005007a1a54006810b107e03e400880ef108606ac059823909b6048411483a90e3a096c3d587af0f6225cc50780070ed209c40138ae31372314c02886f914a216a40ff864b018e000436e809d08b20f3403c85090725009e00d83a90a9900760058005001e22ec4218677001a06a402985d700961e5c2db84070491003e00a801b001a042c002803d014e047c16686210016003c05b82970af227544f8911f01ae00ec00cc015052e047c05981411b95003e00a801b000a002c01e811f0c420034166810b107e004401980b3001e03cc0a8801780364f4caa5400f802a006c006810b023e06c40058463000a00f431082cd014e20fc07c8011108606ac26d81212a960ea451f8a371482284c476897111f2438458390c514421534178801d002a003c27d89ab0252057c1cb80ad0391003e307838f0ed1003600a80a700161f9c090800d000a0dec079800f016e005405581a90166407c06b400f801a01bc005400d802a0014006800f00161f9c09080a7002e03cc00d8015052e02dc01e811f0c42001c29f807313c6035c6e2803b08f202ca00bc35f0059003e01a938e801b006c00a80a700161f9c090800501da03cc105884309b600f408f8621082620fc07c8011027e04ac05980d702860d3c065800d12ea283c87080070c1e1da41c6838f05e5003601f871d069e082c4b089bb140607dc0678246800b006c00a8017001e002c24c80a70006048401380a300320034223811f0352035c09c801b002a002c24c800f00320034223811f004e005c001805300ca0edc3cb81fb0eb2060c49f8595000a0572013c01b002a005c00580030242003c24c80a71bfa006407c800d088e047c0d4806f01ae010405b4019908e005e00a84db001612640538029002e042c05184bd149237146e08027005e006405b4027802a12641ea803080330054085800f001612642a281210422009c2eb802b0eee1f0a00bc01b002a00a4007800b0932029c3f380170032048405b80f9088e047c0d480ab01ae010611c80628053005426d800f00161264053800d0f0a15146d1812101ae006408580a307aa00a405b84931d12106452481730472371404b82108053005424c800d0032042c005854502421e143d584db001e009c2eb805300ca07ec804802b03060acc3b9919b005100ae005878500a607ec8048ef900ca175c6d1800f0eee04b42ca831d056614cc3b980298ae616da013c01b002a047c0198651249a02ca00cc01500161e146d1800f0932029c00b80b7003200543c28da301ae151409080ab004e02cc80f80f28033005400d80b70cc2035c10f811e802f005426d800f001600ac037813f01e6047c05f80290165003e30980150932136c007810b07aa028c00c80b70016029c00b84bd14923704017803181f200441cd402f802a1e142a28da302422a1c06b4017802a126406c800c801f005424c80d9001a002c3f3812109b6029c05880f307c6082c00b8d4b001e029200bc015068e0d3c00b80b28033184c00a80190146042c24c84db07aa036407c801104f5006600a800b0fce048424c80a70162006409f80f3023e02fc059820b000e00a426d884701f2004400687651422370437b81d70e3a55ec06b4029802a002c3f38121069e029c105841309320f8c1948d4b130e371400687b70f7228e452487852026368c03880d712fe1c7402b401d802a044a00dc091002b203400d800b101a00a400e8015006e) (ReplayFast.packedGroup 2 0x801500bd000600a800100161c9c01b8b092872008c03380050216000c02990e5016e001c3e3811d108622eca8284db004203cc8ab926301b61674059941f0756192c2034007802a002c00087272872000c02980b7000e0014085803701ae)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  intro h56 h58 h90 h106 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2906,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z3784,Z899,Z899⟩,⟨Z1573,Z4161,Z1573,Z1573⟩,Z2276⟩,⟨⟨(R u71 Z312 71),(R (R Z3234 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3926,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1733 106),Z2420⟩,⟨⟨Z537,Z3375,Z537,Z537⟩,⟨Z1200,Z4000,Z1200,Z1200⟩,Z1879,Z2627⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,Z4085,Z1419,Z1419⟩,Z2051,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u58 Z3068 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3849,Z933,Z933⟩,Z1610,Z2332⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3271,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1069 6),Z3944,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,Z2458⟩,⟨⟨Z577,Z3417,Z577,Z577⟩,⟨Z1322,Z4017,Z1322,Z1322⟩,(R u6 Z1920 6),Z2662⟩,⟨⟨Z735,Z3615,Z735,Z735⟩,⟨(R Z1475 u89 89),Z4103,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2170,Z2800⟩⟩,⟨⟨⟨Z187,(R u125 (R u121 Z3143 121) 125),Z187,Z187⟩,⟨Z972,Z3879,Z972,Z972⟩,Z1626,Z2369⟩,⟨⟨(R u106 Z460 106),Z3301,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1103 70),Z3964,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1805,Z2477⟩,⟨⟨Z619,Z3460,Z619,Z619⟩,⟨(R (R Z1372 u89 89) u123 123),Z4035,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨Z778,Z3658,Z778,Z778⟩,⟨(R u90 Z1520 90),Z4129,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2223,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3188 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3906,Z993,Z993⟩,(R u65 Z1670 65),Z2394⟩,⟨⟨Z504,Z3317,Z504,Z504⟩,⟨(R u71 Z1150 71),Z3980,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1839,Z2583⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1403 90),Z4068,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z2000 71),Z2710⟩,⟨⟨Z846,Z3735,Z846,Z846⟩,⟨Z1546,Z4145,Z1546,Z1546⟩,Z2255,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3791,Z905,Z905⟩,⟨Z1582,Z4165,Z1582,Z1582⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,Z1747,Z2429⟩,⟨⟨Z551,Z3382,Z551,Z551⟩,⟨Z1210,Z4004,Z1210,Z1210⟩,Z1889,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3578,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4089,Z1428,Z1428⟩,Z2061,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3097,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3860,Z942,Z942⟩,Z1614,Z2345⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3280,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3950,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2462⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨(R (R Z1344 u25 25) u59 59),Z4022,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨Z749,Z3625,Z749,Z749⟩,⟨Z1485,Z4107,Z1485,Z1485⟩,(R (R Z2194 u41 41) u59 59),Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3883,Z976,Z976⟩,Z1630,Z2379⟩,⟨⟨Z475,Z3305,Z475,Z475⟩,⟨(R u7 Z1118 7),Z3968,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1822,Z2483⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1380,Z4040,Z1380,Z1380⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨Z787,Z3670,Z787,Z787⟩,⟨(R u90 Z1526 90),Z4133,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2231,Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3198,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3912,Z1000,Z1000⟩,Z1693,Z2399⟩,⟨⟨Z512,Z3321,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3986,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4072,Z1407,Z1407⟩,Z2005,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z872,Z3742,Z872,Z872⟩,⟨Z1552,(R Z4149 u56 56),Z1552,Z1552⟩,Z2259,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 (R u57 Z2951 57) 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3805,Z913,Z913⟩,Z1586,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3253 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3934,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2433⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨(R u90 Z1307 90),(R Z4008 u56 56),(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R Z1902 u69 69),Z2647⟩,⟨⟨(R u71 Z720 71),Z3591,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4094,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u106 Z2156 106),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3864,Z949,Z949⟩,Z1618,Z2358⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3293,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u70 Z1089 70),Z3954,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2466⟩,⟨⟨(R Z601 u5 5),Z3436,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4026,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨Z758,Z3642,Z758,Z758⟩,⟨Z1509,Z4111,Z1509,Z1509⟩,Z2203,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u58 Z3170 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z980,Z3895,Z980,Z980⟩,Z1636,Z2385⟩,⟨⟨Z481,Z3309,Z481,Z481⟩,⟨(R u7 Z1129 7),(R Z3972 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,Z2487⟩,⟨⟨(R u6 Z638 6),Z3486,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1384,(R Z4044 u56 56),Z1384,Z1384⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1536,Z4137,Z1536,Z1536⟩,Z2241,Z2843⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3210 u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3916,Z1004,Z1004⟩,Z1720,Z2410⟩,⟨⟨Z521,Z3331,Z521,Z521⟩,⟨Z1174,Z3990,Z1174,Z1174⟩,Z1852,Z2601⟩,⟨⟨(R u70 Z677 70),Z3530,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,Z4076,Z1411,Z1411⟩,(R Z2034 u56 56),(R u125 Z2735 125)⟩,⟨⟨Z878,Z3759,Z878,Z878⟩,⟨Z1563,Z4153,Z1563,Z1563⟩,(R u106 Z2263 106),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3064 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3824,Z926,Z926⟩,Z1601,(R u125 Z2318 125)⟩,⟨⟨Z368,Z3265,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3938,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,Z2444⟩,⟨⟨Z565,Z3408,Z565,Z565⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4012,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u6 Z1912 6),Z2655⟩,⟨⟨(R u71 Z727 71),Z3596,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4098 u56 56),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z3874,Z958,Z958⟩,Z1622,(R u106 Z2362 106)⟩,⟨⟨(R u90 Z453 90),Z3297,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1097 70),Z3960,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,Z2470⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,⟨Z1365,Z4030,Z1365,Z1365⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨Z769,Z3652,Z769,Z769⟩,⟨(R u90 Z1513 90),Z4125,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2219 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u58 Z3177 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z3902,Z986,Z986⟩,Z1640,Z2389⟩,⟨⟨Z493,Z3313,Z493,Z493⟩,⟨(R u71 Z1142 71),Z3976,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1831,(R u58 Z2561 58)⟩,⟨⟨(R u6 Z650 6),Z3501,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4063,Z1394,Z1394⟩,(R u71 Z1993 71),Z2699⟩,⟨⟨(R u65 Z824 65),Z3721,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1541,Z4141,Z1541,Z1541⟩,(R u106 Z2251 106),Z2850⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3221,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3922,Z1013,Z1013⟩,Z1725,Z2415⟩,⟨⟨Z526,Z3339,Z526,Z526⟩,⟨Z1193,Z3996,Z1193,Z1193⟩,Z1866,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u90 Z1415 90),Z4081,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2043,Z2759⟩,⟨⟨(R u90 Z886 90),Z3764,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1569,Z4157,Z1569,Z1569⟩,Z2267,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2907,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z900,Z3786,Z900,Z900⟩,⟨Z1578,(R Z4162 u56 56),Z1578,Z1578⟩,Z2278⟩,⟨⟨(R u71 Z313 71),(R Z3236 u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3927,Z1031,Z1031⟩,(R u106 Z1736 106),Z2421⟩,⟨⟨Z548,Z3376,Z548,Z548⟩,⟨Z1202,Z4001,Z1202,Z1202⟩,Z1880,Z2630⟩,⟨⟨(R u7 Z700 7),Z3574,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1420,(R Z4086 u56 56),Z1420,Z1420⟩,Z2054,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3077 u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3854,Z935,Z935⟩,Z1611,Z2333⟩,⟨⟨(R u65 Z396 65),Z3274,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,Z2459⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨Z1328,Z4018,Z1328,Z1328⟩,(R u6 Z1921 6),Z2663⟩,⟨⟨Z739,Z3616,Z739,Z739⟩,⟨Z1481,Z4104,Z1481,Z1481⟩,(R (R Z2191 u41 41) u59 59),Z2801⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3144 121) 125),Z188,Z188⟩,⟨Z973,Z3880,Z973,Z973⟩,Z1627,Z2371⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3302,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1105,Z3965,Z1105,Z1105⟩,Z1806,Z2478⟩,⟨⟨(R Z627 u69 69),Z3462,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1373 u123 123),Z4036,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨Z781,Z3660,Z781,Z781⟩,⟨Z1522,Z4130,Z1522,Z1522⟩,Z2228,Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3192 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3909,Z995,Z995⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨Z506,Z3318,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3981,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1840,Z2586⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1404 90),Z4069,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z2002 71),Z2716⟩,⟨⟨Z849,Z3737,Z849,Z849⟩,⟨Z1547,Z4146,Z1547,Z1547⟩,Z2256,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3792,Z907,Z907⟩,⟨Z1583,Z4166,Z1583,Z1583⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3241 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,(R Z3931 u56 56),Z1037,Z1037⟩,Z1748,Z2430⟩,⟨⟨Z552,Z3384,Z552,Z552⟩,⟨Z1212,Z4005,Z1212,Z1212⟩,Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z709,Z3579,Z709,Z709⟩,⟨Z1431,Z4090,Z1431,Z1431⟩,Z2062,Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3098,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3861,Z945,Z945⟩,Z1615,(R Z2355 u42 42)⟩,⟨⟨Z421,Z3283,Z421,Z421⟩,⟨Z1079,Z3951,Z1079,Z1079⟩,Z1784,Z2463⟩,⟨⟨Z593,Z3432,Z593,Z593⟩,⟨(R (R Z1345 u25 25) u59 59),Z4023,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨Z751,Z3627,Z751,Z751⟩,⟨Z1496,Z4108,Z1496,Z1496⟩,(R Z2195 u59 59),Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3155 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3884,Z977,Z977⟩,Z1632,Z2382⟩,⟨⟨Z477,Z3306,Z477,Z477⟩,⟨(R u7 Z1120 7),Z3969,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1823,Z2484⟩,⟨⟨(R Z632 u69 69),Z3470,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1381,Z4041,Z1381,Z1381⟩,(R u7 Z1974 7),Z2692⟩,⟨⟨Z789,Z3680,Z789,Z789⟩,⟨Z1531,Z4134,Z1531,Z1531⟩,Z2232,Z2839⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3199,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3913,Z1001,Z1001⟩,Z1696,Z2401⟩,⟨⟨Z513,Z3322,Z513,Z513⟩,⟨Z1158,Z3987,Z1158,Z1158⟩,Z1849,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,(R Z4073 u56 56),Z1408,Z1408⟩,Z2011,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u90 Z873 90),Z3756,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1553,Z4150,Z1553,Z1553⟩,(R u106 Z2260 106),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 (R (R Z2972 u26 26) u42 42) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3806,Z916,Z916⟩,Z1587,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3935,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2434⟩,⟨⟨Z559,Z3390,Z559,Z559⟩,⟨(R u90 Z1309 90),Z4009,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R Z1903 u69 69),Z2649⟩,⟨⟨(R u71 Z721 71),Z3593,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4095,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u106 Z2158 106),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3866,Z950,Z950⟩,Z1619,Z2359⟩,⟨⟨Z448,Z3294,Z448,Z448⟩,⟨(R u70 Z1091 70),Z3955,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2467⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1353,Z4027,Z1353,Z1353⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨Z760,Z3645,Z760,Z760⟩,⟨Z1510,Z4112,Z1510,Z1510⟩,Z2205,Z2820⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u58 Z3171 58),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z981,Z3896,Z981,Z981⟩,Z1637,Z2386⟩,⟨⟨Z484,Z3310,Z484,Z484⟩,⟨(R u7 Z1130 7),Z3973,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,Z2541⟩,⟨⟨(R u6 Z641 6),Z3489,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1385,Z4045,Z1385,Z1385⟩,Z1979,Z2696⟩,⟨⟨(R u1 Z804 1),Z3716,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1537,Z4138,Z1537,Z1537⟩,Z2242,Z2844⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3211,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1008,Z3919,Z1008,Z1008⟩,(R u106 Z1721 106),Z2412⟩,⟨⟨Z522,Z3333,Z522,Z522⟩,⟨(R Z1186 u56 56),Z3991,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1857,Z2613⟩,⟨⟨(R u70 Z679 70),Z3531,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u90 Z1412 90),Z4077,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R Z2035 u56 56),(R Z2749 u113 113)⟩,⟨⟨(R u90 Z880 90),Z3760,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨Z1565,(R Z4154 u56 56),Z1565,Z1565⟩,(R u106 Z2264 106),Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 Z3065 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3825,Z928,Z928⟩,Z1602,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3267,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3940,Z1057,Z1057⟩,Z1770,Z2445⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4013,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u6 Z1914 6),Z2656⟩,⟨⟨(R u71 Z729 71),Z3602,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u125 Z1458 125),Z4099,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z960,Z3875,Z960,Z960⟩,Z1623,(R u106 Z2366 106)⟩,⟨⟨(R u106 Z454 106),Z3298,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1099 70),Z3961,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,Z2473⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,⟨(R Z1369 u89 89),Z4031,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1952,Z2684⟩,⟨⟨Z772,Z3653,Z772,Z772⟩,⟨(R u90 Z1514 90),Z4126,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2220 u105 105) u123 123),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3182 u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3903,Z988,Z988⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨Z495,Z3314,Z495,Z495⟩,⟨(R u71 Z1144 71),Z3977,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1836,(R Z2564 u49 49)⟩,⟨⟨(R u6 Z651 6),Z3503,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4064,Z1395,Z1395⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1543,Z4142,Z1543,Z1543⟩,(R u106 Z2252 106),Z2853⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3231,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3923,Z1019,Z1019⟩,(R u106 Z1727 106),Z2416⟩,⟨⟨Z527,Z3341,Z527,Z527⟩,⟨Z1194,Z3997,Z1194,Z1194⟩,Z1869,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1416 90),Z4082,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2045,Z2760⟩,⟨⟨(R u90 Z889 90),Z3775,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨Z1570,(R Z4158 u56 56),Z1570,Z1570⟩,Z2268,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2908,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,Z3787,Z902,Z902⟩,⟨Z1579,(R Z4163 u56 56),Z1579,Z1579⟩,Z2285⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,Z1742,Z2425⟩,⟨⟨Z549,Z3378,Z549,Z549⟩,⟨Z1204,Z4002,Z1204,Z1204⟩,Z1883,Z2639⟩,⟨⟨(R u7 Z703 7),Z3575,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,Z4087,Z1421,Z1421⟩,Z2059,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3095,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3858,Z937,Z937⟩,Z1612,Z2339⟩,⟨⟨(R u65 Z399 65),Z3276,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3946,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,Z2460⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨Z1330,Z4019,Z1330,Z1330⟩,(R u6 Z1925 6),Z2667⟩,⟨⟨Z745,Z3619,Z745,Z745⟩,⟨Z1483,Z4105,Z1483,Z1483⟩,(R Z2192 u41 41),Z2802⟩⟩,⟨⟨⟨Z189,(R u125 (R u121 Z3148 121) 125),Z189,Z189⟩,⟨Z974,Z3881,Z974,Z974⟩,Z1628,(R u106 Z2372 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3303,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1110,Z3966,Z1110,Z1110⟩,Z1820,Z2479⟩,⟨⟨(R Z628 u69 69),Z3463,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4038,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2689⟩,⟨⟨Z784,Z3661,Z784,Z784⟩,⟨Z1523,Z4131,Z1523,Z1523⟩,Z2229,Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z3193 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3910,Z998,Z998⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨Z507,Z3319,Z507,Z507⟩,⟨(R u71 Z1153 71),Z3982,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1841,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u90 Z1405 90),Z4070,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z2003 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z858,Z3738,Z858,Z858⟩,⟨Z1549,Z4147,Z1549,Z1549⟩,Z2257,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3801,Z909,Z909⟩,⟨Z1584,Z4167,Z1584,Z1584⟩,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,(R Z3932 u56 56),Z1041,Z1041⟩,Z1749,Z2431⟩,⟨⟨Z553,Z3385,Z553,Z553⟩,⟨Z1213,Z4006,Z1213,Z1213⟩,(R Z1900 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3581,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1436,Z4092,Z1436,Z1436⟩,Z2063,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3862,Z947,Z947⟩,Z1616,(R u106 Z2356 106)⟩,⟨⟨Z422,Z3291,Z422,Z422⟩,⟨Z1084,Z3952,Z1084,Z1084⟩,Z1786,Z2464⟩,⟨⟨Z596,Z3433,Z596,Z596⟩,⟨(R (R Z1346 u25 25) u59 59),Z4024,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨Z752,Z3632,Z752,Z752⟩,⟨(R Z1506 u26 26),(R Z4109 u56 56),(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2196 u41 41) u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3885,Z978,Z978⟩,Z1634,Z2383⟩,⟨⟨Z478,Z3307,Z478,Z478⟩,⟨(R u7 Z1122 7),Z3970,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1824,Z2485⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1382,Z4042,Z1382,Z1382⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨Z791,Z3689,Z791,Z791⟩,⟨Z1534,Z4135,Z1534,Z1534⟩,Z2233,Z2840⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3200,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3914,Z1002,Z1002⟩,Z1699,Z2404⟩,⟨⟨Z516,Z3324,Z516,Z516⟩,⟨Z1163,Z3988,Z1163,Z1163⟩,Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1409,Z4074,Z1409,Z1409⟩,Z2016,(R u125 Z2728 125)⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,⟨Z1561,Z4151,Z1561,Z1561⟩,(R u106 Z2261 106),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3817,Z921,Z921⟩,Z1593,(R u125 Z2312 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3936,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,Z2435⟩,⟨⟨Z560,Z3403,Z560,Z560⟩,⟨(R u90 Z1312 90),Z4010,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1905,Z2650⟩,⟨⟨(R u71 Z723 71),Z3594,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1452 u61 61),Z4096,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u106 Z2161 106),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3868,Z951,Z951⟩,Z1620,(R u106 Z2360 106)⟩,⟨⟨(R u90 Z450 90),Z3295,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1093 70),Z3956,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1796,Z2468⟩,⟨⟨Z607,Z3439,Z607,Z607⟩,⟨Z1354,(R Z4028 u56 56),Z1354,Z1354⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨Z761,Z3647,Z761,Z761⟩,⟨Z1511,Z4123,Z1511,Z1511⟩,Z2214,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u58 Z3175 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3899,Z982,Z982⟩,Z1638,Z2387⟩,⟨⟨Z487,Z3311,Z487,Z487⟩,⟨Z1132,Z3974,Z1132,Z1132⟩,Z1828,(R u58 Z2552 58)⟩,⟨⟨(R u6 Z642 6),Z3498,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1392,Z4046,Z1392,Z1392⟩,(R u71 Z1988 71),Z2697⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3718,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1538,Z4139,Z1538,Z1538⟩,Z2243,Z2845⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3219,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z3920,Z1009,Z1009⟩,Z1722,Z2413⟩,⟨⟨Z524,Z3335,Z524,Z524⟩,⟨(R Z1187 u56 56),Z3992,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1860,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z682,Z3539,Z682,Z682⟩,⟨(R u90 Z1413 90),Z4078,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2039,Z2753⟩,⟨⟨(R u90 Z882 90),Z3762,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1566,Z4155,Z1566,Z1566⟩,(R u106 Z2265 106),Z2897⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 Z3066 58),Z35,Z35⟩,⟨Z929,Z3830,Z929,Z929⟩,Z1607,Z2329⟩,⟨⟨(R u1 Z373 1),Z3268,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3942,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,Z2451⟩,⟨⟨Z575,Z3413,Z575,Z575⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4014,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u6 Z1915 6),Z2657⟩,⟨⟨(R u71 Z730 71),Z3613,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u125 Z1469 125),Z4100,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3138 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z3876,Z961,Z961⟩,Z1624,(R u106 Z2367 106)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3299,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1100 70),Z3962,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,Z2475⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨(R (R Z1370 u89 89) u123 123),Z4033,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,Z2685⟩,⟨⟨Z775,Z3654,Z775,Z775⟩,⟨(R u90 Z1518 90),Z4127,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R Z2221 u123 123),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3186 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3904,Z990,Z990⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨Z500,Z3315,Z500,Z500⟩,⟨(R u71 Z1146 71),Z3978,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,Z2579⟩,⟨⟨(R u6 Z653 6),Z3505,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1399 u26 26),Z4065,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3724,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1544,(R Z4143 u56 56),Z1544,Z1544⟩,(R u106 Z2253 106),Z2854⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3232 u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3924,Z1022,Z1022⟩,(R u106 Z1730 106),Z2418⟩,⟨⟨Z533,Z3372,Z533,Z533⟩,⟨Z1196,Z3998,Z1196,Z1196⟩,(R Z1874 u5 5),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3548,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1417 90),Z4083,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2048,Z2761⟩,⟨⟨Z894,Z3776,Z894,Z894⟩,⟨Z1571,Z4159,Z1571,Z1571⟩,Z2269,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3789,Z903,Z903⟩,⟨Z1581,(R Z4164 u56 56),Z1581,Z1581⟩,Z2291⟩,⟨⟨Z315,(R u125 Z3239 125),Z315,Z315⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,Z1746,Z2427⟩,⟨⟨Z550,Z3380,Z550,Z550⟩,⟨Z1207,Z4003,Z1207,Z1207⟩,Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3577,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1426,Z4088,Z1426,Z1426⟩,Z2060,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3859,Z939,Z939⟩,Z1613,Z2343⟩,⟨⟨(R u65 Z405 65),Z3277,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3949,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2461⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨Z1339,Z4020,Z1339,Z1339⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨Z746,Z3620,Z746,Z746⟩,⟨Z1484,Z4106,Z1484,Z1484⟩,(R (R Z2193 u41 41) u59 59),Z2803⟩⟩,⟨⟨⟨Z190,(R u125 (R u121 Z3149 121) 125),Z190,Z190⟩,⟨Z975,Z3882,Z975,Z975⟩,Z1629,(R u106 Z2374 106)⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1821,Z2482⟩,⟨⟨(R Z630 u69 69),Z3467,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,Z4039,Z1375,Z1375⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨Z786,Z3663,Z786,Z786⟩,⟨(R u90 Z1525 90),Z4132,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2230,Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 Z3194 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3911,Z999,Z999⟩,(R (R Z1687 u105 105) u113 113),Z2398⟩,⟨⟨Z510,Z3320,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3985,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1847,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3514,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1406,Z4071,Z1406,Z1406⟩,(R u71 Z2004 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z870 u26 26),Z3739,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1550,Z4148,Z1550,Z1550⟩,Z2258,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3803,Z911,Z911⟩,Z1585,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3252 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,Z1751,Z2432⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨(R u90 Z1306 90),(R Z4007 u56 56),(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3589,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1442,Z4093,Z1442,Z1442⟩,(R u106 Z2154 106),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z3863,Z948,Z948⟩,Z1617,Z2357⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3292,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u70 Z1086 70),Z3953,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2465⟩,⟨⟨Z599,Z3434,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4025,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨Z755,Z3633,Z755,Z755⟩,⟨(R u90 Z1508 90),Z4110,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2201,Z2818⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u58 Z3169 58),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3886,Z979,Z979⟩,Z1635,Z2384⟩,⟨⟨Z480,Z3308,Z480,Z480⟩,⟨(R u7 Z1127 7),(R Z3971 u56 56),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1825,Z2486⟩,⟨⟨(R u6 Z635 6),Z3479,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z4043,Z1383,Z1383⟩,(R u7 Z1977 7),Z2694⟩,⟨⟨Z792,Z3690,Z792,Z792⟩,⟨Z1535,(R Z4136 u56 56),Z1535,Z1535⟩,Z2240,Z2841⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3204,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3915,Z1003,Z1003⟩,(R Z1718 u42 42),Z2409⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨Z1168,Z3989,Z1168,Z1168⟩,Z1851,Z2594⟩,⟨⟨(R u70 Z676 70),Z3522,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4075,Z1410,Z1410⟩,Z2022,Z2730⟩,⟨⟨(R u90 Z876 90),Z3758,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1562,Z4152,Z1562,Z1562⟩,(R u106 Z2262 106),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 Z3063 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z3823,Z924,Z924⟩,Z1595,(R u125 Z2316 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3264,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3937,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,Z2439⟩,⟨⟨Z563,Z3405,Z563,Z563⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4011,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u6 Z1909 6),Z2651⟩,⟨⟨(R u71 Z726 71),Z3595,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4097,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z3873,Z957,Z957⟩,Z1621,(R u106 Z2361 106)⟩,⟨⟨(R u106 Z451 106),Z3296,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1095 70),Z3959,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1797,Z2469⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,⟨Z1356,Z4029,Z1356,Z1356⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨Z763,Z3651,Z763,Z763⟩,⟨(R u90 Z1512 90),Z4124,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R (R Z2217 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u58 Z3176 58),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3900,Z984,Z984⟩,Z1639,Z2388⟩,⟨⟨Z490,Z3312,Z490,Z490⟩,⟨(R u71 Z1139 71),Z3975,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,(R u58 Z2559 58)⟩,⟨⟨(R u6 Z647 6),Z3500,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1393,Z4047,Z1393,Z1393⟩,(R u71 Z1991 71),Z2698⟩,⟨⟨(R u65 Z821 65),Z3719,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1539,Z4140,Z1539,Z1539⟩,(R u106 Z2250 106),Z2849⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3220,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1011,Z3921,Z1011,Z1011⟩,(R u106 Z1724 106),Z2414⟩,⟨⟨Z525,Z3337,Z525,Z525⟩,⟨Z1191,Z3995,Z1191,Z1191⟩,Z1863,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z686,Z3543,Z686,Z686⟩,⟨(R u90 Z1414 90),Z4080,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2040,Z2758⟩,⟨⟨Z884,Z3763,Z884,Z884⟩,⟨Z1567,Z4156,Z1567,Z1567⟩,Z2266,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u58 Z3067 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3847,Z931,Z931⟩,Z1609,Z2331⟩,⟨⟨(R u1 Z379 1),Z3270,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3943,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2456⟩,⟨⟨Z576,Z3415,Z576,Z576⟩,⟨(R (R u90 Z1321 90) u122 122),Z4015,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1918 6),Z2661⟩,⟨⟨(R u71 Z732 71),Z3614,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u125 Z1470 125),Z4101,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R u106 Z2169 106) u122 122),Z2797⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3142 121) 125),Z161,Z161⟩,⟨Z970,Z3877,Z970,Z970⟩,Z1625,(R u106 Z2368 106)⟩,⟨⟨(R u90 Z459 90),Z3300,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1102 70),Z3963,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1804,Z2476⟩,⟨⟨Z618,Z3458,Z618,Z618⟩,⟨(R (R Z1371 u89 89) u123 123),Z4034,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2686⟩,⟨⟨Z777,Z3656,Z777,Z777⟩,⟨(R u90 Z1519 90),(R Z4128 u56 56),(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R (R Z2222 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 Z3187 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3905,Z992,Z992⟩,(R (R Z1661 u41 41) u49 49),Z2393⟩,⟨⟨Z503,Z3316,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3979,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1838,Z2580⟩,⟨⟨Z656,Z3508,Z656,Z656⟩,⟨(R u90 Z1402 90),Z4067,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨Z845,Z3733,Z845,Z845⟩,⟨Z1545,Z4144,Z1545,Z1545⟩,Z2254,Z2855⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3233 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3925,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2419⟩,⟨⟨Z534,Z3373,Z534,Z534⟩,⟨Z1198,Z3999,Z1198,Z1198⟩,(R Z1875 u5 5),Z2626⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,Z4084,Z1418,Z1418⟩,Z2049,Z2762⟩,⟨⟨Z898,Z3778,Z898,Z898⟩,⟨Z1572,Z4160,Z1572,Z1572⟩,Z2274,Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
