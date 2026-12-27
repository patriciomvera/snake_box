import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2463063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (lf 55531042021443) (lf 123710025212113)) (node (node (lf 1695919) (lf 3473779) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 15704342630) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 84628054252196339615170568) (lf 11274616839) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437260579666835947542) (lf 5839151171) (lf 1085498367650955440)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 122060556427466) (lf 3211529))) (node (node (node (lf 565253) (lf 3490121) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 131954281152576) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 7181475939)) (node (node (lf 1812127763) (lf 3211649) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 6241755205) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 14630469639) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 120960776315028) (lf 8389615675)) (node (node (lf 123705863938201) (lf 10201530392) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211759) (lf 53332555767837) (lf 3490067))) (node (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 113812943986883) (lf 15571132612)) (node (node (lf 83418980732527781374738436) (lf 1089590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 14027448523) (lf 8389435469)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 105565532782744) (lf 66526426882133) (lf 1958079)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 139103322218701) (lf 3277089))) (node (node (node (lf 1417373) (lf 3539301) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 14630568026) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 66527500755045)) (node (node (lf 47830433718291) (lf 835589) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 132505178595533) (lf 16040943823)) (node (node (lf 12684861589) (lf 704529) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 123709622493385) (lf 1729448235124916288)) (node (node (lf 125906229436579) (lf 12885426230) (lf 125906229436579) (lf 125906229436579)) (lf 869299194036617376) (lf 52232909938719) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 95668787273862) (lf 128655343566906) (lf 95668787273862) (lf 95668787273862)) (lf 97926090784102505085681668) (lf 123710025113761)) (node (node (lf 270353) (lf 3375481) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 131957033566408)) (node (node (lf 119307817394327) (lf 442375) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 1744981) (lf 1007715)) (node (node (lf 14966841503) (lf 10200989720) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 120960977551514) (lf 3178765))) (node (node (node (lf 1613957) (lf 3342673) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 13422477384) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172896167501956) (lf 6913024067)) (node (node (lf 10403094675) (lf 1089543) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 13758980293) (lf 8389533803)) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 52232775720983) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 102265856147496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11732417495893935505438) (lf 123709890978005) (lf 3277077))) (node (node (node (lf 6198790635083801870468) (lf 3490139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 14228062292) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 127558718357668)) (node (node (lf 117108525670547) (lf 12885991488) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 14966972619) (lf 62129856929895)) (node (node (lf 1946378261) (lf 12080021521) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665754) (lf 53332287348761) (lf 8389599345)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421873) (lf 9298167940976811344076) (lf 3227941))) (node (node (node (lf 253969) (lf 3457383) (lf 253969) (lf 253969)) (node (lf 401453) (lf 138553095848026) (lf 401453) (lf 401453)) (lf 128107668971721) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 16107044869) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 123709085556937) (lf 925807)) (node (node (lf 1302559) (lf 15033171985) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 123159866671304) (lf 3219847)) (node (node (lf 125906229502117) (lf 14630469686) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 123710025195679) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (lf 117111478853827) (lf 123709622460577)) (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 129207314800843) (lf 1925227)) (node (node (lf 119307817394325) (lf 12885426183) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136309) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 87045020344130017658339344) (lf 116558433779736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 68725987057755) (lf 3326221))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 13422608456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 1876069)) (node (node (lf 29138736029715) (lf 1089553) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14832738501) (lf 7181475917)) (node (node (lf 120407194837147) (lf 15704342535) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 12617996333166656897094) (lf 8389369917)) (node (node (lf 2885984291) (lf 11274993704) (lf 2885984291) (lf 2885984291)) (lf 12953575599) (lf 121510733455565) (lf 3473689))) (node (node (node (lf 368657) (lf 3342687) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 15301640278) (lf 129204361715875) (lf 129204361715875)) (lf 99135754527523827993837576) (lf 61029808136231)) (node (node (lf 117110136316053) (lf 704517) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 16040845519) (lf 61030076833839)) (node (node (lf 85837127663781805736280084) (lf 12482723857) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 53332287332425) (lf 8389533761)) (node (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 9298154428528259072156) (lf 3408169))) (node (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 86871620378758) (lf 16912449541) (lf 86871620378758) (lf 86871620378758)) (lf 103366241058964) (lf 8265082710607389065360) (lf 925801)) (node (node (lf 4228112407) (lf 835601) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 1794139) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 15704342582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 14967070879) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 123158187999296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747322053) (lf 1013431976714698912)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 1053962173398212802) (lf 7181262891)) (node (node (lf 7969714099905612644488) (lf 14227767303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 119311307415701) (lf 8120901689)) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 51133398294557) (lf 3260687))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 57731139018789)) (node (node (lf 46731190542357) (lf 11275378728) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 6376005711) (lf 8389533797)) (node (node (lf 102815008776339) (lf 983047) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 12617996332616565440534) (lf 16980345020)) (node (node (lf 11208532131) (lf 11275124776) (lf 11208532131) (lf 11208532131)) (lf 864796144299262110) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 983126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 13208364209916567142438)) (node (node (lf 7822230220957683957892) (lf 15033171973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 29140480991253) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 14832345243) (lf 13422362641) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 66526426865689) (lf 8120967233)) (node (node (lf 99517145063587) (lf 131953475846196) (lf 99517145063587) (lf 99517145063587)) (lf 7121298999747529801888) (lf 53332690034767) (lf 3195179))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 66527500738601)) (node (node (lf 31338296188951) (lf 1105937) (lf 31338296188951) (lf 31338296188951)) (lf 34638307680279) (lf 6107603027) (lf 132507191877809)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 122610379350219) (lf 3514795)) (node (node (lf 56628003282983) (lf 105565599039546) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 6510338137) (lf 3522875))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 123157785346106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 927837191354318982) (lf 3506547) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 16107044966) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 84628054252200188107210760) (lf 11275395112) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437233557518980268054) (lf 5839151123) (lf 132507124760752)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 999920078253801626) (lf 3227913))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 12885884992) (lf 128104984289447) (lf 128104984289447)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 3422740499) (lf 3309953) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 630853) (lf 15772237994)) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 118761551593620) (lf 8255266907)) (node (node (lf 123708011454621) (lf 138548666662936) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211743) (lf 68725718556749) (lf 3178773))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 14227914836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 109964519030918) (lf 15571132580)) (node (node (lf 86321931657363) (lf 12482723845) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497287824) (lf 14966989007) (lf 8389435437)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 48934106603545) (lf 1827007)) (node (node (lf 29139809902627) (lf 12080037940) (lf 29139809902627) (lf 29139809902627)) (lf 4362592289) (lf 139103322218653) (lf 3359011))) (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 128657491050586) (lf 3020251173) (lf 3020251173)) (lf 114912455598217) (lf 57731273498697)) (node (node (lf 47830836387863) (lf 1089638) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608667668) (lf 123709085573321) (lf 16040943791)) (node (node (lf 14832345237) (lf 1187926) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 123709622493337) (lf 3162371)) (node (node (lf 99517413531813) (lf 13422362678) (lf 99517413531813) (lf 99517413531813)) (lf 869298094524989600) (lf 12913153249393756454942) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 95668720124038) (lf 131953878499386) (lf 95668720124038) (lf 95668720124038)) (lf 97926681079912863791333380) (lf 123709890961617)) (node (node (lf 401425) (lf 3408249) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 15704457322) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 131957033566376)) (node (node (lf 119309428007063) (lf 1105974) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558581) (lf 51133264076821) (lf 1007699)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 122060489179290) (lf 3195149))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 119860189937736) (lf 128104984289417) (lf 128104984289417)) (lf 1630279) (lf 6913024035)) (node (node (lf 10403111059) (lf 1106053) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 14832738507) (lf 7584178253)) (node (node (lf 10404224882845128286226) (lf 15301927012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 48934106488855) (lf 1024123)) (node (node (lf 8265006124671624773776) (lf 105564391079976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 123709890977997) (lf 3277079))) (node (node (node (lf 7379382255801213173892) (lf 3342685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 40136939708425) (lf 57731273482311)) (node (node (lf 117110136283283) (lf 13422862408) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 16040714443) (lf 62129856897103)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 66526426882121) (lf 8389599329)) (node (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421857) (lf 8265136760400524181660) (lf 3260709))) (node (node (node (lf 385041) (lf 3506535) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 62129454243881)) (node (node (lf 84022336846697872777953286) (lf 16107217008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524836) (lf 132505178579145) (lf 7584210993)) (node (node (lf 4228128799) (lf 15033573472) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 123159866671256) (lf 3227907)) (node (node (lf 6641602578041397330052) (lf 15033172022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570601027) (lf 15101321423) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 116561118134336) (lf 31338833174537) (lf 31338833174537)) (lf 125907571876035) (lf 1013431976714764496)) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 16912449656) (lf 12819243183) (lf 12819243183)) (lf 129207314768067) (lf 7449960523)) (node (node (lf 119309428007061) (lf 12886007872) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558569) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 87046200935750735069642768) (lf 10201251864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 53332555816989) (lf 3162383))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 128656283091016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 6778806309)) (node (node (lf 46730922074131) (lf 1187973) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 990906280989769924) (lf 7181475885)) (node (node (lf 102814874558611) (lf 15704580202) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 12617996333166656897046) (lf 2072796)) (node (node (lf 6644080675) (lf 119858042454056) (lf 6644080675) (lf 6644080675)) (lf 12953575583) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 630801) (lf 3408225) (lf 630801) (lf 630801)) (node (lf 129205167055019) (lf 835670) (lf 129205167055019) (lf 129205167055019)) (lf 99135754527527676485877768) (lf 13208364209916567371846)) (node (node (lf 117110136348821) (lf 1089622) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 8781650092566125297862) (lf 13503521126143666798638)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 66526963769429) (lf 8389402689)) (node (node (lf 88253503491431971867082756) (lf 125356405981236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171377) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 15033368672) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 86871553228934) (lf 16912523388) (lf 86871553228934) (lf 86871553228934)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 925777)) (node (node (lf 6375596055) (lf 1187942) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 104576584825608357357961290) (lf 3416479)) (node (node (lf 1368103) (lf 16107044918) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 1008928926708908190) (lf 3522871)))) (node (node (node (node (lf 73733) (lf 3375433) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 125357211287616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907840344261) (lf 1013431976446263456)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 1679437) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 14228185172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136297) (lf 121510330671253) (lf 1693419987324829752)) (node (node (lf 123705863954585) (lf 10201382936) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 25841543503907) (lf 14227783764) (lf 25841543503907) (lf 25841543503907)) (lf 56630687948871) (lf 6778560549)) (node (node (lf 46732801155093) (lf 12080021509) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 6375989319) (lf 7584129101)) (node (node (lf 120407194820755) (lf 1106040) (lf 120407194820755) (lf 120407194820755)) (lf 105565532881064) (lf 1777753) (lf 16980345020)) (node (node (lf 11476967587) (lf 128654135607336) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 123709890928845) (lf 3490077))) (node (node (node (lf 1286277) (lf 3375461) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 16912449622) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035271) (lf 13208364209366475784230)) (node (node (lf 7822230220957885309060) (lf 15033475168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782372) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 66526963769417) (lf 7584096321)) (node (node (lf 125905424130211) (lf 12080578612) (lf 125905424130211) (lf 125905424130211)) (lf 869299194305118384) (lf 53332690001999) (lf 3178801))) (node (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 131956697071716) (lf 12684992677) (lf 12684992677)) (lf 50033081294923) (lf 66528037642313)) (node (node (lf 31337759301641) (lf 1187975) (lf 31337759301641) (lf 31337759301641)) (lf 30239992635415) (lf 5704933443) (lf 132506789224625)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 122610379350171) (lf 3547567)) (node (node (lf 56628540153895) (lf 109963645616186) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 6510321745) (lf 3178813))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 983142) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 88520954929301) (lf 12080021511) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835849238) (lf 6107586627) (lf 1085498367650955440)) (node (node (lf 12819095703) (lf 92369177608216) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 122060556427418) (lf 3293449))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 138551351017536) (lf 128105521160359) (lf 128105521160359)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3342721) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 761933) (lf 130857655943338)) (node (node (lf 50031738724379) (lf 15033171975) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 120960574849172) (lf 8255266875)) (node (node (lf 123708011454617) (lf 98967321215016) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148527) (lf 68725718556701) (lf 3195157))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 128657088397396) (lf 102816082665643) (lf 102816082665643)) (lf 113263121064070) (lf 127558718357668)) (node (node (lf 99516071190675) (lf 12483338298) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 16040730831) (lf 13429734147099646853164)) (node (node (lf 981886983952621714) (lf 11274616849) (lf 981886983952621714) (lf 981886983952621714)) (lf 67624193450027) (lf 53332287348809) (lf 16040845503)) (node (node (lf 55528088969251) (lf 102266661453876) (lf 55528088969251) (lf 55528088969251)) (lf 96716463925156082222497824) (lf 139103053717709) (lf 3522851))) (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 47832447000599) (lf 15704342533) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 132505178595529) (lf 1080995317913600174)) (node (node (lf 14832607389) (lf 14630469649) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 119311307448473) (lf 3187075)) (node (node (lf 125905692598437) (lf 14227767350) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 123710025195727) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 12483231802) (lf 1384489) (lf 1384489)) (lf 97926681115943859833552900) (lf 123709890961569)) (node (node (lf 663569) (lf 3424633) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 128108407095464)) (node (node (lf 88520954912905) (lf 12482723847) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813353) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 1810525) (lf 3244301))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 123158724870216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 7181459523)) (node (node (lf 84672462880915) (lf 139269) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 14027432133) (lf 7584178221)) (node (node (lf 10404368998033204142098) (lf 835591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 47834326425623) (lf 1024093)) (node (node (lf 1335331) (lf 109962437656616) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 139103322218715) (lf 3375385))) (node (node (node (lf 7379454313395251101828) (lf 3244383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 14630469718) (lf 129205167038635) (lf 129205167038635)) (lf 57729259986953) (lf 57731273252903)) (node (node (lf 99516339658901) (lf 14227767301) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 14966972615) (lf 62129856897071)) (node (node (lf 4093878293) (lf 442385) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 48934106505241) (lf 8389599297)) (node (node (lf 55528357437477) (lf 12080300084) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389105) (lf 9298167940976811344028) (lf 3227943))) (node (node (node (lf 647185) (lf 3539303) (lf 647185) (lf 647185)) (node (lf 368677) (lf 15033221216) (lf 368677) (lf 368677)) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 87421443301523) (lf 983045) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 132506252353741) (lf 7584211025)) (node (node (lf 2080595991) (lf 15301640209) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 119311240331416) (lf 3260675)) (node (node (lf 8412490009117514285188) (lf 15301640246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644342851) (lf 15101321375) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 12885606464) (lf 57727112241161) (lf 57727112241161)) (lf 125907840311491) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3539321) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 981897982156300482) (lf 7449960491)) (node (node (lf 119309428072601) (lf 13422362631) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558553) (lf 121510599237829) (lf 1666398938913718322)) (node (node (lf 87046201075363972919820304) (lf 119856968712216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971869) (lf 51133398294605) (lf 3211535))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 131954818023496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 7047258181)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 1695823) (lf 8389484621)) (node (node (lf 120407060603027) (lf 16107044871) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 12617969311018801217558) (lf 2072764)) (node (node (lf 3422871587) (lf 123156577386536) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 9887797121271134814212) (lf 3440993) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 15704342614) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527527676485861384) (lf 13208364209916567371814)) (node (node (lf 6641530511650192507012) (lf 14630469637) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 1712209) (lf 13503521126143398363182)) (node (node (lf 10537361557) (lf 12885426193) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 53332287332377) (lf 8121098337)) (node (node (lf 88255274378863047984037892) (lf 12080431156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557105825) (lf 1826911) (lf 3522857))) (node (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 138553498501216) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 1253401) (lf 139271) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 95509714830349899919622172) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 56627600613411) (lf 983094) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 1843297) (lf 3391803)))) (node (node (node (node (lf 172037) (lf 3408201) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 12885737536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377215173) (lf 1013430876934635680)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 5436448837) (lf 15973834954)) (node (node (lf 7969822186296669536392) (lf 704519) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136281) (lf 120960776315076) (lf 8389615723)) (node (node (lf 123708011454623) (lf 128653061865496) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 13134550210374361710628)) (node (node (lf 46732801187861) (lf 12080685108) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 7449731143) (lf 7584129069)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 105565532881048) (lf 53332287348821) (lf 16980345020)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 35738356260913) (lf 139103322218709) (lf 3178785))) (node (node (node (lf 1417349) (lf 3391845) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 123159932829786) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906183) (lf 1908841)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 101553901350691461298487312) (lf 16175194319)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 66526963769369) (lf 1729450434685173824)) (node (node (lf 99517413499043) (lf 138550545711156) (lf 99517413499043) (lf 99517413499043)) (lf 869299194305118368) (lf 53332690001951) (lf 3326257))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 15301804132) (lf 846773498580123812) (lf 846773498580123812)) (lf 58829979623499) (lf 66528037642281)) (node (node (lf 84628054144109948558278664) (lf 10200743943) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638307581975) (lf 5704933395) (lf 132507124957392)) (node (node (lf 14966595743) (lf 983057) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 121510733373595) (lf 3383707)) (node (node (lf 56628003266595) (lf 116560715481146) (lf 56628003266595) (lf 56628003266595)) (lf 55530236715075) (lf 106389051217826615441096736) (lf 3277117))))) (node (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 92370185240710) (lf 12483084346) (lf 92370185240710) (lf 92370185240710)) (lf 55531042086981) (lf 123710025179297)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 16912449638) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 119307280507029) (lf 12080701492) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579116744491030) (lf 6107586579) (lf 132506722107568)) (node (node (lf 14966579351) (lf 98966247473176) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 999920078253801626) (lf 3326217))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 116561655005256) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172895966150788) (lf 7181492323)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14027432139) (lf 7584178277)) (node (node (lf 50031738740763) (lf 15033491552) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 7084274890716363292816) (lf 11274731560) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576148511) (lf 105181121531399715726917660) (lf 3227925))) (node (node (node (lf 110512261243017) (lf 3440987) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 113263053914246) (lf 15369535652)) (node (node (lf 117108257235091) (lf 12885426181) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 13893198023) (lf 1957999)) (node (node (lf 1286173) (lf 11275477032) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665770) (lf 66526963769431) (lf 15973728446)) (node (node (lf 29140078338083) (lf 105565196386356) (lf 29140078338083) (lf 29140078338083)) (lf 106115691421881) (lf 139103053717661) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 3424615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 14630715482) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 66528037642343)) (node (node (lf 47832446984211) (lf 15704563818) (lf 47832446984211) (lf 47832446984211)) (lf 101716973625493) (lf 132506252353743) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 14630920282) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 123709622395033) (lf 3195139)) (node (node (lf 125906229469349) (lf 704566) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 15101321435) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3490115) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 138550948364346) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342723) (lf 123709890896033)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 16107110512) (lf 11879702699) (lf 11879702699)) (lf 129206509461699) (lf 131957033337000)) (node (node (lf 101715631349909) (lf 12483354682) (lf 101715631349909) (lf 101715631349909)) (lf 31339772813337) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 53332555817045) (lf 3260685))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 125357748158536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 7181459491)) (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 14832771277) (lf 8389484645)) (node (node (lf 102815008792731) (lf 1106022) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 52232641372183) (lf 1024061)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 12953575611) (lf 123709890977949) (lf 3408153))) (node (node (node (lf 237585) (lf 3318163) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 15033172054) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485877828) (lf 56631493189671)) (node (node (lf 117108525703317) (lf 14228168788) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 16040714439) (lf 61030076833871)) (node (node (lf 6241361941) (lf 1187894) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 66526426882073) (lf 8389533793)) (node (node (lf 55528894308389) (lf 119858847760436) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389089) (lf 9298167940976811278492) (lf 3375401))) (node (node (node (lf 9961593105864873607174) (lf 3178861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 499757) (lf 128657893703776) (lf 499757) (lf 499757)) (lf 7969930299079227113608) (lf 66527500754985)) (node (node (lf 83573018345606) (lf 1089656) (lf 83573018345606) (lf 83573018345606)) (lf 101167217803412) (lf 132506252353737) (lf 7584210993)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 123159866572952) (lf 3326211)) (node (node (lf 8412526037914533249156) (lf 835638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97322144410151951708749891) (lf 14967070927) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112224777) (lf 119859653066816) (lf 57727112224777) (lf 57727112224777)) (lf 125908377182403) (lf 1013431976714764448)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 1053955576194228418) (lf 7181459499)) (node (node (lf 6789122479188201341064) (lf 13422878792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 121510599237781) (lf 8121032761)) (node (node (lf 88521357631641) (lf 123155503644696) (lf 88521357631641) (lf 88521357631641)) (lf 7084401006900703232156) (lf 68725718605909) (lf 3244303))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 13422755912) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151012419) (lf 7047258149)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 5436465223) (lf 8389484589)) (node (node (lf 120409073885339) (lf 16107233392) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 12617996333166656798742) (lf 16980345020)) (node (node (lf 87650737709102135901454371) (lf 125355600674856) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325087) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 1286289) (lf 3490145) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 16107044950) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 13208337187768711561254)) (node (node (lf 7822122132367603810436) (lf 14630821978) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 62127843434569) (lf 16175194347)) (node (node (lf 12684861595) (lf 12886089792) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 66526426865737) (lf 8121098305)) (node (node (lf 95119098552483) (lf 128654940913716) (lf 95119098552483) (lf 95119098552483)) (lf 106115288670369) (lf 53332690034775) (lf 3162411))) (node (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 15301656676) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 31337759301653) (lf 1187847) (lf 31337759301653) (lf 31337759301653)) (lf 31339772698647) (lf 5839167571) (lf 132507192074417)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 104576584816600607743361050) (lf 3482023)) (node (node (lf 30239724216359) (lf 16912449590) (lf 30239724216359) (lf 30239724216359)) (lf 111063963566275) (lf 6510338141) (lf 3440955)))) (node (node (node (node (lf 303109) (lf 3457353) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 128655746220096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 5570207763) (lf 3178881) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 6241787981) (lf 15973834922)) (node (node (lf 7969822190145161576584) (lf 1106006) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542185) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 68725987057749) (lf 3391763))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 98531217785703672605851654) (lf 128108474179749)) (node (node (lf 83417800140907063963435012) (lf 442373) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 7449862223) (lf 8389533773)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 48934106603593) (lf 1958111)) (node (node (lf 93469629776035) (lf 11275272232) (lf 93469629776035) (lf 93469629776035)) (lf 4362592317) (lf 123709890928797) (lf 3211553))) (node (node (node (lf 1679493) (lf 3457381) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 62129454243941)) (node (node (lf 30238247673875) (lf 15301910628) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 114912858317001) (lf 16175194287)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 66526426767385) (lf 1729450434148171840)) (node (node (lf 125905692565667) (lf 12482723894) (lf 125905692565667) (lf 125905692565667)) (lf 869299194305052832) (lf 52232909938767) (lf 3375413))) (node (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 66527500509225)) (node (node (lf 84628054252200188107210772) (lf 10201653272) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437260579666835947558) (lf 6107619411) (lf 132507124957360)) (node (node (lf 10671579287) (lf 1187960) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 122610245001371) (lf 3178761)) (node (node (lf 56628540137507) (lf 12482953274) (lf 56628540137507) (lf 56628540137507)) (lf 46734412128323) (lf 123710025212121) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p2463063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc29d88f7115e02142cf85a1130601543c487650ec62fdc5ff82eb08020e0c001895305aa2fea5fbc11305e22fdc4a74c0b8b1a1cea604c38d17cd301e1c68c058eb2255a601c5130a1a1ac427d8bf898031fa444e87ac97ff13dc2888bfd815e0bba5fdc7250e292fe647b88af010a02cc05c8ad297ef0e0c4a98bf58e4a0b3438a4bf38b661cca431c86312e52fc63538bef97be25ea225c535089604023b3c8990ecd1e2e3c5806e97db10ac29a4bdd81ca0c0a431c97710c62f725f4c2c506012f9e357898290c707044bb86210a760254049808f17ce1abc381870713061b1c343897f0e6a2fa411681f30caa218c3be88890e362fac4a5838d12ae0c5c4a74beb8622253a5f4c97f17ce188429d83090e3622243be88630ca6256c21a896297cf19844bf47d381761f4a5f2c78900a92f8e04a80930cba19cc5e84be18baa18625efc09501261c1a5eec6a712f52f6e27b8bd98176143a56bc76515ad2f5e21a853097ab0f8c4ab4bd39126217c2874bd18e0e25ea5e7c0bb05b92f3611e82410aea15cc092812908fe11f45694bcb87e612a42134b558e6a2d545a14bc989da1c1a5a1c39116852f1e2568640978b2f142e08732978b1ccc39a85c316852f0e57b8494978312c42104bbf8962109a5dec64511bd2eee3998735071e2b8e2dc8ae29773132c2608704976f1b742728704976b0ce40d2811e9767159c30d4bb1871a0bb257fcaff0e352ebe38d8bab175b15045b3481f90f2207a5c0cb8111c92eae59c888a97531de44494ba784f6019a41dc88f10752e9657485309747227441b4b9f973e23825d0c8d101ca22fa5cfcb2d11b92e763cc887310052e6e1c98734973310d43294b978b5a1ce25cac1e716892e4e1998b4c96930ccc5a4479d86ee0baa3b8c06f0ee21e725c8c36706912e3e431889d10352e361c1873a97170af45a047d58ef61f525c4c85b0c792e1e033841f0c8d2cb6010801f16592e1630f86529707187c32b4b818d5e237214ec29d01051fee3fd837496ff226c3f04b7d8cda1c6a5bdc4ef0d0e0af43824b7989de2dde343870690bb226c42e4b75871a1cf25b9cacd0f9d2dc642c87b296df16ec5b6c4190a392dae3ba888c96d30e0c1aa4b67804200743e94b6585c62d8e1ae873496c31b745afc4e70e052d760f386850c852d6e20f80668fa713dc28847778eee1f4a5acc7150fbe227443d4b5786fa1cd25aac5c50e652d4e56687de96a30ebc5624b4f8ee621925a6c2bd07c12c6e58d821a96970e0c39a4b49857a0f8a5a3c5a90b091f9e3bd87e6968b1a0c3214b43871e019a5a0c4ef0e0d217e3bc88329063217c43c8830967f0b7c59ec833167721643f24b39913620b259bc1e70c852cd620e864896670ccc0f3822e96632c244444b2f8866194a596c61f0c792cae40f887911211f3644387cc965316f439c4b27803e007416f4b1b96361f4a410c77910412c962de8732964710ec29884bf0ca520663cb888710312c863138714963f13fc2ef843b0a612c7640f8b1b8eee224438d4b198efa2c5e444871a962b2bfc3f04b13871a0f8a588c38d0e692c3e163836705b52c3631485010e292c2e162830d03f60b7c32b87df161322744314b078962019a582c4050c792c0e1c4806695db1c8c27c871495bb161c1a687368f2b2bb43ca8a6f0e3a2b72580c50d08560fe41fb4aff9136222a57ec0e901ce2b0a57dc2ff0caa1fbe3f78af990f221a2576c79514de1c7453a872314ba16dc4b588db0b72019c572c3850e692b7e057850e8f2b2bb453a8adf0f2a09344b588db15ca0e1c0338af789561cca572caed15c92b9e3c48ae695db1e5456f825304aa09344b5892711b61c7c52e84930922122c00b808300ce2bb409f83b702ca0d52576c79515be094c12a896b124e236c38f8a5d09262bb400b8af5827e1612579c77710bd2bc6072830095df07ec17f4aeb8a66143c574cae9106d2b9e35e80548f2b2b9c4b5892715d629d438f8a5d027a1e5434e4aeb95d61cd2573caeb15de162c5734aef95d62b7c1298ae712d6249c5764aeb95be094c4b58927069e2bac53a871f14ba162c576c5f10bde020a575c37d14322bb45758a7095db1b5c34e4aeb8eae29ca574c77d10552b4600181d115a12b8e2db806695bf249c4b58ae315be0edc1ad4adf92d6249c56f813d15c71e5434f4adf95be2b8a573ca5d0e3e2b9639a8a7495c70d4c34f818112d6249c150808315c3132c3514adf94ba1c7c53a86a312d6236c0ab838500ce12ac52e871f15bb1ccc53a47958dc61b84041478b8f2a1da602a87690f152b6e364865495b31a9c5374ad78ec6000a56ac4930d452b4e0018ad180aa1d8c44b8788959f2224566c89d0fd12b2e1c2873a95931244563c5ef0b012b161bb8354958707fc1008ac1800601bc3b388990f292afe3ca806e957b1ae45384abb90f622744444ab987e61a7255bc1c10c8d2ad620b8646956710743204ab181a2148a557c0d105dd2ab64ea866713b12aae19189e095532784553c32d134d2a965218667148d2a8e5518a4f0ab628a2551c5470a9628b2550c9e30a96279a54fca9d13c20c8c4e14a9d86220c5c4e34a9b953629f4542865f151d2a6e54d8a770cce29ea54dc6610ce62a0a54cca510a8e29aa54aca95152e28ec2a38a3e952f154c2a08a4e952b292452c853d14e5) (ReplayFast.packedGroup 6 0x45c2b2830912c6256c4bf84ff0bae30a438d8889113a20dc2988c27886a25ca5eac97f128625ac29d875512f630bc405871b1112227441b894f12c613fc2eb8c1e91f71a04383410b8b1a309c4a989630bae13fc39380dd0a7623dc0498091010a01c447d88af129e03c4166810b0a6625fc41c883f113621643fa88450fe21d544bd8c1912ee2f34622834706020d7418b8bd4988b024c048839d073e0f844ab4c2781ba14ec049809100e223ec613897f129e25cc4b180f101e613fc2eb8565021602ac299895b07c22da441b866d153a2c62613c3af184d215e42c88569883004c09f8aae982f11bc4ad4bf7892a1a723becc1712ed12de620898312c612dc2ea858d12fe1d343a5874912ae25ac4bd85a912ce2fdc624877d129e1c7c27f8c45188d312618480950126222438387030cba1b5c38d89770a961abc4ad868112dd311e421887b0aea1c5409182c5059a252c5a88952988b2f4c621c6d712e6189c4bb4bf7812a024c0488bf6988312dc03a80710b6616f42f94c3f8fce0b6a61ec6c91877189c3294c39858a0b6a619c0af186530de5b182da986b0cec068834098670fe42914bd3812a024c3814b4f839e18f2589cb091055206640c806e960302ec16f488d83f61952433c1fb0e2a19545a7887c8fdb223c3f64775911e219a3b9c55901762f4c38d47659622255a2ffc09301220c2418b8b1312ad12de4af896309ee17542c6807500e217fc4b585f3186a14f42bc857b0e8625fc2b4856b129e12dc3b988890efa20dc29980dd0ec91dce04980910ee60f844ab831717a11dce184833517a2255a3b2c53d0122023c4458773105a300c0578117066a301225bc0f512fe253c29e84f70baa163447d88b312960c44616888911161d943be8773106e20b42998c0301ba02bc0568017035a12da3b2c4f71112222c3be8773106e20b45808530896f253c4a5844912fe14f427b88f7115e0214444888b111a1df43b98775106e20b442a85330a621434601809901d20f9c05e80030ec61d943de8825184e0eec0c885fd0eaa127425b84da984f30144bf4c21907e21643f84bff9072226c43e4aeb89ee10d4202853115d214322ffc95f12c613dc2ea858d0122023c2ff8c2715d625fc4ab854117fe2f44444888b0efa1dcc41b882d180602bc08c8c1d9862250a5ffc091011e0c24197811f12852f4604a80930e3619743ab8bd095d730d44af896312fe150461385d50b1a016402b8c1d128630cc2f38c2f0ba21c6c610894b01762ffc5754c218cba02540498091071a0f8c1ef83330e8a251c3828c209867150427b8c32986b257c4b1897f0a82309c27b85d50b1a25ac3ac8957183a250c6178c2d186722243be88371863307c4a74c2f863a253a616c09501261c6c32e875517a130762a084f7012a0244047811f02320ce418480af128e300c415882d0efa1dcc41b888b0a621c6c215865d0cfe30725d2cba51805309e06e895f12c613dc2ea858d012a02440478c27129625fc2a0853315d620dc05780bb0efa250c41588890242143418483f90e36197423b895b185319b44b94c27984e25fc06e896309ee0254048808f00e223ec2a08533106e1df441588890a1a0fe4078812106120cdc6144c2b8662308a614c71b128e197433f847712b5309e03888fb014e03ca575c4f715d530965d18888984719fc38d4c218cfa25ea60fc0e50a65307623a895a975320fc5d4871a983703943be88370a65304e60982dc983302540498c178dae1c0a60ac4f70a19304e5d187de97e32fc44bb4c0986ba1cea601c4f70a1d2f9e5cc897295771c5455d871a97c7016402b85170b952abe24b858a901719745ef477b8ef6202a0c7c18f12fd218e0728779859a0c020c7c53b031e1dcc432888b0ef2255c0e089770c42024c04789730cc21c6c184832f065a1d644a1894712d608b42b381f312c6256c21a86568ef307043bc8863128e2abc1848be30e352abe0498091011e08dc32e871b07c60e345f5894a90c7024c04881cf0cf2252c1c6871b06120f8a3bcc1c112ee18844c18779128e2f8c04a8093011e1c6c1848749045a25ec0f9870312e61e2636386548ef319e438d831b129d063e4bb8863128e073c4a5818f0ef230244ab477992ee25fc3c486af13061d64592896a831f218c4a38789039e252c0e0818f12860344178418f90c6251c0e7894b03820bc44bf853b12c6218c4a38679155e0c2438d88930ef21ecc444877d0fd21e240578bff031d083e2808ad6831f0c2429d80930122040407f803f041e256c2b0896b031e255c4a78305073a0f7a557c863128e073c4a581c105d61e244b1897f10c6251c4bb8be70a7619e40e081cf12962abc4a183310e36224c3bc87b3180e25ac2b0895b007e0bbc057810117ff03944a74bfb81ca2fe61cf830097ef0f843a287028f13258c4318947039e252c0e281cd10fa20b40e089770a76015c459895f09ee1ac45fd896b17ee2ffc1778405015e256c287856701ae025c3c44bf792ee20b443e8863128e07340e281cf1296258c4af862109ee070429d86af13062fdc4a18c130d62300c287840117f1304e4bb86af130630462c687328f1316340e281cd11ee22bc04a8091010a100400187630eca1e2402a859912ce303e2f3861897f7257c27b81c10a7617d42b58bfb181b18ec2864bfb8c42)) (q (ReplayFast.packedGroup 6 0xc24524833913220ccc3d989ca8fd30af434386fe8f670b141a1895d119a24643288a3b0a9e039438d88911112224c43c889d10b221a43f488370f660c0c1808289148631c4628843b087231540b58b9c98ab040c07f804501621e043b3c7670005312e63383de8ca31b1c3a385d51476290c2a780e50e36222444e87e9106e0c0c32885369027221c40947e193ca257c4678a3b18b21a1462f89cb058a31544c8830f18ba0adc524854f0e36222c44d87e118960d741bd82db00ce070420d8644989731643428c5d056e257c46783dd06aa054c6254c638382192262ecc590d0a257c46783db06f60de46254c5593ca316462f89cb058a1a144af88cf008e292462a83110e36222c44d87e118ba0adc625837b033e0f7262ec3db18c608da62cc9e514762904635899101ca29242a7831d0e36222c44488931136227442c87e10fd21ecc62c8c5c98df306439b48119132204262ec9e507b60f841ae8377031a272c63b82c505b631741814c6b948231bc62cc2bd18d6291a62ac047119e2a5462a8c5898df29240238a4113ca28ec1dd834312ba24641ed83e106ba0ddc0d289cb058a2a541888c6f0e3531760e08c5c98ab159c0d2812118aa0f72637c88b1122222444d8879113a1f8443487e905b6070411b822d0d0e07cc5218a4706060bfc30f80e918de195263cc047022d31de01e80471322039418e810298ab029c62a4c7584e60d4a639c6af148931c60ff862b0ca931be36586cd173b01bc5ce83a898db13ac3834c6b8d7231a65ab8a4a98cf316c1aa4c6584aa0d4a631c35d18c3070416d4c5f83ce1e7262ec1f30459316e0bb8153035131665248a3b0a762a542a78991008e2ed2628cc510ca5315e15e86fe988f291c6238a4a98ab0ddc1bd80d898a713fc51e4c518e1e14d2627c4ef0e09313627587009897019c624c41b0c8114be2978302902f225c40b4c478d722902622c0e50a9a14d260ec29b04b1171e2e385c500cd30662e085c300cd305e0318065072d301e29e8c14980b0c4c5ffc2cd073e0bfa5fac87d0e292bee3138afa853b00e414e4bf185661b7c3824beb804a00a42914be784f20e5a5eac2930e052f4e16382c513bd255e49d808292a7187c3108a8090c72fd45ff8c1e8f27225c3c9482d87e6125a3d5c71517fe14c20c7c0250052149202bc97312c602142d9895f09ee16b454a896b12fe12dc2c680570ad6063c2b440eb80de03ac3cc88730f55063e4bf896f0eb21d544ab897b031e306422e8bf0831f25bc4bf8661012a024c048808f17a21c6c44588891136227441687e10fd2143c0c7850d015e0fe4238868b06720f8c1f08117071a0e7406e894f17d2252a0c7cc19031e1cd41ae838d06fa252c4a98059858e0b6a02bc96f0cc2257c27b80930122023c0388057116601643ac895710c6250c5e98bd517ce109c5e580130b1605041d7837d07bd2f565ea80dd0a692f4e41c88371136227441688890a1e2f4c38d4bd58c3e02440478119023e02bc19a8339129e252c5ea894697cf0254047842b086a305a5f1c2550d4520be447882e97ab073c5854b4f8c3e19945a747f3901a1fca59dc74b12d517fe0f38646810b12dc04a809100ae01640428b3b17aa16f44b5897f0bfe2c3258cc5310ca623de57c883c8bff25fc4b988f712de187c3308bd50b7a25ac4b3858d12c630644a789770bfe1c8c60284ff0bae151c58c8c4697ab021425b80950122015c02c8bd491ef021425b80950122015c02c88f717ab186c2e74bd3815e0c2409048f792fe23dc04284b7012a024430d896b17a62c3247bc97f010a12dc04a809100ae016447b8b3b8c36172a47bc8f70b7a25ac586c75512f52bfe3408ab291ef021425b80950126024430d870712d61974340868312fe256c4a3855b11ee252c193871b112221e44348be712c523de4bf8c070e6902160428962906720cc59d82dc915f0fe4286480b95fe20b2085c88b0e3502164bf8967021612dc02b80590b1a2f542ef85e117c602142e8422985fa1962042c2290e8e253c4b980851016199c4bd40858bfe0e7429d88f7010a22bc5e9897b0eae255c1d789530e4e0b3438d888b1112226c44e887d0fd22c34576c30115fa0bfa2ffcbeb0bfe252a114c95f09fe14ec576856704522f465f58c1d129508a64ad8c290e36222c4488889113621e444e882d10d220dc601850d015e0fe4202896f17ce08a23cbc79700dd08a64ad8091011e25cc21a85350c82191c06e868f0452045a576c6c712be13fc29d88f7012a023c04288af128615b46178c4512ae1d5c5e8897b1116224460c880b1886226c43c897712e620b443e88691806143457686530caa02cc1fc83e7085606d400184710ed61a1c44389470f2e07e40374c458a7631244bd8c4510c730bc049809110c53126617853b0126024440588638ee61c6c4a58889071a22741ef87e910c52f8e085853b096e15842b185bd12b6250c4c18be30e921d344bd895718521c6c448888910f2227443487e910c61d1c5f3c6c718862f9a431c39d075e253c4318952984f10d429a4bd5984e2f54405897b188b199c4b94c2797d6252c5f18c1d8bfe253a5f1c10b00ae01642e88563185e250a5eac10b12ce13fc29d871b1112227441b8531184e256c2b38c1c821714ec4b38091011e015c02c896b0b96173c5f1810b17aa) (q (ReplayFast.packedGroup 6 0x1cd432084b102ca172a660c1c10c8532fe26a86c70df932f60948ad2997729ac52885d714bd32e625a879292cf259c007800b001a211265bc40b0006205265ac6a7152132ce2ce84070a1932c64458caf8c3e20fa656c9cf0bae2732655ccab065a0c8c4d24cab93560c9c4e34ca999520c6c19389c29953269418889a6863f0d7c18f4ca7859a0bfa652ca730b22299a651c8590d5e220a650c0d307160bb264fc0e50a6d327664e89a70662262264ec31d0636261264dc9f119331abc4f64c97866200fc10f417d82fa06a264ac29b053e06fa649ca7d0d5e2a2a648c2550d3d323e340864097eb132434e4aeb8e421c74504493f899a111a49dc71f0e3a298a497c92f15121abc53d4937804e0094177491798420c0a487c917121d24ce0c380f28ceb19d433e8a7c809b023c026432b8656269c18a898486570cac1898988925f1aa435c8a789257265407289e8922f245c527854f132d249e2e7851c9247148c0b1851c923f1c7c3908a00923709c434f49178a8e15744c94913910e151c44e490f94e629642a489a0921727444e6854713b5241e0318140920720fc32b852d060523fe32388b3837622ca47cc1cf161d23ce2bc869c863f0b1c18f81cf05b5235e24983f6916709cc0f548ab9572107c5fb48a78a7e2baa00bc8eb002d2276469889c9137233c44d48999192226244bc8c1112d223e479888e910f236c443488591de2212441c8e711052206465888090ff22f443f487b916e21ea439c8e310e5216646f8858909f22e44274849918a2122422c8d71089020e4598082908722c44214035804600d2015c8a90055201600c8804809b008c026404980460122025c0230095010e04380428083021c0204045810e0112021c02d008501060168040808b00b402240839156020a007c00f0105003600680828017002c0414017926e005a44ec91f002d226e48d80169133244c00b48979216005a447c93f002d221e4938016910b24ec00b48839266005a440c917002d21fe483801690f723fc00b4873925e005a42cc92b002d213e48180169093243c00b48459246005a421c8f9002d01e603c801680ef01dc00b403b8076005a01cc039002d00d601a8016805700ac00b4805914e005a03dc07b002d00de01b801680ab201402a4003900a000a3eec8050fb91e1e402878680df213c0374785909e1e123c7c8730f1d1dbe439876e8edb21cc3b647cb90e61f2a3b5c8870ed51f2644387c88f4f221c3d34783910e1e0a411c89910451f6644c87d88f4b22643d247d7912e1f5a3d0c88f0f4120fe44d8bf4814b226c052480f913621123fac89b0fe91e7e44e879e8f3322743cc480d913a210a0dbc80d036d1fe640687f88f6b20343da43ef90b20fba0a8c85902a11e4642c87908f8b216442447c390b220fa38ac8850e291eee44187148f4321fc38a479f90f61c523cdc8810e290fbe40783ee836f1f140db47998f8606da0a8c7bb02a102963cf80a48f231e84052406f8f3601ba3c7c79900dd01563c880548f1b1e3402a476f8f1e0152001c76f00051db63b680028ed71dac0014c5f8cce197433789bd03ce19b459a8a34979b1c945e64afd805e2bf2561c03115851dce19487728ec7007c3b14baf8a822eba155c08b05550aa604582a8832302240c84195811206520c9c0890325030600e80c083a7007c0e941d5803e0752101c031040510f6019843c887f00cc21f440b8042102a204c02108111036010840c8087006c02140418036010226ec08d09b9136e04684da808b006c02240bf803a02fa62dc33318bd2f060148bc0977f00a45df44478076111a221c03b0885111601d8444884b00a4212404d806a0132278c09509e113d604a84f489e7025427940d5804a035206bc02501ad036601280d88583024c16042bf81260afa161c0930585069e04881a6809300d4024404b806a012a0d4c091035103c601b80f081df00dc077420980720822079c03701e51086014842081b7009406d41ab812206aa103c039040d082e01c820a884f00a421344238052108a214c029085107c601381f083db009c0f641ef804e07ba0f5c02703d52f2e0488c5a905b12a441647c780522f2a3b1c61f0c5218ac00181d50ec6225c3e34c8d8a9e307a645c06507353226023811e990f12442c04c8589221a8a590c6190c2606942b6487d913621f45904c8389221a7263fc19f07c531f637f84c50e0d19461d786509897011c23a4aa5861e2bc2328cc4b057a19445528a489897194432e8a4318fa289c5248aa519060ce45a0895f147e31fc6254c8387b60df45a08a4b19031d2c51f4c7f8e960df45254c7d8ca219b45244c7b808e048263bc1e50c8531be0a983dc98d30914151487983060d52434c4ff147520de12683528f271e4c03747b3890a1a72328c9e514921ecc5138a3b0a9620dc1848339066626444e580e5058a194438d483794921ecc5138c69147e28ec2a589e512be233c6378a4b0e92291c15e83db07c20ddc0d289cb13220b14188871b01ca19463288891111221e444e8a4310d220dc6284c6f86fa0f6c15b8c6e98d329243a58c6898a310d46284c3b886a30ea1b9c5d50e8d0a36146828b05fd02de05b837305b931ae630864898cf1c4c1814c5d83760d4a62cc4ff0a61315611386468fc3164451e47b3841a0eec4f284490fc2) (ReplayFast.packedGroup 6 0x36ae0048007000a36ac4394d3b800e0024002888512260c4416283b302d21b1c45888a900b6006402f871b111622444448b3915f22b345d18d3b119e379c2c685cb0ee633e42f888b7033221cc6388deb1bca062a6f5cc71033205a445888a9004a008c0048007003200140bf813d022e231419c884f03f619646538de9874a367a6f3c007001200146da8dc89a7705a43638beb11c600240038005110a0c44489871b11122e8c4488af911b622c400c8c711bce22dc2b288cb1a7610d42ed85350ca619643148afc9bcf224c5b8888917462b340038009000a221448988db06220b1445888a9003203d40728c1f0ade0a2418185350bb611240fd8d9f0f2602c43bf8045020103be46088e71b6e00240038005110a0c441d986c70bda21cc6d58dc70e3622245d180ef11362fac2b1856110f6232c6eac435188903be46083110e36224457c8c7111122e8c5668893033a0b140b488b1115200240038019000a379c6ea887b01de039405d818b051214d409187911b3d375601280230ace232c21a85350cb203740fd8dd5022d379e188871b11122e8c566888b16720b1445888a9004a008c00c86170b1a1dcc67c88b70232379606e82891b3e14d26e3c029004a002400380050a7615046e34dab8052009c6d54ddf8176360a6dbc029004a00240038005110a234c27b8db69bbb002400380050be2377a473cd4711cd36c63cf888891cf377437188e70012001400386df1b6137766a38ddc9bc70094013838d05e137861848311126e22f26efc84509fe234a6eec0830dc2239c0048007000a1b746d84ddb86ee0d4a6ecc6c90c4e219a6ebc2950581375619c88b89ba7009401181a50ace04626e8c5411805373e24e849f1829373627c87729aaf069430b86190ace355a6e5c87d11cd3726399888e9b8f148c44d4dc584a61a7a6e1c4ff09ee3706422889b0b6614926d5c6611b5536fe27f85729b7b13bc23b4dbb8eb222126dcc6df0dba020a6dbc4ff1136211429285b30b52223c6dac74b11b5144e41985129b6710d461e4c1389ee150c05d8c13183d36c646f86a7002d36be35c80169b5b101c2008ad29b57191c46f4da98e9e005a6d3c53d09ee307c5748bd89b4b13242c44da383f618a418180e70ed5368606882ec91ef14d447b8656971f10d4338803f0cae1ed65c78452878307ec07284350ce200fc622883d10821ddc3da87f3043a040c1e083049b3f10e421d8ac0872b0e4c1ca8066960f1cd43998393072a2c1a5d3c7350e66190c0b28ba6998b0e146624d9d8fe61c526cdc4f90b1e2f6269fc4f70a8634fa6ccc4f70a8602ec41985109b2f0fc42234d9589de18726c9c8650ca936461aa835b04ea0e6a6c7c35504ea0d6a6c6c71105b5362e3ca87271405362639087951405361e4b5800d0016221a568c1c915a1361631282c9107d360e1b3859705ba2cf4287479d866a1e72144c30105120c0a6c0c501085a14d26bfc0b105960b725adc5210a4605945ad4b0399422c0a6bec6851af7011c2394adb8c4e2b6a6bcc63f096535de006800f006d35d63408b349ae707045874d718abe153452c4d6f89da18726b6c2bb07bd35ae27c85749ad3128c31e4d6785761c0a6b2cb1505b9358e2a08ce29ac306c413182429abf19cc4db4d5d8d522a2a6adc85f0f752f3e0d2861686430c845e74d5989ee26ba6abc4c109e53556314883e9aa716a42904d5184ea1a7a6a7c403089d35166a38bc4896f12dc6a24d4d804a00a446785bd0a4d12de0488095096e18726a5c41f09e535262d687329a8f009c01486469a8b024404a861a9a8700cc017853485031dfc021421f843e086c14082aa9a8316542864d3f8176144269ec5610b52340269dc545086a194c3878530850b0a14145821c9a7307ec6534d378c5607d432a4d3587e612a42114d33886a113a698c7830f19348e691844e9a5f13e4286428385060872696c6b914d534ae1928bce9a5310742914d278a0214c2692c6b91331348e5d1881a9a4313dc2984d179a2e160268fc6471a3322cc35145938b26346268eca8b0c4229f268dc6a71515346609285749a2f060c2c44d1583221e3c3e04d1382aa02a406a4acf959e329a688c6810c85343e34e8d0d894e13c222ac40308a9252e4a5800b001e003443f47e18b3e1f82685c65d0c8502860b680a1025905ae0b8816b0205342630f86650c79341e006884e9a0b003444240998132140c2994ba1803a006c5d081009a07122c2784d01883a147267fc05906c633f60e18ad299f7105c28e4cf989fa02d42874cf795f21e6a67ac4bd0a610ffe3c983ff157d33ce31089d687ff2f941ff876699e31a0437f41bd837a095a677c043043533b64198c0299d70a14145821887db0fb441f43ff89f60ffc2864ce98a1a0fe43234ce78c422952672c24b0d3d338e27b853299c313dc3d04cdf858e0d9466ec0bd05b9336e007800b00713366264882c99af18ac5604cd5864e0d8e16383628f63207c3d84b5396a60c7a59fc0bb167e2f662aa8bd899a7141c3b54cd192e224b43c54c33839e21745bf863d18660b7a667c0af0a4533363168ccb8a0a20fa664c1f903ea2b02663c3f90c812f1e5e384f086c70d8c0e582da97872f0c662c5c70e652f0e39a827b04ea191c34f86a3082e132c5e14bcd8fee211c5e6834698c70fe46314cc38e66)))) (q (q (ReplayFast.packedGroup 6 0x1c00287828ffb06345f0436d803222f402f88c911820024003800506da0b344248383111e1d344774383804a009c1c182f086db0024003800506da1e0e44288c100be23241cf8849003222f4012802705e20e0c69d47398e3a21f21b6c36d11dd12e62a18c1e86db009c24f805f119200a40048007000a1d643a688db111e353425c87390e3619741b688b918022ef239cc49f000a001c0048025004e006445e82ef11822224566830105fe21cc0fd88b9066e21ec322c0e5113912e60048007000a150444e449f803222f4184893686db19e432288de86d713e42cb850e80bb037402e401980be232400c88db0012001c0028dba831f1f240ea4019800a002400380191139016e12983b506b5006642288cf1182063c45b82c500be23241858009000e0014442854100b6159c22a871b11122b34041801907420bfc10088e281070b1418583a301d20c0200cc05f1192230418582c5108a233c0048007000a22142a0818f116e016c2b384550e36222c5bf82a911122e8c448881f119613dc16b88b11152009401180830f022afc21885310a6a12e406e80e7089e114c20183fb0082083419d81170c1a00640e5c73905b5006645888a90032071e0e58cfc8107017c46488c106160b1442288cf0012001c00288850a82063c45b805b0ace115438d888b16fe0aa44448ba31122207c46584f7116222a400c80830efe1e0c3c984310a6214d425c80e7089e100c1fd878d0ece0dac0e382da85530db466e40838a821c6c4458b39116200240038019000a020c1ae836f06d6223c154876888ab232c01480270cba19dc5de40838a821c6c445889116fe207c16e82db016a22c4454801908aa1d9c0e181c70082020a22ac8b100320fec2168c15089e114424f87fd00810aa62018c0b1829020e3b48dcf08a901760c6811880b70b5c02f818f116e20d419d820d108a233c0048007000a22142a084f711820b14464830b0eae1d34475888f172e232c499818d033636e4604839d10e636ac38d888b111222545bf8acd0ef60c0417f80e904021cd41ce82d7119222c4454805d00b60d741cb82db078a0ed413282a9010632e43ed4c098012001c00287471b561754439871b184a2f5a499c0250046001c0028027023203cc499807d030a186c3a3820b0dea1be41184c018012001c0028de50cee23ac5cb888097d722245d18891103e10d45eb844f0baa13543094b978052008c3438dbc908b063c45b856317d520d60128023000a0474090817901e5063e0028009000e017c46488c1061622140c7858d058a232401480250012001c002874d111e30246d5852511a6233c2a080bb1aca1c6a0c7c009000e001444288c105ae017c07a833d058a23241858023004e063c46780bb0ab22e5c42284f90ee6143c32e882b106a2b343f382dd05be0efc17f81f3042208cc45c4b97800a001c004805f1192230418582c5110a063c467874d111e300446d8b9706ba20cc44e4d938e46189c3dd418f9802236c0048007000a221402f88c9031e34ee3a6888e980300240038005110a017c3ac88c8927f175c646444b89ee150c05d8d9905ba1f7c3f28ba316e2112a419c0bb0a8620cc5ed473986ba0dbc39c888e90ff04046008302900707ec6c947fd83961da2322c029004e1974322409b813604aa39bc6830c910dd61ba876f0ff9063e2de818e868b187c3d542fd85de0f1c178405f800a001c004805f111e230469d88851bc236ac43988d31266371c38d8889174636d42ea8009000e00142f3884509fe307c5eb88b71ba62202077c7f30605017e460805f1bc223ba02fc0050012001c4428007000a002469d88d30baa230402f887b1b8e03bc3e188931b561c6a077c0e5005200940048007000a307c6b182fc80bf001c00280091bc621fc46082c51a7617540778029004a37ac6d58873127e234c4998dc70e36222c448888916fe2be45d18dcb0e6e020c13f8dc300bd0bf627f8dc080bf2e8c16283bb116222a401480230012001c00c805f000a14cc2988bd701d2039c17e843b1102367c3c7806f1ba631c4315880310ea20fc1d48725068a1b4c3cc86e70386072427a88b911be1a142384737800e00140048de310fe0b142ea88b11152016c01280230032017c0b481990bda17c46ee8119022e14cc2988bd70672039c440884f0aca172c39b835d06fa0b6c46281c31bd1372e2ea805b0052008c004800700be001426185ef0bd6211427f8bd7110211bc2b285cb0e6e0df44628bf50e4e372a6f5c007000a00246f1887f058a175445888a9004600240038019000a009c6d5887311a6371c38d8889159a2e8c17f830103e608040fd81ff01d2039c6cf88b90a620ce41168ddd0a020ac404184b5158534ee07788c1004a008c0048007000a009c69d887f058a1d1c1ce83b10766221446980f31bc236ac439820b1b8e1c6c4448acd05fe0c040fd80e5117222dc19c822d07a2045a6f3c6a9002d377e27c8dde9b6f03a42994d3b804a009c17782f1078e1d1a077c8c1004a00240038005004e221407788bd11a636ac6f082ef05e2371c4398333066a0ddc427887b118a07ec07282cd0e362224473cacd060503be0048007000a22740048007000a23044738db7110a01f4011802701de34ec32e8de511d621cc105866f11720af41184de58cba00a401386731779) (ReplayFast.packedGroup 6 0x19dc202844e9b8f054c30c4dc3849a1a7a5fac68717e937060238c089b7b0c744e14dbb8cba1bfa6dcc6a713a536d60d2861a813715dc2b9816f013536ce15787029b57188455d4da587660ec44a54d9f85760f8a6cbc2cd1575360e02b8d67118134362608d0c9aef03b403b4d6584e20afa6a6c6090e051336266829c9a8f09ec1a94d3b880a14fc27b8bd7107234e659c872d0a19349e1f88bbe9a2b1abc4eb4cfd938a0b344e14cd18956125a5fcc30b17f133360c283b89993162c2c0815902813316055814091b7015c00588da8fc31f8451f859714b932e63e3858b0b02056425885d2969f0fe45a74cb588022bb261eccf71879325e27b853d0f561c5421d84390fe62bb2621c2990d3d136629e84f70cbe10d420284d91a462f5a61cc2c509ee039405d8543061e2bc43f587f116722dc43e1850f0b1a03fa618c057001a003c005888e985f111c2398475095a109a616c3f908e530a635c8a569827011c11b4bf5808e08d25f7c29f00e3015c03847658eca29fa5e8c66b1bb10f062a683c096ab13e45e84983858a260a2e6c05702aa019a2e4c5c900c61732134c71116a9007e00f826887830c4c1e04bdf8066367a5e8c2c71b052e3e0188cc896770b1c6ef4b0d8a9a2e3a4c1c30f182525fe0448d1492ef238466840418a8601022c9c7270b2525be3918ccc92d713445fa49638cfe325a14bc6691b6506f614b81bc8c8b06ec322495b8d722a0a439c057001a002c00788729197015c006800b001e22623b2ccb515190a7602b829c80e30034465405792fe015c038896b17be2c3202bc76512b6015c4b7807112c625aa4b9c41d0a49258e3408b0c92bf0b34181494f86de22a61858c388ecb25fc454898300e225ac2ad876507f22f44399807112d616344b18cb9185a257c4458b39180d22a6454897e928f02c416f47658eca015c320896e8ecb25fc038896b161a258c4b9843500e225ac2a2865d00ae25bc341894f128e1d2c3ac87651305251e4a3831b03f6015c4b7871b11222be43238657167622cc313897696771b1c6218654954b02ec18782dc92f703444a1c33705dd22a60388b3a8efb03bc43641f1837607b202bc05703e11de61cf8778896f0cdc2b280d118f507c64c186b90efa25ea02bc63100ad0256162830281231f7c16d408f858a2a92042c61f0ca901d611b8235037207c2039c28b157d01c6042808f12be0254048807300e201d425b853b0ac615844bf894312c6256c6178c290e3622245d188a90c32259c2ea84ff18610216047895f0b520212049c5a308061432047ccc5130625fc047874912f5023e4b9809501261c0c5f784b70ace256c4b1843517be19744bf84f70a760254048808f0d8e310c58c86530baa21944358af90c322ce43e188910b1a14d438d850f01ba0c24057811697df33144c1897f0e9225ec28484b70ada2fbc340877d12dd2fbe662898312fe1d245f74cf58dda1962428c77110a2178a677c4bf19e933ae0f082f099bb331c2864cdb81ae0bc2669c4930b01331639985ad010925de34f8976997316cc0424c19827e16223bec09501261abc3be405780ae1cca607c66f0b2e1dca605c83f0fd62bc2604c121023e029c0794c0181a214825f0c4751b2e11da0e2c889159a1c3418180e701ca0bfc0b8870911222be43bb8655086a0a346cf8793038a1dfc6774bdb85d62f161bf838100cd2f0e1aa835b02ca09d40334bbd8a862f6a5ddc50519a52eae3998ae511812e9e27c855715752e5e27785610c252e1e4a7800d0016003c44b4b5b857a1c1a5aac4fd059e1daa5a1c0cb01a6050a583cda50b0921ee4a1800d001e002c43d4345858a0d12581c2c506160bfa571c16101a92b4649b82ff060207ec072899a926f294c69c89fe926711945e048ef8e4e20fa475c3e71a4d00160028b0691c7001466248df800a2c0a1cac0050729236e0028d7691a700145d348cf800a2d6a465c00519b523260028b86918b00145e14079800a01e203bc00500ed00de002803680f7001403d4039800a00e201dc0050075171e00285c69183001460c48bd800a2d5245cc005168522de0028bba916300145714067800a019a454c0950122303a427c56501a921162b28118906b12a424a47fd82ae05023c1c41f0a49191613982568977056c1ef449f82be06a222ac005178909a6203840115a1073630f81cd070609a21fec535097614ca134ccc9157e08641348768870707e4675865481ff14cc3fe80fe839b07340e28ad286db0b1444b41af9756144202fc43509fe175c298404181c61784671402987fa188c31e40278efe0102012c4ff0bae14ca011c4f70a6900662c084d10d39002634a8346800f06d40d782da800b00146a388de800b1e0c4608009000e0014442836d0a76127c00c88bd00be232401280270e9a1d64177888f11b60e0c4628023116e0cdc2b3884f08aa1c6c4448acd1a7221ca011c8c1003222f400280070012221402f88c90e9a223c1c188c5059a1e0c1b6853b093e008c46586770e36222456686450601008e0128027003222f4177805f01ea0d044608005000e002444288c90e9a223c1c188c5059a1d6446d883511d61e0c1b6853b093e00a401184ef0ac21a1c4698471119e039421584f70602308429a44fd85a213f441f48358012001c002888500be1d5c46447838012)) (q (ReplayFast.packedGroup 6 0xa8414981d70e05160e51985571489075e23084ad085106fe0df81d71d6a17a20dfc1d71d6a003414c829d0b0618fc0df4eb583123ace0c085849d631d94756c29305421c0a2c1cb9100fa160c00a80111ce6050412d80631d57161c211458383ae346c2c14ea9849e06fa68dc3b5076e0032621ca8f1a3629f22f4c3b50019160e0eb8ea908c21194755863f0d02160c4168b91001a17a47474b918542310a2c1cb910b0606247564eaf8bce3a1a2c1c58302623ab6006829d053206fa755c015084e1f1c0318b909d530054210806309522e465c88c35831206042c14b91802205042c44b07941e110e50286af1411096e0aa814084472a8c51b8a590a8a29ca0ebc44303ae020403f80110bde2b242c08b0709060504030815502ae054c12d82230b0f11942904225858e2e42111c015084618fc61a868f037e089411183e30771110e00a85870886120c26084c90842119434086131d1d3a9e3548a929d4b189c32a4ea3948e13dc52b4ea1948a189c5214bc5978a26d274fc9ff09ee27f2221c58703ae01fc00a80110bde110c0a0806302ae054c39d842108ca118434086151d0d161e0eb807f002a004421387c700c60504221c5ef0b0d075e04081d7160e0d44221863f186b1a0c1044443888630d40eb4e9d879a1c0a6d0c3351b413a6e5458a7d0d5e2a4a61acb07026e01fc00a85ef158e120c260842308ca119c343861300ce0ebc0d58521186a302468981dd83ba2f6a221c1d71d361a042f786dd08853a6e3e38ac69d332a4c53a875914493a5e3578a7c84cf29fc49e8981150e27044fb89dd058a099a74ac659146610d452a4e93950610d451a4e9192a629e43138a76841308240df4e8f8e663a1a6aecd5d151d2b763098e8695b30bac178833701ad0e1e56c8a6a83af17bc0eb8add09060e1a0ebc1d70c7e3a3c583841d083e0d441a681370d1e06fc033822304f93a3e0eb863f0bde02047478685041206fc1a885849d1f005421084a90b013a365488a250eae2a4a745c9dd0faa276a221c015084212a4256844309a5075e0eb834d160d075e34586891d162c1c20c8351026e019c0eb827d044606fa745c7c71d132f8c3b24e878e9e2a44549875514e91d9649787649b7327646dc89d69d0b29f4741ca8f0d722a4a2f4c5e902f61852740c45f095a108273fcac305fd36be6d788589cfb019c245869c9cf706140bf835a815705fc05580f29cf32a1c2cb8a60904310d427b844f10421eea73bc06300ca0e6273ac3a5074e2afa5bec32916f930f60fc86d10ca9206625684b10c3910f63138c3c838b07ec4488af9010a12f44448acd0e1a071418182ff051a10f40b888189ce72c1c41685889ce31c0c37e828f04e21a0c15f4e6f982a143427c8a4c9c5b019c7148e2c9cdb092c3514e6b8ca639a6598871a976713bc5d94e6789fe175c2a385309ccb078c1794e638d4e27ca730c9f30d7227da72fc6a913ed32f60928cbc9cbb1abc4fb4e5b993627da72cce1514a9395e291892301a931ce6398a409cab0ac41164e538ab2155c4c74e5182fa0f7a727c8b90e79393645c87349c9718143814e498d5e286a723c7c90f1939163578a769bcf379c441489d801e002c006889c9c871d644654e418eaa005a71fca150eb2293a71ec74d150d19f633e89b89c77019c20f851c9c731abc5194e3793761abc4e04e3584ee0b02719c5631bea1482718ce1d14a938be0f486469bb317a46ec4dcf8cc20c4438d4d4f9b9e353a716c0cd05d938ae2cb85769c530e2c1c480669c4f16142c081370916019a712c7ed0f4218a45764e239c46263418b89889c470cbc18e89e09c431c943918a009c3f1cd439985c5072938763548a569c3709d412d4e0f8472383a70cc2390d3d385e18f861f16b138563578a509c27296c708c74d14290946128800c9c1f1fdc1a34e0d86f60de40334e0b858a1ce21c3c73b070b0e1c1c280669c131ccc39a83850b8d381e1758c3505e138165a182f081231e7c0484e03886a1eaa700ce01136e19bc53b4e018cc219e44dc4dff94fe19e44e04bc394e6163c533405780ae2f0a5edc05717b52eae02b8baa800b015c00248e380ae238a46fc05711bd0e5602b83949a8b015c6a248d380ae234a467c057119d232602b88c8918b015c462400d80ae0032005c0570015003e02b800e8b8f015c2e348c180ae230245ec0571179115602b84549173015c45c48b180ae22c2024c0570091012e02b804a80cf015c0334dfd83a209bc16d4dfb80ae16d42d88066984f152c6134d0580ae003c682495780ae17bc2f889569bf3175c52c4d0796122b346ef871106052f164f581fb14d921e602b8bc48ff7015c0078d068e9f1d3c3a4874b14e11d3e539874f151d1f563a4874d14410ef60c4887884cf0c340fd86650c3e073c31e885b10c22c2456687d50fce021432b82ff06060e0c10c82db05be12f40b88267077a05343c987fa9a47348c29a4df78a4214942b084229beb015c2dd85bf00cd09a638682689be715145eb4df18b6216226f7c6a30d3a0a6c12b4ded80ae0034005800f109137ae3a0869c9bd30c5c5764de58532095a6f1c0570b6e0e5439a48b780ae22da6f0c0571892234a6efc1fb0ce2195a263c4c707ea12526eec015091e09626ecc0570916019c2d781310b0933160bf8cc49ba7056c0d34dcb8aae) (q (ReplayFast.packedGroup 6 0x1a1c2114ec183123b82673cce714a115e600c85791d3316a42d980db075e30e63a28e989267296c4ee89f7011e268a3a2c74514461d4c53947458e961d3450c457980322efc5e086810d0a118431f824b01b61974258858d07f215e42f385ad075e1d143ea8a4b14b62a4c2a08ca917a91d161d7887917b60bc41a0810f0c3515e674382a195ca22c2125c5151265036e06d8019049615e43a2869c8497036c150863f003212c46d48ec10b5e16a45e0893308c2019c5c88eed1dbe2e441ce83b9049636d46f584911b4a2e1c44e800b10f630e444d4eed9dbe0ee47148ef105d53b7e0bd861a9d83006406d8da905423b7c20e85b31bf63b043418e869d83036c34786d70d3a1a7c24882711d813b7e06d82a1003219745e086850d022e44258858d1dda0ecc45b85d302b2162c2488ede9ddb3a347434ee9865a2f526d4c013092636a2771c5af00cd036e3a180da9d5b292c27b8a5a81b7006477480da9a67292452c8a370a7e144e5248a0d1516296454289db09ee305431382c71ab50c965248a0d137e26844ed80bb064a0b1c28942fd82c6059417840db81b60bf477680188df727fc072898a878f2a3451c8a5b150e0a5c54842fd80320a8406d8ee10b6637ec28d85b5083a16a431f839d07f21974341804d04463ab426a8eab0df6020426083b90b16050466282fd0022097413e83cb078e045c5868ca90e362244444881f159a24dc771874b147234cc5434ee3945a34cc5364ead9bf63ab41d88ee51dc53ab67708ead0771036e150863f003219745e0893308c21a1434080da9de30f3c30d4eef8ab215044c940db8b1a036c2d68eb3916e3a3654a83f9000a3a347598ebd94e62a3c3ad8a229d6738fc6558bd49d1b291c51f875b14252f564058c1481b73a1c2d78bd51dc2096c2c5882d01020ee430d81a5079e0f2c17580da9b5f3a343eac7d5151e1d445114bd59d0e16341ce861b1b5e0f3c0d283cb05e62f547588a4b14b627dc4ee8c3913453ac63a48a47133e3a8c3b989d89b5f3aec7468ebd0faa283454589bf150a27d454782cd17a12f565248a5913ea276c61c89a092d71f54512875715210a8600c8eb117aa06242bc82a112d62ae4642c4d1001d25ae758801917aa15e4150818912d637ec12584b10846118464285b3031217bc6d74c8583121d146b383b892d72efc4b5800e8497092c642800c97ab00647598bd51ddb16cc2d48e869b5f30c40058dae97ab00647588de508c212c436b8ab9084e146c6fd8ce51ace2f541dc8ccd030202b403b432b99560cac5114bd58dae2f5276fcc310016361c3a58d049d8738a41764de5896234d46f284229a5b34b453a4eb180323b7c2d985a91d6217bc75585ef0e8a06247618eeb9862328e007800d0016328a758c0191d623ba600983f31b513ac676f8ee1003237ec2d984b1084611847588ee307723b943b24ee794ea151c52d4ee58dba359a771cee1105a002c6d44ee180fe0604416858a9d63006476f84610b663ac276fc0190f8e2efc00985e90e86162a76dce3f0e36222c42e8b390c7a30545204eb38f8e2efc6f2c0131b53162c2f4c1590302050200cc5e900321d0c713824d1d65321e43c82f0986b22140dfcedb186100663998019186a105c0df8eb50bd22e44643896b0016223c61a8eb50bd200645c881bf082e321c4b5800b0e8a179c34f8eab1b0e095c13887031b51321e5c88585190e05040308de51d671d0434f4c358bd200645c881bf1d6606244b5800f001630d434080171dbe1ccc6184edf8312002c3a48d049d6717a400c8b91037e334c61a86811d66321c3998ede990f321c0054edf911e2214767c749002d30d656e8ecf084100663998c350bd23ad45648c31037e17a400c8eb5186a2b24007800b0b0e179c76ec8851db7003c5d045878b02161469a825b0b0d30d65c885e8920f27b418e899880331f1c61a82a100321f1c48385889d9f01946f742a185421a722f4c733037e3b3c2f44ed795ea3b2c2c04ecf875e3b3c1da8ed70bde255c4658ed98e9a30c276bc3b51d9e2bd47658ac7119630c43a68d048bd31ccc2f44b0d951628dc54289bf13ea29644d0862716193afe2a58541144d2b7625483f3084117a675f85e90c7e06fc1d8825d15ba107420f8e730e821d0c2c0882d09823b2c09a80671ace1a3c15b827d07963b5630c8e8695bb1d0c2c0882d09520fcc260842108ca1a0456e493793ce24dc4d84ed39c520bc25d0c74b1b0d22d65d088b49d7f1d0c75f4de79bce223a768cc311b0e1d2c4ab4ecf80fe20b461a4ecd89e6186275fc5850b020604416873b81020ee22f4c5e9037e39cc09f8ecb069a1cec75a8ebe961b07ec5864ebf876a2b1c0078ebe9d9720b41f9807a8bd31ccc2f44d5384b6354a764c82d0b013b0675587028bd306fc73981810bd217bc3a285e71d563b04761c2931d853aae23084ad09e117a62f48e730302096c2c084a907e63aaa2f4c7330bd107be0f7827c963313dc58c4ec78016005a555cdaf111d17a60df85e915553b16651888e95571f1c61a8ac71d812a7654e89f50616288a54eca9d15553b0e38187649d83003c0058ebf994630c2483c00f0016241c21345e98e6617a43b2425b8152096a75ecea31d7a1d445094ebd9d4613dc3a88a149d772bac507872515193ae616684f717a13ade6ae8a928bd3) (ReplayFast.packedGroup 6 0xd4c172822c9d9711847a54aab8d12106443c806706a609245554e8d81a6107c43c806706a6093412485e71dad336e1eb80190cba336c2c684b1177e2f0443c863f0d0a1a041aa82fd027e1e747a485ad1d19336e66d84650ad200641eb8ecb1d513d4e57c8b989d53179c2c04e89801a3aa464a82910e05336e00c83d71d962e3460c8cdb1d123d345638dc7001a093c1a983771871306e60d88889e9b2214443c88f0e96221a66dccdb03ae3d2a744c3d700323b2c66d8b8d18323a245554ea99d52003266dc3d700323b2c5c68f4d183218fc340842100c61e7466d4f519462152c5294cdb8d0210842568f4b18711e761bb879d19b53d3e36b8e7c9e9b0f5c00c8ecb18322e347a48421095a3a1c7a5c5e70c253d2631f841b10f2321c1a98355026e173406b82490f3a25ac4424ecb89521f1c43c863f06a60d54643813f0b9a09341248eca9e8f2f043994eb38af239cc416807f04b534b653b89b9143a0c7c4ea4c6f943a0e7c4f744259a5a29c21ebc42518de0f5c2d98bc10d021a142d6858d0cba3aca758cb391829239e27b852b0a190f5e63784b1084a18fc00c865d07ae239c20e85b50a3637ec1118e8718721a0c7a086c70dbe1b5c36e8eb11e2209d47148ef312ae162c6f8820902762212779cf450e962a1c52d89c114722a3477989dc9e8b28b45278a6d14de26d44e88ef38c4e3bca602c1fb18093ac615d83df07b609f47698eb11e87066419f4f419ace1d1c2618eaa9d631b7c36b86dd001a0972473cbc10d023a1a1ebcc6f04961634212863f00320fe432e85a90bce2f0423086850d020f5c5068a93150a26fc5248a590faa36d44fa8e47134207ec1668c1501ca0c64473882a87af12c42d780670b52179c2c683f90c361d1c4b58db5033a391c64e871b11162ce47588e2905e20bac12d83d70b1609f434d8ef69d633ac43e94f21886a3c8438d4f3f8baa2c82779c3271cd710d47354d719de635c42a78a289e7b158c6004f3b9116308a1e9c2ef07a60bc279cc0af05e13cde19f83e09e6b18241ef4f339ce21a7a156c2ad04f93cc613c839898df1ccc6374f2f94da2e645164f2d94a6307c4cd4f2994e21d5c50c4ec9946a267c4f98e931889391e1438a591492150c4d042879dde28ec2a7899084870d2c1a48287048531be63785f1084a371c723807d00fe18fc68b8585095205dc09d860f00ee1a6c104868509e63b52723c5f100fe3b226e3c5f100fe345c2c284a9105a1b5c3074c6f884a0064723841f083a31bc2f385850b023c9c7948ac909e604d46e38140826b002c09a8f2b9e02019a794c5e71e221602793c5e71e223c9636b874698df31bc7434f23964e22ea637cc6f15923aac21286d71da3094434f87031ce20aec15a825698df3b44743415782ae31ba768c01918723c442c085ef1d561cfc38182b51da13c864488af91bbd3c7e5068a8b146e26fc5428a59144627d41668627086a0e7c6ef83490ff221b278ec4351bbd3c6e4ff89e7142a0e7c49b4f1993c62f5c4f74e479c8e179c2c08eeb15b93c5e21a86271e2b0b343d544bb82c212ea723ce471d0d3c4e1ed83df06722f2a788c82d1dee17bc3a34e47884a1a0456e84210b02162403184ad0bde37c436f8703056a30e20e9ce4703a53c3e510839f13e53c2678489e49e1b0b344fa4f0b8402029e0738bde806f029c01b4f09873e284a745cf031dde1c6a1c3c755070d398e4f68e6313e1109674584248c170ccc17744258c161092783ce6113d93c1634e829b0d453c0e18883291311182e30585e71dc216042c2846508c21f1c30a81770b0d10962128e868fa7296c52589dd0fa6268a422c30907c106ae422811d067206aa780c6e31dff091c34f4efd83c60baa55ecabd14d53bde265882c884b3a2c212425184a21a7a307c13102763bf403345798b023bdc2c444258af21b5c21284b1177e37ec21184611ace183a212c5790dae0064564842508c2183c3a38d670e0617c415a869f001a095a77ecce500ed183e212846508c2183c61c4efb84b60bc277cca5b150e2f5c51c4cfd97a633f277bc18304b53bce4c9854b131d155653989a10aaa2922775c46508c2184a770cd35084612c42c04e99839e27722bcc5791d171ccc2d98bbe8af3109423284610c1e006461c8579190a394e36f82b50e0532162f785f11dd515e6343846719721d1c20c86df0dba1bdc2bc882d0b6a146c2c580ab190a37c40bb83e1108a0cfa6f8c00b028132167148da117960f7a307c5e70c26182e2d48bbe8af316042c3807f1059109669a8423084a1a3403184ad096237c45638d170282002c36f82b30e0508ae1cf8a1a81b71794269401981b6006415085791d32105c209863f01b6321476083f107e6006425883f91dc23a1c2d7822b00cd0b0e14c829304f908ae2d780130b1a19741da83af1de6003c2c58351069a09f4161822b0e822b6426980f31d160364305860f02322a743ea8a4b1526296c7298bd49dc33a6400c84b101b615e41f983f1190a3b0420b83b51dc2003c26184e70b1605642e94e9981b615e474c8c8587e61a8c5c88ab906a2162c0c48c849d33006406d82a11d313bd65ea8e3e9d333a643b24ef3876a17bc0074eed93da0c444e94e9980323a647764ef1849a1a8a776c0db0af20fcc1f881d71dc30ed41db800f0bde1b742694edf8d06))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c1268e27091b16ac77144679a8e07aa213c4910db21a72211c3ab1a2d0f5e29d8aa306af16a428e433b8a3a1494068856e865707a464342ab8f261f6c15541f583860b240fa8798864b123403d42b3891a003a13ece8f0aa6371a133c58b095621e4103c35506b20a6412c41d784f60d5a06cc00f027a162a00cc26701b21f1c15984b1084e39f40eb858b116216b42dc80130b1a00645728cc5028201fc03e8177064a081c13e4325952a10a42338465084e0fe432e8ee50d0e1cd4748800506ba22e419d811f06560c9477a8edb1d122902103cc6915a9075e13380d9056612c42138013085211940eb87c71cfa32e42c585af040e006415984b104ce03642138e7d197216bc03387c70b1604f477887650846003c12ec6df0e8d081e0a081770c35036610383d700320acc2c68e7d04ce09742dc85ad07e6162c6628013028205dc45b8f4d152a104c2b4801307f219743418ee50e6a01343a3800506ba1b1c06c8119064a150c3ac8f4498d309d439a47fd8b5e18343e9cd6d00cd097610383d707e6004c73e82b3096200642c581590282019c03f807d02ee097413e8ad504ea09c41ef8dae84fb1b943a3425d840e0f5c1f98e7d0b16004c1598159028205dc03e82670962174c03381230826005431f858d00320fe432e86831dca3aec12e87470d8e1bd437b861b04fa14ec1ae87d307c21ff41848d330e36224457c8aab17aa29145218c3b144d2aae4d88a5314aa279c0fd8ea48fa73aec78f85430e9a292c4e08ee914b5150e5098a1513c22c4c5ea4207840e0a841594207840e39f415984b10032150c232846108261a145558daf1d0e38342d780671b6a0d4c19f827107b5150e103863f04ce39f415984b10b1a00641fc865d15ba108434780130b16056403385d31de2150c43c8ad88a8736bc7068651056e0f7c1ed81a50612391c2a18eb717aa38c22a1ca4b0fa6150c52d420784ce39f415984b100321a0c3408421002a015c211820702b204f400780670dbe0abc6344e6b935e07ec4f24c939d4a196421a8a32855b187c5cc4267856616cc2588019055a099c344841107ae3d643b2426785660ab42d985a91bf616d473e801904ce004c1f984110b163b7c0a081771dca30e4748868d0572088c32e8f4107c21b1c1848c931526296c51c8e6b150d324e649874b1dae29aa772c6d715713b7e00c8e7d056612c4156826707e637ec208868d0b1616a42d98f131871328e072899c88471b743a3426780320acc25882ad0b6616a46fd83f907ae2aac2118edf0686015c23082670afa04f47788c391ca63b9465142ad856616a42d982ad1d0d3d666fd8ef10afa015a156c2b30b66105c555841d0b5200641eb863f1bf616d4258868300ae04fc2be813d1de20ab461c4ef38c4e195a156c2230cba3d0415686c70dba3bcc6824f13857238347894f578576383413e4f5584ea1a8a755c9fb135a28c44f18c05142139f67558e7d1e9b0acc2d68f49916e3af675e8f299e521d6477dc75514413aae1598e7d0b5a22c477d85ef0be23aac00786df1b6539f677d85f11cf93bee15984b1003215ec02b83d69daf1abc5374e399c7228ba4c1ca4714ae27cc4c1899e9d8b0d4c14783da855b383415680669a2f0ad41ef45438a7e150c4c747fd9c521ff417882eb02620cd406b42b385660fcc68b85808ffb1ff477d4e9986362792747ca270ab628fa5eec9e517ba2642115c22b1409345e3998d16963310d429f8b189d13272c0e789ae9a2f0acc1f98d171cfb3abc2f785e7001e30e47558e529ce722245d18ef8855b09141564dc78aae28b268ac4f717ad321668a89dc95532aa4589c317063626aa443c54b142915fe68a89d285670f5c00c82b3110e15fc7478e2716260de46d7457f8e7a15fc3a385810d360d4a443c2b307ae00644438c850b0a0d3c1cd4c8580320f5c1598887190a371c2c4834f0dae1a826e3c4a90f8e238c70685e71871321600c83d705663214443c73d0afe389c126839a8aff31942bf8c19110e22122bfc57f06a9321656483d70dae179c34f8eab049a39f41bd8f3287371b5c34f42b39d323a241eb80191ce604f4762839b0d0e34d4563800d0dbe093c10282b305450e6e76283d71d323a2455580190d1a11846e387331ce604dc64286df049e0d4c7298db30735371e1eb80191dae09246a38dc69d1318fc74c8ec50d06371a261c4c309a21c0a6e3c3d71b8e3d242f785e71d563a227a4c5811dae20b4124808104113b5e2c08585095204dc0334ec580323c442c08e8f8bce3a3a74cc3d71dae336460c88850e66221e2f3888696270f5c5658e268fa70f1c58987d29d1b3a644e04baf975e23325f5cbeb0e35379e78c89e699b709541ad4aab87ae006466d8aab0962146c6fd8c7590f231d46434aab87ae2e3466d8aab08ca14646f38d3518323a347624ecb86ee3682762c68d1d8a07647a64ec58d1a182c61c4ea994361abc50f4e8d99b60f5c55584650a323aa46f3c63f083e321a555ce8d19b6148406583d7171a3d341eb8cdb00322e34600852101a6032c7468de71d8a12a420c804b0d1a345c5558ac71e913b1643c806706a609241268ec49bcf18fc20f88c910f20d4c1248f4c95572aac20f887900ce0d4c12682491bcd3a3666d83d7003214847468ecb1d5334d47544f4983b2003412782050566) (ReplayFast.packedGroup 6 0x37043418e911d76326c34182cd1c2a1a1c341865d17fa1abc5204bfd89ee150439c879f10722194445882b0e360c745fe8eb9886a3ebc6134bfd86120af473e898f17fa3d6c59084ed1c51370674b8ebb0cba3a1c6d78fd11fd63f4c7e18ff11b823e6c3a48a5b149627dc75c89c09f37295c4f98f9b148e26f42a0831b0e353fc65058749141d3f0e5448749151937067f5865d0c4e3f0c7f687491f4627dc7e588890e360c2418e8dc113453fb652b89f31f52291c2a0888b0e360c2418e899f1b83159c0d28dc09fa73f4c7c14feb95061d245434fc38c4e3f0c3a48a5b149627dc51c84f7059a10d421e4fc394ae27cc7d48a471d463a4c2a0883910ca222c29a8f439f5e1c6a74bcebb150a2a2c54986271d6e3fac7f68e97137e29645498a85141a197400c8681146e10d47f886c70dee1b7c37a86dd17321e647e28865187227d45bf83b3059a191c0e08fc313b63d0c18682da9fe328343a389f5073a3edc0fd8ddf1bf621b43f98647194e07a47f7c30d13b53fb67f589bf14b22a143138a93149213dc74b8a59150a28343408a37086a27d41668cf71bbd3fae54986831d2d3f4600c8dd91fa23f4c3a34fe993423f9e072831906053e0605e8f809fcb1fdc1a44fe387620ecc3cc4ce199c229627f0c9b91376189c4d789b11376269427b8f709fbf132c24b4fdd9502287c4f88c0513753f6e52986c914ad1cee03f873a9fb3274c30f89d49faf232c1cf8b869fab133c26583f700f53f4e03f807d0dc93f462d48f8e9bb316a47db4d6d891a37642c04d3d891a160424584f31ada019a2e6c0191a7a1a3c2e68fcf83ca191a09ac251026a01e27cdca57151227cc7cd89bc9dd737b4439800f001a22740058b870e42226c42c82cd09ee187c3cf451f8b522d1c77581eb02ee147a641c6e119051d4653d875114353b0e1998ec29f533a8c7d489f29f9b0ec41d98c3087b30adc1ec4fcb941e292c52d89f709ee0b343cf451f8b522d1c2b0825b0a3d3f265258a5b177a27727d6cfad15093f1e36f83b10e8d3e361db85d300ed3b4634f824d1c4d340e36b8f8d1a063b427ddc5850c3237c60bb81531be13d0e1ae8fbb07be3d0c1ed4fc58b522d1c292861902ee096a7e1c1e91bf60cea7cdc627120516be2d78b210b0213b42738f9a8b5f12342d785ab05762d845574fc18906019a7dfc4ab0b1539ae4fe8e6b194e27927dec93713620c6c4f34fbb92960d9c6f64fb98dae3ed2716c7211c593ede2c285250302096a7dacb910d3e3ece32286469f63044408983e09f5f0bdc32b4fab97e6292427b8fab1f12219454589f51bcb1c947d44cb593ea0e745f9865d1f121ccc2c688b11736276c54e8cb50b5a2a5265aca850c3e296452484f7141a0b345458725107e219441c87eb12fa24e44768513164632d22c3cde50b0d3eb660289f49f5719743a386c7173219544fa8a3703f61a1c4df4f718e4a3dc27d4c2cd107d240e4448acd11222be4445831b03f60b344814fa78d8e1d1a7d2cf831f1d0bce19388f8821b0af4199833b1bf60e240f18f6716920bcc086804a9f47292c2a08a5a9ecb25c47b289589f43003400788589f3f195c17d879e9f3b01fc04086dd07721d1a557cdf1001e2aba7cdc2b3092d3e662f385af1f2f068c30c4f958976149429084650ade1a340cf8f9386720f827c8cc9100f13e3e2c2825b0a49340e68185ef09e13e3603180651e9d340e36b87471bd6109c6814f8b916216dc15c84f10e053e2668286d71f0f31a434f4f858dae13bc48d8702998b01846624f83876617c43a3460f8e8616141a8c60f06a20ee27c0c0b5003d1e1e3c388148abb15742ac8a3e9eff0c444f94f7d8aca14727bdc5b70e653de6199838d1dfa22c272ac483090e111a6f1cde30e65212e53a855d134508161028e548b4f015442585a69eef0c445f4415b82b605741764bfd8b1a12346e881e317f93dd62b28c009ee70a641aa4f71858e1e7a6a6c2b50db635325e7c563179d3dbe68985249edb13dc4f24f6b871e1cf26c3c00f1b0d3da670683ab07bd3d9e19981e304593d96046808712c210d42294ef59c1a3bd216cc2d90a213d8e15e83331c520f6a772c4ed1dc93d861bf8efc9ebf275c1b38a089ebb0af43814d6d891a18640a985848b9b37ec6b68581091617342924f5b86723d660d283e29e9b1e647a2c13d1b1e35b2713cdfb1c4d3d0624584eb083216c425947fb80161fea78fc82509b53c4e36d82b5075635341ef4ef586aa0d4c09b8ee89dcb00647724ee9849a019a772c48b0b5612ca771c0330062195a1abc56106ad07c613981f09dbf06945d94edb82ee054c0d34409902a1022747c5a9172d35564fd855713f933fe6aa8cfe9d1315945584c518c52194a114c54b086a08a46284e7d93920c444f14e3193960c444f24cc581a6331224ec77110521272716c367058e0d1a6d1c62b1b450a0e0fc8282893b1144229849d09b9371e4d4831b13bd35b66fd8584958f0b144e48f1d13490c961928ac69a8f28e421a8a5a9a2f1b7438144e189c21c0a150c2a10e6534164588732998b37ec2924267827e099c57a4ae58b0a160409b848700cd174e09f8af51b1e0d542c58dfb091a059425585d283d71864234861683af22cc0eb81ea8fb70cd47164799801634122dcc4f7184d150e006800f001622742a588808923)) (q (ReplayFast.packedGroup 6 0x53e2d584830b010436086814f1a9210a67c48429151e29cc3ad88b7144510a67c48cb5116e326a0a7c10d029e3a1c21485cd0a3e1a22214c14f1b5e3a1c086865d0852006422286851906202c7f187470dc62a643cc480b9d0e36bc7f58ff106a21d1c36386e3153222744058c30953335b40ce88d78c8e211613b827b07bd202e390874911d224d44bc8a47137a27cc2a081fb06360b3438d88911112240c57c8acd0c5218ac32c8ca7060610ec73a80e70ecd11162148019029e3a1c086868f088a3f3c69e444599060432214c14f1d0a04340a78e870d12320c3458daf1fd63fc41a887470dc610a452b874914b510a632e84450e9210a4307c541148d111632e8c31149635b40ce82b703d60f842c6830906720ccc2fd89a301762772214c7210e923a8c4f98a7b059a187c41f8fed111635b40ce871b056e21121a8c3b107663f34006800b001e3b3a0a7c10d0dae1d1c2138387029e00646ec414f821a1b5c21383870e8e053c1a880191f6a1a321c3c74718723f1c7c18fcd001a002c0078edc86a31b5c213874709de3e145c88251891a3eea0a7c6870d06053c5068a851526292451b8a5914fa27d439084f70a7e187c20282cd0f3e1cb44158c14829f043436b84270d0e11143418747029e30e465c8fc71f063f3446b8ba0829f043436b84270d0e111434187470cba3b94214869f1722235c322814f077233341a8860f1ada163413a8ce500ee02b40578251070e384c2fdc541101637421c3c30905d62a7a128ca4b04271d34509414f8dae0af47c187031f9a094477588730016227426a881b1102216444d84351b9504360868a99021a0e1c3408e910bf604345f983870d023a446a48a95029e197445b87331c7e22c45cd8cab19fa1c6c4458b7f0b06084c696458394061d644fc421391122b344458fdd0e4a084c7b6883e870f04345f9814f0d1a006439a87330b0622c20a7c10d029e1a1c3428d49152a310c6a48aed196a326c1c38a830eaa29b265ac7570eb229c264dcefb14310e1e1c389f317fb1d544f54aed94161d54501438795da1c941c34aed95121d5453743879d220e1c7d48a7b1116373c4ec8f7916e9053e086814f153335247a4414f821a1a0c748814f0bf728345428a5914fa3eac45b8cb4829f04346a4827d116e053c53681758eb228720a7c10d1a9222dc71f810d1a921a0c748865d0e663e744588f8b17361b1c54f871b11222be47978b990eb22842086c65d1d763a5c6e0810d029e05d4340851f0a6e161c46188df0bf6262e54c854707af3b5c53a4175829e3a5c6e0810d1d76197400c83d702ea161c46188df0bf614da46fca5b0e96293a461c9f710db1d2c4f545fb8bf61d2c46f8a8c8bf726d44368a6e82eb2c1c37a8fc4829f3a5c6e0810d1d7619740a786811d2205d450389b91486294c4f7831b09ee15046cb41759d222bb43a6874b1d7605d454a89b50b0e27ac2fd8a4e82eb3a440ba8a0914aa2ff44f841759c2a3a4464d88c312a226a44fe8e9f1b8e277c4fc81fb0a823b7c38d898b1116224444480e5107e13f457c8acd1746358c47b82cf187a0c140ba8bde99373a4464d8bfd84262ff476f8b131426150438d4bfd993a391c38d4213859a222c4818d59107d053e74b865d021a2bb43a58ebb042629bc5018a6d149e053c4f54aed9d76283c52d8a87151a3e8c4fb88df938221b631385fb8636240c38d42139d2e3704086868d00321d341098a1d1f8e16bc37b86f50dba2c84439848d076606741ef858384f6191a109ce970e9a3704086865d042629542c189f11376287c18d81fb0b5e1c6c363889115f2324a109ce97021a1974313821313fe26a46e389fb1aaa3c844ef42139d2e1d340868ebb0cba084c50a814f13c1084e2fa8e971b82043434680190dce3aec32e85af0d8e1bd4590848d1c5e32a467e821314522aac51d85571cd1084e0a78aa113ca253448489e3134e13dc10945af9f8e3e0c2d74213886a189c3cd879f0e721eac40f8af9111220e461e86570e362c8c613821302e612720a7c627059a053c27b85410f361e7c39c8af9111220e438d831b1d7226b20a7c9af144e0c6c481854b0e3504360a78dc10d063a443438e970bf614dc2c3810d151a169e3a58a6e8b0f283c3a58a028a6f29b43a58a86821b1a1c34185fb18720af47e382231d7619745fe8a7f14b627dc51c82cd086a14dc086879b0f3e20fc57c88891072169a29bc6c70dba2e646188fcd15f2224438d8309063a0f840cc89a2821b296c2808687147210d44c0893d11e21a0c53f82230cba1d1c7c1839d1f9a161c7c784b50b6237ec086865710da2be43f9889115da373c18489dd11be3bf2086ca5b0a06140451c8435130223c453a822303e62bf4561810d0bba277429b8c211eed2ff634386830bf61d2c7cd45fb8b52160469a85fb1f3a2c1c36f86f51f752c1e6ec87468bf716a47e38fa50dea1b747dd414f9d2e370434185fb029e2c1a2fdc6830d0e19745228a81151a29542c18a3314f213dc21a84051a7227c441c88651116169e6138b8305ee1c6a0a7ce971b821a0c74886871d7619742b88bfd14fe296c54388f11302292c7d189f71f9628e420284f7059a216c41588210c7a143428886b104da17ec0a785a697fb3a5c6e086830e9639145fe8f9b8d5e29aa5fece970e9a37043418e491d2e) (q (ReplayFast.packedGroup 6 0x292454287ad0baa043432047ad89ee0b3441f88391a2a323c51b479b93ea2a1445b82cd14fa187c52484f714e62a4c390859f107e1e7c66687eb10ca20ac202850f146e02bc741879b137e19940fd86550d8e3fa453e833505de07c4357869f15151e6e5248a731526167c27b82cd0e421e7c415850f015e1a1c15e8c6d1d850a4611b82330522082a3a2c07313b61d146f18a928ec30b340aa475390ca377a378c99913da1ba660f8c2117f518e6166851f183d01ce03985e7150a01cc31c861f0c4e2a2c3748a7d0be2255c45b8e870dd71b8c15a8cf11a051ba654286390c4e2a2c03989570dd230e231cca9514e6283452480730c7222dc4ab827f07760b1c52c84f7150a24e42ea8a930e42167c67087bb0f563abc42a885f0f8610ec74f8bbd19c627d472980e909aa25fc2fe46e99e02341231cca4914e629645068a2300e62a143a98a931d8e288c163893912fa23b42ea89f5153a0e7c64b87251f122a2a07ec00b001e03f210cc2190dd60212289c00b001e003444042e18e4a325a07ec00d1135028628084390f5501ce0868a85141a0b1c28980a100e6187c3138a7d15163514549836713ea0b840d280fd0c2e18646698e810c810b8652c8a4909ee26847238aa501ca0c3c3ef8acd1746076e04a864f0a6903f62468c831fc6211432140738a2635240398a7d0142144c52c8a49150a043454980fd151e283416384f70e4220fc41c879b15f21e7c3ef83670bea24e44be857113ea2a944d081a503b6185c29d8567146e3454334885083b7123437486f11972223451b89bf056e079460940fd949228341638a5909ee1c843cf87df10560d9c0398a7d0142144c08682d701fa076c05d8d3f18c60b820edc9a11dbe076a2d7c72d177903f628980a10dce292450682c714b213dc390879b15f21e7c3ef882b06ce0eec2fa8a85127223b416b89f5154a268407e8edf0b1a28dc69985af086a14fc1fd86c70ec2196c67c88a103fe1d9a07ec1a513ea296431d8619146e16bc26286f9086a3f8c1f08ddf067226fa039c0a10a2628340868d490c620b1c5428a930e420d9c7428a4914b213dc41f88390f362be43cf87ad0fbe20ac0aa8a371dbe13bc4d08e47017634ac69f8bbd05ba0b844df84070b1a169418481c10c7201cc15e861901c208dc0c6803d01f902862898d490141349e2b3819b0c2d02862898a85021a028430f862714fa2a2c3e58dae9897159c2778c4a8f971b5c3a386fd0d3a3ed42778adc814328342898a59021a29241638a930e4213dc38a87f90fe61e7c3ef8a2306be2a142b88daf1a4e27d454e8fad073e22a45fc8b0303fe38b4112826303aa1f2c66f87b90141349e52482c706be0c844d08631063e05544df8a37008e13bc2b3863b08ea349c23b4851907e20e421a853502e61e6c57c8b231972195c14588508c7713bc2b38f4a8a272a1431d85131e9222dc3138a8b1eaf109c36b83868c772a545248a0d021a144c31d86e71e9322dc743463b94b22a3c45b863a9d3f02f42d0850e8c7729cc16384f715261c842cf8fc70f3e333441587df07f227d45de89a11e922c3c0e0863b1d3d3d26184830d137e0af463e87991fc606641f04f2f817a143a289ca7314461d4c16b8a2314e62a4c7638a0d14462a545248f890a25071633281c4845319b411441ab808e06aa6f0c6811bc10ab633182ac9c5713e471548c597e62312796cb9b1e4323043994e7f860203a40738e7e839b19940e64bcd8e462f32481c66f1205340e2138d02835715940d54d39866a34e2563c711158d353e29f8d4e8557022c1554ec587563b123fec5ab0ff92f562a08bd49a0f07ec683435186a225aa77dc0651ead31d60328c749d67146c7594c238aae308a61ec62718792df62af8b7c9c571c7c7154bf9858a2fe2661c8c51985345629f8d149dd71b8c7c84ee5856e3d9a0fac62b03e936a66d48cd2844b1c8411245458cc21c6a02fc54500bd3b762d9851c953b0b5c54e4ddd8102377241ac3f3106907f63b48be5157e07f456b4073964625f449c88ed038207240e781d1137e1da45f282bd15ae304c21c89a10cae194c29a80e300e5304e19c8c129d9f02f42d08dd09d8f1d6c54741fd8d9a07f432a4eb98c4e19846598dfd16462f943c98c118da20804752451393b6043454e8a851516189c4ed82c70e4a296427b8f710fbe0d7c16e8059055202d475c8c110a253ae60e0897d12720fe400f8e9f8c9229f274bca3f0eb2284a734ce91107d391679689ee9c2b09e46ecc70718fa13c26e5c2dd1ee21f7a6e0cf7b11a5365e50e8a1b142a287c508872502a935666aa81e7046e08cc158820a841f140c1074d5583c2190a68cc6270f3d076e0ed8d189a7b07044544cc1998222a268cc6410c862b7468c4cf799ee162a0edc6410c862b740f281db1bdd33de56e8640997f3c1432286a282ab14fc27b861f02a92fee166831517f5055667b815490430b346ce8c0482ab187c2028663055a32fc41040d78152055406b4d3985da044412d818107b934b630f8405199933962578706999b356c2864cb999ee2e6265acfc9134532ae03b807b00f22aba64dc1e10c8d2e860068ec68f6b1ed4329480394162a24313880295db09dc13c82f09533122c2d58580900726f44f98fa91005202e0058fa08b9b0b344f0451f8f861eea222cd591361) (ReplayFast.packedGroup 6 0x4c0d4448b86ae2fcc61c848b0b133c447a6448b97e630e41d785ef0226147429285651a2616241aa813109162b8a2f4cacb1be217a41ef47d3961a38a43e94b0d89d639543838471057a0122416cef7105a139437e4b0786ae044c7c18f8f0b6a37ec2d882bb176e2aba565cf77155d2b262b28d7a8b53011c118448b80260d5c5f98113027e30641da8355092e13ac7298c8a86af044c1ab8ac90b52179c2b08b4717e616042458daf0c2e06746a983af1de92b2674388bd1d7928be0238be0910b1b8c34f433d94fe2e14543422f867a08ba427ca9d153e276a380cf031b7a261a1abc11317e63abc74385a90ac2160430984e3105a0d5a243c33919110506031848700ee0502159cf7d0565145e54889d906ce282a213cf81140d04c62f885ef02263d9c0058131092d0f1e546862114fd0cee4f6822b1e39097602484708263018c20c851d109e1492089c1130a2e04c436b8f890675077e21383868277190c380828f0c8904d61d886e30e8d04c609d85a90a2e097408683c7022604d409881de826b04ec0898517153216a456483c7168e334c3cc86e30269077e1e38bf31d0904ee08984291d0d04c666985810b0a122c098813b00ce077c442425d878e145c0898e270d4a320c12e83cf89261e621e3c51702262fcc1e386d706771d1c2138ed1070e043454c8b071b5216a45a38ee11d6a0cea1e3c51717e6044c7438daf0b522d1c564858106a2122c3a384f30dc6186477a8df0867704d432186450d3d0ace7b7858484bb16cc56542458c520282089c51717e60cec12e8113048a3ada089c5a90b022d1c7e382b3021a044a159cfc70b522f3c2c08b47075e04f43a38f2705661b747ef800d0a4a019412c8ddb1a25091628b833b0b5209745e78b47024616045f98fd3048a096c1e78feb1f86189c7f88cfd078e1d2452b897911d228d44cf89f313b23a4c336831d16fa0d9c445889116fe1fd439c8af91afe089428086530cae0e9c7c643c7947227741e389a3055b2be44488b7c84bb145c19d85a90b022d1c5f98daf1f22097426a84ed09ce043424b882d002a2c1c36386df0df237c41598617026214ec2b1806700961494320820b1a260ab458681e304610ab67488e231c7a3e1438d889115f20ab45dc86af145d38f671e8a1c8677145c5f98e8718723d147a6810d1e620cea7a2c5171e223d1419dc517021a2fcc61c8e871f8e160419d85849e8b145c5f98c391e2204347988e869e232fcc61c8e871f8e0ebc3a386dd1e8a06fa089cf110dba3bdc6f88fbb1f1e13b437c81310766019c1ef838902253c462d48581160e1d1c2f2882c879f3e3c2548f11105a38a426082ed079e18627cdc6670cda28d2122c5a90b022d1c1d7813f0e8e3c4426586e50a3a149412282950ac60d4c1bb80d4945f29dc5178a510cda2e6212ecb47027a16a42c08f9109da139c24b82b3076a09727c8cb470b523d2c30c85631db53cc66fd85b11e613d367e383af0e8e1b747a64f8d8d9e2b0a7c5c2b903c608da798c2bb1bb10ab652a8a33055a29e25dcca8714b628e45468f8518750cee055833b1d6620b47888bb90a420f3415e83d10ade013408b433b8a2e161419d811303023e3a089cbf30b0a1d1c36e8df11f1e149428e81311a26044c7984f858cc23de63368a2e9a373f1c3b245178bde17c42f38f7917e6145c2d884f11872394c4ab451797e6179c2f885ef12ae3de45f985e71872346c2f786df056a145a68dcbf30bce17c42f789571ef22fcc2f38c391a3600641d782b50a4a14747d8856e9a371b7c69f424f801a093c68d83529a7338a469c4f8193aa0d9c5434f3187ba3cc41f041df83be190a7bccbf31d5d3dde09d8c8e9ee726dc18d89ec92af06fc4ab4f6d990e0dfc13983589ecf17bc2f8800e80bb02bc02e477d8efa1c4c1e045178dfe1c0c00c84f10a4a129c2bc41a984b612ec28b81a90b120f7c73b849681ab12ec06a4b2d8efa10d43878c448efb10d40fd831901ca1df46ef435b965a0d6a7a4c9d31e3b29444f6808f13312f765ee8a3a988304fc6208af49917018c6454c419f7e3102785cc4900cd349669289a29e03138c22082b301b53bae27b84b88bcb139c2f2870505760f4424686189d8f29445178a7713da3c744db42af80ce0abc37f4ae5891a2b92741c0570b09091657a824f048a2b9403c4e818fbe22a2552c2c515493496692899e9a8b296c5258a3909ee19a465c4d3f856a1bfa699c8e5126225d43c54d0591ba24a44b6878a9a0727744fb82c513ba27dc4d18ce3861e2c02668cf7306b10afe38386fd052a0afa660c99d0d5e266227ac47508e612b427a4be994262fa44e54c8f8b1633442c24be986162fa25eccd5b17b12e9627b8ba498c707a43214c5189d611c260fc87917b60bb40f480cd00cd2d9e32380190c852cb66c7825886df0dbc6604851887231423c3c0450f0e102a41dca330ce226ea418cb6710622cb23f6c033005e00c447b4493876e124a352c6a5027e016a249c13d19b601f42f88f8d09260362352c6e304a63bac24986a48f5b0c2c3f6883b01062c0c1808f0b0a611e6e7c082da814f03a405347458e8a2a5403989db14b228343cd88b7150a1eb43138a8b1d0e1b5c2138f830dd61e623d6c9f5149229cc506879b116e2a4c2cf872109ee0b3466683f91d0e283445b8a930e42)))) (q (q (ReplayFast.packedGroup 6 0x13dc313836706223dc4445871b0fbe19bc1278b0f154a26d40e08997057a304a06ac0a118723a1c1d787470dba035409e81bf0f3103562ed835a814317bc2f8895680af0a8445b8c3900322a5474383b10dbe0ad47e385d50262015c0be87451d76161c461853701420b843a584f7151a189c78a843519e228e2050ca3f14de162441c8cf101a9015e09882a118723a1c36f8fc70baa0ad413f88b700322a5402b87451d7633f44618537055e0b8427b80a10dfd0abe51f88d912d2274405383111b761c6a02bc27f116e30e41dd8e8700ae0b8427b8d3f0d02028454589f5150a2a4c4ed8a370e3a189c1628e0281431a0c3a58ca90cba1a04739871a80af0d0c5368a3f14e6236449289690f2a27ac53789d10c4e13dc16283110f561eec38a80a108761f0c3f980571cfe03a45ce4131854230e41d88e871f8e175415a827f116e006454a8e91026205f43a28ebb0b0e14b44618537059a19841eb82e10e9613dc4188981151a3c543d087bb10c6029c3fb87c313461c6c6b18465066a0bd407383db17be0d74120834682fb0ddc5628ec507be04dc19a817c82630a8461c8e871f8e175413f88b700322a541578745118604c42bd82e0855f22dc15788b105c122de46f8a5891633a6c2bdc4f71d2214b446185370e9619843f6898111e22a344ee82c506222a9a170ca490e96292a157ca6d147e29cc46c8969149e1e544f58a6b13a2373c16280a6854322dc150413193a20c4409842a180322a541508de305c21d140868a9f1b8238fc74881310eb2284c50f8a1d055e286a170cebd1bc6006454a82a10baa17bc2f884970dbe1d141708f7b1bc21ccc2788db311610b862c18a9f1c7e3a4409882e10eb23c24637857b143e0abe27b8545055e2222170c583153e38fc67e8e9102621d645098911118e287c4aa8a1d05c22782098ca6d147e29bc53589d1026222242a24aa79b9e222c448888916722dfc57c8ba31d9e119475c44978f32390c6c341418016323c664800b0282125a4c5c7c30a691e6e5f489e48abb15744c88553132d176e00a8c8e860f2ce45bf879b0a19083e1668c7110a2083c2ed8ad704020e940738306810b1b3404248f383f60872438c2bd17ea20b660981b904151f4e15e8b331aaa082a3c0c9e70622273233dc9f30622276233ac78d17ca1dac2ed80e7051117a609b8fc08bbb09cc12c458b8876162a2c4ca6d0c4e1622042c2010109008e019802f004624722edc79315ae039c1fe458b8bb634822c4ca4f140627ac27b8de48263293c5018a6b09ee04c22bdc22b13d915e633a8d5f137d12ee50189eb073e286212dc25b0b09127e536866714e1122e32181e500cd11ae17d865688cb17746db4463862e2a9a22fca890e4a2a0c313801906af3ea4445433f8dae1bf2172c02f01d5029e27b888b111220fc5d1862b1a42029c6b142b38ed621c2157c9f91ee2271a127ca6d0cda28b20efcf85146206a633b8a76831b18e44d041318c423dc2089cf9b146219ec54140d594da28fc5168d15149d015e51f8d63149d006608983570032179c747401986ae2fcc00c86d700ae03540ef405786ae006436b8bf318723e0c0898f410d4a3f1c15a83b100ae1bac4798f951e55015e1ab81131e821b5c15a83b1055e1c142da84bb0a4a117c290401986ae2fcc0898c390032015c7e382b30352104420c81311c5216042c585b51bf60aec0c685e883530d5c5f98057056630e47e3801902263314744848b121e1b7408681a91bf616c415d8389155e0ecc1ed83090666318c7488e9b1d76237c2c388c30a6e14b42a289031c6d06a60868e89198a3e3c2c085851f6e05dc3e9405780320d5c5f98c3902261cfc3a180d5056a06a420c80571c5216d46d08e5083533314744817d07be0f8471482e50b62149206ac5f10bde2fcc4ab401986ae2fcc61c811301aa1074208841900323f1c15981310b02162c2da8dfb057606341c38aaf1be215ec3638ec100ee0f7c1f0810d1d22386c13d87070412118c19c890f1d3614dc2c4852c831b0d5c089810d176d04c60898357021a20b200cc0d506ae2fcc61c873f00ae37ec15d86ff0032035202bccd900ae3acc08983570a42117c23286fc80af17c42f78113083210445f98c391c1a015c60c824f00f230d206acbf303520acc08686411d3606a41ab8bf3187203542d885b505663f1c24586dd155e0ecc0898dfb0576043432081310af6395c4878e9102d21b1c67e8ebb0892237c2c388c30a6e14b433085791c3609ec383846b0b120cfc654820907c21514655818d1206127a2c4c661046208dc0f983090caa2cc42a2457b80262b2a2bcc16907be0f6c0c6817706120cfc647820d093f0f9424f452d94d61d2c53f449f8e36222c448889316fe20fc57c8b711e46140c63886530caa3b8c3b3843b0a5a1e04561804502062502098cc3903320f8419c8e9b1c0204c2245c2b306ae2fcc61c8fc7021a2c1a159c35717e6162461c41a98e7e035402b85f106ae2fcc61c8dfb0576044c3a186ff1872197434086870262127c79b41319d3630e42b28523015e043c1ae8e9119fa3aec46f8587118614dc654813113161c6a098c88b12062dfc16e89a4821f0f7c08783da80af15ec2d88bf318720ebc02b40d582260acc2f885ef09160d5c5f98c3902261d0c28e85250aca15e409882b501aa) (ReplayFast.packedGroup 6 0x20c394809100ae179c09b82af070e287c1d787470dba3f0a09bc01901061ca404880570bce1aa41c38137027e0ebc3a385d30dba132c0ad8a4714ae16041bc858d06a6092413982711faa2d9c1ed83f915360c245ea413f84d202440418019070e04dc38e80570e521f5471e8a13142a139c36e862709ee15042148839027e056c03282e11436151418481dd153d056e02b85e702b504fe00c8a130a8213dc36e805709ce179c4f0813d064a20ac3cf82c505a20b3c4e3820f00f62bd409f82670b563db417080c514360f5e7118544841f231c4888019142612d402b85f50ae20f94780876b041d0c9636e805709ce179c19283d715ea2a7c246854505c2286a214c62713c21c7459c883f058a271c1eb84291c910f5e00c8a1300ae179c1928af5027e099c2c685ab15be3db2192c6dd00ae139c00c8a13027a179c44c832515ca3c042c682e1142214342028a1a84d302440418019070e04dc38e80570bce04f4394888b11122e8c1eb84e70dba1d1c1d78e3d142628544f0862709ee20fc16289c704d21abc50d82e10852099c03d442983c22d9a134c8c71222006450984b500ae17d42b883e51e0209a4107ca11109a083a1ebc091010600641c381370d52015c2f387290faa3fac75189f3075e1ce43a385d3058a13144ec8f9906ee1e7462e83d6826f1aa409e8057003221cc44e80fd170e003c005800d119613dc2a08017075e0d6c09b83d712960db4188873911161c6c32e866f0cda1fec5c5851287af0ddc3ce85dd06a50e1e3a68082869b1ad435b878c855f003c005800d1105083e68a85b902e6178a08aca450a822952041c0a1151a024402b85e7150e020c0868ebb022a01fc10786dd0e8e17941dc420f80ae179c0a78a0f0c4e00645258a5b09ee3e8c5488daf0cce1b244fb8fcb059a222441f8bd11a8a1c6c43289c109c60c4418e8adb1f3227744d181f300ce011c77241158142020c5078ebb0122006402b85e7021a2a3454386271496296c27b8fa3127a23c44c085f5186205a44fb8fcb059a222441f87eb1072219406d86e7022a28943af8f83113e1b1c107866f0cda27045c58a38822b0c5c5fd871b134619b40cd8bb31471036e7e98dae81070284546809100322a1c3138fa314b624f447889811496015c2f3813d186212d415784e70dba1d1c4fb839d075e289418b80830b1a16ac24682e114fe19842a281150bf622242158439015e2b3406d8de90afa0b147b689dc85c32d9c13b8702822b13dc330854517aa2244444840115f22e8c32b8afd0a69020e4fb80570bce1b743a383af144a0c5c27384b5027a24f447889810032292c2c085851e9618642418137069a069c08880670c760454176825f147227743368435058a1c6c445889111122ce45bf881f15f22b341548d4f1822020c3c542af812204f461880570bce36bc1d78747099616042d5848d1c1a0d4c1398b670ec90a5627386dd0df9056e24685810bd2161209ec0570bce0edc09e8e830b561612048c0570bce00640488a491516296454289f509ee0284549871d02622a3c36f8fc70e8e288c1da8293021a01cc506870513b60b342778739146e1fac0aa8c0514fa2cdc4df413181423a9a048c0570bce0064048810d02621ca43a4874d02b60a5436f8fc70e8e287c4fc89e1142628541498627059a150427b87050e7213bc41c88651116284433684351e8616e214ac0570bce04c4394874902b602445758019021a02045058fc313e6291c52b8ea31b5e0d44166845f0c4e15043a3879f0d8e0a5414f87df055e0b84401871b06660c741f081a5133d0b8654d866f166626f2157ca0b059a145c4ec831105b61c6c55281c10cde3e6c4cf85a91379056e5418fc71c7904c602b85e70122043400c813102b60abc36f8fc71a921d1c75d89f71f462a3451282930c4e0c5c38284ef147219b47e58b16855f015c6a48a9082b7015c6a48a868263024402b85e70102006437387571a923f0c5128feb06a23aec4fb8fa30c4e199c3a38fcb052a222438d8309063a0f840d289a28123015c2f3808100320ed43a380a10dbe0a6c62083531b5e3fac7e1835d1c1a0ddc1bc86270b562b942c08079094e32543098b210382159c09887490e3a27cc75189d9058a0c44048413194962a444ee8d030cce2c5474540d589ee189c445889111121ce457c8ba3059a27ec336843508d616e2050cd4900af04c402b80d51d0e02847ab413180322a5402b808100fa09fc35286e301aa22dc7438c39070e0ad437583b10e8a17542968587118614dc33082cd02620b843a584f71062260449e82a113ba056c18483350a8a306c4d1415b80ae0f841ed815b07123d3a150c4f70622373c445888916722dfc5d18dfd1d9e32cc2c584650f1504c651f88d912d229d46c480a71a761514516831b0fd226d206ac42900af0a8445b8c3900322a5474380570142035408687451d76161c4618537059a04c41eb82e10e962a343138fcb111215ec29687d3055e27022bdc1550a8a28e4184831b063a270443889a287af230c29b8a3f14ea29bc2c4888b0d5e14b43e989b5055f0c6c337871a826314dc4618587116e30e4743813105c21d2c27b8a8d13ba189c1888f711056222438d866f0cda270451c82bd176e06fc7e6817d134632d42fb886282fb06647c94131947e29d453789d10b12)) (q (ReplayFast.packedGroup 6 0x320c00c80d51492020c02b85e7150a296405089f5152603f4506810d0e420b340398daf0dae1f2c098874714fa35b40aa8799146e0a4c627407381aa015c2f380830032028407e807313b62a647f1813501b61e6209bc315134103f606a80830d4a0f3a06ac0831906015c2f380830032028406a813d026a04dc0a086d71e4a3e0c1d7800f170e37b4005800d10e6227407e810d0f961c84166885902620554246888109de3eea0a0c0570bce028409b81350032291c52b8a8313e602441a885410926067450587211ada2a6442280db16ce276453d8dcf0c3e0d5a09ec08300ae179c00c80a11c7a36bc36b8747027a04343e581311ada12347a7858502a6050430c874d09de28544fc8a1313c2286c50887210ec105065c88c30827b1b5c02b85e7092104de5488fcd1e4904c648d86fe81ab015c2f380830032028437380d50e9236bc1a88feb1fe2292c4c088f1127a296c7d189f7026a1d1c33384f7059a30c43638169033a35b454c825f01b62774188871b111622444448b7f15f22b345d18cdf10a231c433a884516ce1aec53f40db80ae179c6b6819d026a006471483df07ba0adc13b827107a60cd41048ad5006e035c0c540d581421a9409e80938e9230c2048c00f1741020e02b85e7010602440498a8f0dba1d1c06a810d0bca1cea06ac08301262a3c04886dd00ae139c0ad82e101423a6a049c08302622a2a048c08301221e6409e8a0d13ea0b340508a9300322a2c52480570bce296427b810d150a01cc313873913b6219404980d514463f8c0ce8f8317261b1c4df888d0ce2199451b8a7d09de31246318f9900cd0356049808301221e6409e8a0d13ea0b340508ebb0032292452c84f715162a1431387a10fee2a4c39c87eb00ae179c086839f06c22fec1a489a10246066c5d98a3702aa33dc53e40938106028475b4083826e015c2f38093021a020c06d80d50282053e3948fc281b704dc02b85e7012604340a7814101b63874041414f81b6384404140db826e015c2f38093021a035406d81418dba17943a340db80ae179c06a8137012604340a780830e523aec00c87491fd63fc475189f30c4e3ea416687eb1072222c0a0830906220c6c18e89d9137a267c7148f5b01b60adc24641418032291c2a0805713e61c6c54d866f1f3626f42718f9900ce0adc0f28c13133e04fe07283030c9a14d206dc07f00ae179c12d82ec81ab04dc02b85e70126020c7ce87d48127020c09b809100ae024c52a82af13e202dc1d9819d1f061b9406a830906360f8415e89ba81ab0abc02b8a09016e2a047c186e50d8e27c41668019148a15042f380d5137607ec337871b1122222457c8acd19260c0c76f8ca281ab0abc02b8f830dca06741d98a0913e20b3400c8a450bce0af45c9817d1ebe275c4ce883301ca16342258fbb09de28ca05bc74d143d024e09b80190122015c2f38387021a024c51d889d14a6279c50a862707663f4c0ce8f830d8e02dc06a89b10cde223457c88910e36308c1438edf1451035644e8057033a0ecc00c8a3b057a2e4c0be83df139a264c1ae8aa516fe222c5be8b41145102de4f3878106362e4c4d84093826e015c2f3810d01220e1c04187291d76050406d8267076606747c180b7012609442a084f71f061b1c02b819d076605a406a813f0e3619bc33689a71716278a09fc94d117e277c313888b1122222439c8af9174633f416a8b93134e19bc7528b2310a22e3a06ac6270a8213dc02b819d0766179c06a871b0cde19b409f89a9135a0b3476f84ef0f3e26147dd861b105616bc24687fd0712269209fc62709ee015c0ce83b3057a05f41f0833319fa1e7c4158b41131e16bc4e440d589ee015c2f3888b01aa1ce42778cfd1f76186c2d58e290ff9024e048813700ae020c1c381410e52036c133819d076627bc1078091070e27bc05b8541026e015c2f38083021a050439480db04ce06741d98ebb012604fc74889530c5a07744dc8c23146213bc7dd861b091a190c13d87fc83bb281c4f782cd041a0af40ee87d302fa1f944ea842713362dc405d8d991066039408084a108961e1a09fca07059a13dc02b819d0766179c3cf882b0fbe04fc4dc8c2314623b7c277899b1f76186c2d7848d0ffa0e244ea413f857a05f41ef83e113360d741998aa513a9024e09b8a0701220e1c4f782cd016e13dc00c80570bce020c08681410e52036c133819d076605a475d888b11122ce45bf883f1cd22b345d1862d0c5e07744dc809318c612342c28fbb0c2e13bc2768d390ad9024e50382cd125a25c4470854109ee1ca44ea8427154a335466f899b0cea3b7c0498a30816f024409b801900ae179c0418387021a050439480db04ce06741d98ebb13fa27947508a4304d204fc05b830906360f8415e89ae816f02dc38d426980ae0064337866d135e2e2c51340b793ca0b3448c895d119a222c444890316fe1ce456689af0a02140c15e817d07c226445ee833303fe272c3b580b70699099e00c80570bce04340a087291c7a27e450989e109ee150416687391116099c54f8e2316262cdc0cd8bb31b2d099e02b85e70a8a1c6c50d866f0cda26ac50884ef1f7631dc246425186120f8437c82bb04a1083e184831b07c20af44dc41dd93de0af43e9817d13aa109c552899a8283015c2f3800f001a050209fc2870a963b7c5134137827a) (q (ReplayFast.packedGroup 6 0x259c6c380830f3111664a58b11037d115e4448ba3170e00644b380931b0e1e6434280fd089721ec041c083113903f60498d870f32003c006800b01fa0af4720444791122e8c00c89670126361c02f889c885f079c3054233917a06fa049c093113906be5be80bb035d076e277868708e9024e3cc81cb001e00340058843006a201401588db0032259c5c384ff085e005c049894b06da0c4411984330e36222c448888916fe20fc57c8acd174621cc314862b03b60c140e08513088e21ec0728c8d01aa14d414485e117bd111e2b38bb483b708cc007800d001610bc049894b06da00644b384ff0f322e1c18881cb002e10cc38d888b107e076c30f885888671e643338872846700644b3800f001a002c11943d591821cf20edc42f0126252c3cc8b870622072c006800b001e005c333871b11160db400c896709fe076c41f82338e3e0f520edc7990622072c333871b11122e8c566889115f213fc007800d0016210c01a8805005601c431483050a261a14119833910f603940ed4305963e199c27f8bd7086a309c2f0830481270034005800f002e1e645888092885f00644b384ff11b601c45c387990396003c006800b006a0af421786870d06144c4398859086a10cc4a58333045a111c43d831d188a30942a24447866606947ad82e9022d10ce2178873001e0034005868310b2187c3cc86870a2610d432e82bd0032259c27f8b8703960db4188871b1116222441f8ba30e4e1c7c6228849111e21ec1be8f5a885f0af400c896709fe01c45c38799001a003c0058035046a0ccc19c894b10f603945a0851310e610a66138c2516f9109e15e8b7884331f44432821887eb0b1c27f812901c202c46bf87910fc90f661638e1687ab115444743c18efa1c3c1e043d3801e3d1c32043cf8b1e175c6d343cb83f60c3416280e5165a308404a438b8b1a165c6e44387819e068408c41cb801a002c00781cb002e1e6429d87490eaa1d5c4478d87119622742a0854f113621ec59485bd034a22e440c851c83971e64006800f0016072c44d85411139072e1c38799001e003400589130a760034007800b007600d40e5854309de11ba0e5c1cb10f6153c44e41cb90e6072c29d800d001e002c01a88db0b7a146c6188119034a1d3446541cb87f214ec007800d001630044a585430d02118434388590ff60c9c0e78d0910c21f9c30e81a506da072c46543878f32150c3cc853b001a003c005803b006a11d4277891286af1d346e443258a0218b441f4315958a050c0318bf6860b039c57e86590cae1b3466b42e193ba1d244ec429f82ca1742148c4ad09621862143c1bd1a5e29a213bc1650c8e12c41f98f5500cd09ce1998f6084d300644b242678bae096e00c89e884a301842e74221847e0d1a107ca4f09ee28fa105c019037306e41058a3a8413329c37d8304840b297c53486af14c507764958a4c83b30dac28881bd9472101453f41b98416314a0cdca250b2e284a0a0cefd00cd047607285490049043e35d8ae6821b10bc2198ac0820f2f0c524410586220b1433b8ba681b718bc41f40cd885630b201cc18701d900de58880db0ace00dc22e84591d0e0af45f880fc806f036c01b8107007202040824037806e0ce4066819f18f1041e03e80db020b159c0a0819b01fb0ce4023882d046900e606d85670672011c01c80c5001603f41588141046a2fbc6268e868073036c2b38141008e0ce408280db0ace3a1c19c80471f16019c19c8047057a13ac5fa8471081e00e206dc0370672011c5da80db1622041c086814117c211cc27a84ad1f16019a086c037008e2c445da8141006e121c0238339023a03140838199020a00ec00782b1052208d4174829d021d041e5888037008e0ce408e80c5176a05047438339008e0af42728235182611d40dc8441007104160ec8205001903b600c85f281b70ce4066819f18f503667728066806f041c01b80d10a463dd42588ec2806f036c34381070672011c01b8c09034a04145d88e86806f036c05581070672011c03f807d01da06140cc818718f6033401b845708b6111c1fa81bd1b6a043406c8b690b91043608685c9071a0f720dec185096606f201bc185037a1a1c0ee8037081e11bc27484af16ea3a1a0eec185037a061c3428687002a07741048e86827b082c09e850e841713e427b8a4c841313a42378bbf0c2907760ec838d15b1036e0838339008e036c03f81991ab212dc0ee8015185d077606d81070672066463d80470522061417483dc81b7036c06280f2837b38a41ec806683370af4743415b94ca29c40128a56820f0ce408382ed067204242b3838d02823a1c15e8bb717ea2e4c1d9829c82831a1c743413d8fc2163c53440fd9c52399403340db808e0ce407e80db046903f659b813d06720bbc0ec80fd00fa082a09ec33905de08840ec82ed07160e241bb8ec317622cdc02381a503320f2c09e81ab0282020414f8155803217cc3a34141837a01c426f815508e2133c0a041558f8e37bc383876482831a7c37f8764827b011c084820b01020a7c37f84f5088e04c600980f281fb0ce4176838906ee06f45d88c7b0ace082c00c8081053e17cc34f8d1a81b70ce41768bb1057a0f5463d85671d0d035619482cb128d028626284d10c35020e27f893e80e7191c0f481e11bde12ac0334057942a150450940198106) (ReplayFast.packedGroup 6 0x17b400b445b93161eea22cc6d90db6005a22bc561041508be343822e889f0b346ce8ca688972b8434f4447819e059429044338c4e29ba1f3c9d1149e265c5de8ae909710ed61db83b5002d0f4e53289f315062a241628d928193032403b43ad9c1a0d521c5c2c519c50e0e12a835886eb36840688e290832148a1b9c6291995002e1d983b100150db64cf854f14ad0d5e6b88a591342153451b432d9bea38ea18acbbf0c250c1e4cf8559148d0ace2ae85548507061c6044281875a005a03cc9f3063a267a03bc07700f105063de819480f70ccc6508e29028101e603d8079002d09c670683ad07bd09be0d28567090d090e379844e846b29242cb8a66846722e41ee4231940e28744f78bfb133508be2d4822e845b09c416041db93fe0b344f341cb8ac234020dfc5df1ce906c62b3804703b506ae3408c63057d067e27782be82e300bc01880951211051619c8b4c81fb1f643b380938252090a041c685156500d627f8cb880571ccc32084b111a500965288a1b0de2281200bc00b10e5003e16f82db029a09bc1ba400d807e1272005c0170ff61e6433781cb0032259c005871b1116009427f889c8017005c3fd8799001e00340058082804b1e64007800d0016005c3fd866f0396009444880830e350096007800d00161e6401a88590c3e00644b380fd18621c7c41f885d002e1fec402802b0eee2be401286af1a121ae444b861f0cde0c6c0fd888d05a20b3c1c18b83097a0f9c15986d2804b003c006800b006a216430f801912ce03f4618871f107e0db44a58b39039607040a2889b170e024c007800b001a0b34424836d1296006401283771c0905162cb8c0c81fb2dfc007800d001600d442c8799002e1fec07e894b064e0db40e78c3681fb2c4404940918e4621f2038c889159a07ec18d889115f219bc32a871106060bfc0b886290cb234dc5d18777045203940738bdf15ae0a041414035802e1fec3cc866f001e003400580711196020c01a8091117a223a048c0170ff61e6433780711196002c006800f010600d45c381fb03961c6c4488af900321ca40df889d028a252c0488711004a195c0a18b43086a16fc4b98512812305144a5801912ce002c006800f0f32005c3fd866f00e2232c0418035113a13fc3a4809103961c6c44580fd0e720abc36b88aa828b072c00c89670f32005c3fd866f0016003400780830e3622245d18035113a2c7c27f874901221c7c5c381fb159a224457c888b10862014015836d012a0bfc41f81711b461e5c1468aff0452144a041c31b112d00d63cc800d001e002c44d808318621d24048801912ce165c38f81bf09f2005c3fd866f00e2232c0e5871b1116224459c880f15f214341fc803512962e1c07e8711004a223409181450d8e35ac1d7837281fb005c3fd8b8703f61e6433781cb0e362224566888b0032003c005873905fe0abc1ce86d70c8e1a7c18a8644806b0034007800b113600644b381cb16720dac057880f0b2e1c7c27c80170ff61e64337803511b60db43b9873910f60abc0d286d702321a742b38479092a129c2558f3f0ae5020e00c896709f2005c3fd87990cde01c446581cb001e00340058843100a00ac58884551296361c193836d0e36163c4458b3916fe33e474f873506ba0df445c884909361c9c67f40718032259c00b87fb0f32072c007800d00160eec196874d092e223c1ab858d118216f439a889b04f61c6c27c888b00772ce46744017802e232c3cc8ed9001a003c005803b1136005c39985bd092d00ee006800f001600644b3838b001e002c006889700e200644b384f90f32005c46581cb001a003c005803b108600ac18b808310920b343a684970eae223c048889d1e5a1ba44a5887b06be33b407e8859060e222c38d865d0cee312c28940fd8e9a223c1ab86830b82234a049c8cb0f32003c006800b0e9a125c796888e81071e6400b88cb01fa3b62038c017001e00340058071111e125c5d585d5001a003c0058071111e005c46587990eae024424b8f2d12962e1c1b6832310e600644b384f90106072c4218805005621241dc872706be1d1c04982dd113a1b5c16d8cdf016a177c2f082af1c4a189c3fb8f71068e20ac0d88263047e0ffa041c00d001e002c038888f0106212407ec0171756125a049c7990646072c3ef8b7f0f3e222c313861f0eae1c6c157880b012219744628de107a5020e00b8fd680e3005c465874d0f31005e0498d870f320034007800b006a01c400c8967002e19742198091057a08d4118830906660ce40e0894b10f60db404182331135020e2c784f9167d005e5c380930f32072c00b871b0622116200bc01710e50096007800d00160db4166894b16a2212200bc017088e144c4448ba3170e00644b380931b0e1e6422588db170e00644b380931b0e1e64007800d001600d401b84870672045c4a58565015e0c4444e889b0b1e17ea00bc4470a2622245d1889115f2222c5bf8071170e00644b380931b0e08343cc81cb001e00340058843006a2014015808310f600dc19c894b06da0c4400b80af05be0b740e0826b113a03b41168e67004a2c7c1e8843901ce2bf43a387630f11005e007800d0016111c289803712960db40cf889115f2236c5c380931b0e1e640e58843100a00ac22b8859035603f444d8687113a0a840428016810722245d18b870032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec47298fc709da13bc2ea86091ed238e472c81450886152c27f8e5b0c7233020d4c92f0e523a6c38c82bd16c21d842bf8019040a1cac7488017033a0ecc0be83e119820c2472d82c50df613bc71c855f03521da237dc7610afe1ca449782bd1d361c645b08017033a0ecc1f08e5b058a0c2422f8019040a1cac74886fb0c3614ec3b4c71b0ed2222a3b0c7291d361c644978761091a0af43c483b107661e2e5b080168f130af45c98f63033a13b472987659a2e005a3b0c7291cb61ca474d820d1c021bcc38c872b1d2224bc3b08765059a110c1d78e590f122be4448871b0a82153c6398ecb19811e2653b820d1d8e22343c3c4ef0d8e1df672986ea8ecb29dc0fd820d1c021ca43798019040a3a4472c84ff107e1fac432888b0606195c295871a8ec31ca474d8019040a1cac74887610eca1da641f84ff1cb11d963578a8103f6083470087290de61fac432888b06062e0c38d852b1cb11d863948e9b041a3804379872d059a110c1bb83af06a607c472c876118e63ce42fd47618e523a6c38c82cd08860ebc72c820d06ee0d4c0f88b510d5e2a044ba89310de600645c08ecb05e233045a1854f00fa151437586c700e11d4e1628b5915491d160ce86f909da09c2110c43101d2088239dc74d1d511c763a68e9a83533e140d446fb8cba2d6c70040db859e036a270ce2907921382379c6fb0de6123238cc52d0e963b5a38bc5671b291bee4e086f39cb60c6c74d46f19c520f741ed81a30576019a375c45f0e8d056e166831b02b51ba60ce84ac8dcb36d4729845e8db70ae45bb46a5834a05122aec55d0fd5193e388864f0605199627786d88bcf115450689f9141219944ff85e70032280427f8a0d13f217a479684ef138a277c54e8cfd0d4a117c36f86cd140a188436c89a902b6150c2a0835d165227f236cc68717e11b3634086fc8d4b3cb467e8019140213fc06589fd140e1504048888b0a8a37845024665964a283479689f9138a0c8c4fe89fb0032280450485e9140e189c3368bd3174d17a632f85e909430064250465f941e006448f45e9941a11542f4863b8dae1ccc7c388c08c3b0b2c05a82de8c2b04a4110c2cd0ed61d9c3cb8e75044118362b1852119f6031a0fecee303f9152600e8548814f150405342a18a820a82182c54b060904f6284813c8433197c10c458b8e22368a0d7c559035d050e29e858a819716f45cb40858cbe021203bc0cb00ed04ce0998076827304e403b40c3818601da063c0c700ed03160628076815302a403b4097812e01da009c01302850046008814281e70044079460b8336285a2f9ca6f0eb2287a2f8c9d90eae271a2f7c757143917a64fc85e78eae282a2f2c0911511178e3ac89d08bb7291c3ab8a128ba719bc4de45c18bc203a46b145af94961c7c51e457b94d229d42eb8a5a89b705740a98382887f391478c853317ae03944c743e39cf2290a1e9c3e30b820f7211dc3f91af906462eb857a82b719e46d540eb93e62a3c00c8a650a8e03ac0ad8b1f150503ae1e985af0aca2a3c2fa80191d0e3a8c2a387c3112603aa0adc3d30b5e159454785f500323a1c751854702b62ce442f888b01d71c6c58880eb13b1056e2fa8e87151e0f4c2b28a4702b63b3c58889d882b717d4743815b093639320adca8f0a8e17d400c8a650bae0f4c2b28a470b1e301c4758dd102b6039c75184651cce16bc7438449077603d44bc893511d2064411d84db0bfa215442b8b6b0e36174c4ec80bf006e1e8c4de88170cde10fa2e9c5f501d719740758a9a84772094413881704761e4a0c8c19112fe1ef43df881704772b5c3d288110ed210fc167862b03fe08ec05f840b03a215140db889482b717d400c815a8b830a4c71a45af951e0c6c18889bd006e27622b4c31b112222240388af9159a2e8c6838ddf01d21c3c3888da319de0a343cb43d38bea15a42fa88bd1d0d03ae66183d281471c4429f843509f220e44328d15163e14d45cc86570bc2028c17d828b01d516ae1628d2c8b1310d427f862701221d4a2c2c6170c3a17ac279458195221c7c2bdc01914c91576162861f061a199461945558e2a1cbc61f45498aea15cc0a483e915a5150e16281cf0f3e3a0228bc3af07b9144e59e8bbc84cf27ac13389e689ef24ec546872314d113d637086e3002d13ae6cd84f91ab513965ab8cfc89bf183424344d18b8222e2262c39f089d12e64f384ff13d112de74884a1107d0f6652089fd135e290c4e583d9142502b60568076896733cc4e944ad87660f7a250ce2114121c9c53144938d023122222c445193912463048e52888b32a424989b5088a26ac3a68f2d138111166548493136a1c5c38c8309134e11144de8749092111160d2849709420ecc00b84e70dba1c0c1e484448943069424b845f176626b400c89b31e5a270438f83dd1e4a1d1c1bb89bb0d8e26e44d48627059a00d44d84497856a0ec41f04445803226cc79689c10e3e06941ee83e307620ecc1d782bb002e26a427385eb0dba0b3430c8bb30b1a37d44dc89ad05da11144d78d2d0fb602bc4db84b10a1e3ed44158d191375124e3ac874b1356124658889c0891b26ec35789b6890f23041c78d9e890706942b3861c88e70064656446f81ca047418c81fb122d01ce5a587330e6a00140b2807288bf17ac22f446b87ba0f8c14982c088c32bdc2588d1e88bf) (ReplayFast.packedGroup 6 0x1b7c00b824b00320b1c3a6809f0766182a04fc09f04421b7436f801704961a440e4801916fe0d9c39482c705ae0d0c39c84b71c7a067408681c100b20c241f082bd1951043636f845f0dba0a7c00b409f8e9a088412580190df60c940e486dd0dbe005c0ce845f02d200640498b7f06ce0b1c25c83111ae6082c363869106220b7404f86f50ac6115c08684ff1456265433682ad1875043648e88d104161c3c2b18457132628a43368b7d11222be43298c711822043237ac61b0dea190c2bf46fb8a6213fc50a4615927223b4560453194ce1d3450b45158e9a2442192ca5309fe2982110c24b03922dfc1b382c705ae14541108a5914a61e0439c82dd064a082a110c019058e0884542882714cd08860e4801916fe0d9c163822109fe082c25c8a6106220b74192c0af044a117c72986010c0a1482112c74700162d8427382bb07a237d430c42218e420b1c19286910032024c3fa8b7f06ce1ce441f862f1d2227bc470892d06222c3c16e81c10c8619743408f5114621c6c4448ba3044217543a3839d044a29842f085df0c2908862988099044214ca28ac0190a2a1d34305ca17142a13fc39c8a1c8a2b00641b1c82d14cd092e0e48367058e092c05b86d706c6288c3fa89f5073e14521b1c6d70e421fd434e84790032203c394874d142e285427f869f04720d1c1ce87470dd617542f5828f0ae620d4725858d0a3a182a05bc0b71515092e125857f0392006440787f516fe1c841b382c705ae1b5c34e847910623c9437583630baa17ac72982b5061220d427786010c0a1bec16e851d0672082c1ab872b0e7620fc2b9861f0b2e2902418c39d0a2b386471643638dae3c943758d4d092d092e5bf836705ae092c0e0805910922a2c157c31113e1092e0e482af07660ec400b845f16c2139c36e82bb07a21bf430c861b1bea1a04323824b15ba0bce1f884d2855f072439482f31f8e3c943a386dd055e0a7e3238643033a0a4400c86f70dea1ba430c861b0a2a0a7a179c1c90bd6117c36f8e53056a13bc30086050c120f8437f83090cba191c0e4801907f220d434e8a8b14c629545408a3309fe152c5f541c980321fd45bf872106ce0b1c0e4874f05e629cc535883106c629bc36b869d0d3e08e41a3839d0d8a3c921b1cb7f06ce0b1c1798a73109a26d41938b0f03860d8c39488d9124a006441280930e421ad434b883f09fe22da426c74f03920bcc5358b7f14e62d14418c3670e52070402c831111850bce3948c390e9e072416b874b14fa0bcc4188a8b10931b5c34f88b310871a0c62b4831803220943a582c710590bce00c88250e960b1c1798a8b105b2a1452c882789fe1ce2179c01903921d2c53e872918721d3c17986d71e4a1a74362c4c9106a191a34bc7f512de1a5c36241c980320724412ca670e9629720e4c74f0c62203c39081c90e9616442bf86d70d3a11e46fc8dbf14b10bce3fa86d70d3a00641ce8fe31c5a123c2428239099507263948c390e9e2dfc53982f3136a0af446c89250c62024c3fa872106ce0b1c2bf86c30d821b5c62b870311861a1c686831114da1a84587837304720724362ccbd069518ce20f8dd8812725f440b882512ca2dfc029804f00d601b402880690126341439082c7161e18cc362883e904b15c41344093812609a240cc74d12a9024e04986c589fe2582049c721058e20fc31888f500da01ac0348053115a013c02887f516fe0d9c3a48817161e06cc4bb837301221b1443787d701262b5a40bc31112990fb620e85610a450fae1f583ec83eb09040fa480b80ca01842e848059cea0d1a1f4c7350056191c39982770d0a2f0204dc76f0f1a1ee43b583e90135200e00a84ca82c309ec0b080668ffb13a420d84768ff71914040883487cf0f9c51f47bf81a21efa3f2c19d04e106060c0801089971a7c35184cb09291f86408840a8fb33484758883880131fd400446c9950e2a443648a8c8fa70d9c552410b8cde024408547cb871a0f4c17547c78662157c01f8b1a8f7f0bbc0f488cf05d91e962ef85e10f2d146e21a854d193d0e4e2e383930b8e07a417885c703d2146c32347998f3227423d1c75513b11e763a689dc8f331d644e3477b8eae276202ec35f0fce1fcc3bd82dd0ef201741e247918afe29fa153c2a707891d867648a568e772754530872d94862cec4cd472b932a02ec51e471d8cba3a92297c1fb0a5e196a38cc1fb0989038e27f85e101c614ca0d4c1a90e7515fe0d48ea90e521c72145c6570516194a246c68d0df9110e6fa8b96840b359c6fa41a99d2224bc394872b1d361c6400c82050ec215fc0d486f31c02110c15d82b508be1cb471c848d19821e246398ba7058a396a3c4cdf5179d12363968e390e523a6c22182a503523804379848d0ec215fc2af803f0e3622443bb8963043a073c53b81fb1cb51cb63948e9b0e3224bc22182b508be0aec0d48e010ec215fc00c82050e5a13bc76f8cc10f12184c6fa8dcd18e51e2622b85610f11110e3948e9b035238043b0857f0e321cb44978b610df6117c00b819d0886186c383868d08ae2ecc2b08cc10f131dcc63944438e523a6c38c892f03521bec5b0801707661bac70086f30ec215fc00c82050e563a443a284ef088638e41638e590ed313fc2a58aba8df7394c36f84ef0d1a1bfa0d4c7291d36006410287190e563a4449782bd0352)) (q (ReplayFast.packedGroup 6 0x22e436b804595ee1a7200dc04f003634c4022404f809e25f2029c5bb1add014615e808c809f021c045895912c201a4035805100da013c02989770a96098a045c06900d60144036804f00a625dc4a68951059a115c04f8945011609a4393896106c613fc29d85470a9e15044b4894112ba011c04181e31a0a252430f8715079625541cf805c8797011c19c81a504de30240c381850f120adc0be436392a2253422b806d00d601a4029804f00a209a427f83cb12aa1d641f6874d0eae25a44a4898112f218ec1af8de11a660d8c7488f71100d0f2e4a8806900d60144036804f00a625dc04f894509ae25e41e584870a290f2e134872709fe2534166809f128a01b4035806900a6013c02882bd0d0e2edc00583cb13021d2c4b48b7b0d4a1b5c4a08d330c4e18e21e5c94d00da01ac0348053009e01445888de1129234146588dce810f021c1e583af12a90f2e3ac874d0df5023619c8bf4810f1c84034806b00a201b4027805312ee021c04689790e921d5c4c08b5712a902364b082690796215437a898117561ccc4b4858d01191bd604f89450e9a1d2c4aa8515884e25a21e5c4ff08ae20bc5b5854512da37841e58980810f021c4b48515010e25a43a58b571301021e39086f512aa11544c08959013e2514036806b00d2014c02780510e9225e435289771282258433680870f623d9237ac74d0de91c8604f894512c2151c2a785410a9625a44a0895d12b206cc39089810e9225e435288188e430e1459446fb92d21bd65d58980826704cc03343cb813e2514041868512ba19042cb88ae81132bdc1c24087929a115c043808907951afe2b18e33019e0cb2046c089011a121c2fe426388ae19b421a8262890f175c13444578d7e255424384568d7f1afc40b89488d7f121c4b48b110e962602243c309013e25144a68311063a0c5c4a4894112aa0694243860b857a072635281c91c5213b424b83b30ec9121e4bc8749162226021ccc6831791078e068897b03c638ca156c4871b29027e4be839912920ab44aa809f130201a4035805100da013c02989770cde1d644b48bab129a254435f8b731809115e3ac8968873325f422b82ad813e26044be8399013e260445e895d055a25a44be855300d201ac028806d009e014c4bb866f0116021c38d88910eee08740fd894c855b027c22a8980813f01a4035805100da013c029897712fa19bc1568949064e182c04f871a8c170ab44a4897d00d201ac028806d009e014c4bb866f11221ddc35f894c813f25f41568949064e1d34305897900d201ac028806d009e014c4bb866f11ea22b44a681fb058a1afc3e887cf013e2c24566809505fe0ea440089610b1614ac32b42ad92fa1d344aa806900d60144036804f00a625dc337808b010e253418d81fb043a1ddc448871b0dea250419a82ac8deb25f42a78960855b25f4106860b12f21d344aa874b12d2253418d806900d60144036804f00a625dc337808b03f6021c10e877711221c6c29d81a5092e117c76f8959009a0ab409046bf80d201ac028806d009e014c4bb808b010e0c3447946a98822147234bc5bd1c9d182e4be84d78e921d5c3aa84d7130114563ac895489af255422a896888f719e438d445792aa0fb63a683ed13010ab62ab855f05590fb63ac8f2d12d10f2e072810287330c9c588894886c7022c044839f07890ab64ae80d11281098e043808d163a114a0e4c3351eb106fe15b8066836715845b7414f80ce37d45b64135898220d208dc1170236159c02640fd85ae32a418889eb13c21a9478140938e52027c6d7809f026a2a3c0e487f50e520d0c04986a9151627d418789a101fa3f8c370883081fb0c2416b81a507c20f7473b82790732059407e845f0dd6186430b86e10ace13ca07ec2b113ea0c344df4093813e04d454786a9026a2a145bf8b0f003204d45338a5909fe1c84163883f036627d4545809f151e23b449c8093101e1fd41b38373029e09b435f80fd197a0d240df8574829f04d400c8a6714b213fc39082c7107e187c53e8b7f06ce0b74057858d046a053c04086e3115614920a7c13514b20d9c390801914ce13fc163883f0c3e29f45bf8b0f03920b74057823507da28dc21a809f151e19a42c68373036627d4476893901261fd422f8bcf13420d5c2928d7f01ca0f2c1fc87671a461d8c26b8263100904d60e4809f0032024c40787f516fe1c841b382c7055a0d8c5938b0f05ba02bc09a845f029e1d2453289f31506295c1b984ff107e06cc30f8a7b08ae1b84418874688af299427f893503821c8400b819d08ae09b432380fd106a1a8c11c8347069639d465e85df08f615ca22bc58d0b2e186430b8a470ac2352c292414f813e0ab40a74135813e0ab43948fc301022dfc1b382c70e42072404f836305ba2c3c00c80930dc604d42ea8457015e203c59c87290e923fac49a8a6514ae13fc41f81b30c3e29ec28a8a470b2e150467c850d094609b42a445158ac622ac291445796fe0d9c16382dd015e027c0e480190e421ca422b87491fd629944f98a5706da260c07284ff0c7210a430f8a3507da29ea22bc749133d0d8e188874913e50ab604f83670d5223a449a801914ca0b1c04987210d6a0ab441f84ff14ad0c9624b845e855b1c8431786b70d2d0a7e28a8938849710fc72282218c3e294204fc019058e092c1b182210dba) (q (ReplayFast.packedGroup 6 0x205654a88df117a38fa401cdc50dd51f9638184e709da1f9400b41ef80ca0aec126880303dd202e29c810e88cf22cc233478d8a721e32402c08100fa03b2400c9bf13ea268452c80b1146d1f363998ebd0dae1cd41ca857989561a72101c5790f9a080a2a6c7130e1a2c245d1854c8fdb3a9474a47db8c220f4a03dc5ff083e01ea3e7c31915dd15d62ba87cb901e20e20a0c101020614e40a581408b9b26542eb8996899b015440a418983121332240c5cd09011ec62e28e150b8d00be342802e84a3019412841918322295a2e6c8230b991eb60f387368d33034c717806686971a641a547a5997e191a3cbc0cf02cd1e4e4cd854f14a50abe54582af13ad1e3e116879e8f1b1adc35a84728ee329cc52c85d70032299a3b7cca9137e3fbc4fa458b98e21bb45c2428d8e222224566831b00e2162c14685788c2b22245d1889115f215367cf85348557187c60542658c1e15e2118c23114a508861108a528437086c10e82650555074e2e98472816319c405840ef960a09b40e940b1886a07ec072854d0632311447b88410e2203ba04dc0b10c1d013e02786148047008c027809a8edb008c02787a48147008c02780a28a93008c02785488ad3008c0278568821f013c08741c7809e008c0e340718046013c0384305809e008c182476b8046013c6d6400f809e003a006c023009e0032053c04f014d074e02781d28ceb008c02786748543008c02782a0869b013c1a64767809e39fa172c04f05c91d9602787ac83fb013c0fe4763804632da155c02305551276027802309391c8602780231ce91c5e011804f19791bee0278023192d1bd60118bba803f008c027801e839b013c01181cc8b17008c2c546ed809e2f7a1ffc023009e0ffa001c02300051b36011876c8d43008c3b3465f809e008c5e6460f80461daa2e9c02315ad1736011804f157d15e6011804f0f2d14e602780230f25145e011804f0ee11456011804f0f1d01be011804f00dd135e027876e80ab013c02a4487809e1e32239c04f17c911ae0278b8e87db013c57e438d809e2b0a1c4c4350a7e2e92192c67117310b0e5f184ab100509762b3825c84d309a4542429f809e008c2a58435162615a438d4269941a288c4df882113e905d653681751509098e3ac85cc845b3c34506409f813e197a0fbc66f150507c6588803082af07dc10089b8818b006419a837716a20ebc0e281570332004c00880c505d901ce147822c806300640398269064a06e401b833507da00c40d28567053e07141318ff1059a20fc0f88e29071213a46da84830bd612ac1a883e11bae1a747e186271fd507c600c846b07a60f7440582c308be185a0e2c3770a2d00c61928037066a112446f803108ae11cc2968679175e14dc027802308ae14b433c889115f2187c0fd865708720714481858706ee0ebc1a981f105d500c67438037066a00c41c643ed80e60c9401b833511160e341f684739d0e00c6340803088af0dd44e043ed866a00dc039832511160a7c22b871b1fd6199c2e9438d871a0a7c1f684579f461d24228c60f14ad0fb638d8579137a11ec53d438d952a14b438d847b1bfe0dd63a589b4864b15941ba42ad802a37ba134c335162227dc15688c280e709a418d832500e61cd44fb407384d20c6c039886c864b09a418d838d118601ce134831b0ace01cc4fb833505590a7e0d2829e855b06943a489f3053f0c9476f4269806e11120b8c4790d4101ce0d28037066a0ab43e54033834a1c5a018c49318c61f6a011c92d00462472016c4ef0d99008e49c8033127a00b433089290cde240433689150cce24d400c89210062008c559891880471504011859710722ce460a83f90c92079c482874d177a024c48888fd121a315c15e83af00a21b740be8bee806700b433089290cda24543338de1126900be59a81e50b8d00b649c8019124213fc018802d1232150401187ed1072187c59c8929005e00ac49e402f8a82165c6638c14805b00b4492874b0eb224f445e8910805b01cc00c892109fe1d2414f8935005a245421380cb120223f42a7833104d100b600c892109fe00c4016802f0066152c61387ed107a187c40f8929198e1142065c56309de1b92039cb25127900c649c865d006200bc0198019124213fc039853b0a9615042a3854f122a246449288fd02e224a45c1886b0f8614e42ea80cb126a1a2c3ab83cb122105c6039854f11fa150448c854b122a14ec3408685083a05c41f6407380e6241400c892109fe1974018802d005e00cc6a188f704d220f430f8327103e2be449489010cb21a0c3428935122a1bb4229407380e6006449084ff0cba00c401780330a76152c2a085470a9e245448c892511fa115c4948b8310d61f0c29c85d503c61a2c065c4ef019636d414f893c88af150448c854f11fa152c48a853b0d0a10740b8864680e7006449084ff0cba00c4017803311ee09a4313861f126224a4039893d0e9224d43418901063624221f6c9350032248427f865d006200b4017803306c61a1448a8c270a9620f440f8af919ea114a1b1c68f083a191a134c71b184a350a0b8c65d038205c4558890482e32404018802d064e086c3e78acd02e1098e2f4809f923e1c9c534408d9d7e28a42ab8a3a811711cc4e8408784aa093409c812f0912019a036c69d15ee22e2034c0690e6901ae3cf8b8880d3) (ReplayFast.packedGroup 6 0x37e4542823d109e276c1af8a59152a1bec313862b15161d94707839a847b27d43e68a8b150a189c524801914ce13e43918bc314e6288c4768a0d045a1e3c1cf87150f4220ac3fc8b6309f21c8c1a483470cbe04940938129047a08fc12085d90bf20ffa14eca4909f202420c7c20107420bfa0bdc18f090d035619480bb1602035417182c90ba60dc423940d989ce13b47b18e29169205ec0d1829d01b111761d98f2488b3116437e8d6708ba019c24284d289af27d44d08a0d1492299c4ed830f167508161d883b3040a005c1e88b60840b0ec41d9801709ce1b7422f86190a46081426b452387620ecc00b83c91a2d135e1d883b3002e1b74273845f0c32360c543861b0a760ebc5038a850032135c4dc8b49057a3d6c4ea8f030e75135e54289ef0636290c1d883b3002e139c22f861b0a76186436e83af140e006453087030dfa3a741e4865d09be1c6c543888b09ae2ce44ea836b015e0bb226bc53b14860b5c049873b1116159c6118a30898f0ebc37586dd002e06743a286191bea16ec25dc2bb04e11136226814088cb0b14144445789de1584729845f0886186c15d819d0f1510ce2b08df51a01109623e85950ae5100e19c8c7e87d72ce43878ea10a1a143c1f58403018218bc3158a8088230af47ad440993ae02ec4ce43f38d3e3594381430d824a02fc36687a8839b14f418682c5048a187c1a281cf107e1c543cf8ccd08761f4441c88650fce20ac20384650c3a3a7c0e643e58b1e34b21c2c13906a90d6e6fa852684a30b142ae8aee846f01f41db835a83330fcc3204191832229c2060c0b5017a074a035c7290baa1dc43a788b71872000c3a5801914ba362403585cd0baa230c00c8a5d09fe3f1c001853703320304188831b13a211140188b95057a28b465d81a9086a187c00b86dd0e8e0ebc2c382cd018e051622d886505ee2e0a060c5d51f8e066429b88c3003229742ef85e109fe236438d889115f208dc79280c1028a29bc30a82d1059e093e60886ec846f0e741d78181059a161a0d4c3b302f9066629b866f0332115c0058017057a05f20ccc5370cba093c3378bb7057a115a0c0c88b11120dcc5668766828b17544618fc70e8e030429b86c70dba20fc00b87eb10ca06640a28457063614ba035c4ff0e96362c39488c301ea236418e806b059a0b142c389d116a20ebc1bb8bcb0e8e14dc5a486c708ae053633780710e3501ae072831d00d603041ce8af10fe21fcc3e188950a6a1c6c3258a6c81833c94219853680d7039418e883f08b61fac44583030e36193429b402f94420c5c4f940038a762a8c54a88150a8e00bc535841d0006148c68085c50c8e058439a400380063a1a017c8150a8e000c538802f0d723b9a017c003152a22f47944003902e242c0178327102a151c5518a950a7601ac2088aff14d6073c0608523015e000c43087e716c9000e0178817121620542a38aa3152a2bfc53581cf0cf201ac1f288d908922a5c0a687111ad2000a0a6caa3102a151c40b890b005e01ac29d8a9515fe29ac20880c10a4602bc76e8a5d1b1613fc0e7832705be1f7c212879e80071c4416482cb0c7a000c20440c1818214ec5518a9515fe01ac77381a90822006436b869d0912249a060c53b15462a540358411124501ae40b890b102a151c1c28251005e205c48588150a8e2a8c54a853b09760304537806b1dce1abc0a6406b8b66297427f8d8b0a460fe420e8a6b0cf2073c310806a8183094454a80c10b8a171c2d98c6909950306128802f102e242c40a8547121e2a5c54a8aa31dce0604060814d95fe29aa060c0971b12236407a8237039e0c9c16f82db029a0dc406087a90d82135a0c0cd89064e2bfc53581cf046e0b6c47c835d14060e0c6328be302b215f40c042378fbe29b400c861f046d12ee40b890b005e0c9c40a8547152a2a8c0578aff14d619e40e782df0fbe2b3426389ea84a3205c48588150a8e0e140178817121620542a38aa3152a094457f8a6b039e02bc193853b05be1f8c57984bb14d9131e0e7820d14da2f1430f8b0b0a560c0a25dcd010a3a2d3c5354251902a151c54a8aa30a76149c20e8a6b04a2109630f8a6c84a3205c48588150a8e09441c2c2c513d50946017881712160c9c40a8547152a2a8c29d8527083a29ac1fc81cf0cf218f443087e710b60b6c1ae80cf117a3b9c6c48019046f1e7c27f8a5c819f1cd461c40c789fe362c41f402f902a151c29d8a95136a00bc28e80c7102a151c29d8aa3152a26d4017890f0832019c0678520826b0c0c2958b82818f20542a389b5046e3b9c29d8aa3152a00bc68081a9102a151c11b853b15462a540178d01018e1a1c21240c7803201944878aa3008e2a5429d80c7098e2b2409a8474818f14ec5518a95005e1aa44878a951cda031c29d8a95005e148211bc733005f205c40a8547121e2a54551823706120ce44f5825100ca30e401785b314d6297427f8d8b1d7a1cd434382b904f60e1437f822f140612ec36b81f312a6113a128c90f046e0ce44114237921e2a8c02388150a8e2a5429d8819046e171c0338ee7083212bc23b86850d0e2af211bc237152a006445e8250846f2a8c4878047102a151c50c88231e5208dc13d874d0e6a3b9a11bc687057208da411ca950b8e30e240cc0cf02be31ea40bc8150a8e243c55181f114322a543a68e1f1dcd)))) (q (q (ReplayFast.packedGroup 6 0x297a119ca6703ba273c07d8a2b084e26cc19384ef0b7a230451e82bb0e0e19743408a5f14c208cc38d82938a822932119c61f01f21b1c4488af9111a27a207dca6705c603ec1e64133857a0e6207dc13314c6298407d8a6706d203e4363889115f230ec52641338dae03e60998a650526210c4d9845514d2299c530866f01f20f240168a2a81f303e40998a650466115453481dd139e222c0498a010e8e1bac729860908450a4e22a8a690afe07744e7845514d203e452f831f052628ac1e4888b01262804119835318ca1a740438354852708cc0998a6508aa29a407c81dd139e2dec4d982931116024c3578a0114c61d1c78986ea852708cc22a8a6901f604cc53280f914ce11ec3758a4d056a153c14983de863f04cc5328a670cee19e45158b7b136508ce22a8a69026629940ee89cf046613bc2768a2b1c1a2804049888b063e0f2607d8a6706d31c6c2a58a4c863f04cc532823309de28ac53382e38cda2982149c1a5132908ce0998a6501f21df2099c31f0799021e129824d010e005c2428ddd026506fe45c823307b6068c0df40f994ce07744e780f905250a061d5828085270a4c1d983b1002e11545348b6106d10a4e533829307920b8c1d9801709ce299439a874914d10b8e17183cd88aa29a2171c2e306d30c7c53242e385c60a4c22f42e3857a26cc1e883cd03ba273c30d861909be29a41ce83af13d228045e980930fd62bbc53041dd94c20da45328a6705c627a407d81dd0d8e1b7c36b86dd08be298c00580170c4e06745c989b30cde223457c88910e3614ec30d84ed0df238a437441dd86d2299453382e313d203ec0ee83b307620f0c22f845308321fcc44a8469057a0f444d9861b0cde14ec38d446986d229941d983c30e05114e1b48a6503ba0ecc1e189e903f63d744d943a18c2a1c6a0eec36914ca299c17189e901f61d1c37585d5056a29341d08453132a153c38d8889159a2e8c0ee851b03f628ac21389b288a70cd40d2849683bb29344f48a67132a07746338c8c88330e741d78ca714010f0e27384ed002e38a47e383b1056a3cd21d1c2bd06660f6a1d0c65d06d21bfc532436985c60c7e3a48a6685c73cb453441b5962229a20a8c4e90905043e0d2856300a638a46d040fb904a03ec1848a670e9214c453289e9063a0c6c4ca89b3034a182a07dc9cf14ce03e618889e881ef039c37640c98fae043a037c83916722dfc5de87311549015628e852108320324033404b80961584164404b803227a402589f10e4614ec4fa89e3059217d42b1898913ce12e417186e700aa03dc5d180e301f605445d18cef161201bc43a86d50cda10d407c865682a31b444f740fb8c4e27ba07cc79f036a080c6158b2b001903de4c489e313ea22244f78b7d13863cb44fb8c2b134e2e5464c405593ce278c02589f113ea015441e8af90741015616482e313ce158c4f1804b13e214ec4fa80fb078601541d180190972279c4c489e313d227d444489ef087e19b46138b7d063e17544e1886b1e5a27dc212859b0e363f1c26380f901ee277c092836902a10f0e59286b513ed03ee4f389e313ea0e8c4c489e313ea22244f78b7d13863cb435b89f680ab00644f482c90ac6262429d89f513ce0b8c37384b90bea278c45f805510520f0c444881b13de19b421a8c27163e137422980fb0e35109606c89f48787279c4f1804b13e227d41d1cb09074327bc18fc66d18750b8e02589f113e6397c59282c88097012c2b182c88097012c164c9eb13ea1d6446188bd13c1012e0258b2513ed09e630f8768809715844fa853b04f2012c06cc74d13c1012e02589e31312269c4fa88bd13ee27bc16487c311262df44e1874913e61b5c15e80d90e050b2645e89f713ea27bc00c84b913ce10fc2ea874913e61b5c11242798a7627d416489ed063e1b5c34f8aff13c619fc4f789e7086a0b8c4c4856f007e30ac4488889103e2e8c229827909aa17541128e7085c7279c16489ed063e08344f789f515fe278c33f801913d214ec2b189eb00be1f0c44982e2863f27cc4fa831f164a0dc63a489f6863f27cc5fe89f4859327d416489f3063e22f43ab89e0863f3984164c20d0a7627d416485650ac2327423d888b16fe0bfc45e8e1f1c1227844e1831f13bd0bfe46189f48593006425c89f50cf2083429d82c91312158c13382e311122e8c6f342e393ea1c6c4618e1f19510b264f189e70dce27d433c801913d214ec07a8c2b0ade224444485f5103e2be45d180e304f2177c4f7861f086a0a2c0064279803212e46f342398e4609e20b8c7270e2a1eec3fc87c5068e15cc11c817084f31e8432f423d98723af4083822f819e1ccc70f88e3141a305c2e3827904ea09ec542839b1516189c11784c31f3908be51189f5073e387c4278a8513b60b1c00c8a670e4e08f4363822f146e376432e823f806a2962117cd75109e27d400c8a670e4e276c5118a7d047e26fc11781f3098a13fc52c423f96a63eb211ec6ff0e0613c434084690d0e29f412889be820f3af411e8a950ee200640838a671872288c53989f5047e276c42782c505922a2c044c6d70e6a022434e42c9950a296452484f90eb623b43918627053a1bec67087ab10a60f0c1d083a3108e10d421d85fd0a72109478f423f969630e211eca0d144627d41cf822d0032299c3938a4909f23af461c8a7311da) (ReplayFast.packedGroup 6 0x17b4706819d01d9030e00c809f007213d41db80070e3e10ac1a983bd06aa0934097817700ce27dc076833d1525026600c809f007213d41db80c3013231941c240998032027c003871f152602641c8c9f7069f0c5c1888a2506ee277204cc0c30032027c003871f00722a1c37084f50d8e2a4c478870d0e1610141c88123030604e4097817717c6038441a8065094e296c1a780ed01ce351c23684710a7605342a289c11116222402380a51746268c04c80b30af6158452543918032027c01c84f5076e336c6c78097069f0064003871f00722a1c54986d70b02199c27a81690d8e23c452d834f15f2224438d8ee71f46153c4b585ed0f12268a0bfc019013e001c38f8039150e2a4c36b85810cce13d40b486c711e239ec0bf82550722025c6bb84051346296c2a7854511222be41a7c0850b15030e00c80070e3e00e454986d7013e13d406186a31de204f41a783ad030e05e41fbce8712d6383414883f6875b006404f803909ea0edc36b80070e3e2a4c1d6818b1d0e06744b543ad80721b5c1d684f4880b0064003871f13ed0eb62f68e8687230064003871f013e27dc2298a92827b0064003871f0072027c27a83b715260d541de812f02ee019c4fb813d067b0c2418b83dd144904f600c80070e3e2a1c0768d47081e0fda076c019000e1c7c52d863100722a1c54986d70b02199c363833d10d62be43e188911cce1c6c6c5853b1f4616ec30b40c3803200e404f84f5076e1a6c1a984890072006436b809f00b738346d740398032027c06180390d3e094c22f869d099203b41db848908d20eb461c40398d3a006404f80c308d2001c38f805b08be17542028a7f0722132441a8495007212ac003871f1526000c04f89f7150e02b4057813d1b9e106461c413d800e1c7c52d8a930006027c3ca870b1116222459c8ba3027a3be46468a4b1efa268a234c019013e0e440b6c16d0d3d114e18b8311144a10665a889dc81871d1c34f8019013e0e4434e808704a6001c38f89f7080a29fc549839d076e0ebc00b8a25091e1304242831701c2296c543866101861fcc44a871b187214ec7d185bf0c25030e386830115e2037406189a2880b006434e809f0d3e094c20c83b7002e13042028e711b5d030e06180ac88331d1c00c809f0d3e094c22f8c39080b101400c809f075e1d1a202c019013e1a7c1c8869d010e2d44129845f099220d4743884311fd0f3618889dc87931bac74343998da6145c43b43918032324404f43698dbe005a0a1c8ed141a2a2c094812502850c7e511898d1c46153c2a242e3859a36743bc4293848a163c30f81b9107e1eec37d8ccd01d20bdc43287c5080e021456d84810ae507be21a84ff0f5507b600c8006837706ec2ee41d3963e202a0e3c69d157212244918066837313fc28f853282af0b1c09387a11fc9050e23f847d03a504b66868e7081f3193c29a40d58dae1d1c38184c31a1d001e533800714ba035453081c714d22d5c0e38a6901f222f451e40f9800e297453380f90ab6050c52f812d139e07bc0a18a5f01f210144448ba311162ce40038a5d14ce156c5268e6f0bee345207cca67000e29743aa8a67025a273c50082c70286297c0038a5d01f228f42a98a4d0372298c51588d514ca096c36b83110542373c3f483a502ae2b3a0dcc1ed0d22050c52f8a67025a273c50082c7000e297451e8553037212dc44581ef9b9e27a20a1c12d139e280416381c714d2299c0038a5d11aa07b451e85530eaa2994399858d0e6a29340dc88b915ee12c425787a514c6128431387bb107e33345ec885f0f8621944458cf902860a4c51581ef0d021c6c5ad832713650a4e3368c3b086a16e468a83fb0da23bcc0b983ed05c908ce39a88b915ee106c3d241ef838e29a4533865d0cce19bc53289b3057a1cd463688b883db071c45e8a68838f001c41241b586ee0bc4176833303d905b6043869c825b001c41281b481f71a8439040f9800e297453388250eb229a445e8a1681ab1d6450b400794ce035450b875713d2001c0e389ce800f299c06a8a17062e299407c88d50e9a29a45308bab140218ec53184a10c4e001c1498a6114ce035450b83170e360c7c3368a2b09de1b6c7904007873e0d7c162888b11122dfc3fa8acd05522fe45ff82dd000e0d2405a816d025a20fc3db84fb0c1d03e606a80f901f5077643c841f0c8e0ba429240278a72009c24e40558d5201520e3c0d51e5a03ee2988a6881ab03545338a650e920f3207ccb251479038677484ca81ab299c07d8a2b084e26cc17180d50b1a08cc53480fb1456109c27781dd139e038444580931402071c07c8df505760de4383868103de15fa0e3c0fb145603fe27785670dc903e651e8a67132a06e43b940e194ce07744e780fb1456109c4d9832709de1c6c29d84570dca28f42ac899481ab299c0ee89cf01f628ac21389b3064e13bc241899506d2035438d855908ae28f206aca6106d203ec51584ef090608cc53484271366115c4ca81dd139e1cac5338a3d0ab2224c5b888891746224457c888b16fe07744e7832701f21b1c46a8a4d037221442fd80ff0b46169407081c701a90da607d8a2b084e0c7e4d98a6705c719bc530423394ce07744e780fb1456109c4d9832709de08cc7b5873d09060d741be8391132a22f45008a3d058e15646958b7f11161c6c23d865d1e16)) (q (ReplayFast.packedGroup 6 0x152c05ac83f028902b654e884f0032001c012801511da08b452c8a37144628345498a7d09fe10d433183610626187c41f879f0f42219442d87f717061b041a482f703fe049422d80ef0a7630045244025804a027e71189f5026e288a012c09f002a009404cc42513ed009604c80251ef229f204fc4ff1c262962012c357013229f446e8025140a294438d85df059a060204cc3570c3e026444483d7045a296460589a081332b345d1879f0f1e08240ed82cd05f6309c4fd409793ea29640c68a0c811f021c36b805b00fe17ac2738f9d011e184c30c80970132069c2b68dd300c614946fb8d3505e5026636b85eb010e3e74084811119221a740b6848f0159025e03f856701e2069c76d8dd309b602b4247844109a5023e36b869d09ce17ac0438f9d17561b5c6e18df5011e057c30d853b02b205941c18163028e082c2c68015068612d4040807f00b600640038479091e025c05687030dfa0fcc06e80f10cba1a1c113894301ea02644fa8a37149229f42d589da8133213c00a871b1116222459c880f159a15cc2bb879b02de04ac0ec82870f6e1ee43d385150e9a02fc23289e0811f1b5c00c85790ba1021e04c8457010e0ecc36b8743040a002c04c80d50b1a3b7c04784e7075e0e7402d8455002a082c72380c31c02327438d809f09c202d206ac4e70c263e5c22c40c393ea08b452c89bf14fa268418c82aa816b391c1ce8e01193a1c6c445888916722b34735850f015e027c74e82ec813f2224566888b19fa32bc7a44099811e021c102800b09ce1b5c02d848c811f021c102800b057a2d82043c6d70d3a1b5c3758f251a9a125c2f5880300b6115400c883506120ad42f685d5002a006472986ff1c9613bc1e186010cba1a3467e851d0672082c1ab80870e36222c444883f1746092a043c4d71525016e36b801907361a7402d808f1086021c79286eb099217b47298835078623fa043c6d700b6023c043869d005a08147dc8743044a2b72047c05b0dae1a741cd80191ce2139c41a808f1722005c1db8fb8811f016c36b839b1ce2139c34e801909da1254016847910061d1c375863b0baa182430285ed048e02d40e381310cba1a0c105804d011e296451b8a851526292411a8389100202bc08c408f8416005400c8007011a2aa438d888b1112203c5668ba30ae63aac78d8bd707c5016e02d808f010f0e6c36b8c910d3a021c00c83af10862d4479281d70d89023e02d80891871016e04f809900b6000c36b869d0736006400380b50cba1a043418d0d0186191432384a915ba03547928d671d3a0e7464e806719421c6c4448acd174624dc27f843f0b9a099c047808a81ab1b5c34e8019073602d4340812c81871b5c34e8019073602d43408299051e035204fc6d70d3a0e6c00c809f0d0202d632187fb0c81027e36b869d0736343409d86d70d3a343404c839b0d06013404f8f251ca611746b38e9d0e06191412b83d10c8e03cc08f8add0a32045a04fc6d70d3a343479940998dae1a741cd80190992201441a8fb280b7016c340833f0dae1a7402d86810032129c26081990929016e36b869d1a1a016c51b8a7308f200640038a590ee213fc5428df30f9600e202dc39b0dae01a473840398032001c52c84ff0ee200545498ca50ae5005600a801909ed00560618019000e1c7c01c809f09ea0edc04c8a7f0dae1b8c549805b002a0d541a9812f02ee093403384150c8e079c16083df12d5005602d8019000e1c7c4fb80c30072027c27a809914fe2a1c54986d70b02199c370870b13ba0c4400a83f9106a104c20b84151de228e42d78067035e155c09789a30e36065c4458b390a1a14442c680af02cd005600c80070e3e27dc04c8a7f0c8e0064003871f13ba030c00a8039013e13d41db846703820064003871f013229fc0f28019000e1c7c5498311018600e404c8a7f150e1b5c2c08667016a1c6c29d8fa3000637d467d40b58032001c38f8a5b15260c4401c84f5013229fc54386d70b02199c0b486c711e21c34384888b11222dfc57c82df0ca603846a380b50106292a02dc019000e1c7c4fb8139013e03b41ae80c30032001c38f809f0072026453f86d7027a105402d413d8032001c38f8a5b13ba030c00a8039013e13d41db809914fe2a1c54986d70b02199c363870d0e12191c32081c108ce1a1416d8a391ea61f8a09cc019013e00e436b83771b5d038638486550ca631c410086ec8187006404f803909ea0edc0618cdb012e0d54003871f150e2a4c36b85810cce05a436388f10e1a1c2452d89f701da038406e8d771346153c38d889111122be4566865318e20a2437640e18032027c003871f007213d41db80c306aa1cfc36b818b02ba03844ee8b511b5d038616b8d91033a3a1a061c019013e00e427a86d7030604bc0bb813901c209541618be3094e3b5204cc019013e00e427a83b7013231941c28099003200e4061809f09ea0edc1a9824d0d3604f204cc01900721b5c06180070e3e2a4c04f84f50132061c0bc8e7b02fe1a6c1fb40998186026401c86d71b5e0064003871f14b600e439f833d06ba1b5c318868b0d1213d404f870d1c1a0ddc4ee8e87033a09bc0d981eb134616bc2c68832867b006404f80070e3e27dc076c34f1525030e00c80070e3e2a4c04f80c307220064003871f00722a4c36b842b0186027c27a8e8712d6) (q (ReplayFast.packedGroup 6 0x27444ed874b13ba378402d89db13a21d2c4ee808b000627345ab89c5117a082c0f6801913ae1c8c4e189d30966056c31c89a5130e0af40288687176e06a46d28bef02a9016e4ed805b03b20824065820f134a109c4e4866d13a9083e4ed805b03b20824065866f13a9082638086a50edd016e4ed82090e02032c02d865d052a3692104c3b108be36944ed81eb13920764273852308221dbc4d2867f0195080e444862917462c2418241eb89c604be2b38db4819707644e189db117604bc4d280cb1116224457c81eb19fa0ebc4ea89cd00e21e1c56341eb83da00644eb89cd09fe02444ea40cb93b6032c38d412f939a109c4e489c313b607b427f854b0e3622245d1812f0d4a261c0728c2713a904be0f6801913ae1c8c21389c9057a276c1d78da519fa1b7427387690e0a1a0c25940cb93b604bc4ec89cd0a9e15042a589871396032c4e4412f88aa1b9c09741e581d20a320ecc455025d075e23189f5062626fa0e3c2c71b9506ce00c857e82e705cc000417982f21cca000c6570516080c00082e480471c3c011405d858a01720d3c7110a99059e21a816682db32440b641998ae2173a0cbc5710ba1064e2b885ca802315c400840138ae2004a0c6c5710b91062e2b88494830f15c424c40078b62001a0c1c5b5000d05fe2db800682f316b4003408f8dce2a6a011c711011d007600e802280bb0c2c02e40998cc602620a6c31b029905c62b283ca821b1154086416f841e0f9a0b3c54b0ad103de07480f682b71c940ad4135826a39120afcfbd14b1053e2b0814e82bb1a0c24540c1803a030207ec32301f9056612e846c828f19fc3e3402180421daa0a2c0210ec504f639a8e868277157c61541398ac60e1a09bc84b152500be0178a8e826b1e4c5424131860e2a3a097c2e113b504b624f8a7282571e0452c405780ae288a08cc52d14f9045e2c18a0c82233e8c54941098b0e2832079c537150903c67f88a0c81df3fac54240ed9f862a2a070ce7d146d03667768a7c81ab38c452440c79b8e2832044cf511509021e71f8a5880db2a844fa405b955a276a022c445137d00c665489be80532eb4476402593ba2a4c1918a24803300940188019077630e200cc04500b600c40148a7d14462a1430f8019000e296427f80250ee21b5c4fa8a93194a005404389db0d3a0b1423c87bb0f8a15ca022c05b006200a453e8a850c3e00640038a5909fe1b5c00a8025045a1eec3e2803908f21a72018c6d70e6a01b4399803101121b5c0b28d51072d00c636b8735008a0e52014c025187200c4014805b004a021c05a874b13b902d600c80070006005446f8537118614b427f861f1b9e0b146d840318052016c0128019000e29ac50c83af13d629b479285d5010e27441628030810f1b5c648816d16a100c6330861f149e13fc00189eb002a20fc04c81b9111628b407280308053016c00a80250032001c0148003010e29d453689eb149e29ac501861f0cc20b3427f80c7013220e44458a2d00d63234018cdcf132e00c44e84087805200942c380250006016c00a8019000e021c16488df0a6e1d2c29682cd09fe175c30f86391e2a20fc4d18d47111600c46e789dc810f009402d8019000e082c05a8f25073a237c2eb8086816b082c012800300b600542ea88df0a6e230c3a5852d010e187c166863911e2292c1d28f1513460a846a381f113b9021e001801511be14dc461874b0a5a187c166863911e2292c78a89a30df6351c0f883cc805330e4012c05b0dae006400380870c76005401488030dd602b40128a2313f2286c4f08a15059a187c33084ff107e02643f588651116284427786d9155226ac2a281fb0269009636b805b010e18ec0148803015a1bac00a8019000e02d406a8a0f14b627dc53f839f09fe0c5c30f80250e3213bc36c89c081ab1d3405ac6d700b6021c31d8029100602b437580150032001c4fa8a59141a29f427f839f0c3e00943328268805300a404380ad9c7a2a12047c6230c4a19d2014c39d010e1b5c02d8019000e023c1da863b002a009427780ad13ea08b452c8a23141a29f427f861f107e09a43f58bfb00522682056c087073a023c1da863b015a283c3a689f8815b021c31d8e130dae016c043839d011e0ed431d80250032001c27f84ef002a02d416680ad1436187c41f87eb11160c7c2b380c315522bbc4d540c38d0e28ba056c2cd09de005418b874d14fe187c38c8c0b1382268c014c687008e159c5f040258032001c34880250b1a00a405680b581b227da056cf85015a27fc4fc84ff016902b67c28e1309fe02b450d80b5862e038406a40ad859a005404c8a390e9a284204cc61f09fe1da42a58435016900a600a88ed045a296451b8a23141a2a4c53e84ff0cc610d41b0861f107e1e840b888650fee177c2f0828b0d820d2429c86c3024a11ca012c019000e009407a80150bea02b404c80c311da08b452c8a37144628345498a7d09fe198c1b0861f089e0b8c41f879f0f4208040ff80e901ce202442d87f70d820d1c1a4812500521ef4239819304c20f12014c7d70ba6358401440c3813200547c280c313f2286c5088a15059a09e2061cf8501c2035427f80c281c3187c3a68a7e81ab005406180bf0e9a28e2061c74d14b502fe2a58435074102b604c80150032001c0568f85062e27e450d8a11142a0b3430f843509fe) (ReplayFast.packedGroup 6 0x2a1427f85890c4e1e7c4df87df0d060dba0b0c1d50f920d320a1c0071aba2c945494063800e018c099cd5d08aa2a4a031c0cd000e04cc0a1806300ca0cb20a1c133019a050c04e80070446191c13d816106b5088e5458a850c4e28dc4fa82231342043c20886470c82276c4df81c10cba296421a8ccf1615088e52c8697146e088c5454133819a027451b89f5000e2a2c2b18a59134204cc5948223840e2a1421a8a93016231144df8839172a382c4ed417d8c4e10d422d413394b2081c2b189a114b205f454280b1026626fa0bec5631342296434b8e0d1c522a4c50689db012620e462284351509050e066809d146e27d400388ed083e1a5c54981430a76158c52c89a101ca05f41ae8e0d1c52283411689db01260c3c3f5883915e2257c6c083a703da13fc1fa8a8507fa0e320bec9f50ac6268452c80e50a3214ec20f8697002a28dc545817d1da62a144ed8627086a0b1422d820789fe07b20bec563134229644fa863f02fa0af44df81ed09fe02c4542417d98fa1c1c3088fe307bd050e066841f000e050c0cc8b610dd205f400b863f0dbe1bfa0ccc2bb056a37d4033845f0346185a0becb610dd23f8c00b810d07be12443a341439516001c066809d03da107c706822d146e27d4542817d08be296436f8589028505f620f869715262a1471489db1c1a28340498839146e05f44d08a5909fe37520bec6e50f12139c13d8fe3021a1d1a0a1c843137d03360668006813b001c04e80cd964a3a6a04ec0070ac22bfc20e8d5d152616f428e4007819a35745498143013a001c0f68a8b0e462a1431380cd151e1ab43558a731492163c27c8a8511da29643b88ce1152a081c12288470f3e07bc6b5882b0892143c2058149099903365458a850c4e07b43918007013a29cc373823d0776088c52484f90b1e03343948735117229643b88a95040e126c12281ef0eba11243f088a0819b29cc0f682231492163c27c823d151602740038a850c4e1c8c53e823f0d02033415e8b9518ae31f44ed86df0016005c0be8bd91341033653e868108922a4c53981ed1492163c27c8a850c4e1c8c06689db040e08d43cf872f07f228343ef864903323182066ca7d03da1c8c5428627019a11240628a0d046b1ad45398a490b1e13e454286270e4623b452c877119c22a541038245108e102c2c98234819b1a0453981ed1492163c27c82b3009229643b882070ad603343d5423f951607b411e809d000e2a14313872314fa28dc1208693048e26fc338823e848f1a0c15e870718fa2f1a120ca37150a00e60f68a7314b200e43e5805e8447027453e8a8b150a189c0f68723000e2bfc0f7c771146e296411181ee824f2bfc34182bd0c661902092c125024e1e3211bc2ed05e2079c1a0423590260d32103ca95199906664fa89bf06120c643b789a10926307a0c6c1fb1fcd060e2c6850c800f001c11e4123858a07ec4ed811d972a26fa003c22d13ea0b144ed80c50e261c3404e8a7d14e626844fa822d058a276c1bb818d024616341c98a931aba001c0c1811d045d060e04e8a7d045a27d416289db031a048c1c98a931aba001c17e8199013a29f411689f5058a276c0c6812307262a4c6ae80070b1a0ddc4d087130e1a29cc03284b1193604741034007800e060c03381e91df609246438ab500ed048e0f689f5058a276c1168b8d15262684389870d14e616445a8811d94b21dc40918575023906365248a7313ea0b144ed822d031a2e34549859f06ee2684389870d03da08d4178822f024629643b885751dd508d64ed80d716a106364fa82c513b6063411a8a92831b1ca40c681ec845f0d6466881ba83b31cd4399817f117106de12081ff036d050e45e823c820f1bd4243409d8c62310c74d809d149222f4117409d8c622a2c74d8c43020e027452c41078ee2296453981ed0b1e13e4284872311da1ccc39a8a8513ea05944538193146e12bc37e8687046a26fc0e689da813b29cc0f6858f0a7a18c45458c430d661ac431087710dbe1b7400b810703da13fc545872311da2ce4407883f03b2300c2868d6b141a02742a48123035a08da083c63114e607b42c7853d0a1213fc54587231d361acc3108771048e18d460a8ccd105620342b98d6b02862d5c0834143941a0b4c0a14247950a07b4539853d0ee220e462c843909fe14cc58f88650d8e1884476865507da27d211ace1f1622041a0ecc723101e076423f8572841f10e420087d883b3203c41f8d6b05a61c5a0aac66102e9016e02d89c713b6055400c877a82ab07644e98c8503da016c4e381d9041e36e40aa89c913ae1c8c7ec89d313aa276c3ac89d1175613bc4e289c319fa08d40488821111626942a2868717e214ec22f86130db6230211ac1ed09f208d2107c05b109d05560aa820e846b2c944e5415583b236e40aa81b313b9083e02d884f03b2274c0f689d70e46276c4ea86611fb233f43b489cc83b3275402d89c713b6022c0ec820f0f39089631386cf165d083e10789c50032275c31381ed0e46016c4e387350e66270c5928c170b86272c27c882102ba2692107c9db00b61e620ecc05b138e276c3ce815580b6271c4ed8bab0bc5032e32086470d0a22ca045c9db0be2016e4ed805b13a21e8c4e1805b13a2276c0f6801913ae1c8c3a589dd117a2d5c10589c5139a000c04580cb13923c5c4ea40cb80b6))))) (q (q (q (ReplayFast.packedGroup 6 0x13a46da40d5825e1dbc041811d1d0a023e427808f11721dbc036812f01c204f2047c7330b8a03540bf84f9023a213c3b7806d025e03845398a8f007a276c16288ed150a048c0a18a0d0e4e08cc06c808f14b21dc454a861f03720d1417a843b0525050e5ab884e81c30384268848309d222e2097c143023a213c5428b5703da047450687270286213c45e80d5025e29cc2c78a370aa213e401e89db058a34b453e87330e6a22e457b814b89621e940034143823a001c036884f023a2a4c3a781a503da005451b8a8f007a276c162876f06122a1452c866909fe00d401c8fe31bd61d0c3a084c1091e12146ab861b0b1a14ec2b180d5084234b47da8a7c80730f741f08e77056e0ac403383c908be05943708ecc806b296454281ed002a0ebc095803907ba0f8422f86c71c1a00d4148861f14fa31540a14149950a0a5c52c414382560ebc22f83dd026738341488640807304ac1d7869d08f21bac01c412b84a62212092c6b9151d048e003811d807a0c4402d406d807a1c0408e89da807b213c3b789f50e0200f403689f301fb0af434181a900eb0af462b8c7d06d101b6427806d08aa27d4373812280db0dc44fa403d93ea1c044278075007a1dbc03680e19eb60adc1ea406d80da3c1a03ac9f5024601b601e89f501b21c043b7884f06120af400c81a9055e100c1ed83b1002e1b7472e81ed1eb21cf445e8703095e064a01ec9f501b2270c01e89f313de01b44f580fd109e002c273852280db27bc09280e1109e17d409981ed117a035409582670b1e229a01ec03d024a1b9c344403d93ea036401e867b1e0e213c1be8cfd13be0494036807513de187c09280e113ea19dc09589ef024a03844fa89c306521dbc1068435040e20fc65c87ab08b62194365817280eb1c9c12d403d81b227bc30f812501c227d433b884f0ede0c2415e814316b622e41c784d509da1bfc03a89eb0d8e00f42ad87b5086a04aa0a1c76f109e0af44fa89c3026603f463e800a826727dc3a589f4825f1154427411f823e0a0c30b412593ea1c043b7884f024a014615e868700a206a45db8bef18ad04964fa870113ea0494091c12313d504963b7884f13ea04bc1848125026613a40df83710cf504be380876f109e0c240238567176a0694141812e8267159c184876f008e213c0d28bb5030a3022092c7010ede213c1048edf03620624028412380b61d547bf40cd8cd6199c4df403185ae0c9c01840c1972a13bc0d540bd88ea133c5f040638d0626fa027c2b505361c0a003c00703d9002631680bc800f018c0048a931756001a016c4ef11f5007634182bd033a2f24138400995161adc6ae857f0e46002452489f5000e23b452c8a85003a1b1c36786d10d2600b451b804f137e2e5442189db03aa288a027c4350a7e189c2cb84f903f6162433880b1059e0b4447b81a7014603a4415880f07fe0dac0a48e2a803b018c6ae8007150a29640048a490b2e15fc27c834313ea2a2c06082c50246276c5ca804f003a211c41787750e3a0332027cb95150a0ebc5628377018a376c06b880119d631d460e802c803b26fc4fa82c513b6048c31386b50d6e1c8c51181d7003a2c2475283250cba28dc631819e803b288c4df82c513b60b441678a490b2e13e44158807019a1974340888d146e21ac29f843516321f0c60a836b163e14d42f0801d07f61cbc17c814b054e013a066ca4918c6190415f83f909de143429f8a3681832a143138a591492165c27c872313ea0a743cf87eb10ca20ac3ef80c1144603344ed8b95137e075c0fd88670cb60c0c32e8cc711cd03364fa894f03aa07046888a3681832a1452c8a49075e04cc3528b9513422ef44ed4063801229244fa8007151623b42508a0d045a018c06080cd1d362a4c0f6859709f22a14313829d0f3e1eec43287df0f8a049409982bd172a2d844ed8fe30fa61a944d04133949207b427c89bf03f6219c32d865d0ce210ac51b84ef02b2394c1fc845f199a3b7c72341258d9e1b4434981251c55047618789a0819b001c22a80628183018c0998006817b18bc0604063894200245458a2300c6213c0668c43151e1ab43558631141a276c1af89f5073e292447681ed09f22a1431388211ee2071c22787df017a07fc0bd88a8819b018c42789db141a288c0048a491516033474d8a9303da13e404987eb0d6e18c41af89f5073e23b45818a851f5a189c0ff8f71038e1f7c05e8161129d03360038179141a288c03189db06be213c4fa839f045a12840048a49151623b427c80cd150a189c14e878f02ae071c3d0844f10ca1f7c05e87f7040207fc4548347038209b434a811d0d6218dc06084730ca610dc29c411d968a29f2066c009149213e45068a2313ea128454589bf150a0276313882080c7001c0318f2d1d35018e50684a100122924545809d00c6047204ec0071aba3cb4549406393ea288c5428627104213e40f640098446050c0318a23019a027451b89f5000e2a14004822d172a26fc11a81e91bea3cf44d083c114b108d65ca8e0706fe0e0446440099516088c00380cd00c6050c5928a93002a288c04e8a37046a28341b08b9513ea0e7c54289bf03ae3eb433881fb0fd6002457d4235950a2e540f68a5909fe200479e80d10d7e16ec19542239516001c066806302862c9454980151446027451b89db03ab07b44fa82c514b2) (ReplayFast.packedGroup 6 0x2d5c38d8a0b11de222a011c02d00ba1d5401e805b03da28fc27c800314d627ac46c8a3f1b16293c3398022822f00141ae88b905b6106c55b40e194a613fc09a40c9948e155c51a40b38a9628d2052cb110009027616684f90252037c05980a4810f27cc4ec8a83058a32ba042cba30b81008e38d8889174617044458b390312055456682c5004620fa031c4f910d1017622a800480b313fc0728428805b22f4002400783b20016043800500b2001c02e87350e6605940428bab00c62f9c524802d146e14fc52c4085800e021c54a406380b2017439a873302ca001c002808717562f9c016808c80bb3af402c800503da1cd45d58c17022e01744fa8a23175628341cf8a85010e2924002803d000e016c0f68a8b0c4e038202ec007010e0212003c05d047a001402d805d000e27d416281ed00322a2c39180590e66163439a835d010e292427c8a2317562834542809d00c6050a003c05d151e288c3ad805d00b200140f68a7317561cd460b8117000e017602c800500b607b4043884f00ba006439a873306ba163406489e11426287450f82c509f21c8c313810b199a1c544d583f90fce1a0c63540c98eb2016402e87330b1a1cd400c8005109e07b406484f9023e04bc09e89eb13e223043918627021609ec66689a707f21cda09ec05d025e032408f80590e66163439a835d0032001402d884f03da04f4445871b0cba19b4337814314de28cc4dd88c109de1b6a0a1c4f90e46189c666871507f21f9c69e8648827b03240f684f900b21ccc2c6873506ba001402d8b7f1152070401d412f800a016c1628cfd175627aa08fc1ed09f2016439a87330b1a00144278a6d118209ec01d888b1a161c6a064c05d0e6a1ccc0b28019000a016c4278087147e290c52289e51756179c5f38f0901921fac4458e6b03161c6a064c2c503da082c048405d80ba17d475e407f8bca2a0a02ec00500b6213c02c81ed010e01745098a19143a288427c8bab0e6a199c09e89f906ba1c6c163888b107e2ce45bf8d8d0382032202ecebd000a016c427805903da2eac39a8cfd027a0d7460b807f0eae27cc505811f00ba2a2408bc18f0e663c8437082750309017654184f90c4e042c0488f71098a1c543a989bd11161f7c0f9899f0e360b6c32e8113038216a42b38047054a0172064c6470e660fe40c1407f810e176a02cc059047a01640b9808700b22a540f68087000a016c02c820b0192213c08b888b1d2201fc41f4117833e05e203fc2c500fd032639185f280471af4011407f93c21d644f5405983da021c03f8a4909f229f451188ed000a016c4fa803d058a045c348801917562a3c5428a0d027a050c30f879f0f420e7c1af87df0fee01641a382a90192358208bc07f000d03861af872313ea0b1427c88ed14b20b8c0e385290a1608e203fc08700fe038400c808481c301fc5d584a1000a33f4748853b109e021c046820b1c8e0214277883f0fd6038406183d90a823c6a070c5eb1f39021602b85db0a821d5c52b407f800a213c0f6808700fe00645d58cfd027a2a6c38d888b10ba2e7c4448ba3159a082c0ab88891746222c41f8221010a27b453b822b163e0602042c61f0bdd01fe748800500b6213c0f68087041602145d58cfd094220fc445816d0e36197470081df008e159c2778bf1017a030c375807f07710216748884f15361c6c44588911112217459c8af917462e7c2ed8189025e1e7c3918a8913e229e452a8a810b8202140e9408f88560562002c0e1000a021c7968a94800b3cb40b9815b1e5a07b40d584f91d7a17cc0ba873317362d2c39a8117072a001425787ad057e023c32e871b111606dc1318090836f29bc4f58a6d14060b3404841ab9e5a021c74b40db8c4e036a0adcf2d02b605ce00c8ebc82b73cb40b98b4b1e5a17cc399858d1e5a07b404386210e46045c74b84f90356231c4f0815b059a26ac41f879f0f421c54666888b10561fdc4238407080205d428783d7015e0cdc17781c1036e1acc39a871706ba0d2c2bb41ab83da021c74b84f9022e1c8c310875913d60c5c166883f1116067e2a28174832712fc1cc40db911620fc4488af91112069c27e80db049d063e399873502ca1a7c34e827515ee019a014c02911a1033e112862709f210d40678d151de61784235418b8cda2de4513418989f2166479741858d46062c13d827682ff128c2528c1482c7217459c883f05b22c120aac4f9080e3502067c3fb08fe10b41f74087810e00645928ebc810f387c06781ed00b62c9411e8ebd0be6213c70481630e4605e43108117058e08f40f68155010d05e611e817394361d6453540cf9c3e07b402d8e0909422c9411e8ebd0be6213c08b80cf0e660b1c3d881750cba189c043c087000613fc55d416d8fd6222c19d85450461058e39987350b8e09ec6ba41618032001a0abca0b14ae2a0c4f9811f0e4e2c7c1b98766828702143f7818e827b1c9c2f4412f858a398a091c4310bbe316208fcf0f141504761db801281c33cb411e408f83ae2aa45114053834a158c029406d82da2b1201ec1ed023a213c047803d152601a4091403d8ede213c047803d023a276c162806d0e3e035615e8019035201d434186871a3a2a140f78b611fc61a92050c0a10fc9023e036876f109e0c24097808f01aa3a1c06cc1ed008e06942b38c7b023e30240b181970bda)) (q (ReplayFast.packedGroup 6 0x1445b40ed800a03b20b8c00506a105b60028dae82cb001461c4163802a10f20adc0051d0d055e00a8ba682ab00545e8414b802a35aa0a1c0150f7504f600a8714826b00543cf412f802a20fa096c0150f5504a600288f0824b0014546411f800a27da08cc0051525041e0028a24820b00144ee40eb800a268a074c0051495037e0028a90817b001454340b5800a29d2043c005147101a60028a5a8067001453f402b800a2702007c005141d0006002800114fe003c3a48a7a801f001400081b314fd0006000805b000a02d2000c005001e36bc034802b001e000406f8033111615143a48a5706da152c0b88a3480d30054015800f00b6037c30f81ed0e9226f452b81cf09fe27cc1628554806700ac00781ed006613fc6144033802a1ae4043402b801e000402d80df00ba00ac00a80050c3e19840f68a5b09fe1da441f8a39111615142a78171134500ae002805b00ba2a440f689c11d1a00cc015405d800a0172015c015000a187c41f89f703f60862007c0190afe003c000805b01be01a4002861f03da296c27f802b0a8a14ec2a5854f1472268c2778687008e1b6405e870508be0ae42214069800a07b40198005002a2704512861f00b600ac2a2853b13ee09441df8542801f00642bf800500b6037c30f800f01d215140348a5a81d300140f6802b006713fc52d400f800a0eec373800100b6037c33085f513823a3400787d1111615143af88a3114a1e143ee8a5b000a0eec373854b0a9e28e402189a3043e00cc12f8df4801f00144e08019151a0eec06f861f16fe1acc35884571472003c2a2854b14b5003e0028a8d11e207b4444802b0e260b6c007836503ea041a06fc005150e037c4ad40e78dd60b0437484f481bf00140d98a86814b10440298e0c80d300142a584271471006e002801509fe0f1c53a801b134500ae00a800500d1008e4438a108013068c0114001800a00040048e84804b049453e4009800a00046238001001229ec002874914fd002601e8015000207b427c805b00121ae45418087111611442a24009802a00140f684f9150e187c4fb82c50f3e222408885448003058401e80050012292c0008c80801300140008119000a000402d80090aa606cc53a400983da00642bf8005002a13e45438a75151a15142c7888b16723614359818900121432000c161000a00040d98a4a8003001400c87910032016c012857f002a00140ef8e9103da13e451c81bd150e2a342ab8105035e00ac41c886511163be4112854514b6351c2f083270002309a012c0190afe00145438661002a001401280191d2207b427c805b02221c6c034c88b107e017616289f6804b0014012805a805700540b14025804a109c018402386f6047a010c0051d3500560028014800f144c5804005800a1154003401b8bae18e2003c0051622001445e800700360014010805d00462a2c034802b04661a3a011c007149207b427c802113b627d4162801b137e1c8c0118a8f17a22a12011c1ed0e460014399800713b627d4162873511722a1425886410c4e1a040f74021800e29244ed8a73003626fc4fa88ed000a29f40f6858f09f22d5c5428a590ee2283439381cc801333e40104007800a22f454a805b0046037c052800500ba128467e8007007a006c399873500c616341ae88b9093612c407386410cba1a0438d888b11122dfc41f8fe11e46335416e8ea107d6002451940e7941226a40858a0681bf001445e8007004600f400d80050006018c5ab801919fa128406ace011d222aea052c00500361cd439984611171025e27c810a80bb2d5c002401b800a037c00d868301cd006e02e800501be029400d8a59149e29444f389cd03da2d5c45e8019058a128451d8ce709d604144c980511451006e06f8007003213fc002803d012e000c5ab8cfd0942006c74881df1575006e06f8007003200145ab84a119fa016c45e8097000600f427f820d089203540748e91107e222c00d40e994d629044f683cf1331006e38d85450036290a06ac0510009025e06f8007003213fc0028771151634744ed89f516ae22f439182c5152a035404b40e7857a001439a88b919ca1cca06fc00501d6037c399873511720df4255814a81bf03ac4fa8a7d150a187c54d8a5911da2a3c00280df03da017445e8b5709fe29cc3b88a951492283411686bb0b1e1c9c78a820f012e1e3c41f81b9087600dc415886501d2039c4ed86bd031207f206fc0eb150a29645478005146e22f4524805d14e61dc426c401f89f20f9200dc66114da27bc4cd80bb058a1eec38a8bd910be2dc43f3859d0b4214441c581d1003e006c06f8100823f0a041ef411789f21c6c3b9888b0b3216545bf838b154a09ac0bd40eb800a2c44011402d94aa3f6c5554023800a07b402d88bd08aa008c01880030416047c01688e9137a2a0c52b89f30216053454486c7031d008e00280230e66163422a88bd00b607b4001820b023e00b44f98a711506295c52381911b4e267c075811715121c8c31387ab199a10ac11d8e92822f001445e802b031e13d41f48227035100b6011800508aa000c01e805b03da00b4445889111122be45d18755022d047e2728004822f2dfc4f588d914da362c52782c506e60c1439a8117145900b638d87550259008e011803d00b627cc1628a9b14f62a0c30f800503da22f402e820b0006) (q (ReplayFast.packedGroup 6 0x2b344f9817d14ad01be003899f0652016e1b6871a80af001c0458749133e0ca400081ed00ae27cc52b82c501ca13fc2148a350106291c2cb806f177a1dcc29a882b0c9604d2010c0070e9223a40f680ef0116005c52b84ff004200c44de800113e60b1402d809300fe03c41d7806b0d8e13d439f814d08a202cc0d28d271bea107446b406b9b8a071a02dc1fb000e022c162866f00021d2452b87eb10ca222c57780950e360e7429584511de6196454486c7038e3bfc35f4021800e07b43a48a5709fe005c47480ef011600f44f98001058a008402c8113146a1c6c44588911112024c57c8ba301e22c7c5eb83af030217547d3822880b30ce404180d880ab37d42b080548043295c228854b0041015e4cf81310abe00860418a34802f056c003c03d02c2005c003805b003207b40108057020e01a4092805d017a13fc3138091001604d43f580870fbe13bc57f811101d2042c01586d908be01640758321077e061202ccaff0d0213bc2b380471766184c3fe81a1032d015e003805b003207b402c806300ae07443a680b70322284c50a89e1131a189c5de82c510be050a02bc1ed00b2018c003801900ae1d3405680b7142a2784508862700c319b405f405783da006402d800700b2015c00b80610041015e031874d015a02dc4f08057021226aa030c4930ace13bc061815d0bd6068430d4059800e016c00c81ed00422bfc03080590e9a02b44c68a110142287450a89e10c4e13fc162812e80c3005c0108aff000e1afc032806102ba01463a688c70047287450a89e1142226ac06a829e803b1d34011401782ca001e0b0805b00a2001c034811f017a07b427f805d0032049431380910fd6002c043842701fe00ac0be80ea801719b40d7400780a2016c00c81ed002e018c005801d1c8e01ac5298a4313de266c4dc8597058a02ec0728773000e084410b887e80d7391c031806b0c4e01d404d82c50216074c0a189af0176217c2cb8dd0813727944c48c0f134d01d64f38109136101ae522899d181e26ea00ec1ed003200744708a8114a6290c4f789b90a82165c16280ff1462308c33f888b02ae1adc0e0401d83da018c00e80ff011a035438d888b11222224449809115f22e8c16582c5117e279c029c9e513c6033c4d3401d80322914472811514aa27c44dd80a5058a19bc76f871b0baa117c13f80a68017005c028805b003207b40108683084e00740468cfd00160754035872d039d002e15e86a518fa002c102401780a217d402d801903da00843738aff00ea029400b835700a6238452989ef1462266c4dc82c501ca04ec33f803f035e2224449862f0c5a2b345d18b7105120384080809b0ed9014e1ab862701aa1c6c445889111121ddc40f8af91746014c27f8b23012210fc16285e11312278c4d38089886a02aa029c35701aa1c6c4498b71116a2224566889115f2222c51489e7132626c411282c5182207ec08587cf007e25bc0a3850702d6070c132401780ea01440108aff00b6005c67e8053140e022451889b901263cea029c5630dca014c0cc8b61034a005c00c8aff014a07b431380d500160f7c1ae844700ce211413a810d0e8e1bac30082a30a4218340f980af035a0b743f187df15f22b3409a86570fda13fc2838505097a23444f389ff01f6057a052ca8111ca29544f88a33107626ec2a581670e3501d6028802115fe17d41dd805b003207b407e835700b2007467e806b140e294c4f78a311336024c27f80e50f5e1fac41c888b0a6a0a241fe80e3089a1c6a00ec683003a01d2035ccfd00d613fc51489ff014a264a035c35701221fac41c888b0e3619b451489e3027e263a02cca8114aa27c451980591339014602d801903da000c093806300d601a4074811f024a02d4162858f0bae369c07580bd00d2175c313810b025a00ac02881be80d707b400c805b0b4e049c03580f300c6000c3a589eb136a0426162810a80d700840f680190b4e03f408486510b2e1d2c0bc806b02dd049e00181ed024e01a405a85d7017a016c08f82c503da01a427f8019024a0084313812d15fe06fa093c02103da00642d381d7024e03cc31380d50e96293c4f58a2d09fe02fa084c0030e9603cc0b9810902f201ac4cb862709fe218a0ebcaff0041073e5038627039d0756522899d0ab207520e7c9fb13fa073c0ab41d5941229142048b5483a7266c4c2810b1339029604980a191162df200bcaff014a005c02680a083a302f43a68a1c8157003401f81f9050a1962050c19d00a612ec05540178ac602940d28053009a383405584230576028400b41cf940e19b44fd417d858a063209cc66d0aae1c6a06ac66f0cda26b2010c00100320082055cdf5034a014c7068067027202ac3cb4015802a035200fc015003d036e00a80da807300540be4005800a00e201ac0050069036600280d8832f00140cb41cd802a3c5a09bc005026d026600a8098817f005405f41c7800a0f220e0c01507d5060600a8180837f00146a341bd802a20820dcc0050de506be00a87688357001436441a3800a34920cfc01506e5066e00a845a832300140cd418f802a34b20c5c0051d59029e00a80a6831300141e34185800a24ca056c0050159060e0028f0682f700546664111800a04420bcc00505fd0426002810881e7001407940f1800a03c2077c00501dd05d600a890282e7) (ReplayFast.packedGroup 6 0x2c015866f023e0b3400e80eb0032049431381290dce001c034400b817a047c1668019024a189c0f68427010e002c034401d8002006409281ed00d6043c01581110039006e00180bd001e006c04380b50ab619b40f6871b11122e8c02f80688037000405a80bd03da00fc075801b172a00ac08f82cd08de01a200ec09701d1006e01f8137003207b408f801b00d1000e00080030cba06cc0128b3700850036056866f0e9a26aa001c1b3009600740148019000605942fa86e703da02b41ab871b11122e8c4488af9103e1d341ab8a1f13562854508898d187a10d458f80e3001900a600c8003003a06cc3408aff00a607b40568e470e36222c59c802911122e8c4488af900c6084c2cb850f0e9a287c4d58a15131a30f458f80e30115014e59b8000803b000c0d98019004a012c05280ad01ea07b4313807b003a1c6c448888915f22b345d18f1b1d5613fc21a8b1f17ae002c0308c270516178416a82e480972e540004025800606cc012804181820002012c165000700040d9801903da0eec5ca80030cba0094021803f009617d457f84ef00c6391c0448053137227bc5218a53059a165c072805d0f5e1fac41c8289060601041fe8515042a1f0408081030172065202ec1ed15fe018c59c8cdc80a7018c32e866f1376269c4d789b10c4e0b342cb817b01ca0fe4047819a8097000c025866f01e5012e00081b3172a0dd201fc1f10001000e00081b3172a0eec0f68003140e26e4025899b00a617d44f782cd00ba28c42af813b007e22244498acd17462dc45298ad101c2039407183a50bbe050202ec00113de012c4cd8b9503da1a0457f84ef1486018c2cb8eef14a61c6c0728bd511120fe45d18bed02b1014e00180f28097000419a80f3034a081424b83e10de2117c37582910dee1902001c00103662e541dd80190dce07b402580030bea014c1ab80a50e36189c4488889112601ec3bb881f15f22b345d18b71116a0174112807500fe001c608815f13620e9c0fd803f043501fe4d3807f13cd01d64c2898902ea264a029c001009606cc5ca801903da2bfc0318e470e36222c448888916722be45668ba30052014c04480750c4e02440ed82cd1646038c4f289a70b2e374461e808b81721e32044c989059a074a03ac9f113762954166818c80a7222c59c802900c601d44ff4003803207b4001871b11161d2c52784ff036d012e00081b3172a0064025810f01fe0234052871b0c4e222c448888911262ce457c802900a5012e000833503662e5400c81ed03e202243df853b0096029438d8627111601ec166812f09fe05ca044c01903da09f438d888b0e9628fc27c81b680ff038c044407b93be27fc4fd84ff00c101d64448ba313be28244fe80718b82036a029cba3003207b407f8063014a04d40ed8071059a0b54029407193be01844fd406b80020af419981a5039101764f18a29000e263a014c029119901660fb89bc80870354518867f137100f656e82ad084100d603d8000804b0004503866f0cce26a45ca8a0a802f01840434007859a153c072871b11162244444812f15f22b345d185030a022bc44af8289074e07fc1c686ed0ca6327c3678192800b0b5c000c00702da00f40008a8503da001c54789db0232009400b8a5909fe27d4162800515161ce40aa8865137e052451b8059010601742cb8a48800b000400b800513ea0ebc0f68a85004a296427f89db0232001c01080431492165c02e81a5006a04ac22f82c100d60f7c347813280d7159c0d281ed08be0b040f586171b6a0024257819680bb29241628a591342391c5de80e510562b345d180f9026900d600089db13ea0b140038a8f034a0ce402c8a370cd200d2021c005075e000400b802113b627d4162834303da2a140128a5909fe18c40038a8f077614246fa86bf00ba072c4d083571072210451b80e5033e1fcc334843500d6119418084f50dc21cfc0b4819d0c320ea426a84f30ffe348c24d8811081900861bc8836800b000400381191aba000408c89db141a024c43288390fd61f441b382c7150a009400b8a5903da001c54788ed13ea01c45248597106600144df80cd03f62bbc4af839d074a0e9c01086c70d961bbc3a38539043a17543bf8d15008500866388020800b000450689db058e04641b38a5903da165c41989a1034a27d404988390fd613fc476800700b20ce451b80050a7e0e7458f87670c520fec0bd40718002005c4fa811913b6024c41c87eb06ce0b1c0f68a85004a296427f88ed000e01746fa8071134203941fa8af102fa119404a83a7137e07fc04186ed188a28da038c9f5150a069403789bf15de0e7442283630c8501be15b81a91eb613d46a8405d93ea07b427f81cb146e10d462289a1034a158c35f80650b0900c60188118804b000408c8007004900c635c8a7c804303dc32c4001800e005c0108129020a02f406f866700ba07b403484ff00de00c40158001023e055402b8125010e01c438d8111083a032c323869f08961b8c0b8845f00ea153c0754075834a21143c4407183f6222c4448071025e2b3436581e5060501be00381ed004201a427f8017020a017406f80bd0cce04a4106803d023e00043188057010e016404180eb022203a438d8117111618ac09740578cce152c00582030e3500860038749011603bc010899f00ae26f4337806f1112)))) (q (q (ReplayFast.packedGroup 6 0x14014815302ee2f2c00880130136013c12c8077011500a602383df08460aec0dd805300b6232200bc005000601ac64e401580ca011403d400b802e002c00a80df02da00cc35380050006024406b83af008e049463280210141002e00b80150016037c3ab8106801707b40018047002e00cc00280bd0c3e0ebc014811f00be01a427f800b00c20494043802118ca0152014c15b002b005c00c8125000a03ac05e81ed002a041c197811f00d2002e00b8033000a03ac09484ff0a9e03942a280291122222416781a705a22be45d180e3001500560f68017017a00640c481250066001407581290006011c1d7811f00be028c034802b09fe153c07281fb002a053423d88f7059e0b4436888890dda2e8c0714017802e15fc013c749000a000c00c87d502b603bc4de88e9075e007c4f986eb06da295c363814c802f15fc00b8027006f00640b640278006001402380370122035c026401f8756094c04c4017800a15fc3a4801902da056c03c836d175207b452b84ff000a000c01b808f00de053c3b0400f81260162002c00502da00140018019004e012c5548051024a047c007801f017a062c03480410c4e005a028c02700960014007804100a100060368000814f08dc00040a583ba0002051c3a3000102860da800081370f0c00040999bb6000204bcceb000102560e2800081232d44000407780ee0002047c273000102362ff8000811731d400040899c0e0002042ce29000101fe43c800080f72f6c00040759aaa0002037cca1000101ae62d800080b7034c000405785d60002029c2f1000101361768000808f0ddc000404583d2000201ec1e1000100e60f38000806f0ccc000402f866a0002013c003003207b4002800f003e082c0d980e9022204a4019812500b6047c05e80690cc2151406d80851111007e00080d11c6631d457683b50e822d7a007c00502c9002e330824e800b0004062800380060014554800502da00045ca8003000a016c0178003000a06cc02d40058006003c64e800f000601d40078003000a1d2404540058002007c0d28003001e002c04781f10122155c0f6859709f2031c07a83090032010c022831b117e279c4f889ef0c4e10d402b836b0a1a02bc1fd811b01ba00e447b82d501460b4c0fc860f0eda001200fc003001e007a005c001004e003c0f680030612002c3df803f0a76031c023809105920c6c4d884ff0bae1d544de8019137607344dc4027801e000c03a800f0006009c04586b91ee5009e0078003003206e200fc74b008d003e0008003001e017c00f8b950e9201e200fc003001e241c02f86b9036601e2007c07b003e01340358027001e037c08f82cd02b600040d281ed01d213e40f38037017a06fc0b181250c8e01bc56e803d1e0a117c1484027800201ec0f6801f006e0134001830903ce01ac0298063011a17d407a820d01de1d2452389f3146a295c2cb843500fe207441c88650b8216e4091802705ee09fc608865901da1b1c0e382eb02e21ecc714407f8002079c01d406b8002079c6854053803e056a026c001006e07b40268001006e007c03d805303d9007e000803700f607b400c806b172a09f42bf800f006603a405e811f010e02d4166801e80f700d4001807b00fe01ec044815a80f7000c00c807b000207b401b81b3009b003c01980bd00d2047c0268086805f00bc35c87508127199c33e4091935a0c6c4f1408f9d3226ba045c9f3063626f2044c1e3000101fe0c1831d034501ee2bf805e80eb00ac18d811e80bf047c18e80ea80bb00ac19880ea80b7041c18b811e800b001459c880f025e37440a582d505a60c3202bc82b1672028c09a404d859a0262023c9b5063627aa012c001193619043238e2f1bea149428e80770d320b9c1748489004900fe00083350ac61efa012c7db1af1001e63180008007001c01280690006003c075854f03da13fc06f80bd0cce047c07282cd00531c6c445888900ae04ba012c003000e02f4007816d01be04a40f6803f010e047c0268068800f000c3ea87490002000c0238029004a07b45418a0b11d2291c098899f09f227cc52b80070cba19bc59b89bc800f039438d80071112015e5668ba301f100963a480010006009401f81a5066a00a402381ed1506291c51a80c90272222c4448b3917460dac52b80af0b7210bc06e811a8053000c01487d480a71d2453d8a831416291c4f98a350192165c27c82cd031d011e00180470fa901361668056808f00040128003005203bc3a48c5f00a6013451a899f0abe1c6c4448acd008d014e01480530049011e0268035008d014e000841d1c5e10ca023ca83141627cc4cf89bd059a063452b40298002000c54d8749008e07c4014805a809b00042b180d1066a069409081e30099011e0f68a7b1506282c4f98a35059a026452b4029800207c40018a9b111621745cf8a7b1506282c4f9899f0c3e001c52b40258006056a00ecb5d0001006e6f78641095200f2005c00101a215946944003800602f400d802b0016041c00c81250c4e003c0f6811f037a13fc034401b800602f4007801b009600cc33080eb0032049431381290dce01a4003811e803700045ca801b000602f400781ed0066047c166801d010e0264034401d80020cdc27786870ace06c402386d908ee0fc47c5845f08860c5200dc1650017000c05e800f0036) (ReplayFast.packedGroup 4 0x2e8c08f812503da13e405e812900e1002e0058001800205b2005c00900d2002c00180010022012c009807f083e002405e811f005607ec0028049024a189c08380eb03da13fc2a780e5078223dc043842b0d023142008c0370003002405e800501d6000c00583af00d600a404c802b00ba01cc00081250356189c08f888d15f2224438d854f00d10026004816d0012001404f801103da002c723871b11162ce400a80a7015e0dac1094015800a00240088e470006027c38d889316e222d4005807f0096124c3a6802280230044004816d0006002c025801300fe05942dd80a48027000c0058005068200540f680a70112016c01e8013045e0474054401383da0d4c1aa8259015201f40094011806e002600181ed001600140238091075e01ac04c8049005201cc008801701ae025c029808b004e06ec60e808100fa010400480631c8e0f7c3a3801300ce1c6c2ea86090c0e180c0c38891111235e45f08af9174610fc01640278016000c03580268023002c001806b075e026401480730122011c0f680410dd20f7c0a98011002601dc0458df50f06019a020c02902b500061d78091008e000427a8177095900a600183af01320244023800b000a006401480d7012e014c0458c1d03761d1c2118491100900a600c8003075e026404881ed0016)) (q (ReplayFast.packedGroup 3 0x54425587a4802700241e98056801b0024006815a80170004001800b03da2a140078039006a00745248a3709f2165c3348a590a7e10d404683f90076207412140118012056a007c00b000200c2006c00901061074012400b80120004547400980020582002c00113ea2834116895f0fe604f2001c1190003000400180bd0cce19bc06f800b0055000e0008011001a000400780190086000c004865d000a011c04883af01322bfc06b8053012e022c0dd8c1d056a3f1c627880480230024001806b02da002e025800980022a6c0d980010066198405e40018002002400c8069000a0024075800b01d2156402f871b1112) (q (ReplayFast.packedGroup 2 0x26fc0078a5909fe001451b868f0162001c4d0802f00ea004401f81a5012a006a002c0010012296431889bf03da11240068a490022004c4d08e47000a011c1d7801f0042039a002c003000227d407283190b2e13fc0fd8a0d000a257c31586290fd62ce404e8c1502fe0512009c02f034a025400980850836) (ReplayFast.packedGroup 0 0x240b68009000600046ae8009000207b454289f50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463063 : (runProg 6 (evenMask 217) (s2463063,get4 s2463063 0) p2463063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h54 h58 h59 h64 h122 h123 h127
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4081,Z916,Z916⟩,Z1701,Z2463⟩,⟨⟨(R u71 Z313 71),Z3839,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),(R Z4153 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),Z2685⟩,⟨⟨Z551,Z3945,Z551,Z551⟩,(R Z1345 u59 59),(R u57 Z2078 57),(R Z2908 u118 118)⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3658,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4098,Z978,Z978⟩,Z1741,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3888,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u6 Z1923 6),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z579,Z3961,Z579,Z579⟩,Z1387,(R (R Z2166 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z778,(R Z4029 u124 124),Z778,Z778⟩,Z1539,Z2342,Z3408⟩⟩,⟨⟨⟨Z162,Z3724,Z162,Z162⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,Z1773,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z443,(R Z3910 u91 91),Z443,Z443⟩,Z1212,(R u71 Z1988 71),(R u54 Z2770 54)⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u91 91) u124 124),Z2226,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,Z1595,Z2369,Z3472⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3783,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),(R Z4134 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2649⟩,⟨⟨Z478,(R Z3927 u115 115),Z478,Z478⟩,(R Z1294 u58 58),Z2040,(R u127 Z2846 127)⟩,⟨⟨(R u70 Z676 70),(R Z3995 u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,Z2260,(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨Z880,(R Z4064 u91 91),Z880,Z880⟩,(R Z1638 u128 128),Z2395,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z949 u91 91) u115 115),Z4085,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1715,Z2470⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3858,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z560,(R Z3949 u91 91),Z560,Z560⟩,Z1375,Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),(R Z4017 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,(R (R Z2327 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3696,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,(R Z4103 u107 107),Z992,Z992⟩,Z1745,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3897,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1186,(R u70 Z1938 70),(R u54 Z2755 54)⟩,⟨⟨Z599,Z3965,Z599,Z599⟩,Z1391,Z2177,Z3158⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,(R Z1558 u63 63),Z2356,Z3417⟩⟩,⟨⟨⟨Z188,Z3739,Z188,Z188⟩,⟨Z1035,(R Z4120 u124 124),Z1035,Z1035⟩,Z1799,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z454,Z3914,Z454,Z454⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z2807⟩,⟨⟨(R u6 Z638 6),Z3983,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1451,Z2230,(R u64 Z3275 64)⟩,⟨⟨Z854,Z4051,Z854,Z854⟩,Z1615,Z2376,Z3491⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3789,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4138,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1842,Z2653⟩,⟨⟨Z493,Z3931,Z493,Z493⟩,Z1312,Z2048,(R u64 (R u54 Z2861 54) 64)⟩,⟨⟨Z686,Z3999,Z686,Z686⟩,Z1491,(R (R Z2270 u107 107) u124 124),Z3320⟩,⟨⟨Z889,(R Z4068 u91 91),Z889,Z889⟩,(R u1 Z1647 1),Z2412,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z955,Z4090,Z955,Z955⟩,Z1721,Z2479⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3862,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1892,Z2700⟩,⟨⟨Z566,Z3953,Z566,Z566⟩,Z1379,(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z760,Z4021,Z760,Z760⟩,Z1523,Z2332,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,(R Z4107 u115 115),Z1000,Z1000⟩,Z1751,Z2541⟩,⟨⟨Z424,Z3901,Z424,Z424⟩,Z1194,(R u70 Z1949 70),(R u54 Z2759 54)⟩,⟨⟨Z610,Z3969,Z610,Z610⟩,Z1395,(R Z2191 u59 59),(R u64 Z3174 64)⟩,⟨⟨(R u1 Z798 1),(R Z4038 u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u127 Z1569 127),Z2360,Z3436⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3757,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,(R Z4125 u107 107),Z1043,Z1043⟩,Z1823,Z2613⟩,⟨⟨Z463,(R Z3919 u107 107),Z463,Z463⟩,(R u57 Z1232 57),(R u71 Z2004 71),Z2819⟩,⟨⟨Z656,Z3987,Z656,Z656⟩,Z1468,Z2234,(R u64 Z3279 64)⟩,⟨⟨Z863,Z4055,Z863,Z863⟩,Z1621,Z2380,Z3509⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3821,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,Z2657⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3935,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R Z1320 u89 89) u122 122),Z2059,(R u64 (R u54 Z2870 54) 64)⟩,⟨⟨(R u7 Z703 7),(R Z4003 u115 115),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2276,Z3328⟩,⟨⟨Z896,(R Z4072 u91 91),Z896,Z896⟩,(R u65 Z1670 65),(R u127 Z2424 127),Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨Z973,Z4094,Z973,Z973⟩,Z1730,(R Z2485 u128 128)⟩,⟨⟨(R u1 Z370 1),Z3868,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R Z1904 u69 69),(R u54 Z2710 54)⟩,⟨⟨Z575,Z3957,Z575,Z575⟩,Z1383,Z2158,(R u64 Z3071 64)⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1532,Z2336,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,Z1760,Z2557⟩,⟨⟨Z434,Z3906,Z434,Z434⟩,Z1202,(R u7 Z1967 7),(R u54 Z2764 54)⟩,⟨⟨Z618,(R Z3973 u124 124),Z618,Z618⟩,Z1418,(R Z2196 u59 59),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨(R u65 Z821 65),(R Z4042 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1581 u91 91),Z2365,Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3763,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),(R (R Z4129 u107 107) u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,(R Z2619 u59 59)⟩,⟨⟨Z472,Z3923,Z472,Z472⟩,Z1277,Z2028,Z2835⟩,⟨⟨(R u70 Z668 70),Z3991,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2239,(R u64 Z3283 64)⟩,⟨⟨Z873,Z4059,Z873,Z873⟩,Z1634,Z2384,Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2662⟩,⟨⟨Z533,Z3941,Z533,Z533⟩,Z1334,(R u57 Z2070 57),Z2895⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2304,Z3337⟩,⟨⟨Z905,Z4077,Z905,Z905⟩,Z1693,(R u64 Z2441 64),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4082,Z919,Z919⟩,Z1704,Z2465⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3840,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),(R Z4154 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2686⟩,⟨⟨Z552,Z3946,Z552,Z552⟩,(R Z1346 u59 59),(R u57 Z2080 57),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,(R Z2324 u105 105),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R Z4099 u124 124),Z984,Z984⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z382 1),Z3891,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u54 (R u6 Z1924 6) 54),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z580,Z3962,Z580,Z580⟩,Z1388,(R (R Z2167 u105 105) u122 122),(R u57 Z3122 57)⟩,⟨⟨Z781,Z4030,Z781,Z781⟩,Z1540,Z2346,Z3412⟩⟩,⟨⟨⟨Z163,Z3733,Z163,Z163⟩,⟨(R Z1027 u5 5),(R Z4117 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1796 u107 107) u115 115),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z448,Z3911,Z448,Z448⟩,Z1214,(R u71 Z1993 71),(R u54 Z2771 54)⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2227,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z847,(R Z4048 u91 91),Z847,Z847⟩,(R u64 Z1597 64),Z2371,Z3477⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4135,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1838,Z2650⟩,⟨⟨Z481,(R Z3928 u115 115),Z481,Z481⟩,(R Z1295 u58 58),Z2042,(R u127 Z2847 127)⟩,⟨⟨(R u70 Z677 70),(R Z3996 u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2262,Z3317⟩,⟨⟨Z882,(R Z4065 u91 91),Z882,Z882⟩,(R Z1639 u128 128),(R Z2406 u63 63),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z4086,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1716,Z2472⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3859,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4159 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z563,(R Z3950 u91 91),Z563,Z563⟩,Z1376,Z2130,(R u57 Z2924 57)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1519,(R (R Z2328 u105 105) u125 125),Z3373⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨Z996,Z4104,Z996,Z996⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3898,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1187,(R u70 Z1940 70),(R u54 Z2756 54)⟩,⟨⟨(R Z601 u5 5),Z3966,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,Z2179,(R u64 (R u54 Z3160 54) 64)⟩,⟨⟨Z789,Z4035,Z789,Z789⟩,Z1562,Z2357,Z3427⟩⟩,⟨⟨⟨Z189,Z3749,Z189,Z189⟩,⟨Z1037,Z4121,Z1037,Z1037⟩,Z1803,Z2597⟩,⟨⟨Z457,Z3916,Z457,Z457⟩,(R u57 Z1226 57),(R u71 Z2000 71),Z2812⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,Z2231,(R u64 Z3276 64)⟩,⟨⟨Z856,Z4052,Z856,Z856⟩,Z1616,Z2377,Z3493⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3791,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,Z2654⟩,⟨⟨Z495,Z3932,Z495,Z495⟩,(R (R Z1317 u89 89) u122 122),Z2049,(R u54 Z2863 54)⟩,⟨⟨(R u7 Z694 7),Z4000,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,(R (R Z2272 u107 107) u124 124),Z3321⟩,⟨⟨Z892,(R Z4069 u91 91),Z892,Z892⟩,(R u1 Z1649 1),(R u127 Z2416 127),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,Z4091,Z959,Z959⟩,Z1722,(R Z2482 u128 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4165 u124 124),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1895,(R u54 Z2703 54)⟩,⟨⟨Z569,Z3954,Z569,Z569⟩,Z1380,(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z761,(R Z4022 u107 107),Z761,Z761⟩,Z1525,Z2333,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4108,Z1001,Z1001⟩,Z1752,(R u54 Z2548 54)⟩,⟨⟨Z425,Z3902,Z425,Z425⟩,Z1196,(R Z1952 u118 118),(R u54 Z2760 54)⟩,⟨⟨Z612,Z3970,Z612,Z612⟩,Z1412,(R Z2193 u59 59),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4039,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u127 Z1570 127),Z2361,Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3759,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1045,(R (R Z4126 u107 107) u115 115),Z1045,Z1045⟩,Z1824,(R Z2615 u59 59)⟩,⟨⟨Z466,(R Z3920 u107 107),Z466,Z466⟩,(R u57 Z1234 57),Z2005,(R Z2830 u63 63)⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),Z2235,(R u64 Z3280 64)⟩,⟨⟨Z866,Z4056,Z866,Z866⟩,Z1624,Z2381,Z3512⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),(R Z4144 u124 124),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,Z2658⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3936,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1321 u122 122),Z2060,(R u64 (R u54 Z2873 54) 64)⟩,⟨⟨(R u7 Z704 7),(R Z4004 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2297,Z3331⟩,⟨⟨Z898,(R Z4073 u91 91),Z898,Z898⟩,(R u65 Z1673 65),(R Z2430 u107 107),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3652,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z4095,Z975,Z975⟩,Z1731,(R Z2486 u128 128)⟩,⟨⟨(R u1 Z373 1),Z3875,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),Z1905,Z2742⟩,⟨⟨Z576,Z3958,Z576,Z576⟩,Z1384,Z2161,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z772,(R Z4026 u115 115),Z772,Z772⟩,Z1533,Z2339,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1005,(R Z4113 u107 107),Z1005,Z1005⟩,Z1763,(R u54 Z2560 54)⟩,⟨⟨Z437,Z3907,Z437,Z437⟩,Z1204,(R u7 Z1976 7),(R u54 Z2765 54)⟩,⟨⟨Z619,(R Z3974 u124 124),Z619,Z619⟩,(R (R Z1423 u91 91) u124 124),Z2223,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4043,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2366,Z3456⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3775,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),(R Z4130 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1831,(R Z2620 u59 59)⟩,⟨⟨Z473,Z3924,Z473,Z473⟩,(R Z1291 u58 58),Z2034,Z2836⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2240,(R u64 Z3284 64)⟩,⟨⟨Z875,(R Z4060 u124 124),Z875,Z875⟩,(R Z1635 u128 128),Z2387,Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3833,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4149,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1854,Z2664⟩,⟨⟨Z535,Z3942,Z535,Z535⟩,Z1336,(R u57 Z2072 57),Z2904⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2306,Z3339⟩,⟨⟨Z907,Z4078,Z907,Z907⟩,Z1695,(R u64 Z2449 64),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4083,Z925,Z925⟩,Z1707,Z2466⟩,⟨⟨Z315,Z3841,Z315,Z315⟩,⟨(R u7 Z1120 7),(R (R Z4155 u115 115) u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,Z2689⟩,⟨⟨Z554,Z3947,Z554,Z554⟩,(R Z1347 u59 59),(R u57 Z2081 57),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z729 71),Z4015,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3689,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4100,Z986,Z986⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨Z391,Z3892,Z391,Z391⟩,Z1163,(R u54 (R u6 Z1925 6) 54),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z590,Z3963,Z590,Z590⟩,Z1389,(R (R Z2168 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z784,Z4032,Z784,Z784⟩,Z1545,Z2348,Z3413⟩⟩,⟨⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z1032,Z4118,Z1032,Z1032⟩,(R (R Z1797 u107 107) u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z450,Z3912,Z450,Z450⟩,(R u57 Z1220 57),(R u71 Z1994 71),(R u54 Z2776 54)⟩,⟨⟨(R Z632 u69 69),Z3981,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1443,Z2228,(R u127 Z3257 127)⟩,⟨⟨Z849,Z4049,Z849,Z849⟩,Z1608,Z2372,Z3486⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1839,Z2651⟩,⟨⟨Z484,Z3929,Z484,Z484⟩,Z1307,Z2043,(R Z2855 u115 115)⟩,⟨⟨(R u70 Z679 70),Z3997,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2264,Z3318⟩,⟨⟨Z884,(R Z4066 u91 91),Z884,Z884⟩,Z1640,Z2410,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,(R Z4087 u124 124),Z951,Z951⟩,Z1718,Z2474⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3860,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z564,Z3951,Z564,Z564⟩,Z1377,(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,Z1520,Z2329,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4105,Z998,Z998⟩,Z1748,(R u57 Z2505 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3899,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,(R u70 Z1944 70),(R u54 Z2757 54)⟩,⟨⟨(R Z602 u5 5),(R Z3967 u115 115),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,Z2185,(R u64 (R u54 Z3172 54) 64)⟩,⟨⟨Z792,Z4036,Z792,Z792⟩,Z1563,Z2358,Z3432⟩⟩,⟨⟨⟨Z190,Z3753,Z190,Z190⟩,⟨Z1039,(R Z4123 u107 107),Z1039,Z1039⟩,Z1809,Z2604⟩,⟨⟨Z459,Z3917,Z459,Z459⟩,(R u57 Z1229 57),(R u71 Z2002 71),Z2813⟩,⟨⟨(R u6 Z650 6),(R Z3985 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2232,(R u64 Z3277 64)⟩,⟨⟨Z858,(R Z4053 u107 107),Z858,Z858⟩,Z1618,Z2378,Z3501⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3792,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4141 u115 115),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1846,Z2655⟩,⟨⟨Z501,(R Z3933 u124 124),Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),Z2051,(R u64 Z2867 64)⟩,⟨⟨(R u7 Z697 7),Z4001,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,(R (R Z2273 u107 107) u124 124),Z3323⟩,⟨⟨Z894,(R Z4070 u91 91),Z894,Z894⟩,(R u1 Z1650 1),(R u127 Z2418 127),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z4092 u107 107),Z961,Z961⟩,Z1725,Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3864,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R Z1900 u69 69),(R u54 Z2704 54)⟩,⟨⟨Z572,Z3955,Z572,Z572⟩,Z1381,Z2154,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z763,Z4023,Z763,Z763⟩,Z1526,Z2334,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4109,Z1002,Z1002⟩,Z1754,(R u54 Z2553 54)⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,Z1198,Z1958,(R u54 Z2761 54)⟩,⟨⟨Z613,Z3971,Z613,Z613⟩,Z1413,(R Z2194 u59 59),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4040,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u127 Z1575 127),Z2362,Z3439⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3760,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,(R Z4127 u107 107),Z1048,Z1048⟩,Z1825,(R Z2616 u59 59)⟩,⟨⟨Z468,Z3921,Z468,Z468⟩,(R u57 Z1235 57),Z2011,(R Z2831 u63 63)⟩,⟨⟨(R u70 Z664 70),Z3989,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),Z2236,(R u64 Z3281 64)⟩,⟨⟨Z868,(R Z4057 u115 115),Z868,Z868⟩,Z1627,Z2382,Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3824,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4145,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,Z2660⟩,⟨⟨Z527,Z3939,Z527,Z527⟩,Z1328,Z2061,Z2891⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1505,Z2299,Z3333⟩,⟨⟨Z902,(R (R Z4074 u91 91) u124 124),Z902,Z902⟩,(R u65 Z1679 65),Z2435,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3653,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,(R Z4096 u115 115),Z976,Z976⟩,Z1733,(R Z2487 u128 128)⟩,⟨⟨(R u1 Z376 1),Z3881,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u6 Z1918 6),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z577,(R Z3959 u107 107),Z577,Z577⟩,Z1385,(R (R Z2164 u105 105) u122 122),(R u57 Z3110 57)⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1534,Z2340,Z3390⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1768,(R Z2565 u58 58)⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,Z1207,(R u7 Z1977 7),(R u54 Z2766 54)⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,(R (R Z1424 u91 91) u124 124),Z2224,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1589,Z2367,Z3469⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3776,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4132,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1833,Z2647⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R Z1292 u58 58),Z2035,(R u127 Z2840 127)⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2242,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨Z876,Z4061,Z876,Z876⟩,(R Z1636 u128 128),Z2389,Z3551⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3835,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1105 u118 118),(R Z4150 u124 124),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1860,Z2665⟩,⟨⟨Z549,Z3943,Z549,Z549⟩,Z1339,(R u57 Z2074 57),(R (R Z2906 u118 118) u128 128)⟩,⟨⟨(R u71 Z721 71),(R Z4009 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2311,Z3341⟩,⟨⟨Z911,Z4079,Z911,Z911⟩,Z1696,Z2457,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z948 u91 91) u115 115),(R Z4084 u115 115),(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1710,Z2468⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3854,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4156 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2692⟩,⟨⟨Z557,Z3948,Z557,Z557⟩,(R Z1348 u59 59),(R u57 Z2083 57),(R (R Z2911 u118 118) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4016,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R Z2326 u125 125),Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3690,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z4102,Z990,Z990⟩,Z1744,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u70 Z1935 70),(R u54 Z2754 54)⟩,⟨⟨Z596,Z3964,Z596,Z596⟩,Z1390,(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z786,(R Z4033 u91 91),Z786,Z786⟩,Z1546,Z2353,Z3415⟩⟩,⟨⟨⟨Z187,Z3737,Z187,Z187⟩,⟨Z1034,Z4119,Z1034,Z1034⟩,(R (R Z1798 u107 107) u115 115),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z451,Z3913,Z451,Z451⟩,(R u57 Z1223 57),(R u71 Z1997 71),Z2806⟩,⟨⟨Z633,Z3982,Z633,Z633⟩,Z1450,Z2229,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z850,Z4050,Z850,Z850⟩,Z1614,Z2374,Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3787,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),(R Z4137 u124 124),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2652⟩,⟨⟨Z490,Z3930,Z490,Z490⟩,Z1309,Z2045,Z2859⟩,⟨⟨Z682,Z3998,Z682,Z682⟩,Z1488,Z2267,Z3319⟩,⟨⟨Z886,(R (R Z4067 u91 91) u107 107),Z886,Z886⟩,(R u1 Z1644 1),(R u127 Z2411 127),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3629,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4088,Z954,Z954⟩,Z1720,Z2476⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3861,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4162 u124 124),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1890,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z565,Z3952,Z565,Z565⟩,Z1378,(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z758,Z4020,Z758,Z758⟩,Z1522,Z2330,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z4106,Z999,Z999⟩,Z1749,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3900,Z421,Z421⟩,Z1193,(R u70 Z1946 70),(R u54 Z2758 54)⟩,⟨⟨Z609,(R Z3968 u115 115),Z609,Z609⟩,Z1394,Z2188,(R u64 (R u54 Z3173 54) 64)⟩,⟨⟨(R u1 Z795 1),Z4037,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u127 Z1564 127),Z2359,Z3433⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3756,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,(R Z4124 u107 107),Z1041,Z1041⟩,Z1820,Z2610⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u57 Z1231 57),(R u71 Z2003 71),Z2818⟩,⟨⟨(R u6 Z651 6),(R Z3986 u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2233,(R u64 Z3278 64)⟩,⟨⟨Z860,Z4054,Z860,Z860⟩,Z1619,Z2379,Z3508⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3810,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4142,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1847,Z2656⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z3934 u124 124),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R Z1319 u89 89) u122 122),Z2054,(R u64 Z2868 64)⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,(R (R Z2274 u107 107) u124 124),Z3327⟩,⟨⟨Z895,(R (R Z4071 u91 91) u115 115),Z895,Z895⟩,Z1661,(R u127 Z2422 127),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z967,Z4093,Z967,Z967⟩,Z1727,(R Z2484 u128 128)⟩,⟨⟨Z368,Z3866,Z368,Z368⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R u54 Z2707 54)⟩,⟨⟨Z574,Z3956,Z574,Z574⟩,Z1382,Z2156,(R u64 Z3070 64)⟩,⟨⟨Z766,Z4024,Z766,Z766⟩,Z1528,Z2335,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z4110 u124 124),Z1003,Z1003⟩,Z1758,(R u54 Z2554 54)⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,Z1200,(R u7 Z1965 7),(R u54 Z2762 54)⟩,⟨⟨Z616,Z3972,Z616,Z616⟩,Z1415,(R Z2195 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z814,Z4041,Z814,Z814⟩,(R u127 Z1576 127),Z2363,Z3445⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3762,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),(R Z4128 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,(R Z2618 u59 59)⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,Z1269,Z2017,(R u127 Z2834 127)⟩,⟨⟨(R u70 Z667 70),Z3990,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2237,(R u64 Z3282 64)⟩,⟨⟨Z872,Z4058,Z872,Z872⟩,Z1630,Z2383,Z3517⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3825,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),(R Z4147 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2661⟩,⟨⟨Z530,Z3940,Z530,Z530⟩,Z1330,(R u57 Z2067 57),Z2892⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2301,Z3335⟩,⟨⟨Z903,(R Z4075 u91 91),Z903,Z903⟩,(R (R Z1687 u105 105) u113 113),(R u64 Z2438 64),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3656,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z4097,Z977,Z977⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z377 1),Z3887,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u6 Z1920 6),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z578,(R Z3960 u107 107),Z578,Z578⟩,Z1386,(R Z2165 u105 105),(R u57 Z3111 57)⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1535,Z2341,Z3403⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,Z1769,Z2583⟩,⟨⟨Z442,(R Z3909 u91 91),Z442,Z442⟩,Z1210,(R u7 Z1978 7),(R u54 Z2767 54)⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,(R (R Z1425 u91 91) u124 124),Z2225,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4045 u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u64 Z1591 64),Z2368,Z3470⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3780,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1836,Z2648⟩,⟨⟨Z477,Z3926,Z477,Z477⟩,(R Z1293 u58 58),Z2038,(R u127 Z2841 127)⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2243,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨Z878,(R Z4063 u91 91),Z878,Z878⟩,(R Z1637 u128 128),Z2393,Z3563⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3837,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4151,Z1110,Z1110⟩,Z1869,Z2667⟩,⟨⟨Z550,Z3944,Z550,Z550⟩,(R Z1344 u59 59),(R u57 Z2076 57),(R (R Z2907 u118 118) u128 128)⟩,⟨⟨(R u71 Z723 71),(R Z4010 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2317,Z3351⟩,⟨⟨Z913,(R Z4080 u107 107),Z913,Z913⟩,Z1698,Z2462,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463063 ok2463063)
