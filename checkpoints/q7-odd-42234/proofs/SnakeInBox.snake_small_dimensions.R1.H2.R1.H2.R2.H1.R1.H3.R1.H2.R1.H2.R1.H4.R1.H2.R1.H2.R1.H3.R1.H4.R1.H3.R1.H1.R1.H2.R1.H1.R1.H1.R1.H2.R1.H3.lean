import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16712016103) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 3178801) (lf 15235080355) (lf 15235080355)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 14698586323)) (node (node (lf 1712273) (lf 1957999) (lf 1712273) (lf 1712273)) (node (lf 97318121824421) (lf 3408225) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117051) (lf 15101272279)) (node (node (lf 118209782145171) (lf 1728691) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449485359) (lf 2031621) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 8265136760400524181660)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 139649252048936) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173263995074) (lf 15504023779))) (node (node (node (lf 303109) (lf 59930565173323) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3211577) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911276699) (lf 128657893703776) (lf 105015911276699) (lf 105015911276699)) (lf 102762089264516544363790356)) (node (node (lf 14161207443) (lf 132507192090799) (lf 14161207443) (lf 14161207443)) (node (lf 8560118009301034107016) (lf 3539303) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 51133398278171)) (node (node (lf 84628054252200188107194376) (lf 8523833435) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16040452263) (lf 15436144742) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 69825364451359)) (node (node (lf 14832607389) (lf 3260685) (lf 14832607389) (lf 14832607389)) (node (lf 34638307581975) (lf 12886392886) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 107598678058756990325784612))) (node (node (node (lf 9739988966106397196292) (lf 1062978719843958954) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724216359) (lf 3211591) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187741) (lf 131957099724906) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573217428)) (node (node (lf 117108525670547) (lf 1974385) (lf 117108525670547) (lf 117108525670547)) (node (lf 129205167055019) (lf 3359091) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 120410684874907)) (node (node (lf 7969822190145161576596) (lf 14093884494345342271550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 2064401) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15638143173) (lf 9371954918371161194654)) (node (node (lf 14966579355) (lf 3227927) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 100949364644900102929465414) (lf 1062975421309026468))) (node (node (node (lf 647215) (lf 130307900350669) (lf 647215) (lf 647215)) (node (lf 127005338427555) (lf 3490133) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 122609976631447)) (node (node (lf 47830836387863) (lf 958563) (lf 47830836387863) (lf 47830836387863)) (node (lf 90673421238059478307651620) (lf 3506559) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 120407194837147) (lf 16980582593) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 16644243480) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 15101321377)) (node (node (lf 8265006124671624741008) (lf 3178789) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614297257) (lf 2031808) (lf 136901614297257) (lf 136901614297257)) (lf 15101206735) (lf 1044962122311188646)))) (node (node (node (node (lf 1204357) (lf 16175145189) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3375413) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576050203) (lf 16913186902) (lf 34638576050203) (lf 34638576050203)) (lf 14430134467)) (node (node (lf 3422724115) (lf 62129856897103) (lf 3422724115) (lf 3422724115)) (node (lf 97318121824393) (lf 3195235) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117039) (lf 136903762043033)) (node (node (lf 7896026202252887867526) (lf 7852433461) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243495) (lf 17046683653) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 1826911)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (lf 6241755211) (lf 15772475619))) (node (node (node (lf 1351813) (lf 109412288176132714901618730) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3522875) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295844221098) (lf 139653010145376) (lf 855787295844221098) (lf 855787295844221098)) (lf 102762974726248130400518164)) (node (node (lf 1220629) (lf 140203773485287) (lf 1220629) (lf 1220629)) (node (lf 58827831877675) (lf 3441003) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 104576584825608357357961242)) (node (node (lf 119307280507029) (lf 8255135803) (lf 119307280507029) (lf 119307280507029)) (node (lf 26941189365801) (lf 2064391) (lf 26941189365801) (lf 26941189365801)) (lf 14027382981) (lf 123710025195727)) (node (node (lf 4228128799) (lf 3211535) (lf 4228128799) (lf 4228128799)) (node (lf 93696104730988573316399126) (lf 123157516910646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8707854109071898132676) (lf 128108474425541))) (node (node (node (lf 368645) (lf 62129722712141) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 3195211) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021045) (lf 16644964464) (lf 139100906021045) (lf 139100906021045)) (lf 1761367)) (node (node (lf 117110136316053) (lf 13577312605488510992432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1053944579064430763) (lf 3506547) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 990912328639266970)) (node (node (lf 1269787) (lf 17114587327) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 98966247473176) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14564335753) (lf 1843297)) (node (node (lf 8191210140627843104918) (lf 3424537) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 108203214782563847118798886))) (node (node (node (lf 1433735) (lf 139104396091621) (lf 1433735) (lf 1433735)) (node (lf 8486285992611741450374) (lf 3424599) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148527) (lf 999917878962176150)) (node (node (lf 47832447049751) (lf 974947) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218155) (lf 11275378728) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 139103053766869)) (node (node (lf 102815008776339) (lf 16712081633) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 102265856147496) (lf 12282388643) (lf 12282388643)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 2885984291) (lf 3309863) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184565) (lf 119860995244116) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906966672) (lf 62129454243941)))) (node (node (node (node (lf 1335431) (lf 15638241449) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3506485) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124557991190806554) (lf 126458467762266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8043744303020015894674)) (node (node (lf 3422773267) (lf 69826438324327) (lf 3422773267) (lf 3422773267)) (node (lf 101716168319113) (lf 3457381) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 16711885013)) (node (node (lf 18143619768341) (lf 7986798679) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 12027736550504384708614) (lf 53332690034719)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 15772442787))) (node (node (node (lf 188423) (lf 130307900137643) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3277119) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855786745484361882) (lf 16644866148) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330785989)) (node (node (lf 29139004497941) (lf 140203773485231) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994736874783114616866) (lf 3342701) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575585) (lf 122610379350219)) (node (node (lf 88520954912905) (lf 139104060407996) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914660876304) (lf 12482723857) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14564335815) (lf 122610245099727)) (node (node (lf 4228112407) (lf 3326223) (lf 4228112407) (lf 4228112407)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (lf 6376005711) (lf 125909316706469))) (node (node (node (lf 9887797121271134814212) (lf 62129722662957) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811120685952352403462) (lf 3342667) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557138589) (lf 17047683198) (lf 106115557138589) (lf 106115557138589)) (lf 103367511432038939215151174)) (node (node (lf 7822230218758660702340) (lf 16175194349) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703019) (lf 3187075) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 50031738724379) (lf 17114833137) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 1044949476048404616) (lf 12986944728738600517712)) (node (node (lf 10625473221738958618640) (lf 3244315) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288719541) (lf 14228652116) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 128108608643271))) (node (node (node (lf 1695919) (lf 139104396091565) (lf 1695919) (lf 1695919)) (node (lf 1384489) (lf 3359067) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 1777753)) (node (node (lf 87421443301523) (lf 1007699) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992677) (lf 1572869) (lf 12684992677) (lf 12684992677)) (lf 14295802051) (lf 123709890928845)) (node (node (lf 837756402579759250) (lf 1144052860462170304) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 119858042454056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 3422904355) (lf 3522857) (lf 3422904355) (lf 3422904355)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 5704933443) (lf 1621353597059760168)))) (node (node (node (node (lf 1597603) (lf 16712016041) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3424567) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399648939) (lf 16913219674) (lf 103916399648939) (lf 103916399648939)) (lf 46734814781461)) (node (node (lf 12013707411) (lf 69826438291503) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034123428) (lf 3408231) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 15101272217)) (node (node (lf 48929945329673) (lf 16712016057) (lf 48929945329673) (lf 48929945329673)) (node (lf 11745452199) (lf 1572999) (lf 11745452199) (lf 11745452199)) (lf 14430101703) (lf 69825498701903)) (node (node (lf 12684894365) (lf 3227913) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 16644472884) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 59930162274341))) (node (node (node (lf 1237127) (lf 129207851638955) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3178821) (lf 1368103) (lf 1368103)) (node (lf 1423171021246398492) (lf 131956831289446) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 121510599237781)) (node (node (lf 86321931657363) (lf 9372026984762366017710) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204227498147) (lf 3408241) (lf 129204227498147) (lf 129204227498147)) (lf 12953526433) (lf 121510733373595)) (node (node (lf 119307280490633) (lf 14093884496544902529118) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849705) (lf 15033573472) (lf 132503030849705) (lf 132503030849705)) (lf 14564253833) (lf 140202699612319)) (node (node (lf 12819112095) (lf 3195157) (lf 12819112095) (lf 12819112095)) (node (lf 105015642742935) (lf 12886425658) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 130307497435301))) (node (node (node (lf 1679533) (lf 139104396091627) (lf 1679533) (lf 1679533)) (node (lf 100617059377319) (lf 3375445) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 103367511432038389123694614)) (node (node (lf 17044108140563) (lf 16175145137) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094042157) (lf 3383707) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 53332555767885)) (node (node (lf 10404368998033204142098) (lf 17114800353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 125354526933016) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 106113677893785) (lf 3211553) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719529) (lf 15302393956) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 127008828350631))) (node (node (node (lf 401425) (lf 9298240007368016167084) (lf 401425) (lf 401425)) (node (lf 26940786647049) (lf 3539291) (lf 26940786647049) (lf 26940786647049)) (lf 11732696719070832476190) (lf 53332287332377)) (node (node (lf 118208171548823) (lf 679987) (lf 118208171548823) (lf 118208171548823)) (node (lf 1433647) (lf 15301640197) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 139103322218653)) (node (node (lf 981886983952621714) (lf 1135043461647171776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025198314593337364) (lf 128654135607336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 12013838499) (lf 3309867) (lf 12013838499) (lf 12013838499)) (node (lf 7084382990303170461848) (lf 139652204838996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839151123) (lf 128108608659625))))) (node (node (node (node (node (lf 548883) (lf 136904835915945) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3211569) (lf 15235113123) (lf 15235113123)) (node (lf 34638710399019) (lf 128657222615126) (lf 34638710399019) (lf 34638710399019)) (lf 14295916739)) (node (node (lf 1204243) (lf 62129856929895) (lf 1204243) (lf 1204243)) (node (lf 101716168335525) (lf 3440993) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 136904298930391)) (node (node (lf 118209782210711) (lf 15168323762) (lf 118209782210711) (lf 118209782210711)) (node (lf 3154468903) (lf 2031749) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 9298167940976811344028)) (node (node (lf 2214830101) (lf 3227907) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (lf 1679437) (lf 15772459235))) (node (node (node (lf 565253) (lf 59930564976683) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3359035) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 102762974726248130400632852)) (node (node (lf 12013756563) (lf 132507192058063) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 3178857) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 51133398212635)) (node (node (lf 88520954929301) (lf 8523833403) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 15704342535) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 69825364418639)) (node (node (lf 8117414157133615939732) (lf 3293453) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407855654) (lf 116560447045686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832738501) (lf 107598678076771388835266596))) (node (node (node (lf 9740061023700435124228) (lf 1071985919098699946) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 3227975) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472891) (lf 16644915306) (lf 139101174472891) (lf 139101174472891)) (lf 972894631594852500)) (node (node (lf 117110136283283) (lf 62129856946281) (lf 117110136283283) (lf 117110136283283)) (node (lf 129205167022243) (lf 3391859) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 999920078253867210)) (node (node (lf 7969822186296669536392) (lf 115457101795695841518534718) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 2064529) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564237449) (lf 9371954918371161129118)) (node (node (lf 12819095703) (lf 3277079) (lf 12819095703) (lf 12819095703)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448523) (lf 1062977070777794724))) (node (node (node (lf 9961593105864873607174) (lf 130307900350637) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875298467) (lf 3539285) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 118211661586583)) (node (node (lf 47832447000599) (lf 958547) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686315) (lf 3539327) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 139103322218715)) (node (node (lf 102814874558611) (lf 16980517089) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 16912678936) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 15101305049)) (node (node (lf 8265006124671490523280) (lf 3227941) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614297241) (lf 2064576) (lf 136901614297241) (lf 136901614297241)) (lf 16174948559) (lf 1071984270166769830)))) (node (node (node (node (lf 1335429) (lf 132506789388457) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3391797) (lf 55528088969251) (lf 55528088969251)) (node (lf 94905178124558541550665770) (lf 139652339056726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14430134419)) (node (node (lf 1812127763) (lf 62129856897071) (lf 1812127763) (lf 1812127763)) (node (lf 101716168335497) (lf 3375461) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117023) (lf 15101272277)) (node (node (lf 7896026205551489900678) (lf 8523800679) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449468967) (lf 139271) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 53332690034775)) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (lf 7315497035) (lf 15504007363))) (node (node (node (lf 1613957) (lf 131407546245323) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3178813) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844221082) (lf 126459138850916) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237843)) (node (node (lf 29138736029715) (lf 131407411994831) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831894059) (lf 3457387) (lf 58827831894059) (lf 58827831894059)) (lf 12953575609) (lf 104576584825608357357895706)) (node (node (lf 119307817394327) (lf 16980484317) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695688745) (lf 2064519) (lf 62125695688745) (lf 62125695688745)) (lf 14564253893) (lf 123710025195679)) (node (node (lf 2080595991) (lf 3244303) (lf 2080595991) (lf 2080595991)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (lf 1695823) (lf 128108474425509))) (node (node (node (lf 368669) (lf 62129722712109) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 3244363) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100906021037) (lf 16913399920) (lf 139100906021037) (lf 139100906021037)) (lf 48934106488855)) (node (node (lf 117110136348821) (lf 13577312605488510795824) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053944578930204834) (lf 3539315) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 999919527894007962)) (node (node (lf 32437673631771) (lf 140203773386943) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (lf 15638143113) (lf 53332690051161)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 31339772715033) (lf 16644522042) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 108203214755541699262988326))) (node (node (node (lf 1695879) (lf 132507057823949) (lf 1695879) (lf 1695879)) (node (lf 8486322021408760414342) (lf 3473751) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 972895731106496662)) (node (node (lf 84022336846697872777953286) (lf 974931) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686309) (lf 12080021509) (lf 11879686309) (lf 11879686309)) (lf 11953868503918561476612) (lf 121510733455517)) (node (node (lf 120407194820755) (lf 16712081601) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 12886278184) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 1859683)) (node (node (lf 2886000675) (lf 3375401) (lf 2886000675) (lf 2886000675)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 1728595) (lf 57731273498665)))) (node (node (node (node (lf 1597575) (lf 16712081641) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3522869) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559987) (lf 128657491050586) (lf 105016045559987) (lf 105016045559987)) (lf 1744981)) (node (node (lf 82814444134824463330082835) (lf 61030076833871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128105521160357) (lf 3506533) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 14564368537)) (node (node (lf 18143619751945) (lf 7986798647) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702695) (lf 12214919222) (lf 11879702695) (lf 11879702695)) (lf 13893165251) (lf 53332690001999)) (node (node (lf 12684861595) (lf 3547567) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 126455917625396) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 8634112179769926238370))) (node (node (node (lf 319495) (lf 131407411962059) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3309887) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 16913301604) (lf 1548349) (lf 1548349)) (lf 121510330785941)) (node (node (lf 46732801155093) (lf 140203773452495) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082665643) (lf 3285391) (lf 102816082665643) (lf 102816082665643)) (lf 12953559225) (lf 122610379350171)) (node (node (lf 101715631349909) (lf 2089087) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526761) (lf 1572881) (lf 97318524526761) (lf 97318524526761)) (lf 15638077639) (lf 140202699612375)) (node (node (lf 6375858207) (lf 3391763) (lf 6375858207) (lf 6375858207)) (node (lf 101717107859607) (lf 16644489270) (lf 101717107859607) (lf 101717107859607)) (lf 7449747535) (lf 130307766132933))) (node (node (node (lf 1417361) (lf 13429720636300764741676) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 3457359) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472885) (lf 17047715966) (lf 139101174472885) (lf 139101174472885)) (lf 103367511432038939215151126)) (node (node (lf 7822230220957683957892) (lf 132507192107217) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 53332555816989)) (node (node (lf 50031738740763) (lf 17114833121) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (lf 1044953874094915720) (lf 12986944728738600517664)) (node (node (lf 106113677910173) (lf 3277083) (lf 106113677910173) (lf 106113677910173)) (node (lf 101717107974313) (lf 14362869846) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 128108608643239))) (node (node (node (lf 927837191354318982) (lf 139104127590605) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26940786663461) (lf 3391835) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 53332287348821)) (node (node (lf 100615582834835) (lf 1007667) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218149) (lf 1572997) (lf 15906218149) (lf 15906218149)) (lf 15369543875) (lf 139103322218709)) (node (node (lf 981871590655615122) (lf 1144052860462039232) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 87650737709102135901454371) (lf 3162411) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184553) (lf 131955623329876) (lf 136902151184553) (lf 136902151184553)) (lf 5704933395) (lf 132506789404901)))) (node (node (node (node (lf 873787397950718084) (lf 9150666052579048063144) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3473719) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399648923) (lf 139652607492186) (lf 103916399648923) (lf 103916399648923)) (lf 48933972254741)) (node (node (lf 14161191059) (lf 110620845065368920025317422) (lf 14161191059) (lf 14161191059)) (node (lf 8560081976655523119240) (lf 3424615) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 16711884953)) (node (node (lf 84628054144109948558278664) (lf 16711884985) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12819226795) (lf 15033171975) (lf 12819226795) (lf 12819226795)) (lf 15503843527) (lf 69825498701855)) (node (node (lf 14832378013) (lf 3178765) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 16912908340) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 107598678076773038304280644))) (node (node (node (lf 1368199) (lf 1071986469458690250) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 3195205) (lf 25841275035683) (lf 25841275035683)) (node (lf 1423171020843745308) (lf 16644882534) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 119311307415701)) (node (node (lf 99516071190675) (lf 8855513644349823500462) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167038635) (lf 3441009) (lf 129205167038635) (lf 129205167038635)) (lf 12953460897) (lf 122610245066955)) (node (node (lf 119309428007061) (lf 14093884496544902529086) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 15704342545) (lf 106114751766697) (lf 106114751766697)) (lf 15637995657) (lf 140202699579599)) (node (node (lf 14966595743) (lf 3277077) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552530086) (lf 116560715481146) (lf 855785096552530086) (lf 855785096552530086)) (lf 6375989319) (lf 1062977070778040516))) (node (node (node (lf 918828892453732484) (lf 132507057873101) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 119311441748119)) (node (node (lf 30238247673875) (lf 8892402629997261095088) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315267629) (lf 3408255) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 53332555767837)) (node (node (lf 10404369013426501156891) (lf 17114800321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 15101321437)) (node (node (lf 123708011454617) (lf 3277089) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288719513) (lf 15436611686) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192783) (lf 131407143297191))) (node (node (node (lf 663569) (lf 8855504637150434525356) (lf 663569) (lf 663569)) (node (lf 89464347826477860678582308) (lf 3342685) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405495) (lf 14564384981)) (node (node (lf 118209782161559) (lf 111830139851395718072385586) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719403) (lf 15301910628) (lf 3288719403) (lf 3288719403)) (lf 14295867589) (lf 139103053717709)) (node (node (lf 1286173) (lf 3162371) (lf 1286173) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 131952670539816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 15235063971) (lf 3457325) (lf 15235063971) (lf 15235063971)) (node (lf 9150449853405433594024) (lf 119861129461846) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107586627) (lf 136905372803303))))) (node (node (node (node (node (lf 548899) (lf 15638257833) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3244337) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691)) (node (node (lf 1543675923) (lf 69826572574827) (lf 1543675923) (lf 1543675923)) (node (lf 92919941079177) (lf 3490145) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 16711885015)) (node (node (lf 6715326495144419672198) (lf 7852564565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243499) (lf 2064389) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 4093911069) (lf 3293443) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (lf 5436448843) (lf 15369789635))) (node (node (node (lf 1122437) (lf 109412288176133265261609034) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3391803) (lf 125906229436579) (lf 125906229436579)) (node (lf 102816351084699) (lf 16644833376) (lf 102816351084699) (lf 102816351084699)) (lf 102762974708232082422267924)) (node (node (lf 14161240211) (lf 132507192058031) (lf 14161240211) (lf 14161240211)) (node (lf 32438747504683) (lf 3359083) (lf 32438747504683) (lf 32438747504683)) (lf 9371806279240076607646) (lf 50033349713947)) (node (node (lf 84122774184073) (lf 8255266907) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 2031623) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 69825364418591)) (node (node (lf 1302559) (lf 3326221) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906480325) (lf 107598678076773038304034852))) (node (node (node (lf 11342651529) (lf 1941613) (lf 11342651529) (lf 11342651529)) (node (lf 56628540153895) (lf 3342663) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665325) (lf 16913350762) (lf 103916399665325) (lf 103916399665325)) (lf 990909030104334484)) (node (node (lf 99516339658901) (lf 62129856946257) (lf 99516339658901) (lf 99516339658901)) (node (lf 837765199746654370) (lf 3424627) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 999920078253867162)) (node (node (lf 7969822190145161576584) (lf 17114718431) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 17046683665) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15637979273) (lf 9371954918370892693662)) (node (node (lf 14966579351) (lf 3375385) (lf 14966579351) (lf 14966579351)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 1892455))) (node (node (node (lf 1302673) (lf 139104127639757) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 3359063) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 122609976533143)) (node (node (lf 47830836371475) (lf 958515) (lf 47830836371475) (lf 47830836371475)) (node (lf 11611234469) (lf 1089543) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 120407060603027) (lf 16980517057) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 139648178307096) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 15101305041)) (node (node (lf 1335331) (lf 3211559) (lf 1335331) (lf 1335331)) (node (lf 106115288703145) (lf 17047224446) (lf 106115288703145) (lf 106115288703145)) (lf 15101206733) (lf 1071983720075411622)))) (node (node (node (node (lf 1597573) (lf 16712016101) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3424565) (lf 55528894275619) (lf 55528894275619)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698569923)) (node (node (lf 3422740499) (lf 69826572574799) (lf 3422740499) (lf 3422740499)) (node (lf 97318121808009) (lf 3391845) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 136904298930389)) (node (node (lf 7896026205551422750854) (lf 8523800663) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449600047) (lf 1105937) (lf 7449600047) (lf 7449600047)) (lf 12027664488512300269574) (lf 53332690034767)) (node (node (lf 85837127663781805736280084) (lf 3449251) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 5436448837) (lf 15504007331))) (node (node (node (lf 1105927) (lf 131407546245291) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 3277117) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307530437)) (node (node (lf 46731190509587) (lf 131407411994799) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827831861283) (lf 3506539) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 104576584825607806998102042)) (node (node (lf 101715094462601) (lf 16980484285) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695672361) (lf 17046683655) (lf 62125695672361) (lf 62125695672361)) (lf 15637995717) (lf 123710025162959)) (node (node (lf 4228112411) (lf 3260687) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (lf 5436465227) (lf 130307497681093))) (node (node (node (lf 630813) (lf 59930565189677) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 3260747) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021021) (lf 139654083887216) (lf 139100906021021) (lf 139100906021021)) (lf 52232641470535)) (node (node (lf 6641530511650192507012) (lf 13577312605488242360368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053944579064422562) (lf 3252619) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 1810525)) (node (node (lf 50029859676187) (lf 140203706269886) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 102264782405656) (lf 3691421747) (lf 3691421747)) (lf 1044953874766020804) (lf 53332690051153)) (node (node (lf 53328528793625) (lf 3162395) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339638497305) (lf 16912957498) (lf 31339638497305) (lf 31339638497305)) (lf 14966972619) (lf 108203214782563847118569510))) (node (node (node (lf 1433759) (lf 132507057823917) (lf 1433759) (lf 1433759)) (node (lf 8486322024707362447494) (lf 3490135) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 999917878962077846)) (node (node (lf 84023517438318590189256710) (lf 974899) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025453) (lf 12080685108) (lf 12685025453) (lf 12685025453)) (lf 11953940561512599404548) (lf 139103053766861)) (node (node (lf 120409073901723) (lf 16711950529) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 6913040483)) (node (node (lf 3422871587) (lf 3424553) (lf 3422871587) (lf 3422871587)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 5839167571) (lf 62129454243881)))) (node (node (node (node (lf 1335443) (lf 136905372803241) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3359031) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559979) (lf 131956025983066) (lf 105016045559979) (lf 105016045559979)) (lf 48933972369477)) (node (node (lf 10134659219) (lf 61030076833839) (lf 10134659219) (lf 10134659219)) (node (lf 101716705222793) (lf 3539301) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866527) (lf 136903762026649)) (node (node (lf 31338296188949) (lf 7986667575) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 14430036163) (lf 69825498701911)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 128654940913716) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 1876069))) (node (node (node (lf 581639) (lf 131407411962027) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3350935) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 117112149942421)) (node (node (lf 46732801187861) (lf 140203773452463) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361732267) (lf 3309935) (lf 129204361732267) (lf 129204361732267)) (lf 12953559217) (lf 121510733439179)) (node (node (lf 119307817394325) (lf 69827243532351) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783085) (lf 1573009) (lf 106114751783085) (lf 106114751783085)) (lf 14027382921) (lf 122610245099679)) (node (node (lf 10805829787) (lf 3424531) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841239) (lf 16912924726) (lf 105015642841239) (lf 105015642841239)) (lf 5302214727) (lf 130307766132901))) (node (node (node (lf 1417373) (lf 13429734148748914294828) (lf 1417373) (lf 1417373)) (node (lf 100616656707747) (lf 3490127) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 103367511405016791359471638)) (node (node (lf 7822230220957885309060) (lf 16175194345) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315234859) (lf 3416479) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 51133398294605)) (node (node (lf 50031738707987) (lf 17114833089) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 119856968712216) (lf 3959873587) (lf 3959873587)) (lf 1044953874766020744) (lf 12986944728738600452128)) (node (node (lf 123705863954589) (lf 3440925) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107974297) (lf 14631305306) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 131407277777063))) (node (node (node (lf 139273) (lf 139104127590573) (lf 139273) (lf 139273)) (node (lf 31339370061863) (lf 3440987) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672799) (lf 48934106603545)) (node (node (lf 118207768879251) (lf 811091) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 15033171973) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 123709890928797)) (node (node (lf 981886983952629915) (lf 1144052859925168320) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93089501971846011145191444) (lf 125355600674856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 11208532131) (lf 3195179) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184537) (lf 16644735060) (lf 136902151184537) (lf 136902151184537)) (lf 6107619411) (lf 136904835916005)))) (node (node (node (node (lf 73733) (lf 1925227) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3506487) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399583387) (lf 125359358771296) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293)) (node (node (lf 10403111059) (lf 132507192090855) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 3457383) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 9150593986187843240088)) (node (node (lf 84628054252200188107210772) (lf 136904768684216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040452267) (lf 15033491552) (lf 16040452267) (lf 16040452267)) (lf 15503909063) (lf 69825364451415)) (node (node (lf 12684861589) (lf 3195149) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930775) (lf 139650057355316) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 107598678076773038304280612))) (node (node (node (lf 1630343) (lf 1071986469458690218) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 3342661) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187765) (lf 16913317990) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253)) (node (node (lf 117108257235091) (lf 9372026984762365821102) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816082649251) (lf 3457393) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 122610245066907)) (node (node (lf 6789122479188201341064) (lf 14093884496544902398014) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 2031633) (lf 132503030833321) (lf 132503030833321)) (lf 15638077637) (lf 140202699579551)) (node (node (lf 10671579287) (lf 3162391) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552530070) (lf 117660227125306) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449731143) (lf 1062977070778040484))) (node (node (node (lf 385055) (lf 132507057873069) (lf 385055) (lf 385055)) (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 122610110881991)) (node (node (lf 47830433718291) (lf 974965) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 3441023) (lf 4094009381) (lf 4094009381)) (lf 14161633475) (lf 12839352759550854397980)) (node (node (lf 87421711769747) (lf 16980582641) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 15101321433)) (node (node (lf 8264866511433774596240) (lf 3359011) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184567) (lf 15705047146) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 1071984270166999238))) (node (node (node (lf 1319057) (lf 9298240007368015970476) (lf 1319057) (lf 1319057)) (node (lf 89464347826474012186542088) (lf 3318163) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 136903762043093)) (node (node (lf 100615985488019) (lf 1859795) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719399) (lf 15435874309) (lf 3288719399) (lf 3288719399)) (lf 15369609413) (lf 139103053717661)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025196665124454420) (lf 16644374568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 11476983971) (lf 3522861) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405433495704) (lf 123159664394326) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6107586579) (lf 16175145191))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136905372803301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3309873) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 16644751446) (lf 34638576115755) (lf 34638576115755)) (lf 14698602707)) (node (node (lf 1812111379) (lf 69826572574823) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402149) (lf 3514795) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 14564384921)) (node (node (lf 7895918115861830975622) (lf 7852564533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468971) (lf 2064517) (lf 7449468971) (lf 7449468971)) (lf 56630151012419) (lf 9298167940976408625308)) (node (node (lf 4093878293) (lf 3326211) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 12886376500) (lf 99517816152213) (lf 99517816152213)) (lf 5167996997) (lf 15369789603))) (node (node (node (lf 1220741) (lf 109412288176133265261609002) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3440955) (lf 99517413531813) (lf 99517413531813)) (node (lf 7010609527555859234970) (lf 16913268832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 102762974726246480931749908)) (node (node (lf 7748434236364146507923) (lf 140203907735759) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32438613270563) (lf 3391851) (lf 32438613270563) (lf 32438613270563)) (lf 12953575613) (lf 104576584825608357357961290)) (node (node (lf 101715094462613) (lf 8255266875) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 2031751) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 2214846487) (lf 3162383) (lf 2214846487) (lf 2214846487)) (node (lf 93696104703966975552176150) (lf 119858981978166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906611405) (lf 130307766132963))) (node (node (node (lf 6198790635083801870468) (lf 62129722712165) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 3162443) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916399665309) (lf 139653681234026) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573102740)) (node (node (lf 117108525703317) (lf 13577312605488510992464) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053937981860438178) (lf 3473779) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 999920078253801626)) (node (node (lf 7969822190145161560200) (lf 17114718399) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497287824) (lf 92369177608216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15638143185) (lf 9371950412022486253726)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 108203214782563847118798918))) (node (node (node (lf 1302663) (lf 139104127639725) (lf 1302663) (lf 1302663)) (node (lf 6715398561535624495238) (lf 3408215) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564735) (lf 999917878962176198)) (node (node (lf 47832446984211) (lf 1007735) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992683) (lf 1089553) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 120409073885339) (lf 16980385985) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 100066832859176) (lf 12550856883) (lf 12550856883)) (lf 12175328519691929477186) (lf 15101272273)) (node (node (lf 2617548835) (lf 3227943) (lf 2617548835) (lf 2617548835)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 16174948557) (lf 1908841)))) (node (node (node (node (lf 1204359) (lf 136904835899561) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3473717) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178115550791936065562) (lf 125358956118106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698569875)) (node (node (lf 5570224147) (lf 69826572574767) (lf 5570224147) (lf 5570224147)) (node (lf 128104984289445) (lf 3424613) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 123709622493337)) (node (node (lf 1253401) (lf 8523800631) (lf 1253401) (lf 1253401)) (node (lf 91277957943850287122169894) (lf 11275395112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027736546106338197510) (lf 69825498701915)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 15772442819))) (node (node (node (lf 73735) (lf 130307900334251) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3309885) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 846779546229620890) (lf 131956697071716) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307530389)) (node (node (lf 46732801122323) (lf 140203773485263) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994520702001000833058) (lf 3309933) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575601) (lf 122610379350227)) (node (node (lf 119309428007063) (lf 16980353213) (lf 119309428007063) (lf 119309428007063)) (node (lf 11215841098488869093392) (lf 12215001142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13356277897) (lf 123710025162911)) (node (node (lf 6375596059) (lf 3293455) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091751) (lf 128655075131446) (lf 105015777091751) (lf 105015777091751)) (lf 5436465223) (lf 130307497681061))) (node (node (node (lf 630829) (lf 62129722662989) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 3293515) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557138605) (lf 2064632) (lf 106115557138605) (lf 106115557138605)) (lf 47834326425623)) (node (node (lf 7822122132367603810436) (lf 13577312604388730732592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1417261) (lf 3449251) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 32437539397651) (lf 17114833145) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959857203) (lf 12886147096) (lf 3959857203) (lf 3959857203)) (lf 972891882010476680) (lf 53332690051105)) (node (node (lf 53328528777241) (lf 3195163) (lf 53328528777241) (lf 53328528777241)) (node (lf 1405154423445192728) (lf 139650460008506) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16040714443) (lf 108203214782563297027211302))) (node (node (node (lf 1695903) (lf 139104396091597) (lf 1695903) (lf 1695903)) (node (lf 8486322024707295297670) (lf 3539287) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 999917328870719638)) (node (node (lf 84023517546408279781031942) (lf 1007715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906250925) (lf 12214902838) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 139103053766813)) (node (node (lf 120409073868947) (lf 1144052860462170336) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 117659019165736) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 6644097059) (lf 3457321) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280857) (lf 126458065109076) (lf 136901614280857) (lf 136901614280857)) (lf 6107603027) (lf 62129454227497)))) (node (node (node (node (lf 1597587) (lf 16175145129) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3408183) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559963) (lf 16644784218) (lf 105016045559963) (lf 105016045559963)) (lf 51132995625029)) (node (node (lf 10403094675) (lf 69826438291535) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 3359079) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 16711950553)) (node (node (lf 48930482233365) (lf 16712016089) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040468655) (lf 1572871) (lf 16040468655) (lf 16040468655)) (lf 15503777987) (lf 53332690001951)) (node (node (lf 10805813397) (lf 3178761) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 131953475846196) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 57731139264581))) (node (node (node (lf 1122439) (lf 131407411765419) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3547567) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 33539064504349) (lf 128658296356966) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237829)) (node (node (lf 83418980732527781374738436) (lf 9372026984762366017742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102815948431523) (lf 3375473) (lf 102815948431523) (lf 102815948431523)) (lf 12953559201) (lf 121510733439131)) (node (node (lf 101715094446217) (lf 69826438225983) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 15033171985) (lf 106114751783081) (lf 106114751783081)) (lf 15638143175) (lf 140202699612367)) (node (node (lf 10805829783) (lf 3522835) (lf 10805829783) (lf 10805829783)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (lf 6375989323) (lf 128108474179749))) (node (node (node (lf 1679517) (lf 132507057873125) (lf 1679517) (lf 1679517)) (node (lf 127004935774371) (lf 3539279) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 103367511432038939215052822)) (node (node (lf 1237015) (lf 16175177961) (lf 1237015) (lf 1237015)) (node (lf 3288703013) (lf 3359103) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 10404224882845128286226) (lf 17114800369) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 123155503644696) (lf 3691405347) (lf 3691405347)) (lf 1044953874766004360) (lf 12986944728738332016672)) (node (node (lf 106113677910169) (lf 3178785) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297269) (lf 15033958496) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 131407143526599))) (node (node (node (lf 270353) (lf 9298240007368016167116) (lf 270353) (lf 270353)) (node (lf 26940786663433) (lf 3490139) (lf 26940786663433) (lf 26940786663433)) (lf 11732412989545260630046) (lf 53332287348761)) (node (node (lf 100615985504407) (lf 811059) (lf 100615985504407) (lf 100615985504407)) (node (lf 8707709976289488486564) (lf 15033475168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 139103322218701)) (node (node (lf 981886983818403986) (lf 1144050660901912768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 126455112319016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 11476967587) (lf 3244331) (lf 11476967587) (lf 11476967587)) (node (lf 136901614182553) (lf 16913170516) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 15638257893)))) (node (node (node (node (lf 172037) (lf 61030211084387) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3522871) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911276715) (lf 126458870415456) (lf 105015911276715) (lf 105015911276715)) (lf 102762974726248130400632900)) (node (node (lf 12013723795) (lf 132507192090831) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123400) (lf 3506535) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 1794139)) (node (node (lf 84628054252196339615170568) (lf 8523833451) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819226791) (lf 15301927012) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 69825364451407)) (node (node (lf 14832345237) (lf 3244301) (lf 14832345237) (lf 14832345237)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 107598382910851810972958756))) (node (node (node (lf 1122313) (lf 1071986469458493610) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 3162439) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187757) (lf 139653412798566) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573217476)) (node (node (lf 99516339626131) (lf 9372026984762097385646) (lf 99516339626131) (lf 99516339626131)) (node (lf 129204361715875) (lf 3482023) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 122610245001371)) (node (node (lf 7969714099905612644488) (lf 14093884496544365527102) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 2031761) (lf 132504104607913) (lf 132504104607913)) (lf 14027366537) (lf 9371954918371161194702)) (node (node (lf 12819095707) (lf 3211543) (lf 12819095707) (lf 12819095707)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449862223) (lf 1044961022799544484))) (node (node (node (lf 647199) (lf 139104127639781) (lf 647199) (lf 647199)) (node (lf 100617059360931) (lf 3473749) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 122610110881943)) (node (node (lf 30238650343447) (lf 1007733) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315365933) (lf 3473791) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 123709890978005)) (node (node (lf 102815008792731) (lf 16980582625) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 131951596797976) (lf 12282405043) (lf 12282405043)) (lf 58829979639883) (lf 15101321425)) (node (node (lf 8265006124671624773776) (lf 3522851) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107875993) (lf 16107700336) (lf 101717107875993) (lf 101717107875993)) (lf 14027448525) (lf 1071984270166999206))) (node (node (node (lf 1450129) (lf 9298240007367613317292) (lf 1450129) (lf 1450129)) (node (lf 89464347826477860678565896) (lf 3375457) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 119311441764505)) (node (node (lf 118208171532435) (lf 1859763) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228259887) (lf 15436128358) (lf 4228259887) (lf 4228259887)) (lf 15369674949) (lf 9298167940976811344076)) (node (node (lf 1946378261) (lf 3195139) (lf 1946378261) (lf 1946378261)) (node (lf 93091568025198314593222676) (lf 16912810024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1053955576194228418) (lf 106993846205060452603936802)) (node (node (lf 12013854883) (lf 3522863) (lf 12013854883) (lf 12013854883)) (node (lf 9150449853405299277976) (lf 125358687682646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14430150867) (lf 132506789404841))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35f63dd892b0c7d35ee406891c9af333743284a69959e29a26bbcc850ca1299656c8a649aeb0fbc48e4afd952e2a2a57ccafd1aa62be26b9c06308ee28c64d68ab3146135c63c189028b6716c42d94d6f866e12f26b6c361087a0e424d8c67b0cd126260318989136135ae6ae89389ad317d438586a89acf23fc41e4d6582de1b2a4c6ca0d081a26345134d639216225c49c4d6187ae2472673cce71601357e0b7843093e321ac02d4993932627c24f6cacf13d935766748a8a9ab7071c6acc31f0941355e1f08d55903224726a9c0230042279a6a8c4ff0f7534e64378d389a9f121c6804d4d910e1e963b687c68f3f1e7c47087a49a5b11ec6964d4b84ba1f7a6a4c367092210aa6a3c715121a24f26a2c51d0fb9350e49c8d4199d229fa69fc021003e007409083751416271a69ec31f00e5327664e8ad69a7714143e345b38b6624e2515ca2b0871282e56a8a0a951b2b545464d3990e2016a4e5ca87139534de44887ce939b13ec31f462995a22732310c62111c618a24d4c06302b226a44e7cad3139d34d61b38443085534ce348891c9a6315ec3644d2f889210aa696c367077934ae1c787c09a53008c00f8d249a4f140402d4d258bda18924f7c35f07ae0ef24c7c98f13dd348e39885790d95348627a863e9a3f21d402d4d1d8a2a19aa68dc99515ae24e268cc7810fea1f7268bcce91411345633e891c9a27332433e85d10cd5335e011801f19ad344628e866c9a1f1fd448e4d0d8a3a19aa685c5ff0cd534261f98d07903233ba4c5c98b1531341640c8cec9a071c243344d0186be0f441de4cff8e6a19ba67ec57b0d9533ee28b8c7699f30dec509c993142533de22a805a94c30d7c1e983be932326445304cf58c4a2a465488abf14bd33ce1bd8cf194c22a1c5084a5b95aa296a677c685123933b61f6891c99d732ac5074ce995b22b5a4f3c76d0f410dfe56689e686eb0dd4472837e944726545114ce795e233964b08b0499c7147466a4ce18a0a335266fc50b0ca216fc3e34cdd94d22b3c56e4cdb8a3a1f8266cc9ab14872b345214cd78bde189266ac5ff0cf619aa669c35f07ae0efa668c51d10021a143f088fd0cd52a5e56c8a96999f1db43ce4ccd81861902665c44f00b533262ff867d0cd1331e17d82ae998b130c2c3856309da330e5238ad1147133063df87bd0b4a21b402d4cb98ba632e265fc2c3108532f63b78847104d32ee12b88030fc12a9656c8aa499730c8c0394cb78b360ba402d4cb584720812659c59b0d91326e480841b0d89325e159842c992b1e344814c918f0e240a645c0e901ce31aa63ecb5701662e3a54ecabf153931ae124824b167331ac0034af795ee3084613891f192d2c76054862295ef326c6138c7d19160b0416182bb16722c7457b8921192a30342bd85790ae6324400d807300b605bc1b786ef195d32c6054837a995f10ac0e386c4995b05bc3624cab931e2a4264cc0e30749324e12283a2990b32745324c7d95ee2c7464582c318fa324464c4c7d99160b0415d8b39163a2bdc6498c7d185224846138c0d02da05bc0b38073190a31ec02d883b0dda17543614ca98ce2199c62b4c9399160aec1618c931931329e20f890299272ce458e8af70d92309c64986ef00b5328e3c4890293032604057897f000d32764ca8a589903001c10a8c8099271bb43648c918c1e183400d4c8b96722bdc6458c9311fa23fc2178c9d192230a44908c27181a113422586c919431bb402d4c91993a322c64988ff085e10c459c8b1d15ee12546488ca7107d32766458c9311fe10bc2188b39163a2bdc64a8c29092a124c039856d1941324e6458b39163a2bdc6498c29194632444218ca9085e10b41b6836f193a006a654cb1d1672324c6148ca3192220f457b8ca69947324c6148c8b16722c7457b8495085a10c41b6836f0036328c4208ca7984e32962268c7a99472ce457b85711943309c226844b00b5324e6458b39163a2bdc4908c27181a324c2bd8c95085e0db41b7801a992b309c2268c949927210463d844d0dde10bc48086c899172ce458e8af71916064c64c816d02de321464f8c91185232546138c7b1925327e41e884305ea166c02d4c8b991605bc64c4c9b985231f663e8c269917309457b8b1d19360db400d8c9f16722bdc0b38c8b190d326e57b8b1d190a2ce421481bf193620f4421859b193a006c64f81670af2016c03982f3063e081264fcc0d124230a44a78c26993b2ce458e857b0aee30340398921092630a264dc1bf16722c7457b832300e622bc2e78c29192624846138c0d02ce31ea64ccc0d184e248464bcc7d1851325659c8af71242309c606844b0ae6016a649cb39163a2bdc420883f0f1e1e4400d816f02d230344908c29192322c44578072991f26a4646c051133b26044ce4c8b98f6309a644c8830f9125ee4bd8006990f1e3c2bd8840990b1e3c3c8801a9907001c640c05112f62b444cd4c7f95a225ea50acad9142931f64a78c2498f7219c432805a98f30d8421e842a98ef23fc6304c75921e11b449d4c738a3a199a638c9110f8d31be2898c6d8aea1382635c06312fe2b4c4d44c699352018a633c4d509a220ea632c2570fc1318e07d866a98c309743f04c5f843a0e5262ec0c90c85316e11587be98b330c461d87e91891315e5fa8c070ce6309262ac027012e06440b8806500b5) (q (ReplayFast.packedGroup 6 0x1b22506cacf14192a9e56a8aa69e3313cc2704f1789fa1f0a78ac8611076165c3dd4f13838210aa788c0ab0239216e42d885d00b53c3e15d8428934f269c0314f0d85d20b1a785c30d06160e8a784c4751e0f1c6c49e418983120de2782c1f70851268e0288a7d13453c0e38e8f018bea194277fc8f50f353bf611c80d7074d25fe4bf8006933b0cbc028899d1405359e6b384289df714746c24ef9858210a251dcad314753bde04b819101a53bd60fb82349de7011409e4ef183fe07f42144eef8a0a1f7256bcad711913bb6022869b02893bae66e8df69dd30b942144ee7922609243bc87c8946317943b444799112222c0318a3108f13b9610382a09dc7224449c4ee1858610a276fc70912713b7627987ba9db708ac6b64e6186de398276cc5150ccd3b5e30389029da714147694ed5836a063c0ee4ed38bb2153a768cec117e93b3e47a87c89d9b15dc2704ecb8bea2fa2764c4fd0f753b1e21884290326327a4f8c85f107921e643689f090ef21dc02c88789c4302947104a3f95a228fa762c79d0f3e1dc42754ec38eda242c44387c89d8325845fb4ebf84ba0eea75ecde91bdd3aee1aa846d08193ae663a8ba09d6f3adc487891518153ade5d2890d176d3ad661f890d18013ace13183c29d63015c02a887a9d5f1e04756c51b0fc1127e0e181c71991127624f806d093938ce7198c749bbb1e346ee4e7391e623dc739893a8df31bf437d805a8def1bdc37c805a85270a4c14885568e271c4c3ab85af0ca13aae25984a707753aa602b805908b93a9e1f180fb1d52051429d8ea69d53065c0ef81bb037236443344ea78cd619b448083bd077e25246ad4ea5838e1282751c6731be93a861ca8391033a033a74fc48501ee0ef2561cac311f53a7610f87bc9a7b00ec69e4e9b804e00ac3214e99900e1f0a74bc34f069a2e7a74ac909120e2fb2749c5ff0cfa1902748cb2700e53a3e0e1866e9cb3005c00c8e589d1b1b1436384dd0afd37f63b6876f186d372648a8dc91bfa37da4c5c8fb13161f1a4d3cad1134d3a2e268857e95fb1f1c57e879a9d1323ec6fe86509d0f009c01586449d0b018c07589ad1566270a741c34f06ed2a4630f8a910f4139764888e5c9d03396c3284e7f869a326273ec7e90f3539ee1c687be94bb2b3c52e4e7986ce240a547cacf151d272656789c89ce739cc56f4e7790721b2a71dc67b1c75287e51b8a1e9ceb1e0c3dd4e73953a1f1a6ecc017013a3762738c91f127539be41c84309cdb028c0b84e6b90be38da734c7811cc9399e00b8523020a19ba732c35f1205398e1f884bc9cc302742154e5f84260dea72ec6510f8e396e54e8a6a9cb30dc44814e578fd2242c6a68e071279395670389389ca7200448e4e518fea1f7a727c5050ca12af655f8abc9c9b0d844814e4b86ca240a724c5ff0ccd391e3c0822b0ff21efa722c8471c81390e00a80190c2139063b7879c9c7f1fe43dd49ab9356018a71ecd410ea52a165438a849c7717fc6394e39802e05bc6ec4e37920215ec64384250d9538d620c884098ff001c63f89d69c67231c56bcad715b22ada718c8bf107538be1b0842a9c5b24741ee89749c570f8c0a24e2991061dd43e34e2782921aa2711c0a91c45389606183969a1703ec68543fb87f603241fe4e2389c6190a710cdff1205387e4838213199d3876271854e9c3720d42184def923e37ba70cc8811271385e422879a9c2b2a5c52c4cd999b2018a709c51d10021a142aa4e1181660dea707c2450f91383612288fb0f92262e4c58ac29c170e8c704cadd14332b3c50c4e0795ba2a6e5678a9a9c0b1e2441d4e0383061d4a700ca6d150e28726ffc015002e1e4a6feca6715aa2b0a6fdc4db09aa15426bbcd771bc537e610989e69bef24546fb4dbb921236ea6fbc0e30ca537c66f883789beb17b430f4df383f6240a6f8ca65141137be44289389bdb183c0b84deb8dd21b0a6b5c76f108e22146b5879c9bd335743ce4de787c20efa6f2c4331261376e6ed8b429bc717b43114de1839a1d5a6efc2630fc9377613187e09bb72cfc4b08b349bb315fc3654dd78f26240a6eac8910f8d374e1eb835f0721374644887c89b9f17dc4bd4dcd908a24c26e5c5f10be6320a6e4c92706aa23ea6e3c4330721371628285509b8724b4214497f95a625fa647cc8f00c5162e41488270b16158a6e0c0b106f134960598d249b7f08e43e44dbd900a1f724cdc99b00a136ee2f68cf58166188a4beccf50f3525ee4be897a9a47181c6914db985520ab435486a702a205542b0855b190533ae47488dd042636e4675879c9b7323b446e80b304260f341bd4a4795a2291a230c4d10b2e140a22fc46100aa117a1d9c1f507660e526dbc6010d8936d604f81049b670f6412e829e99ef115c67b4db18b4216743dd4daf84c21f826d6c8a504c21f7a6d5c3d9077536a6460851d18b1369e3f6851d1875363e2928d8e9b4b168c2814da38f021efa6d0c70f182d367e30386cb0d8619bc04e86ef02e132863778ca083b70fc40ed81449b3b114c1c94d9b8a361f72685c67f1a15366627987be9b2f08746cac2530539364e12a83be9b2324041de4d8f91461f726c6c263077d362e38587529b1313fc3234d8788da351a6c2c7890fb926565458887132a2b5c4a14d83925a1ef26c0c69b123935fe344891c95f31f9c406880115f1) (ReplayFast.packedGroup 6 0x187a7bfc98314952fa65f58be90e162f9a7bec5ef0d9e1d443a985b31342276c0e8817d03061aa43118a5d14e93dee7a38f79924624845df4f7792463d1a7bacf751eee303438e8bfc9eef1c3c38a8bfa9eeb30a4605870b18353dce1aa83a29ee30ad441f4f6f8b8e17442aa4f6d9ea2136c3354f6b96d61fbc5ef4ec785863b1a7b4cb01184a2c9459e8c4916c21d4c3a881cf039a3d9e2ee85db191d3d96065845107253d8e07186569ec306ec0ee4f5f8a021f027aec31d064208127adc2610fc93d665d98bcb1e7631427abc0710b9a3d564218abf05893d4e2e885cd09c13d4601e80390cd53d3e40d8ce30f161e3401c4f4d838a042a7a5c5d1019937463ba890b1ba13d1e7a38bb89e9311b45d04f479e762e827a2cf3b176237bc5d74f43910620927a0c1c102e13cfe3c6878b1d4d3cf63b7879a9e77243c236893c9e6b175445f8f1580da1d12784c7910e830d8c481473f8e8201bc39f4ea780d6019c3a24e6791aa235c41d4da58c061e3c4814d4d838a041a69bc8f111e6194c70083a69a6b13ec2a74d3389e2153a5aac1c502192cae3c587dc964f1fbc6184b2186c6240c0fd8390963f0e4c1cc836304612c663f38d32962705c43644179818e19040d1860502f12c46300878309f215ec322883b157e1b244308c54961f2d540718ba6961b190c0cf863e95ff0d94302890295f704041de4aef86860bbc171883c95a7134427a8ad2959b00541b28acc95db1f7c29b87e495d33094603867716c12b9e1b8803900760f02572c6c915a62b6602b817095ab00f401d87e48c9f193c1d34ad390762afc43f4ab383ee2aca568c7e916ed2b3e30086430c82168c35886eb157e016a566c0c315970e541c982f104612b263488e52958f084c1bb4ac58d2624742ff80fb1d4e33540a1852f0c852b0e2bd84e095831a446bd4abf90760ba44214ab385ca08ba544c6091ccd2a1e3f48d4c94fb242c69b401b95e6006a53bcaef150d29ce5838a7c94e32c0c53b4a6d95da29ca52bcaff14e128d657d8a6c80ff2ba452b407388f634d201bcae7146900960128036805b2b94016402980523692023c31100fd010e0128046805f01d4017404180ea010a017c02f0081010e01780428027004c0394011802201ca007c00f00e5006e58c801a950f2c4c00d4a7d9656006a53bcb27003529ce588801a94e32c8400d4a6d963e006a52bcb0f003528d6586801a80d301a400d406780ce006a01ec03d003500ee01d801a806f00dc00d402d805a006a035c06b003500e601c801a80a328d40284007946a001a031ca7d00c5261653e8984949f29f452749a1956626824c3cab3130d29365598a4c93072b344c149e3959a278a4e0cacd1381266656689988eff2b4c3bf4a4995a629224facad313e926e656989b893e72b444f949bd95a226f24efcacf13bd26b656789ac94ab2b54561409395aa024a529cad514e5289656a8a2493bb2b644ee49af95b226ba51bcad914e10c3e51b830e85c328dc17041f3946e07ca4d2ca37134928a651b8a28936b2a1c4da49ff950e29da4feca8714d926de55f89b693672afc4d948fb959623ea4fdcac911f5277e56288fa93bb2b0447d49d5958e23ea3bfca890efd170652b85c0936f294c2e049b594aa1702187c9ff061d0b864fe82e0936727ec17041f393be07ca4d7c9dd03e506364ea818c812726cc04949ad936a024a4d2c9b70125018e4d78062934326b40314051934a01424cfc99f00a1261e4d08050800f261c0034985930a001a4c1c983000d32fe3c88cbe9b73249c6dc4d6b923e35aa23cc88708f12a464828a9095fb1db457e4cdf9222337a645c031191531ae0198c6a9ce723b47394e21814638826ecc60f1bb1399e0098e669c73183c71c4ef5921e3c22776c7831e2935364858d4c87670da41d94d879246361a69bc7751a6d3b0e3f48ec29d5f1fdc7574eb386d23aca76dc3f71dd93a7e1ed8e9e9a5f0d846974e1f8fd6387a6d6c78d1b5936be3c68dae81db00c4076433180f20cc20e8c07703a102de00f80b698eb248c63a432f80f20cba10bc021042d0866010821881df00c407740eb806203aa127c033049d0936019824c84a300cc128450d806a1432288c0350a21143e01a850e89db008c2764cc580463312275c02309d532ee3c68cba808300740204043803a010a6dac80d19dd36961728ef48bd30fa46b6407f80fe3cd2293c3e51db500ae0158da4869300e46da40cd807a149a040c0810bd1009e01380cc81a3009c06840cf804e033a069c02701a50d0e03f8342868301fc1a0434780fe0d1a0f0c07f069101f603e81e0808f00dc02341e380fa078a663c2d1198d077603e81dc997300f465c410580720412083c039020d042e01c810a821300e4084426d807609b2133c03b04cd043601c810c81ab009c06a434580fe0d1211bc029046d077e03e81de84d700ec135426f807609ba134c03b04d1140e0158502846b00a411a4231805208c2119c029046508be014822e9dab01f476a4ef7804e3bda745c5971d15118601584609e73203c48e4f37843a089c1634f3585c60d12799c3671d7d3cc60d087071e5f01642324f2d808a0512795c5790d853ca62bc88409e4f177c2a74f258a4a1f92791c5790f1222ac41d4f218af2175a78fc6070ccd2aae55f8aaa9e3b01140a34f1b9062))) (q (q (ReplayFast.packedGroup 6 0x40f45fa8923127a119c2009041167a248c49c8881127a11bc2388467073610046278b03167e2c945b08be107b625946248def111a221c62189a71876275c3c4909d14ba29a48358e85213e408c603509f8c0e03ec1de83c11d660dac1328ae7208a148c67f509d869e289c541875303a205ec21b817d18f6103c84dc2a3107942663388c5716c2425e3038feaa0832f848208b60a07b1c5460386070e1240f45b04fb1911e3ec284ac47108de31a2849c3551f8542463039046949b13343a9875103a216b44eb8a4d0efa25ea679c5ff01f60f041de836906d633cc5734a4d8c3e1d4c3a8858d1499364607d8d91208d423e2ff86429617159452880511616001a846c1ab01160562845c76d0fd61e82844c7350e62120c7485087802229c2788cbb31e222d82842d0770819023e32b8651011e03aa841c0850bf2194a840c891187541fe107837c9e231c2438a8fed180d34fe33e869516a51d3e237846d08e20d3c38c87150e9e26846348d3f13a6270c64682d5081e056482b8f10a0fb13fc3e1507b89fe18fa641c209190541e627c863e84a3094413d5077869e40c41bc8987010e274c0ac507583a21c4a839c0af06f941c605a837ca0df181c3448feaa0db082482d506b8be602bc3114d79953a2752391c7231af2358a820c3db208116ce27287190b6513964d384e518d141a63c487e4a0cf2e544428b9689cb266c272897ea0cb0b5420750638ee61dc44bf50618e2a408a82fcc23110a308282ed00519ea416e2f885f312fd41663428668835f06bc0e7874f02b217cc4105057811603ba82ac7830f79414e0fe82c49d0b11c47424d03942e2b6c1d2893d01ae340a828c9230ce6351c7c18adaa09f02d4057899b133e25ec4cc823f209b00bc13e504b8bda302a824c9dd15161e72823c0fb1a194116303904304c619bc398901c9a1b1a1c686504384c6149480e50419606184c3388c570c0e03ec1de866b06d20dac28a8ae691370a9c207430b8c4a27743b787730eda1e5c128889b065a09ea180c301061609ea7c8c9a718d2266c80284e90c4113962f884e50c3d0c1e1a78b25167a0c1c5048a1514460e94785808b08190c1e1a7901f06f202bc5928b3d1e160c1c50b4f0b874a3c2c7c880ec860f28942068307081540fe303903d81f640ee34386688b6716cc3a84cd98996336281ccaf31a7231ec81a5037910e2f6a81acbdd110a2f7a819c76f180540c621a820f1d0540be40687c2a05b1a142ab502b9192231c1958f66a05317c43bd89dea04f31ec812c791057220f2811c5ed0ca52d1e0718b46a04317b44ef501f869e10dc05a8378a03b004c007803aa037273c4fa82b1081e021c0ac50198f06218c3e05017909e1774463501583a21d5253dc85f1d1526a6109879e8dbb014453d86dc860f0c1c4d450138b9a3a2a808c6010dd2403e3488640a01b0bc4117500b910a31d2804ca5d09c618927c1c2131f05401e36785ef069e19e41948cf50412083c52c8a5b146e277454086a90d4e1d440a88155099a161464150058db61b64646500386f6186647a86190f4140064438c749fff08241078dca9ffb14145434cf186f633c43104cf38cd619a4291851f0e8601b413444058d9e17bc1a783cd016633d452c8a63146e284c354840506f120861e68329816633cc67a42e1899a2b6c5298ae31b721df42ad855f104225fc4bd899b18d210d4107832905c13fee266876f0ee625fc00389d914a207443aa85850b5a15927fcc5f10be625ea7fbcc7f03a13fd65ec87f517b533d633c8cf49fe717f44c14ff18426388a7f7c8131899388e5468a0b0f42388c1bd4fed8bfe19fc7f5c0fb0cd13fa63bd8fe78bf629527f2c243047e2ce27f1c5051a153f8671d8ce31a8a17540e287429fbf1efc3dd8fdd85e608ba7edc7f718753f6607d83bc9faf28fc51c4fd5848a37427e9c033069e3f3c11f827313063a0c21b899e9fa3277c35386a91f821ddc2c285ad02a21594523899a9f9f007c010837a9f2719cc2f68add15c229745348f9313bd3f36624888518853f2e312837b09c6081c6d14fc999ba24e27e3c6cf0c453f1679d846d078e09147048f729f8711b41d24fc18eea22447dfca551f7b2b6c49c4fbb9bee2ec27dcc0c70c8d3ede30184f909c13ed63c087ba8fe721a43f98fb38f0235427d8c32b11993ebe238846f191d3eb647f83bc93770d3c2fa8a5515b624f44fd89ff13fa27745048a7f1d1226ec3294fab82aa320a7d2c7730ee21db42fa8add15b629a452986510d521a9c67381551f1126ee0d88fa3006a11bc49c85bd1342269c4dd89db1f561aa43a981511f493eae1a786d30da2266c21a837d1d0602141e680b69f532ed47d3c3dd15913e9620281d1079a3a0a66cc03508de24e42de8cd90a1d3e8e03d80770ead3e6e52986a91f361a9a7c9ca850ca23e4c3a84fa189da3e7e0038a3c9f27132c2d786230c3e02bc2c68f929f3b0d3c52a4f9b8ca2194c7ca81ab14aa055c1a8898313a13e660d3808b02fa055a7cbcbf9121a2f9a7cac76d0ee63e2260dc9231252306a7c9c4ed147228fc4bd87790a1d3a162378e849f2327044d54f8f9e763e3652a8ada9f17261c4ed4a4d83a2159452689da9f1300d42da8f878a1e3e160038a449f070d3c52d8a0b14aa0dec74187710ee602d4057843512f6266c7c0c6d909d2) (ReplayFast.packedGroup 6 0x1ba484f8cf312060dac1b48ab515a909e620089231eb224e45f089651892221c61d8def18861e2459f8b0316fa220408789f519e6305c13c85ff12060dac1b48a2315a909e61e6810f18922cf41a78c0715d217d46c88279060e40c26c8c34f060e06ba13ccc070bea043c5748923127a2c9459e89391892223484a8887160211bc2388c8d0da23da45418a6904f2277a679c7890c021ba448186c306d60da42bd8ad493eb1e24567873f0bfe240c1b5836913ea2b52567c7890c021ba4481836b06d22b542bd8843157e1b24162882104ca2bb45674cf18382029a66cc8210d912ad67ab857b0e8a289e0e086c89447148c33783b70fc927d67ab85230e86071466a49d79ece40524e5c67f19e5271e109876d1c4526ce0e889a113b526c67a083690d92240c3c88e8a931f3d9c64681d10da21d524c6c25f077520860c88097004d1d6600089230e121c545be8c4f180e02c449d8be112ca31244438e3b18750dfe0c88644831b1c3c60b86010e2a301c3848f1116c20f1c33f80651416340a08ec245187502c6384870f182e1ba46db81490c021c546038b3d164a1c6438d892308da24dc84a8f1117662f8408783cd12ca3124410811d016219c4334837f0c8104761a78435065a40c45078a09157a288c83288c8816320841e686e90c022cf45928b3f16062c043ac8a0f14222af44e5818d0162073c08e80d713610636646902b0b060632461ccf7126120866d3867b1c911d661e6834f08021d3e33d80648e97231c46682db065d0dfe0808191004d019630086e91d0e18fc3208db70d8602a40c8809702e213442cb837900de0194219857f18f624c20c4c34f03110c2e7f68bd2831b33dc6e640018002309203ac7f71a8900060008da116fa01d45fa8923127a101460b407597ea01d4090c6cf182d01d6491893d08de11c423389391e760d3c6278c17164a2cf45d98b6117c225941ed8c491bde223444390951876292403a8d9118ad01d62f78f7d15062a0452e89df14a6187c35384c50b0e1592000c075031a2df4090800117e9094642f893080030f34491893d08de11c449c8f3b0d3e0d3c33c86db0166313c5808b25167a2f844b28c491bde22344438c4318d226ac0318c3b139e40141bf8ab50f1210d4107832d2062283c5048a11131e288c4c8830b081e26cc0ac88c300020942185cb251602220415182a7107a416c42f830b186104860908bf4831310dc0c445b383a23d9c3ab4121924624e4440893d08de11c42338f3b0d3e0d3c20086db189e2c045928b3d17662d845f0904112ca31246f7888d110e310c6348c3b0f12273c8028121086a083c60385ed060e0df405781591d0a194c5338a2514aa103c83182a30b650c1e4918939110e24f42388a0914ca277413cccd90ca106365be818d17ea2cf41e687150e321c6c38486cd0d3e248c1a78c4f16022c9460386070d8a052413c893b17c22594624888f18d2401421a898d206109e65928b010db21b6c1e6874b0e9a1c644918937212a2f848028965086a40c46248a0f141228441968abd1446272c3a788ca831b2fd434f903d167a1c5438c871b1246313c5808b25176611b41e38c75060e10d45f0900512ca31a44478c4882432cfc581840108ce427c1ed8be080eb248c200818d1eb22df43ac8bf5079a1c6438d834f0cf202cc03a8c4f16022c945d9846d18ea2f844b28c49111e048413c8c688eb32fd459e87150e321c6c384869f12460d3c6278b01164a2ecc603846d078e31d41838607086e10d45f089651892221c4478c3b134e3d9c4eb81d10eb219c463947598eb22a0c52e8a1920d63c2a0c6c69f213a06345be8bf5079a248c49e846f08e224e41a78679016601d46278b01164a2f844b28c49111a42544e789c7086a083c8188821141217cc82d8a23054e103c0258158938f2c9458083cd0cf202cc03a810f1ed22a0c52e8a0d20ba226e104837a831b06345be477f90be1f020c6c18d17e906be1a784371b8106361e687190e36248c1a78679016601d40c6893b189e2c045928be112ca3124447812114ba28348359031203e0dec10484e48243248c38483cd0cf202cc03a8b0116062cfc5928a270e2a301c303871b0e3231a444d8881069e221c4428c3b18861e24090817b086e31ec84d840a824330ec6218789164a0f3433c80b300ea31a44e78a83144e2c0434f834f1ece1d64090837b035e2844208899105463e442d9c83d10be30c2090c9f5139e0d3c10982090562416c82e841114b205644ee80030efd01d603d807700ea1d6409089c91505063605983cd0e320d3c6278b01164a2f8484a89651892063413cca5d141a33d4836837a831b1c6438d846f164a26ac4e080b30cf20f3438a839b04f210dc0e7901f031a284482b89cb023909e649187090e361c642378b0116062cfc59290950e2a301c3038a2711362aec5418937016619e41e6834f080216cc4e38a9904f1226e1a782cf086a083c65088210d8a416c0a4889a84f3181c5928b01016619e41e68c8d1ece428406b8103023e428c6cf90a5119a40ac13c859119e1429659f8b030fce2c9c3f68c3b0f021f746ee87e10642173c80e50a38a0a369c28e88cd187609dc3e650a1964a2c04334866f0a5614dc6d3902b202e21144248c311cea310a2d9c923069e296c505906b20620dec10485b2a13b)) (q (ReplayFast.packedGroup 6 0x305c5928b0115c22a1456d8a5312460d3c2fa8a550ed6074433880030cb20f1c5d985b3060e1b34354823b0d4d19664918adb14a6305c2fa800316c20744338834f14aa2cf45928b0115ba283481887130c0a180c2d98a71176607942ae40038da6000a2d9c6050c0629c40f28c170bea1f145808adb14a62b74534840107b6230c2d986cd01ae1aa4353865902aa13347c4455d8bea2b845428adb14a62b7450c8adf124611b41d183a50482192c07380e91ece157436886a713ae133463f455d991a266c634897b111a15744db48c38c0a180c5388901167e2c0c1ed8e9f04c63aac1dd89310962120c0bc801118f63abc44dcc430ede30c2389c92315b60d3c52a876b16c22c945808ae1150a294c56e8a0d11861b3435486a702a208ee0aa81531ff630c43fb84ff1af907464918adb069e17d452a876b0f8a2d8459e8b3f16062c0456e8a690ca6194406b84cb03a20f141e38bb30b6608ec183c693060d08ee5708a8515b6294c3668003047516ce48086050c0616cc1df423b8d9a1be4167811883a32b7453485f50ca2194c5708a85141a40c451181190da2323402fc9d91482143c5708a8515ba29a402f907482331d4c3a881a703a217747c54061982e2cf45808b7d15c22a1456d8a5315ba2a6c50689ed151e248c1a7810f079a06bc8188be112ca31240308c3b0fda221c11d85ff0e2619c453c86cd0dfa24ac44d837b0156046408b827d04fe1d547e885dd0bf63f4a44dc5ff040e084c61884ff0c861f04013876b012a33843e34713869e248c56e8a0d079a06bc8188c49110e08ec2ff87ed021e2cf45808ae1150a2b6c5298a9b151e19ec53c86cd1ed21d441218ecf1fa108ee62487ed021e2cf45928b0115be2af456e8a6915b6301c57485f50ca6295406e80e10ef21ddc44d897b0656266c2ee88cc80c331245be8add079a2cfc0878043182e2864491834f0f8a1c4c0308ce304762ad606b8fc3176508ee5818ce30a3a38ec33d81c502021d0c2e385d51ede34cc3fb8a711e9e377a030cc4915ba28341e69031035e043c5928b0114d227b456d834f180e2ba42fa865314aa194406e80e10996226c030832b1f0e082411d827a913731241e6810f167a2c945808ae1150a2b745068f691ece1b443ab899b0222226c4bd47138f8a0f340878c17164a2c043098ae1150a2b745348a0d15b6248c1a787e7164e1e0427f8fe10f76368c6038ae910be081c2fa8c4313760dec32986511fd21df405581110e263e1a4c7c5d10e851d66627860100022b74506834f0dd22df44c78b610eb22ecc1e388c28eb300045be8be112ca31244c78b610dd2180456e8a8f08021d6461d87ed0d2629e631f907b09c637e461848c38d26190483d80a91cbe30c23acc8c312ee2cfc30086e91d0e1a4c53c86410c7e0c1c3618759017a13c43c6806b1d1529e674386930c820c1c05e8f3e8dbb164c36e4a2395c22a1456e8a0d069e10dc0c48e0306f1263e0008b7d15c22a1456f8abd15ba28645068a8f15b6248c1a783cd17c2259455a898f176611b47e283a5187626c606b8ce2931f31245be83cd0c021ba4743869f144a0d3c4c78c3b0fda221c4d8498f98922df41e6810f0c021ba4743869f144a0d3c200898f14f226c651186711361288e62483cd206206bc0878b3d164a2cfc580861312460d3c6c88a2294f3312459f86010dd23a1c4428a790eb2310a55ac0010c261a7c5be83cd17c2259456e8a0d206206bc08786010dd23a1c5708a8515be2af456d8a2514322a3c1a78c0715d236445678c3b156a2ecc2368c98959f31248188b3d164a2cfc5808923069e1fb44438a23944640ac4228931086633dc206858320ed2ad65748c4912461a7c5f08b7d15ba28348188b3d164a2cfc58086010dd23a1c5708a8515be2af4547898f14462ad43ac8c43110a2b3a55ac6011892263c59e8b2516022df4374869f1246100453c8ab5159e310a6c8cc49021e2cf4580805d039a3da43ab85dd0db92b3e56e8a0d20622b7c55e8adb144a0d3c8158845109224c42199084956b2cfc30086e91d0e1e24567890311560dac1b4874514e207046984a7998922cfc30086e91d0e22044428acf1885288e6248b3d164a2cfc580861308e211bc7b486dd0b06163c2c98cf7205626a44988885186226e642f8c4293630c1c83d876b1fe230c24c7cb7d0fce2c9c3c084ff1206368c3dd83691fb9230e37486010cfe190405e80c70c7e3a1c7f6873101f619ac26789b1007900060008c248eb31ba430086c319e615cc41588c284f30da405bc7911205000e0a886a8800300043098923069e10043ac8f3b127a24e4233847108de22045be8c4f16022c0c59f8b25167a3d645f08965189237bc44688871886425461d878904f22d841ed89f5182e272c60385f51446000c33880b7059e1be418389010c0a180c1dd85b384c629c2183c9030c7e0dac1b484f114e102de2fa89a113b626ac52189c1131e32345418a810da229a44ef8a530d4e1aa426681550a1e03ac32c4003924624f449c888d0bea425452489b91bde3cec1a785b3060e013c21a820f06fa02dc0018155210615945338a2994a61ab2511c34f02f61b4c21b815118f61aa441e8a79054628a420745b38bea11c423789a113b6425449185b3191a2a0c54086d114d2294c354865302aa3a124fac7890c02) (ReplayFast.packedGroup 6 0x29e6818834f1f9e3d9c4eb902b119a1d544ec83270396323425e884908660de4741820920350626818834f1f9e062436ec6dd2055045e5f18b41165240c41a78fcf08de11c42338613035e3d9c52688cd20560c9c36e87510eaa072c08b84bd08660de2526c887144f2b2461e49f588e218041a7896112ba1ba47a48bdf13ea2d3c34a83e30c8218fc48e80a914470de41bd8433042624c43d98bd893eb18043748981162e2ccc818834f1f9e100408781af0b6640ac422893108660de4054900e93031fbc5ec86598d2241ea2d9caf30dd2180444088850cb10c2e2368467124610044c085b30e121c5449b830b12c22ed45b1874fa0de3022185c923169e0c2c75c45b38c0224e43a788810d2a3a6c4fa8b4317c62ed44b583f50b66312c37386eb1bde221c02d8c45187a1e244818abf06d60da42bd8ae693eb180434a8e9b127222044b0895d1e8e2cd45ef83e31bde26de4438bdd13ea2f6a4c0c46d12461004087874f0e121c544618be317a61ba43ac48c3821e18044b08061176a302433e8cc91c92247408087590dd6009c29686428eb33a4c4108db68e9f180449c88810e9e1b9c6ed86eb0dd22c1c5f18bb500b625ac6258def110e311461e878912062afc1b583690af629ca3a7c9391102180474385b317c63d1c4ae8bdf1bde19664438bdd17b61e24679890306d60da400d8f570af61b240e088211d261d122d9c8810c0225ac4b08c4b176a37bc4438c45187a1e24481836b06d229cc588857b15ca08ee51386c280c30f744b08bb480bf215c3dd4001984a00040308b7d189e08ec1e283c7079a2ecc5f0896500be40f46d0405f98922d845f08bf5167a2c945808b7d15be2af456d8a5315ba2a6c491834f00be30ec3f688870cb2315c3ac8c170bde1b3c52a8fc10d4e1aa42d987790eee0554027832d000e233452885db0ac919665b08be1164a2c045708a8515b6294c56e8a5d12460d3c32c8c170bde1b3c52a80030d4e1aa48358153149919666248c3b110e2c9459f8b0316022b7454d8adb0eb2301c2f68a551f821dac3b68c4318623e4c42f86cd04a233dc27e857309cb1f04559884080bf2fd459e8b2516022df45708a8515b6294c491834f00be305c2f786cf14aa000c35386a90ed615640aa815305c23fec6218c3110be21043fb82a795661ef202fc7c516c22f84200869f054e315c6038bf515ba297402f86db016a378a153cb3f1606230c844909e80bf2fd459e8b2516022df45708a8515b6289456e8a69141a0d3c60385ed0ca2408c52a84cb00be273c84684e5086a083c207837d054e2602272d005023108ee030800117ea2cf45928b01189e2df45708a8515b6294c56e8a0d12460d3c818901f0476368460b85ef0d9e401c52a86a70d521dac2ac815502a60b847fd8c431862217c4208ab30f7a16cc7ed423b80022b74506806117ea407c5be9031189e28641a78be112ca31243a787090e361c6438a8c070cb22d842729099176608ec236811d074513960008061069e2df46278bf515ba2834818901f17c22594624874f0e361c6432c8b3d164a2c04272903d1765230e07d83db0c0e2cfc58188c3213e19bc74f83bf0906410a272c7190e36283480f9031143229741a7846d074608f41208c69200a41ac27248c381f60dac1b4866f0a4629c232ccb3d164a2c0456f8abd15ba2a6c5068a5d016619e432c837b1876081c109820903a21fb44438c3120ba138c8158c69108a090c3e0876b0f911d3e5be892317ea1a7c5f0896518922b74506901f15360d3c3a78c3b1f8a221c5d988c316c21d646038c57136d1d661ed8c4916fa30ec3f6860701f61d643b587750eda310c618885f12060dac1b48a71190e2acc27987c08eb3181c59f87c70f92141411c866f077e0f0439a873106d60da42418758936f0d3c4918add141a407c4619031167a2c945808ae1150a2b6c5128a690bda19448118f831f82142c08c8c3118861b3436c900504a2266c84a84330c52423420648c3967a2c945808ae1150a2b745068a5d016619e41bc837b0866084c0e88c3110a633d47e086cd04a2310a429cfff0c2e17743a8474f96fa2fd456e8a0d203e28641a7865916c21d3c11d8c568e9f2fd43a78b7c8eb3004c538474f96c21f144918add141a407c8188b3d164a2c0450c8adb069e08ec60385ed1f061c4a11dc60704751c4e56e8a6915b617b43288f9314aa4014265805e8cb32cf45928b0115ba283452e80b30cf20dec103821318621e040e884e30fee1efa0e8c6210c4a1b647ff418d8c1e02c61b5890280c3000456e8a0d12460d3c20080610e121c3c38a8b7d189e305c60380b1031a0f343a7406180022b7c55e8add141a248c1a7875916fa313c5818b3f182e01845b081d118763f145d98be112ca312432c87ed110e0b3c21a820f065a1be41be88c90152214461886931b1119665b08b3d164a2c046278adf157a2b6c5298a2515ba2a6c4918c490fda221c32c8fc114aa000c2d98c430eda1de43bb86cd0da230c44cd89a304a225ec55788530866055481584710819196647a85f50f8e3f8c60345b395c22a1456d8a5315ba248c52a80030d523f443bc877702aa054c7fb875483a30744183c96517c107460308b6116fa2b7450c834f12ee31240e88c070bfe08ec2ff8b7d078e411c5d9423b9a1a411c55a41d196c2)))) (q (q (q (ReplayFast.packedGroup 6 0x11bc7a483e30aba023c4db85db18d21a6c48e880d10022f645ed8ec30eda08fc82d8a54936f2d3c265c69b123a1f9c4068801119a2f645ed82751d85023e5a78b1716662cd4579888d110e26844c48bdb1386291484f8bd30ce617b40478a550996143a2aecf4908de11c458b8b3315e20d3c818901f0aba22342d9cb4f07c62c5c5998af10d3624743f3880d10022f645ed82130eda405c543837b0f421304827455d98d2268480289db13ad01965ef80650e121c544918b4f17a641bc2ae8eb880cb248c1a7806512790c2e491834f079a2f7c2d98add15be2b8452e8a0d157a2a1481881af1f9e2f445998b17016619e41bd82070412084c0e8905d17b2138c4db87090e361c6438a8c69111e2c5c599880d06161f0c3f689f4936f02cc1e68a0d1f9e2c5c5998a5d0cf20dec0e884e304262f6410383790866214c4ef8cf50ed61b343df82511fea3f045ee498b86d60da400d45b392460d3c032893d1a8e24ec384855d910e0c2e5e98bdb0c0e045e3428c7280cb248c7a48bd115e22ccc58b80650e121c6438a8937212a2f4c30386850cd2199c08085050a2a147400d8bdb03ca0da43f6905b12061dac4c54065927237bc440888717ba2f6c3c488010fbe1f741318517031a006a029c05300ca2f8c2ae8adf157a2b7454d8a8f15b6000402980651832045c5b183f50d2a25ac625870f12460d3c1858ac9187a1fb45608c3304261db44ef8887147e288a185cc19160e248c200846708da2ed44e58ac91582302461e830b18651576000805300ca306408b8b6307ea25ac625870f1246293449c4189946e29fa08bc70f022e2b7456d8a19079a248c1a7818908da0e947e280d701c6279a0c4c69100c22c645648ac1136e30f461985eb0311045e4b58c4b0e1e248c79d893900c22932032c00100ca045c4b0895d15ba28345ef8a1912460d3c2008bd5169e1c3c2d98f4917420f1c1d283a31f8a40c406b8239047a15745ed4981910222143ef878917b915763878b1716662bc456d8a5315ba29a4491880119c62f4c2fa89df00061dac2ae8e4f0fc116ce4b0869507c6247459a8ac9158a20345ed8bd317b20c2e2fa81898eda277a08bc00112c225745ef8065124610045ea8b4f0e1e24e41858f4680cb00044ae8961021e045c59a8bdf0086062444380650b65062656d83cd12460d3c34881890fce20044068a2717b506265ef8adf157a2b7454d8a8f15b60f34491834f1302062442289bb17b6271c513cbd904261db452a8a238bd6388a4e3c4ff0f76154c3b58d3a8313231c2ec855709c613fc0c449bb97aa1c3c1e6834f15ba28347e7861312463ecc5ec82131ad63a0c5ee84330f1224c47f086cd17a619dc7d289ba80cb25744b08bdf15e62204442888700ca2f724c0cbdf0fda1fbc5ed8bd909fe1e042ab87bb0aa61684461c5c50101045e4b088c3022e3d22461c923127a0eae3878bd4822f25744b0892317aa2bcc5ef870f1bde24e45ee8881110e01965ed8ac90f1224643ef83ab04c6240c6d286050075014e000834f022e014c0328add15b62b7c5478a1915362af45f1896b138e2d8c1fa88c3176a0f1c1d18245144d230e6258923069e2c643a789811446230c51fcb051652184c5648ac1187a30cc3b68e57202e3b0c52a87a1098209d411f84eb119a28e42ed8a3f12f617e42864a23949a312a4c0c695163218041a78980938f18041a783cd138e2ed41d283a301ae038c12289e79812338c61e49c787ba2c6434889b7879a26065648ac1187a271c61940659246351c604893d0e1224ec0328c4b0dbb25ac5f14065910e38ec61e4053822e18040008923069e25844ae86e900a624ec56e8adf151e283450c8abd17be26040328b4f0d2a190431f80a90dba2e841e383a306f60de413984331b9a232236ec4e30d2a0f8c48e8a23136e0df42198931108a1ecc0c4c9a917b101961a784010d220f3408786e90c02190431f8065015220841bd83790d92084c21985cd17b229ec49840538dd200044ae89610c02248c1a7840111021b740c4805315ba283459a8b4f17421a541e386410152031c1bc90391bc9014e30086e91d0e24f46a387091a7e1b0c6db86410c7e165c2688821018e02f462a817100a601bc03390271d1506262008bdf03120c2e44383e3061527667a086c88dbb00044ae89610802043c5ef8189110e16ce1fc830b95922f6a0c4c5b317bd045e000847108da11bc1858add15be2b845478a0d157a2a1408b83c5079a06245f18bb516c625ac6258b19149a1b743a7c7090e2a1d3a36ec8c3079a2d8c34a83c50c020d3c36e843706fa02a432184e315922b0461e89e71865230e1e28ab48dbb0f144ec83cd16c61a545828b4116521b7446149d9865a23244288aae91870f345828b4116520f144eb89d9191a405c55746dd8c021a7c30986cd0dba190405488c283130f341e2847108ce18041a7840112c225743748af11e922ccc58b8b4f17be260434a86410152062446189b706fa10cc21b893113eb211481549b7878a084c5608bd891870d3c21a907e83132cd45798881110a26da08bc00106162b845428adf157a2b6c5128add141a11b44fa8be3176a25ac0308c4b1632045c38487151812230c7f68b62822f2f8c5a08b2908de11c4233869f0c26248c08b8a4d031229e421b8e83156b084c557cac11865) (ReplayFast.packedGroup 6 0xd441bd50bf87b20f0285ec789115a3f7285dc1bd020d42e638e8deea16f24642ab508fa11e1f22836d06d04d142d64b08a70a0db0c8483650b38bea1c7432950b190021542857c9210e3a24f2856c5f50e16194a855c5050d2e154a830c90d20c142a636190a78baa20ea852c8af0e6e2532851c3150689428646a894ca13f0f6c07d8d2ca13b01b4083509b9216272a84cc31f04d1423e11c83c28eff1e0c3bf508986b217cc52a508588920e5a841c6751bed02be05789a4a0ff19fc8475077858210c283ac6650a9d41c62dd87c6a0db0c6441e50658646128a82bc2c1092610c2828c2c7085d320e1078c82a09f2214738504190062472715c97f1c5540f613387e4a0630c6416340df921e11d406f83a4a04f1ba480dc6010c8940563878921127a1aa423381490855401e21c898714593ffe26185629ff7287c1d34ff781d2194a59fc7ef167d2bce2218428801b114c1cb400b887a10a2004c00d001600245798a709feb220c3ba8e0c9e0f248c2388f069fe317bc311418b8316061c6f14fe984b2120c1e04fe3906210b27eec2c110793f6e1bd87990c413f4e0e381c108593f463b8877312f531c63ba8c709be324242f68675016637c46fb4fc5922a32627e1c147028606dc0ef4fb38aa6230c2ab4af3801a002c0048af314e5321633985ed1bee321467a4af392c22bca7d2c7751cb93e2e4558dc09f0f17343644c71910631c2720c2151c813e0e431886100b53df61f78f6981920e4a7b3c4d90b8a03327acc5090a162ce27aac45908b6016a7a7ca1f11f53cfe2f6867514f53c460b386c89e1b133c0664f0b85d210ba767c42b05ce10c274dce2f085e0c6c7864cb184561ef259fc9070ede2cfc6584e87892210a2742c58709d53a0e59f879a990308346404e5f8ee60d4452a4e5387ae0eea727c3e71ad939160de81049c5716ec701c1b318d137e61d28309074d349e32086430342349a665cf651995379640880450aa532263ba8c889b8323fc7aa4da78022004c01c4da18bde1aa26cfc095004d364616982189b1326444fd4d7d92da347a6b5c6010dbe190269fc7ef196133ce55a89cb19e6347e4af8be299e72ad4670c96d139532c61098e4498ff24e46f78887186d31ce5348df68e5f1cbc396901c98ab35746f74b438152189259fccab13a901e603d807911992cd6491846f1633223c49d4b1190e6347a018c03500621952583c77514a92c0e1a7843720e12b96274884f13512b3e3b78ac5908e1e6a03ac78100e92ad64e58aaf94f22f8253dc0b30c491a063408c7294f3259c627498d86d2263251fca6914ba408c0888de29397272c5cd8a3f149b25845c34a3f93962e62513c2451ee5288e3bc823f0f910a9e3c4885f0fee0a9c41e49f58fee3eca4e5c00118a6272c4f3c96117c9276e4cc899e93af13fc32249cb800231422c8c5dd0b22231a4e3c5ff0cf618fa4e1c207196126ee30086e90c81014e30086e920f5000600080530e9e309a429c69b1af51d3e4b08bd68abb165c364430b901a1ef2170c5ff0c023dd20e8c4ff0c8501962fb865080c301ec7b340538002014c5bf896116d5014e000805300ca2fdc5f18b051652248c1a7896b1896018460c870f0bde1b3c1708add15b62b840e889df14a62a145b180030d4e1aa41fa815502a63fec6198f931b6a3022170c70f05c101864b58c4b06162b7454d855d0e121c54604860712d6312c34286670a0a147461e87ed110e2a1c3e68c33048a01846da455d95b62b740e88b6307ea248c1a7869b0aba1c4c61e8fc5176a35ec6198e570eda141452a85eb0bda318c604471387ea16ca2aec69b1536248c233846d176a16cc61e87130aba3022389cdb501f630cc1e082391d8515762f689df0eda35ec61944cb8bda19420e8cae1150a2b745068a5d160a2d045948923069e0f340598679035e0dec103821303a230cc271885313be1dac40687be861725ac62582e10e121c54604860706162d8c3a78689176a199c63a88870a3a30f2185c715181225ac6258923061624ec4408885110e311461e8789080b20046a2430b81660f3438a8c090e1225ac625834f08da01846da86851866199c10985050a3a0dec61e8a0f153a2a1a170c96b1896248c49e8f3b127237bc2338bb500c222044438c45187a1e245a18b0710021f743ef85170a36098c1328a73203a0dac07e83bc80cb25844ae806517be248c1a78bd117aa2bc45998b170e1e17bc367830b15ba2b6c5708a5d13be294c5428cf50ed6000c35386a90ab205540a982e11ff62f745ec885f101a0a9c420430b8e1e248c200893d12723d1c2028887169e2f6c047c3e30b650196185806517be2b7450c834f17a22d3c04787090e2a2f4c303906f0d1219a47a48ba101ae0f1c1d2408f969e2b845428adf157a2b7454d8a69141a27b45478adb12460d3c047855d078a1c4c1e28b1715e21a6c26585b3123a176c5ed880d17b23b0c3b68e57047e29542f685f120b626de520850c8e272d3c4438bdb0b671a6c729455d95ba28642ae8add141a407c8188b1716662bc456f8abd153628644f68a8f12460d3c2d98ba11f8a0e941d18bdb01ae08e46688bd30ce617b482887128abb15745a7498181f61a24715455d910e2f6c34d88011302247411c83e31ee62e82047cb4f162e2ccc5788923069e1004233847108da)) (q (ReplayFast.packedGroup 6 0x154c2aa859d0a0546c60e18cb8a2af084c1945129808a0a8280ec045053d3fd61908fc19bb640727cdc9071f3538ae3f68e2a99e709c46794eff926644a2000c373000139fe4858fc09c831e3c77f49b3869a26ca6eac3c91cfd21364268e409a7f241c69f4afb9216375245cc36b15f522de6ed819100b51c0e45b807111711bfe37f80570e053e6e2fa8f9a82333e8c08c4e23920e388a7edc9071fb538ae4898ff499e724cc6794c99922a3262010c0211c553d6601a8f58947f19d451f512986e633ca194c9090651000649980009f83247c7e04fe580663f927a2c9231e893bfe2b491289be3241477f4c85921232124d9c3c91be101de03b89b295a713545694d37922a34da7bbc4011eed3ae64918eb8a23f24348d8432b921e0caa88cc76f223d3e5648691569c2324247084e7f922a39fa572c7ef15c939064838e409cbf241c72f4619920a186267ac90919e9000e49480029f13131c7c444cd899a3e527abc5d51ead3d8e48a8f629bab1dd46ea4f6d91fa3db2860c891223142be48690aea16724348594e03920e430203dc07b1c0541ae484906aa03f242480f4f5b8f1a3d6a79dc9231e753aee4918ebaa22b1e4488a51c7915241a27f4c3d91fd13a162618e849d0f0d9c7434fb78f0a3eda829c31920a5434e0fb90d29c8b027472251c59bb6004400780130035366e6cd91c2a177027485d51c39bb6003c009801115a947065be825d187534f66ed8d3ca03b004480e51bf97ee314c8308c08a37b0f8c42951bb88da3dca8dcc015044a3a828dbc36d120535d63448d74a36b0e1c48151b389ba15f28d8c7151bdd46be1b38491077546b632b8cdd1a8d46ae1af80fb07aa0efa8d4c015004d469e1af8ea12292005488d51a581660f241bc51a389f219128d0c7191ac5467e7498095199146760ff82669ff71f341a68ffb1541466e0fb8230a33311244984d3b9a76153a8cbc6930c814656161883c9dff296c5468efea32709541dd5191802a034a8c7c3eb0d26032478e518d802a07d47504eff9dfe187a8c5c34d074d462652986a6a30f1dcc0f3879ca30b005c01351839c0e25028c0c91b077945fe1eb8ceea2fb1db43e4517b846e08128bcc35f1ca541863399060a2ef07d41185175920e272a8b9c3671dad45c6428899aa2df2b748b6ca69204545ae150829f03ea08d28b4c60b1205459e1a6837895a713e45695165917e20f28b1c93d0362194a8b0c3ef0b65457e251915d83fa10c28adccd3094545663068902a2af03843928652a2ab0f6475f4cad8c1e32b28a9c225072d454627187ba8b7f2b7449c45b18b6216fc463514f840e333a8a6c57b0d8531863fc8c60a297134c4814c9999d2285449e88f3193145261ca80951d41451e0e68752a28b136c0665143944625ea8a0c16f085d44fe47f83d9077944f626a8502a27705bc36451398bea3e3485751379de2099a89ac0a1013e240a899c60112050cae239888f12810c3e239888f06560904187513184721f82897c147028a0254086512d81921902895c5551e1a155a894c86109ee20ec2e984e0a24f11ec893819118f1449e1e88392a24b115c63d5123889244861b08428a23f211c412464f922a23e4327511d973e2f3c7ea8bc6a2370efc84c83bca233242c7385117802e033a88ac2c3108144361ca8391033a4432889c36107224446222844700b5443e1b18787072a0e443de87bf033a1694886c2f500b5442e17f8b18a213200c676510787da0fbc02151058882440e0b381a2a203010c2a84dbb8cea36ea87fc9ff15c143f62ff867d0c7d43ee2d381a100b53fce2fd8ff2a1f30d847b449a1831e05ca2dcca53120a24843538da1127a16e40d6808702fe0c344d089ab18d2274c4c1906302ae0d6c52a50f791c2237c424855b10492cbe12d87de94ef2cbc008800f002629da87ace3b19c6071408250d786c60d9486b50f386ca1e241b18ad506be0d846e0859b09a2135c3ee87e504ce391c3ff887ea1e3008c010879ea1df1f7c3ee851704c600f2876c0c3019605ca7c3c6011f0e36da875c0a11a9943a62ee86d92189439e48083bb077e070c0834f678aae3d9c2a950e5833a009a513ca27122a0e8c1d2824501c62d6a513cc01177a244c5134ccb872a026c750406589820192004c00919953d560048f548e5f00243974da78012369a588c00916213e0e0048f829a4f002469350438012410a80ec0092039411600490449d8f00247634069801201a2753c0091d4d019e00480668073002401c4ae780122b9a035c00900d500ee004803a9ea300247a8403d801200f256ac00915a93db60048f6c8df3002437c4879801221e237bc0090ded216e004885a9d4300247504d39801234e267bc00919ed32860048ca0996f002465b4cc18012330202dc00900b5327e0048c9e98f7002463d4ca580123292871c1a1032a10b2870c92121bf1c7449c50dd8b3615fa86bc0091202435a86dc5970af943661768344a1af19f47a850d5832605c231cc19f0e0218f431c854ea1a70b9416250d183360772867c19502e5380e2d88e02a19b0e4c1cb83ed0461432e040854ea19342d400d50c7895634ba862c7150ea138ae27484e719010c061848e2a85bf090c18087c8831717b431282132182139c1bd837511ee0d4c0c5879d13060b7c4cf50c387b211ec79950c1841a) (ReplayFast.packedGroup 6 0xd8c1b2803ca61723fc1ca5309844e0e62983c0c920fd3eae3c087f90fbd05460a88faaa56b147495a530588c2154239ec73d26091cee71d8ce30e7a1cec6d353058e763f0293ac78124e94c0647488dd26014c0e1b5836921914c06109879ca5ff1e043fb921ca5fb07041b3843104f60b9c16352fb86d6003c1329210a5f30da403352f5a5ea10c297bc6cf19e94bd618c83c2a40b19ec90252f3892e126400952f18c862c3401352ef84b20f02976c75d25d933ee4028cfaa5db1d6c31f5263866e0a5a459c8b324c54bae291803ca5d33fd43f04c618f023182969c525090a120c96952e78a461f92972c3d925494b8e23d842aa5c3338c96fc101257d4b7650a9154a5b738ec33d85c71a654b662ea81c70646004296bc1010c1619ba96ac4851a7a0d7c1e884831b4e0efa969c01125914b4645688ab1b4d278e4f1899ea59f15ec91152cda3ee10a2965c35f07a63afa964c5230a4a003c01e52c786be0f4c952504384ca410c3374dcd8d9a3732962c19f019d4b0e1af83d323a94b0602d85010c7d4afe3c6878b00714af675092bb819e4ae602a8230a56f0bac1a152b5900a1f8a959c22507294ac6116910d0f81350e28c866c934b1cac4d247559a861d52957c1ff03f20a6a803cc851c2226cc36d86d9042a401a956c5ed121a3a227d2cc2d185e303c5f68c2b17fe30d42f788871f494aae1898342a55320fc41d820305894a9e0628392a54b09741df52a380e201bc02d81730af223641a3887705ed236646c88d705ed4a86228844f00b54a7e74990fd033a4a762d2805aa5334a64362529b8c0236dc94cc6c302ce15cc02d4abf91fa210c55f905294af18343078a56a52f0f8c1f08042a52b19f47244f0f88963c3a949c8190d220f8448e5291924e24945df528fa1ce095401d528d85ce0b22945c21f0f7d39564488e551ba14a169428bd2a51308741c852878bfe2f4c2ff9285980e4a0e4b08c08a503010c2a742bf857e004293fc901044211641cb4f5fa4fe116422d8f5ea4ff24041cb92790c6649f65888930a4f710bc0df8172a4f324040658396a4ef110421f805aa4eb1fdc6cd5273926249c6226926f8896016a936c44d162127c647e89f0a4d7156c6474f5f91fa016c5888f5e87f70e441fd8396a4d311ec1dd526782e6016c0df844b232f0adc2145125817a465a090c1211849376e6ed9124a1f7376c87d51079bb6441a886cddb2219444e6ed9112a203376c880510f9bb6443a7aacddb1ea91cbe6ed872e9623376c5884f839bb63e0a693cddb1a4d40e66ed9038a087376c82150459bb64112763cddb1d8d00466ed8010801f376c00740139bb6004a37ccddb0df121e66ed88788def376c37b485b9bb6216a69ccddb1a7133de6ed8cf69943376c6504cb79bb632da660cddb1981010e6ed80429973376c65c405b9bb6016a64fcddb193d31ee6ed8c7a994b376c65250cf885e10a40df90cea4cb17c42f98c6aa4c7146c3f152619bb63f040078013002200f43f1525f9bb61bac373805aa4bb24043018605072a087401c525b819206640cd8f6912021902004c3d5019200220a5c99f029626aa92cc2f10469495e3c2878714e149561798396a10f376c00990869d23376c39b87391d21494e6ed86f910f949462d285a70c89493e6ed822b19621efc2d2910ca49b2ea41228c1ea497182c08251119bb64442004cddb1ed20e54004924985e2491e0d08462a48b0bd41798398a48703141f38b1ea483376c40085510a9a1a6c021523f9bb631ec41e51b18cce19bc34381049e27376c306805b194215bc3614a2b9bb61134225841700b632842b986c6942b376c1df87e123621f7a2dec19523c90b7e04a810484f7071c7894187878e091448987eb0eda241c10987a115162a5454b8a151326284c8be87cb07460e9c16f827b06ee0dec2de81b105b2061c4d38a2aa47b23fc3f08b2b24770c841335239802e00542818059046948de6ed86f10dea016a91ac36b002a334c1eb8095159548ce48589412463381c8be51839216221c8c18ec2a45f1b9c364522da44e48ae30792298c1a29ca913cc5312423062912cc1712423142911c84110760c741625221907620fc3c8921f86360b1290ecddb09fe41ec3dd87bf161a169c179805aa43725845cd521991fe23f40e28cf0a42f1eec3e185570f0e011411752158b96135c2be5213803215dc16349a59bb615cc02d86e502c21b120a7c8030fbd02b6646897f015a053c4d24cdb900a336a908c1010785483e10f8f5ca41b005c08351e5837a4792904c1c72411482e3fb87dea41306fc362520782ce10ba902c5190ccd480e07f8066a403070c05342959bb60a5402151ff87ee3c728fec46d06aa0ea28fdc0f100cd47e612c8daa961705fc58551f78546209a8fac25705391a0e3418666a3e709943ef51f188da47be52a8adb128547b65c28355170547ae2cc857ea3d31b2c361819502e1479e02a8706a3cb02740b84da79bb6003c6d351e38eda478a73ec76d1cf9478e3e387eb0fd22dea8f0c0f501a6051a29ac52f0a6a16a28efc2bd085147768ec86cb0d8606548edc59f0e0d47662e185950101475e23086cb0d8606542d187069af335e471451d584b20eea8e9c1df00fa065c0228142a3a3067423251cf87c210c40fe8268a39b376c0088013001e29ca8e5c0cd2393))) (q (q (ReplayFast.packedGroup 6 0x4ebe84093af18954cc68408dfd18a64cc449e8add151e4ed63cd93ab988a211c625539b838e004423e8be0a70b23f49bdc931082e1b229b6d11506da119c3f3933b0d8e1b0c9d2816d084623f40088d3d0646124c24682051eb6081c627881918a637f499887a1151631149cd8c3ca6632dd46158c2d175643047038fd493b3006400a933111fa1ea4281846100ae27643615331895a14f429685450a82138c9d587b70fee204427e880d10124dec74593a100224cc40e393a1002206fc0e1866d0d8a4db49da938509394ede4e58bcaa76b12144bb53b392462f329d6c93d12764d8c4439366a6db24042f593a1002206e40e1846726da122c13682050572016c4bc89311eaa06745c3813f14f729ec4848bf494f7315c50b8a5b17ea29ec5b053a186460c6c41e537ba7424eb40e380111a7a0c6c102890126f61b229d6c6c702c2004469e831b040a240436153ab895a14b400c84e30a0611849d180572742081c00a87e7002205c419186c710761c249d586c90c0e3d6c99e87452766257c9d290811bfa119c629893d15ba2a3c9d653b3989e24c44b18967103608747545081a102314a9d7d3af2763242c4878baca75f23b44758b81187e311c7158bb6a75b1e8461953ab802a05c49d4c9490d8d4e9e40c8c4ea74b30cc4828bf6a7434e849d1c1c7037e1b1a9d0c015002234f40b8831b0d922404102536d8932125c00844ad895a4db42a0806f0c0200547c3939d0c8145d65e68c3322ea2e6a9cfc3692702032c110805aa73b06440b853998f0e4e629cdcce921814e661b48902a72f314c6228e5518794dde2a08640a6db12b4038806f26da1e1c3db93770ad60c2c9ca938509414e56627939392aa2f829c8c143028a065c069538f8eea1f229b9d373180d4e365f985ed18094e2e5f8877517dd49369268b72a7132fcc5cb8d2516bd4dde9b687b70f0e0c2c9bb538797e239545f75377895a4db4037807126ee128427e9385989e4e0e67b8930a7034a849bfc3d107214df65de85ed17754dee0c99344a6f315042968666a6ef4db43db8787095a01bc00a88a702e2064c49893758616313a9b9c91118754db6256807100de006400a84e30fce140c230805700b205c445384a126da204c40086c70e621ca42ea92211bfa25849af536d895a01c40378461002a0064281805702e2229c2508c4f26cb129c49848a78e6e1b1a256c4ad1026229a9acc5e926d54d465ca821316f14cf69ac8eb51815420648f8c449be70f9c7b448a7a6a2229a4b9cdfd26da251e8408c42914f12b440984ad101212b41b6801909c61f9c281846100ae016488a87fd102e37cc47e8607114e4cf439486bd128e08dc0fb9199085e10f44b9494786da100400a93651262251c4b9847b26d54d96384836d082a081411c8c511d6a310c9b28c3aa6db24ec9a6cadd151e4cd63d08c30914f1cdc45393349be71b2436184170e521cdc1b68401002a24c44b9847b26d637cc4a3c07100de0e441cb80cf1c9e0f5425144ad86da4d344a386011f0e105c0b38423002a4db439885410a8a206427d8641095a016a9b8c3ed25114dbe1f68390a6db0db49a689470c023e1c20b816708460054361856b0b96016c94a85410a8a206432084ad9be612b29b5cc3316522d0461e8b7f176a2e6c0c3c34d030d4da66298c090e2a309a9a4d34917fd4d9e60f871518014d8e6268c050e2a308a256c07100de0bdc1a384a9095a11ec2f4912f004d251e9a6880d128d4d866268c391caa31029aec26d0409251e9a6894706da006423384e30fce140c230805700b2167488a85410a8a14b4400881926ae1c24398872926ba23f46fe935f12c246644988237082a081411c8be526c23ad49b18c2d18564d9648f8e54a6c7460c5ed4eb592163ad29b0cc39188230bc4489232a6bf312c6298c09188a30cc5fb8c27108e24143cd8d5d9aba447a6fecdfd185a1dd4615535d8e521cc488a836d0d92105c6f9836d002a46dc3b5893126ba033c9a083971736312c6048c4518662fdc5b188470bda02cc4be535d80e201bc9ae84a316aa17a41fa80d302854d7623d8974a6b730a45fc867318154d664888eb4a6af445438185d6a6ab301c38a8c24a6a70cec17b5351a68e3e1a9a7cd5d0f354d364a3933d0e52313c9a5c931088625da99ed33d189d4d2638a8c1ca68f105c9a2c931189d4d0e1c8839707d6033a951d199189d251e39b933d189e203439b933d189e12041b68015128e3e1c3008423082e059c36189030ad607ec40c92a2928f006439b8461128e4cd29a0d34126862d4433b8beaa68719cc33a8b56a6832ff45f3867916a54cfe99f89151226300299fcba512222eb299ed33b0ad649ca99dc6c7082e24c250bca1717662d8499ccdd5180d4cde5d98915180d4cd636186010a06167429685d6a667113402d53318e5606e43b4532f86c22082996c00f210d4cae2d3883aa40f44449035329838606f42185327863e128a992c1bd013a04328fec90f23f94c8e4048d50a6430dbc218514d8c1a453298fc22b07ca0e6244ac243112a1f226bcc7751af142161b0908492fb24144be4fef908a30d42308503107616746238555108e3fba98ec6011f0e3a2c364531b89de15442ca84e0a633016c95092a6a62f08748fa53158b324452989c5a325414c4634592fea61f22a44a6530d9206) (ReplayFast.packedGroup 6 0x5044a1f94430baa004c53993851082105449854459026200445f5443907620fc47e84230d9150fe1918c6700d1504636186c711fa108c4205221816248843d493a1095a50440e38f5709fa47349c1943ea883181c9f95411816248843d493a1095a4534406937b14e23cae3078f2b001d4dee0df80670c1e1b12910c0b1095a48849e2941126f624c4a1d84a7287f2524250537ba82212b40589221278a1804a1f800f26f63e1aa1fc4ad01624884a1ec4f114e550ee300937b0d89504625680b124424f14300807106460c6c18a88a718ce15cc03485410a5a19049ce80c3012a36dc66a89490e8a50ec40c823312da257ca08543b989e503e9c18be0a44311849d188a7281e4f7c3618f570baa44f402c9220a81f118456c80130d92140c47e80592445229e1918f71244102c645380b1281e50e6498943788961134a1ac4fd00b550ce0b78a72a8634fbca17ce07218150b665694090d854d9600785cd2277183c89d40b181624d94a07542ba54238961b28e24a85324f4a13cadd153650966228bb5187a3f545bf542397ee24245cd54218cde199c3448e44a23b2f1488e8b68a83f4efc628541d917a470a55acab517955066a0c8bcca8372f3462994199dfe2e6a833d0671739505e5e28887179150569c083d10b2e50149ce86c6a827308c60f8c2117524fbc5b9540ba5420e5a914c737239902c6a0588a70f5212b4914849d094201c49e48e8b281e24c43648193016205c2a08c0c30182117c17b805aa81f229c4068c4ea81b02fc0535229929248a2a05c06f1d164e8aa00c13f0762051a9fdd3bb179a2fdc5cd93f19212272a9ddcc53121630f29d4cbdd21822f6a914c4ad24524ea4306860f2792019c24d53a98d8a1b0c0df8e8b00e2126a914c8a70f6e1ea4256849924522404306860f0076009401c9409077e1b1c9ce81710326063c18583970a82204409f83fea453240c36286c301465022453c4ad114e18049e29229263a05bc20b84211262502436193bb08fa12049fd940127523a9a9ddc8a70c0248a4256931d02de50243618417126210849e2940b27e24eec25153f189264fc2a05c48d092250043008c4f12061354753867d1ea1502674584d100d5501e2a089baa80b0d7c1ca540398a6243460454018e5247329ffc3d115954ff6619890717354fee39891cca7e71cc4009800f1ea14f9604e8106a79f31144488c3ca6f74e749bb533b87d60e4a914c8a7263a06fc9ce860126ed229e2568461114e48a499d8949279e257c9bd53cf914e118491493e5279e4fcc2218930a7e74cec4a493a312ee1ca499653cf914e1184914933b129212b44b1937ba79e18349bd53cf88c215049de86070c1e3a9a9dec6c902de4d667a88ea6a4534f944538461274614b4256846709c61f9c9f99081189e4f3c914870927f6128c9ac801309aa1cc42ea8eb7277a40f6401903ca6b31004271850300b2200440c823126b14fee9f98c4f245211849d184e30fce4fec00987310e524f729fdc8010f2639e49fcc60f14e54fde01c911aa7eb1084481522988c232b491486c2a7e711849d193f1a7c647329f7c24519114f964538461095a4f24364816f08424eee03493a989aa240a453c461274612b427193bb114e4ea425284a127ca4e7456c93df12ce1b0c384873112ca12ac9f6896127d74f5c23387e727aa2fd49f588051bfa2b129f6c35f1b394fae9ec93e9a7aa4eda9d4c46127464f8c56c93a8914f11849d184e30fce229c25284a127ca2b649ef86c327cf1cc43948c4f10264f729f2c4610d922404306860f007200ec25583be914f11849f18ad9114d4f8e39b93e18d864f7e306860f00d5229e45391cc95b3004c0078ad90a054f766198c450ede4d7a9ddd3bb26ca118425693c90d924eec0368be1100238849edd0d512612b169ec8c51127a2b745478c3118862b1462453d9920a30c29ebd3d71246247c5e353d7979e249c62353d5a7aa31429e8cc3b121631429ddc461095a4f24361870908ce138c3f393a5279e4f449dd8483189e200440c9331a7964cc29cec09727394eee23093c90d864f449d2870908ce138c3f38c4f100237f462993d70e4e4cf49e993baa7af4f0c24e53d5921a301a9e8d3d3092e1ccc627880110324f429e9cbcd124e31129e8d3a5179a31145fb8c3d18962ed45bf8c0906aa17b471553cf9026313a9e6c09d1c8a4e740a353c98c1a183c03453bd9bfa4e9462993bb927a4ed656e8a8f26db4ed461953478cd61d124ecc9cb1799118e02b805908c512b625689d9278a00449b693bb277a4d1a9ddc7870f6e4eea9a3d36d095a27649e2801109264c7420b89310c023a2c361870902ce0db4200848d062a0c6c23384e3268e32549e493cb1bfa42043f3936b102a30cc6298c4518962e6c49e8847120e4d3a9e5d3b1176e244c61f53c989f6016c11082f6a78f24645905347a6da27649a3931ca6db12b44ec93c526da00429e2c1c7037e36da9e1c48312e94f0648387a0a7574eac61953bf921e2eca9b6d36d277b1e449d0536d80da27643008015263a4e749bb49d9895a27649b687870f6e4e6c9dd801102da071c3638e8b058620f43fb8809117d4eee1b6831f27730af4102539b89261254008536d93b20db4256801909c6140c23080590a5a4db40e380111a7a0af423e939b10322f8c8cc938522f5)) (q (ReplayFast.packedGroup 6 0x1ea424393a1289220344a554498032105c7ab81c70025252e4a58487076a1ea49d080b128921ad441d88410fee202445f93df0572515e6508c4ea89302c4a2486df28ad5126058894b090e0ed43d493a128a25122a2cc6b11076175445f54579296121c1da87a9274202c49b69448a8ab4ecc62954498f6e1ea42d187f7102220249e89453094a512453d545394f6513650b89769297121c1da87a90f6e02c44a5830b2899252e358894b10755136058944d28a31b8c627544f87220e641b280cea89b02c49b6944c882f183420b544d890e0ed43d493a10162513430786b5107622bc5f0848b210d51369d085a317c2122c4aa8707032a1b2c2bc932ca8970d94538544992063c241b28066882f005c2bd8416a7e32f3c5fc93f1173950fe372805aa7cf071c3988d3d00260c8c3f24487876a13fc24381c701620ed43db87a90b460c2c3fb8811101225249e88c4f19421b8c53d8f5512ee285c25784a506360bda9c0cbf70bda30229a6c36306ca3d42243c0b1090e005c306934ca6eb2eec5fc8eff17114d7e1cb839107aa033a98fcbf51796310c6038c3b173217b46fa8775069e3622914c19f03420e5a243c3b509fe121a86bc3d328093856950931e890f0ed43db87a90162168c3f385410616151429687f71022202424393d1189e3284371897719ee12bc25582f714f60e4418d8363059929ee5fa897392e62ad250bc35f2701126e1028068890f168c18586cd09c63c7c9b9937519421b8c3778c57090e255424d80a917ea310c5be8c3b176631243108e1527dd126e24d85eb0c1e2fd45e58c4316fa30ec5d98c4914e2249c1aa8e2b24fe25ce4848b988937265423384e303be126c038831b062a3a2c17b86cb08663d540a491e5170e04fc74b8bcb14f623c42068a25142d121e2438be0914f0f54a0243b581620ed486b81c70d62229c4b98c671e5317540094973876a02c486b86b1114e071c9f3925f1e521ba431e86df0d661abc4b985a30a8a48a43a284a509423a9c79185d526be4cf441f80a721a60b8c1d883b928560a5c8ba52298dd2071c91453e78b4600ac89e80191eae004a86bc973076a02c429685410a8a14f486b86010dbe1bac31e86e924be13c49f3944b28923adc9b68819287e01bc03681c3037e51148128067014e0d948ba543f893a497c30084a506464094a1f83f5096244baa24d449189e2064400944d064651142508f290af24d7c1ee90990d9647941df544d9e424f0c8e6544984f25122794c2b900221e44794544b90264db2a1fd43f09494ffe1af93fea893070c0df806706d6029a9f3c0b1076a435c374853d0a5a511c245848927cd511e3748be2a87f4e844538069021623fc35c80a6a803029c03353e7a7ce22bc8e653e79e42473286bc4610056005c306841692e70ed405885a30a5a25cc0e386b10e62229c0098da719aa140a4b9c60726f10ed605883b50dbe18f437489732802071c9f390d70e8a01c425084a507ba129c278881910024d7c99e839322e9435e9f39401038e02c44b983b50dd218dc31e86df0c02168c29687310cd6369ca1f93c3093a13c440c8801279645d486b83e928874a841c9543f90264f9aa00c97301620ed492f86e90c6e18f436f86010b4614b433393e709e2204c40c8801267a45d44ba83e925422b349f5c399044229ca9f3c0b1076a4db63748c4e92e725241da8601016225cc00b934d89a2105a4b9c3b50c022654058925f0dd218dc31e86eb0dbe15142968f1f12e64d346278813103220044ad936ca75f38840b8536d8936077c1a3940126be240c3c98dff0402080c0fd810705ee334c22f535f86d20dac035534d932a3a2c0078417882e1b2a4cac06f037e3a2c365497992060da41b58a7292e702c41da86e90dd61b7c300807100da122474586cb02e2388440087fd12f10ed605885a309c61184296802b227a005c30685410a8a105c4ca86e30d96071c4a48973076a1d14038896109410ed63358903076a258424e49739292071c38486e30c1a25cc00984a1094a1cc44b28e6527d525ce0e386e319421f9c0388323063e1d143f2935f10361c245fa93d906460c7c3f293d11bfa0c5418d93d708ce25cc24e8cf705ee081c628934d127925ce5fa93d906460c7c0e380710e8a1f949e8831527ae119c33583b1052e081c4b98c50a6bf259424e8ed7076a19aa910ca9313222fd46fa8c06932b02c4015846109c61f9c910935f038e26549f38012932b1c249e993a508ce1f9c6278813103220046298dfd275e312c9b68995187950461aa8e82a75f4ebc485848317b54d7e27180b108c214b40158541244218343f38667189e204c4008dfd26be4f164b68be2a443005c20b860d12921b2a256ca8d26d9105e0ca81bf02e102c60589221082e1ea4256938584a2112c226841500b6165c42044ad8162105c3d493a1244212b49c281c726ca13cc5395385a44202c4256914d12e332b4539455da2220e5a20bd221270a18044b889310896113420b855d00b525c69c293c5244250444b89365095a50f24b8d3850c02488420080b1095a138c191847d09260c6c24693a1217a50fca2188ff02de15cc217854122221904060805b089625c440c936a92e325c440b936aa8234e149e29221016212b48a68cad1b6e01a40358417126247329c2d221016212b423093a32276) (ReplayFast.packedGroup 6 0x211c96193d91d06503e1aa8bb29eb7470c7ad8ad495b3313c2408ad9047601bc7458573281d4fa667b8be095b32abc56c53af92ce2f8256ccad9189e120408e93af0a8214b49f484fb281d50ee04a8038a7d3120423086c3272652629d7cad9189e12040588f2327d250ec2a0852d2922524c3a24ad9989e1204058947715b21ca474586c9290a5294281947900ae4eba562d3d527ae31445628bb3294f11b45e554a58eba51f2a3cc50300ae01642a08545100a39b40b891e5002a24c4a3c89670ec2117409f83fd15952b66627848128ee2b642a0947d0a06118402b93af0d91423e5fa93d127ae37f46288ac5090e24e45e58add08da2a6c5d9908f1875501e8f2866a95b3313c2408ad90a820c5256ccad9189e120408e850308c214b45fa80570a82201436491e50cd64ede9ea93d9126225dc22993b695b3313c2409477023a02c439b8e8b0d925214a03852d0a062b6402b8059100a255445a8e6d03c23d6c16583250fa6240aa51c72b268d52861f28394a93f05c415f85d50d8d527641d831d1081526ea4d888717623cec5e4549b978a3cec5d654998056140c230805700b21b2411d91e51e8200543358f350e8a20fc03882c4a92f30245fb8b9b1a4a2d8a8f6c06d117e47b2a3fc6c30af21904a1d947f292b01b445f52f986d64be2a49d30f0f123c8c39c8945238e20f418c91c2a9231e24791866719c61cd46d392d1107a1f9415a9052a7d31e24791802b0a06118402c884104760afc91153478d8e1da40da817092c7089c1c84315862a4c74a3d864092a3173c745411d823a258c40b895092c723f430084611ccd254608e852d0a82313c240895112ca24c446a8963268e13ec4dd8f55033a1174812948b27d2523e618890717314d1e240850308c2015c02c86c30d9208ec9548f41013a01c49a3548da6aa3142a45c66b012a3d42a44c791057221028f6c16102d647b402d54878cd6240c080879100715216361947b0d9151fe362943b116e025c8f6d02500cd3a5e9ce839698833a5c8f6411d81621f9c62093d728fe240430086070056140c23093d500ae1ff440b8c4f12ca24c44b18ea9290e1b1c62894850472047448083c307760f548755487a7aa4f5c8f2948718a2521408ecb7d023a2ecaa43d3d527ae0f0c11c8c51290b310c6128c3b180e1c5472a5483877a0eec01c825f1b4d52062368ba2a8ff313c24094770a8251f428184610d92015c7a087fd1bfe028c481547da63a26eca3dc1c1273951e648187d3078551de361831508c151c67038942a8c733a470c54518e621cd433588b91b4e26347a85429984a2d8433c8bf4a7eb11b45d95331979a11b45da4f21979a30f46228bb5112231d26b2c213173531064a88c4e89031ba401543b58dbe00aa18ac6c3287601bc74540b18fce02c42d183b50902359430684d109aa319c4ca93310f6e13e43fa880f1cf23c84a148055062a004c25189610e0e1ca49fa4487890e221c4428c36890f30e44488c40862b0c542435429a79618342338ca100b642040b386cb18a61c24a1453319aca13c499853f387d20e4a998c3b51aca319c306899509aa134424080b10b46138c409881910021f9c00c860d1e424cc473c93f3274a314c6fe84ad153250929f9ce7912c2112c25193e71e52240a998c4671942016c9d2816703421b2c828870926613c86306947127e93596240945127e602c42d1848110260ed420084e30a5a140c30086e924be14f440c880105763c84a2f88ff0f2235942bc86b9085e44449b5848f091a47326b2c83f064651142ea8d6500d53c8624984951e414fce24093f328a31ea43db830a890f121c48153f38162168c24088130a820ed420084e30fce14b428186010dbe18f4374925f10322004a2893f309224daaa28c3610aba08846eb53f3a10237f4200846727fa12b456d936b091a4fcc99e93ad18a53ca61b09462890312042798f28a7cf0c6c18a82f6a7134e246025051891a0d9c8284f29876a120463380b126da4f9a633c4d509a2183442093a118ce108c36581c71e514f9e05885410a7a51b424084d5099e134430683b50d9a138c3f38995189e1b8c9f394510e0651d4a3b847d00261cc42eb54778dc625daa28d45128e94f9e3f393e728eb315c567cbf527b248846188c43159e31229f3c60d27ce199aa39c79b151a2ae44648c4aa8e3124c39b8012a7eb4fd4365546f85762102a36c307189d51ae2eb8012a8d338ec67187311b4d519e2518995838e2652a32c90306de0db47a85033a0662ffaa31c36d0465500647f879128014fce2478f1f0e6200449f9545b98122e6c5da8dd516c51206058936d09013c868e68737115e3c82a28c7331e3d15761b0855c890302c41da87e700561ea4296853d0fee2044404848128a2516aa30c2b714e5517e9d082bb28bb20f44208579117d516e015945b1202183c35b86b50d5e51749d09115107601ac45f545d8e06313c2eb8ca1089610bc4bb831b08fe421aa2dcca727425164a2d85791082108c365545ba74222fc41e841f1ae151260e18da6994f119c6539431a7a231446218b7d18763124a188bb2994f11ec4bb4481816200ac40488110f6e1ea424083b4890f107c20982f68903124c2408347090e183c6278ca108960bdc4a5c2b714e1121e2498481068e313c650844b194e0bda1dac0b1076a))))) (q (q (q (ReplayFast.packedGroup 6 0x4724a5c7b706c213f4888855d085238bc4a588b6862b0d842cb846122221edc2148e2f0aba05bc45b82bb056e502208ec0b109c60474a5f8e6d12f212044988917123225744af896113c63aa429685030c0226ec18a8819100252140ce947f0b9a016c81293cb170e2c544e5890717b12c5658a8b3117862da45e28187173d4096a288f350e8a409497c81c52235278e08e89791cda120448b89311eaa165c4f18601290a26ea4f1c9791cda120408e893108b63d542cb864b08b225844af895d1232245ca5f80b10fce14b42a288191002278c88e8903290a530c985511d900220645f293cb0fce23f42f58607282a4f5c6fe8bd117b224147f78f4515ba2a6c4ef911d06aa2e827f7d34717ad278e32589ef1ca6035c8f2823922ee1b1c36494af072a1c2479a88fd0bd64cf40548abf27ae37f49b08fef090e4e1c63f8add14d22a6c3e489e326b741846004fef89c630d45fc935b1fde25f24bcc11d100225e2a64c90f1769528e4e58bb8a7d7526c08353478e2a2f4a4bcc11d102625e278ac0711e293d0630094850c8125e64bc8f410c0239b4a5f811d01621504296881929464d1c9fe89d9267a4f2c9bc83dd28a14d1ea518f4109f6047440c8e6d07d24a8456693470c7a4fac92f53479e8215043008641268e5342a51d4bf12f225d29a3cf4109f6150430086410196016c061852d12f252fca3f93471e12522a9a3cea71e6a40924bcc11d100225e28f6c265077525e608e88131cda04747a0868d1ad60ed4a6894bf1cda047440c934718a63d0427d868d1ad60ed430080b128fe47b48478727239a4cf4a69891912f2263447f949fa876446a9a3c11d1e821a346b580c30c0239b41da84fb297e53448f6908f1e1201a48e64f419cda52fc08e93a5103220047a0934729334eec4ec54159002204ca4e8e311076488c420860f288a01bca4f53479e82047473688011032204c281805708c200aca5f80b129aa246432583bd2936479436386c90e52183ca414f41823a39b44008819102615142a0850300ae14b4230802b297e02c43f39347282a23f436186c9293238847a0541589c6016402b846112ea50541f48c530c96528c1c98391290a08c40fb860710824f72a51cf2107d238c4a4e88410c0e183c86994cb1d4150561f4846109c627bc1af8e53293645dca0a94af1e6a20ec9ee5347823a39b4400881910261504281805900ae118429e802b297e02c44b68463268e53240fd8230a68f00ac230850300b2015c23181e1299208c40fb81f5002a2104a5193470e061ca419291cca9ab4f2c62994d398822f3461e8c4b16fe2e6c5da9331048a221c63a83c71c1553463009485263a3a2c9cec06f273938c6a4e90a91c61533e3d48902a99b3c8462954cb87d212dc897949b028953263258973072e183ca4254bfa97e253c08e54c79066240aa62c35f07ae501448194c383f62b2a4a8c6b1129a2544458883729830d1c17b54bf823a52f64ad8be2a9772fdc6138c33187a2dfc6048b9b0eda084ca12c5ed0ce62a42736c80d023925ce1cb839107de033a325c9010d9208ec736411d8fce04743d487b7284a150462786e90a5a1fdc4088809272a4f445fa89731892314461d88870dd22fd45be8bcb27a21b8c65085a30d9a138c22c8977142e2ecc9fa824508da0d5463a82b515ba516452e8a1915360ea43e487cd01ae2384325866d180d52e6480934c8c9717b4325861ea96f03dc6d35425823a4e54627942512614c0e9818902a96b248ca59d0371271509627f87f7102213f49e88f5514f53c86a128e071e4152c67ea8e0718e952be1af8fd9234d52b61dd8127078552465ee889117b53d167a29491178d4fd65e593f5286152ae5e48eff172d52a65e38eff1729529604e803899ff181c67f549b838a06f4363504ba0962fe2a49d49b127152466f78bc8a8f33c245395411818e1902854c57921510ad615a93b7866a0bda24dc2bf09354cde01c803b217d429e2bc90a6a06f40dc5ef52c386be0f4c1c851eda11e1cac8f686c4a11f15e439486c2893720f47fa849b117d3f3e6008df716b50b6e46682db118d3a465f58bfd171e34945ab4aeb980e2fd433a8b608563103c206830505612b667e78aea88d70da45394469881a103c234846b055a2bc458b8b38958b240412f83c293c730846448c1e928b24047ae93c8823b0474627848115b223f430086070c1e24c4281853d08c2015c2a0894500de01b4a518ac510764e549ea8977117e114c4028bcb13963a545cc421793c6085a562cc4f09022b6430786010a7a118428180570a822514a5180670a8a181c2f5811d0162138c562893112021f9c4bb8453096612dc06981471d2220149478c5102124d548474e91926225dc22993d5276e4dd474a8b88958b01b403784610162138c3f387390d8e25340de88bb1d664cdc6248bcb1862310c5fa8bb3124e1dbc42393d92821251656c86010a06016402b84610c1e23f46278481128a20ec420949f2445251662793af189e2b6430084610902183c281805702e21b1c38485411262181c08e84e30fce25144bb8bf508a612cc25b93b701a63c7494788051bfa2b124a2cc4f15b2180423084810c1e140c02b81710d8e24c429686070bd623f408e80b109c61f9c39b8955128a3aa47ad881b1bfa4dcc5e58c3118863a445fa8c49124e) (q (ReplayFast.packedGroup 6 0x326462853d9a7b22fd264ccbf5180e2f2c5d98b610bda187c2368c9914b14db615d945696634db40164037805a02c408e85a30d5e2cc428194cf06de00da598c6b324be4d5c5988ecea6af0db415b8430805b00b400b860d09a2135486a93570d854f6e1f193eaa1ab24c4364823b1206106c86a5357a6ae52f4a1393db0e1200b426884d5062a4d5c05884e30fce4f74038806d09e24f143a293fb274a2004a6353fb8fce1edc3fa880f27f653341eb94aea7f71fd440793faa7bb138c3f3946109e2535c9ee54db8fce138c9eec4f327b9535e3988735002551fe2ea88bca8c31ca43958012a84f2f8c9ab895b29ae00b4268860d0d92059c11d93db0e12135418a935709c61f9ca6d942728c24e94a3f946109aa240c79484ef0935509e384860d00261754398881909c61f9ca138367299e4f72a13c4d5099e006481e8c5321021f9ca139490a9b713c401654d7a78a4d5aa48d33d299551fe40194c6a8c31edc27b849ba4ee126c02d53db90264d5a9dec36726d54ede3b78c449d2f435474b5357805a1344306801726ae313c364823b27b54e5ea488938a6af00b42779356a713314462acc43186231244238c54a4df24c427a926ea6af00b4268860d0d92059c627926f1261465e8cb88d8a49b444421451979e5210a262acc431862312462a8f3ca15310fc24d4cf997ba37bc5ef449b85664eda20eca830ea50e7e159947f05ed0c56306823b21525274009402da8c200b408e8401062a02c4271849b232e0e7c65686c30d8a50b49ab8c9b1d16107464a844b05e201c467c84610a822064320924d21ca0804a6b4cf98f52203c926439fa32e126ca30802d023a0c540588709202644ec364823b02ce106c20e8cf912c2112c4a78917123225744af8903299e1dac9ac8c9504021c0c1dd839f0e620044192881903c10e7e9e5844b00b610cc20084e30fce043427d80d30a8a20640a1934117b653542438bd917a22f4c1cf891f272e2e521cfc5ed120a24e456e8a8f14ba29a454d89df0f364e24811917d073e211c5d74cf9823a465c016849b20261b2420d81672276518418a80b119f232549de94cf1206080420094db0a0601644ad8464a9b7138c2a088190c824394a6bd4ad26d54ef608e802d28c2465c24d90130d92106c18a8cf9192a107438484e30fce537c9de93fd298f42046fe8c53090e4ed49dd8938a77b1c243f387a90f6e1fd473c8205279608e49ae5397975e300c4d98b5ca6bb42049cb524d9cf24d728cbc49b005a04740588931249a50b49ab836d232d493667c836d08524476101890299f3404ca6e4a6d952a0d341e38cf892e34f2c6108c29249a395224dd461005a04740588971277a32b436186c52532447464d816d05e2126ca63894c8937204c2bc811d14e61e44536849aa77b25c4a30802d023a02c4a6d94d7089a112c02d894f122e257c2cb93bca9af02c408e94db29be25c4a6b80b1023a536ca6e80b1023a536ca30802d0b9a39bc40091651205537e409946092e304740588ee11262537c4b854d7a9ae29caa70c4251081537e058811d1dc2537435f842b06de29caa6ed13b14e5536e88a86bf129539be47f86bf1cdd3b861b68ee0a2cb0dbc20c806922c9536620e884092970db44a554d78e720dbc0b7905726c9534e2f68e7ea997121c49c53578d861b142cb816700b54d1e0b68430a23b00b408e9299089624c259dc36f12052cc61b78a7095af37bc4428ad6964717442ea87e494ef1e348db4a6d8f1a2cc4130801094af0adc1024a35920601fe1b68ee8806f0db4538402d823a100418a80b109c623f448086010c1e518440094cb08c220645919115293a29b401d8039146a00b401b806b00ce295c03f83c314ed2c8ea6586010a06016418a9461103208dc40985450a82015c23088010c1e181c48088fd023a100405884e30fce534c88e89611232257c9ab8b3b29360ef49c88b229677034c0ef8147020e0ef4591cbdb29aa2f649a38b9516762c8c5bc8187175d4d1e5e88bd9120a121c5ed9341267a37f448f94d7047249341029347054624e456e8adb14ba2a9c65e9388a9af247c9a08e550f924d1c54c8a5b1d2153565a28b2d186a2e045ce8187176d4d5e307890114da00ec0348a35005a00dc035806714ae01fc1dd8a77830e29da88ec6070c025184a6994cb1026138c3f393dd29a6183ca65860128c220044098a730a06016418a8819046e015c29684610a7a0474058911d26ae25b423254d3a8c21804a6588190a06016402b8801023a0c5405884e3129e183c2008a731232256c2328ef1235e4daaa65c80d28c1530e1a68e2aa6af240447e842b1de21af49ab8b30a8ff0a1c1925461823a313ca28c931282b110c5f04d659aca2dfa9dcc34d167d3ba6034806b00ce50724bcc90111fa25e24a5c2c308610c5608e80b106c20c544a585a30c7a497c8888ee90ab9252e2a083150c02190406180cb016204748cc836112954e1e1b0843d1be54a8e1b0878d043a095c598494b89f6444402d946108510c5608e80b1062a168c0159111101a38bc0b7894aa04b0e5c09d839092f300441298b30862b0474058831522764664812850300ae25e453992a3087a2f8a951c361085207dc4b951778d7a10c288ec16d0e561b1a812c80d12f12cc69dc8010962b445403589e39076527445f4979a546) (ReplayFast.packedGroup 6 0x1b8c1e0811d099e1bbc306803709a21b2c8f2801702e233fc62b93d5036a328436680b109c61f9c5678a7b190e3d5417182e528a625dc25e83c507ce3144a468c98883739b41e0c02d189e1ba43718ca1066600dc2d186cd0162138c3f38b31073e14b4230913d28de15043fe866728e90e7e3fb833387820ccc4a783c10666258401b841b005a168c24d85030c1a4de440c881308c21b2c37186ef1942006400b913d0d9a02c427187e7267a0e7c8f2817100de01b44f18347059a500c7aa89ef05ee081c5ec84ad120a2f42256cbd91bfa4cf43d08a8b152e5094a09439f806e106c01685a30936140c306833326f24cf41e086e312c2206423086cb0dde32842a28541227a1b3427187e7080251bc0b68e791bfa077c9928919120605141a5836126822f6ca6a8bd117b22f4c2f689051bea2a4452c891f13b90cce1e093930836126c230802d0b46140c306803707821b2c37186ef002e150489e852d0d9a138c3f383330cce05c462b806f073e278c567439f8836126c230802d0b46140c306803707821b2c00b86ef066605c403686e30a5a15043338ca1227a1b347338c5727b2140c00c84e30fce37f41669221073e3d5446c820726690e7e9eb8c5727a24c7a199c41b0936118401685a30a06183401b83c10d96328429e913d0a5a02c4225946f02da12b440d87030bae004c199839e895b106c24d8461005a168c281860d006e0f04365816d1942112c29e852d0162205c46a86af232d0f0601685a30836126c281860d006e313c1e0895923ad0f06256841b005a168c24d8c4f1032204c281860d0032005c89e8461006e02c43f391d70d961b948f2817100de01b44f182691232314c1e08f20895b106c01685a30936313c40993a50a06183429e913d08c214b401b80b109c61f9c8eb86cb0dca1a0c0b6805b267a51bc38185d700260acc4b68703275637f462984ad090e2f6c54c8ab90f9208e4192832728e62324617449b893639b62798e6c92a33d549af48bb9e922f923dbcb6f1802300c5d28245271d126e406849b10121edc3d4802d0162313c65089550896204445d895128dd22ee058802d189e3284598803705ce1ae445d4b3192021adc76748bb893613cc404803701621b2c0b794cf06da253403580691175126e406849a92e344441b08972893720243db87a9006e00b42d180b1189e328437786e312ee126c296853d09e61c9c3818b3109e638e44b84b318bae1ad435c82e692e3421c0b6935700cd1cce5b682451745106e3998971166200dc01685a3249a14b494a87330162256c48c90a10dbe1ba492f863d0dd618dc2718401185a1514278881922ca05bc0b681df028e4f9420d83bd26d5106e794836d0836109403494c0a2cb10049de8ece8e671ccc278811c8e672cc401b802d0b46493429692950dbe4594374925f0c7a02c427187e7185a4ff43998dfd2102314c2568adb26d25242399d25f0e660aec643524d901a2cc28b2c813166130b62ae836105ca4932399c6e924be1c9c47f879128663b3a393d46f05761ae42bc93571d9e459421646af856651aa19ac03d007219b2173c6cb26ae3b3c1b79408806f00dc01686b30d621abc38485a30162138c3f382e7066a1c9c39987310e6a30b42a0852d101a2064400866b227a369c4f19427287a258476b944d06be2f945ec8bd1120a4f5c9a893cb1bfa121c5ec8bdb19f22b745478a9b0f3645f44238b79048a2ebaa26d40317ca242c5ed543da74a531aa13d427192e3282a13c707033606848718be306224f729c4cbf3172e2424a555351a7962dec61c8bb1048a4d82616c3350e661c9c01686b30d5e02c431b925f09e20474767935706de4d621dad27708590cd601b8335129e0ed2548ca9118590ed619a87390e6e00dc4ac82e7005a1ac42d186cd09c61f9c1da870700aa067c0d09389227a4e9428188191002004ca4e8c331bfa4eac3cd8a93132252ec58f83ef17ee30249a08df4876b0cd4016925f01621acc1da897189e252fa1dacecf26ae0dbca1e433585ce00dc01686b30d5e1c242d186cd0162138c3f383b519421bbc37186e9066a3c5400b801909aa4e242a085451032200499e945926a24f5c1668961068e500c7aa890305ee0d7c1038bdb12e250966fe8bd917a250945e95403a9464ed674a8b89120a2e429a8cdfd0e121f9c2008ecf1a5e0d9c4b0834b01a62d5448c814326822f6ca6a8bd917a224145e985ed1cfe2a469a88a90876b0b9c01b802d0b464e241da8f15276a140c89e880128b2536a9ffcc5316fe2f34a018cf2a7bb246425e53b5876a00b492f84f1066b00b435980b106690ed69c482e7006e00b4358870909c61f9c1da86df09aa51849d2949d1002314c6fe9081276a52429c4c80d006d0cd608e93571d9e0dbc75342e7902600de17393dd0e6600b46278ca1006e535ca3686ef166213542678019002e1abc38485a309c61f9c27993d9271220149fd8c5117c2315467b8335283e0bdc8238233019e4ffa9c4c70927b24f449c453fb863a0c643f253dd805a313c3718b3118ae51b417386cd09c61f9c56784f3006d325e2258c96a6db0d7c9af42e7806e135400c802d0d6202c464390a7293a5184a6b80130e7206ec598936d2446434c17382e31cce278c279880527b2315c9ea87090b461b342718a7b289a25dc25e83c507ce))) (q (q (ReplayFast.packedGroup 6 0x54d62ac8adb154e4462a99cc43123e211461d876d27a2081c113879d00b62a2c2cd8ce929961c24a4686070d8554c61f284530dda3284113833b2a0e285c1c8836304de0c6449582f6aa5f0e44480952d88a60e441cc83632a57114c498886518f6219c78d80bf290a15ec85a4f1b82ce3c6c903544f87ca114c3748ca10dde089ca2742b587ca114c02282b51262549463d835f018a07640d181471de61a1c99242b588a61bb4650892b044e0ceca8382b5142e53c413755298ad615bc0665525aa4a24c2a93c36108924664a92d33b018a31eaa91d46d12ed5486303835f1fd646ac7ec87310e6a34f2a8fc36f02de4504215831b057611fc92f8ca6a69b491492f53138d0e4c1c98984f126994c4e983951b262637ca931cf1f0a2a0f6445c919314e5094e1299262a51f1834307928e805300a414b551d858608120ccc19703320e4a76cced92699546e349912caa3308c40fd81f729d9235e46b893094af0db452b551786da10baa8ac1670d921734a6b842aaa270d3448f876d04260f1c7ea90031531544618d842aaa1f15643634cdf8bda1db45478a691536277c79e8cdf1f2a37441ae84e71fc937b63618ded0d8d54361598428aa172a945455003951a282c8018a54aa130054067550787ca089c14b55059bfe2ceaa81c6010c7d3b8e48f8ee2aa03328435886b329ff112c15d946f11fe10baa7eca450991464e1b49192a9f70d9c23d94f9a4ee1f2aa7bc6210c3e02d46e554f585764504a788a70a9e71114113836107214b3e00c878f259d53c610d82b905ed53be2b99114a403067c02d4ef986de3be4900800ea9db481c2b98840a9d7059c365520786c2481c02d54e991fa1ad4a3754e78c0e05bc1b78ef91a4610c4a72c7350582003a763c79106da3b1aa71d1151dc215cc93b54df86de3be2a6dc8970a161f1aa6bc47d08fe4cb2a6ac48f091a4cb2a67d25f25353f763c7857b1fb94dde92f8601210e032c9bb54c786c244443e554c18b5e1f1aa5fc5e70b514cce3e58f0f266552ee7aa89308f9710ac21481670f9540fe3848bd717422d3c38a903f17a5520e1e8835f0a32145496a88b929052b0e3c78ac2a337090c44c917c9c2f4a841af847b224e10a43e5c2bb00b500ce01a80330f9528ce65092988c9b15cc2d443338fce138c70b833288ef0b948cd44078b6e3ffa0d9c5bb006a06cc03189ab1466290c23b84c90a1a27542638407105113262dd864d09921432a57d01b0d262082a55c101293f145401e5475a5aa0ef2958c0592561014e0298c50a8e715cc9c1544d8186406a20dd44d28e5014e627935f27a2106c029878310be1f044088bcb10be1e0c5f0896728ea272c5cc8ab3121221045fa85730dd24e0aa3ac45328e708b46508250a89b0bc442f8783044a3d542b9922280a7204402953f580ae4e0a029cc4f27ea2f84a398b9912ce310c61d8775167a2c04404848708364f5c9af93d10fce2df455a88e312122fd430086e900a6271c32286710d264d54603882116c2532c72a8e5d1b6e3e1c56e823f04861d1453481a5289951ce1af83d108a60e443da822d28d7328449853f59012106c3f3881127e95176243943198ea2eca20dc811189e106c588844d02ce202442f848710e621143f38c3b1886247c3ba943106ce10bc21582a308ce209c860945795562b7aa18cc3b18861dd45be8c4927a22ecca1893ef08ce2f8454c83b5154e47da7f7cfef272d514e36581951f05513632980dd1eb150fe3498c5ca87b03cc01c543386be1f041ca87850f0e527aa13c7b510c24432a12c0c50731504e3bb87c698bb180462e45b18b6216ec55d8a9b15f54d96836936504be51729f2c66f0a6e19a29dec60f1c95421e30080cb210d4d960fe906ca6bf1ecc1995357a4ee4b8a9a8d2990d8e2404418842ea66b10fc1748428a63f2a9c41252e386ce4b8a98cd25f1b6d4c3e2bf913a994f4d9465648d5884215d4365441b805a313c20d87830f8239b446a91e70e4e3284128844d00b615cc89d8b148e4f1e0c178945f0e4e094246ac78310162354559883c8837202462787e7083623fc92b881102de4ebc9a58ca1194e3b3a20dc811189e00b43e08e6d10121c0c55993af269632841788223228225dc20d8a70a49b123c246801088372acc11782f122821834637841b08fe11f4009522186da10c4192816d002145061b791409cdb46641168ca0883708bc17882eb156610a420d836702da39b28f3c60d232f15ec270883b0ba6278a8b2d115058608142bc883d064222fa89ec50521432a6c08e5087a4be1912256c36102de12b46564fdd8a2a1382790c60d0d8a1b0c0b3856f00b53be60b78cad1d9e10ac365925f0dc206842cc87069cdb09ac192801298df31bc035441b9566106c1174e6787ce4c6264cc60d0c1e019a548c901086129ee8718706914322847ee49afa7423be2370c6e1287d227e2bc889f107514f696b853c91b33b3c92f47fd84120d4411f89ae8dcb15d400946af80b2479a29ec39f0cdd12b636585992222126e717842f06360b1a20dc2f108590e7e3c287870071047661d8afb188502c61f48aca805b0ccc400802c806f4d2461a402d866600dc01686cd0162138c3f3811d261e428462786e30dd20e7c240860d26f251d21e0c60d002605b4365411d866600b462786e90b46106c40287fd27b2) (ReplayFast.packedGroup 6 0x1f9c01693af184a44140d9807b17ea24c476f950309664d542a5907480f73094423891f167a2c94580807b1caa3b8c56b8add05fa2a3c52e884d230e0cbc82e8a0280f73094423891f110e2cf45928b010e12523430386c30ab244645548aab154e2a3c52e8a9b15be2ae4667884d1d8624ec463820d0612417403d41b3988630ec5928b0104e21b3437486ed19422fd467b82cf067602cc33c83010e2a06ca180c847123e39547718ad715ba0bf41978a8f14ba28048c38ff919e906ce6218847123e30ec443876d167a2c0438c871b060219343ce8a8b195633a454b8aa5127604747619265061206ca326c5f11886247c61d8887164a2c04103820d05ee416c1518a41197a14348508aa88603310c423891f1876221c3b68b3d164a2c044be862309ce29646748a9713ba24ec08e8ec306a20d4c1804093987651b462488870eda056c5b082b517322cf45928b01189e4f443f38aaf184a19344228c7b10ce05ec37789771bb6024c5fa8a711796248c76f9355180e3ef449c85f90bee2b7456f8a8f157a333c80b8c809dbf1804443867b138e19042a2882128623b7c6db4a718c021bbc94d81672a3e5454364836d0af64322049c17b108a221c3b68b3d164a024c5e589231fb617c42f98fe3151633a449c8709229a17ac5384fe38eda44f2538cb3d164a2c0438487190e361b0c362857902c205949968a7105f2079459c4fdb869e248c7de8f9d13ba2ae452c88c70e9a33d2049c679016605ec422876d167a2c94580869f02ce4d44971870917663f6c60385ed12fa37dc0498a669fb7181c69186c929ae3f8a326caaf189e51b401691050c9a1804374901b26964e0c2b994848c9b2abc61d946d1892221c3b682b51732313c9e88bf51fb64d2c5e5864d29e944f666780210f351936a368fdb220a2abc627934b27ea181c0168c4f268a33dc2b9864d0d9214cc2a394069fb7056c5b08aaf184a2fd433c9105005a30eca368c49110e1db415a8b99189e014c40d93d10dda32843778fdb29d233dc19d80d5179653c4a7a834f12461b3459e8b250fce181c7ee913d14e22ecc04183c918ea2b7456d8a0d200637c40d780209fb7056c5b08aaf184a2fd433c802d187651b462488870eda0ad45cc8c4f00a6206c9e886cd0dda328437780d5220a33dc19d94e929e22f2c7ed8bb3227a53d69aa8c07229f17b47de513d8c0e3f7489e8a709fb70d3c05983c918ea2b7452e8a0d1fb544f6303836b02024f9435980a6a20b2abca9150978c82540c410931c9da7476404085c9107534ee15d914082b7313c029946d10364f443f3804517c20fc44b38c3b1892221c0ad8c43123e41d4384948d0c0e1a1c769892b0d8615648ec911915522a3c54d8d3aa0eb211c48f94cb1caa2b5c56e8239064e41d2769ced3005a51b4624815b1886211c48f8c3b110e014c40d8c4f17c2259c02293d10fce181c34394311dc61c24361855923b244642a7913d15513b4ea368c4902b6310c423891f1876014c40d8c4f17c2259c1f8804527a21f9c3768ca119ee0cec76993552996395456e823920eb2a3c8a782969da700b44238887008a1f9c34394311da63b8c103870905ee0a5c84b89d3863207f4137415b987651b462488870eda0ad45cc8b3d164a2c046278be112ce30949e887e70d3e41d49aa8c0729ea21144328c7b02f61bbc0ec95310ce21a4c5fa85ed1cba3ef4284850b1796059c882935701522ecc4be809314ce2a648118c8b1d85024e274834d0eda17b47de8a8d199e0854010898701ce024c4e9906102b629a40d6953395ba2502a98cbe1189e0ad45cc8c3b0eda41d4a7a8c7b03b21bbc4338ddb108a301c029946d1036259c9aa8c49110e0fc402293d10fce50c40a38145127202a4063819111e2248c5fa8c571cba2f2c4be850526a2138c2a785c7038a1d12a7acc0700a651b440d8c4f12ce4d5461d8c49110e01149e887e7005a54c43498bf50bda3ef45e5934b29d3110c650833b29d253d43c79196aa63301c9aa8c3b1892221c9e895312a062fd42f6934b17963ef64918f9d1f7954c660393551892221c61286cd0dd21bb46508bf518ae17b472e85050a9e17648ec8081218a1724540883f1f3a0aec5e5507580a651b440d8c4f17c2259c1f880450c0e1a1c83a805328da1a1c3038c3b1036313c5f0896707e2011415a802d2a6654c449855338c0e3f743438c49110e0fc402286e90dda328467b833b29e253d45388bcb01ea050c0a28ef703ae348c00780811fd2153c5d9850518ea381c543507590ca31ec37781d9028e051406381911a4641d2a98c44319ee115c2b986c9290a47940a1507581021b24362846120e954be0b7806a9f3b248c7ce54318fce2b7456f8a8f15362af4a18552b8ae649c2a27c0c71ad550c646385d91a771f9c3b68887066634ea769c76d110e333c5458a8d152e2ae43e38ed3118d0ad6627805328da206c3f38c3b18921db444382b517c2114c1f2944f12ce24c4a188c431d62247ca998d6d25860e445e58bb30c9654d463a543187ca114ca978453126221141f28207043a1e745458ce92862183430790b4a863114c498886718f62194a958f1b27da50c45e5545d8c0e4a3a15acc3b28da31244438c4f00a6206c3f383eb008a2f8422982b52a62259c4988c431d62247ca998e4f25860e445e5864b28ba)) (q (ReplayFast.packedGroup 6 0x23e458e8392870753a41c1826b0c021ba448b86411b6e18fc0c8802d18f65342135d4e90706253ca74880d04d546e6080911a9d2b203c9af83d706be50fc307860d27ee0d7c11291b9256650cc0628b1084d753a41c1895f29d22064a7493e5279609ac74a8382a7cb53a440c826b29d20e0c9f2895f29994f9630393e50d0a04042de866709ae172c01e83691dae1e44aa354cda67a3a56a668e94aa9b272c5e24e9597862e4461a8e951dfd5336a668961294535766ae8d3eaa97362430f54cd920e24145c4426b84d653a41c1934592c22f6a135d4e9103253a41c1895d04d64d144b0895f299a181c9f286850b7a199c26b85cb2a8f15fc02b86ed23ca1b129c4c2f3248a4e241c8534584d653a41c1895f268a40fcaa3534586be53a41eb86071dae4d149f285bd03f6137c419503f92c21f9c66f810f207d45b65f88c0320c2308281fd33d07364f5c5f28bd317a22f5c5ee903f1fde19cca178add01ae45b266fccdf177155264238b5c99bf4d0499e93d717ca2f645e98bd116d62bc45998bdd169e3fbc482884719be2b72aa3d4e9070655164b0895d17bd5506342866684d753a41c1895d04d6258448c895f26ca53365dc8bd70fce52565f28bd917a62e845b590371e921c54a3cc24524654d964b0895d06be54dc47e860f0c1a4d94864886518f624b4886839303ea03148734383870630f2a1fc80f07ae1e9c73253898132033a1c1d4e9101a0e0a9bccc4d12164992979cb8521362e721c1c383297a53a21c1d4e910320e0a96bc66f25ae00e2958c96d13b10e0e1c193bb27fa506a932d3891899479e28c85150afe16f2729c31f04dd3206625888718a523ee03794948e8332045b146df8b4e21fa1c1c383101a53a22a5c7870e810e0ea74881929d252f41c14417807a01ac8654383a6f2152c3f3838329990e162438883188d0e0e47d8601070600b427d84f110fe0bd41798e2528f10e0e47d94e90d2250fc3008643018618fc92f86df1e1229cc3c78da5082e15ec8f38383070a1b2c1778ed5097a25d22a5d3790c0253a41eb835f0a964d7c40787a72562497c48b863e8f4f1eac3d394328a970d7ca7483d726f2180447d954524ca240caa088771bfe00b42a592f30f2608040fd8cd31ca6501424c80c9020d4bce1af89032862137c97985bd13dd55161af83d70c02550443b802d0dbe1a44949943f0c7e190c56686e712ea4e7c88d9545020e520c94a554586be01b424282691ca51b7e30086df0d1a18faaa0c601103254da9bcd4e9101a4de2a9cc80f07ae0d7c9af8783284e3994a19860f0c1a08949fb542f99a627bc11c8467285e3222a9ac36323714f1e01c8cd2a6f353a440c8c330eda23ec625954124ca314c4438bcd2776181ca7493a50fce2dfc135868527ca4eac33380d70a0a478c54c8aa1151a287c3ce8207268a54e45da534587ae54d2932d4e91032181ca74868527ca199c76c85bd0a321454481895b123220cc3c89265278d20cea1d8aca84d7181ca7486850cce145428c8ed927ca4de4a9b8f09120616f49a2826b287620cc41c80b1093a0c940f082eb05da0e5aaa0d541278a53a29b2c35f26ca334c72981c32a874e84250554191f653a43f38c3310322dfca5e8c0912221db46138c4b18a64da49d9888712722b745348a9b237e3b0c707953f81ae08e46698bb4aa7b27f44fd553b83ea00eaa9cc24523f954de1eb8f0906be5314481911b0f1e50eaa9ad06f234d5206a408bba91f7204ca7440ad86aa1db42f689d511f63a0c54e84e909ce1f1c3e48ee70a16092c64580ad18d154c61e38b988b7b1b0c2de86caaa3f2a6c3e646b599421ad44339488aa2b255462754f5954a2adaa74d3950239537e9b99021180d52be43a82230f8151de650892b045a1f02a36cbd1170e38445a754538b9e15fa695d01b0a962c446958930a1af08ac86b54439802220c602543180de005c2ba81710d95501e4419118a7eb0bc40c9805aa6a352bca815345a7ca4d1407f8da6a68b3f7401c93e4a6572e443b68b92a59f3284497929b844e4b0a932c4630afd376604e8dd90d961664362513d8af64534a2992ce9e871dd47a151058a12322a850c1b903860512843c3e5043a0e6282ec3e5288523669c688d917613b7e2b9932a9cef0f6497c83ba996f0cec25e4c8197ee30246dd8b9a98ab12540338ac38c1e537a44fc783113d29c62cc86ca80130d7c004497d90b6227a46cc35514a9206e35988d88c9b124c7638068862b1e3c2bd83148b5b23f40b78e772281152e02a90868613183456141b381ea00e208ec05318a1024e54e8abd111645f417e88c880f70464811405380a630c4627805300f64f6437488df28da206c13893d10fce1a7c4838c3b18922e644438aaf184a024c621884712ee114c4988eb103662b7456d8adf15362a9c55e811d223232f480b88c9118e16b426382fb05a20cbc15ac3090ac506ce62186e90c023b8c8608709291a119c36189c7196e448ca3b415ba90a406a049c6e912ee114c4988c7b10ce4dda03dc0531862313c029946d103609c49e887e7056a056c61d8c4917322d8444380931886247c42381b3155e24ac03d8bf50c023b7c9aa8c551dc6138c56d901b154e208488c85590d910c265278a06836751b462480931886211c48f815b16c20ad45cc8c3b189e014c40d827127a2) (ReplayFast.packedGroup 6 0x354c6e5c9611741354e534895f12c2354c6e4c0e320c22f5a6a9c961169d337e4968f171ea92e0ea1986c496932e3c5a48b8301c641820b8d341271a30145af93631f7500d60568171006a181c36286c328662ebc1eb835f298a501476b821d09be1e4a5d7c60727e900d60b880ad006a0f5c1af943f0d8a1b0c481943309be1e4c0fd8394806b06bc4af92f312c24de45f2803516952366617890511b12d2e9a08bc1177a4df45e48b4d173e2f1c38a8eeb223d00d69bc92f327ae06bc4b08dfd267a2f94243895f26823ae456e8adf14d22f7c5e88bd30bda2f6401a93671f9e2eb201acabd0fd201e454d8a87006a1fa44828a8f1aa629a42f6850b0a12277c1aa835b06ba2d2c5d7897f1f2a211c0498c6882e302b40d7896126f205c430386c50d86372402a91e520b105c697981af12be25845ec93b51bfa02b49eb9379267a500c5f2848719be0f8494786c50d8638846e4805523ca05c40df83bd06963e8c5ef8dcb108e2f727d1cbc517822ef49be955a9b974cf45f28bd117be2f6c5eb8b4f170e2f4c3f485ed1fb5372618089310326117266fcbe518822ee45e88dcb1d710c062cd887a815b0e0c1808b4501592fe61f7892f19424b3c1af891d07220e4c110812922352d161f78d80815b0c040d7892b125e32844af9379070602b411687bd0f8623f447f936f07220e5c021891b28661b2c8ec8e8b1613172c2aa40ad860206bc4b0937925e60e0c056860722fe2ee45f2848717be2f6c75c8add15362f6454385052a8102b649786ef0d9a257c4b080ad165a2ee4243934117be2c245e84b2d87ae0d7ca1f8903072637fc0674b09a67a2f4c75c8ae1150a2b7454d8a6917ae17b438a9061218a3e8c3288ce70bb62c246fb8ba096132d6c5a58b590fd244148be40ad92be4d0499e8dfd19420b3c4b093d7186a302c5fc8c3f179e2c245968b4516ca311c614904b189a0e143f48847015a2edc9678cde815b241405687171b910c069f88301237a0c049f881af12563284366895f12c24bcc1c195650c0e55a411194ab8d0a19a4a558666aacb4f5c99e8bb9170e2f449a08909069e272c11487bd0f861dac2719419aada552a180d3f107060c048f3c3e31b010c060d786ed12be258497983012832500c99e860723cd0c0697981af12be25849f88ca1059e1b349bc838304e20f8448e8685267a2f645e88be517be2e1c9da8af1162e2f5c5a78bdd17a61c545ed87e90601372e6e58bd2a7e306bc4af896126f24bcc1c193cb27e25594a9f9571a94655beab38bd0aacb4f2ca0183f71afe2f945dc84872796500c1fb93b51bfa31049eb8eb915ba277c02284871d724ed46fe8adb11b25594ab6c5ed17a555965f78beb17ce2fc45f687e90e2a41d29f8d2f3035e24ac65086cd12be25849eb9379070655949f89569045255ae1fc8db4aad3181c3de87850d0a19a433385192ac54fc69e58bb917a255a411487bd0ed6559c9f855699396559e4848b86aacb06bc37686cd12be258497993d726f237f49da93f10c0e55948f3c66923ce199aab2d2f326f24f5c0d7895f1bfa25849da868527e15066a01868526794fc662093cb26822ee45e888bb17a617b452a89dd15b629649d6862316ca02cc5ce537992ba06ba979c94f035d3fee30686ca88d7314c9dd9418835f4f142358607035e0f145f183dd07d20fcca11895b279630f4ab286690cce25ac06b850525e64de49f889cb110e2e7c5b482450fda3feaab2c68508d54ea67a48ba12752382484955638b7a3764745857f073e52620d7c46b1b6a06baab0cf2b04560a8414e833704dd557e156858a88d72f8c4b6846aa933166c3dd446b870606bc2358be307d23cac4ad933d0dba30f46138c0918a64da464093b312722b7453491bf01ae557c5da835f293227baaafcbf70bda309c3398df72abb214c5b15499a236443e253822b2585373e2fc8dce9e570894887446b97c606bc3ca94231e5625ac1ee895b12da4cf45e68c3d160a2ca45fb8c2718122e6ca4c8c5326d232041a785ed276639fc49c9547188a3e4c3b591bd0d9a06349478903229a11aa795cbe312da310499f942317c606bc3ca8bcd187a2c145948b4117ee309c6048b9b176a17b433986dd12b6314c9b48c812932551c6c38e7f27664cc41f9877915ba3e4c6228a1914d21b346ea91bf0ca22d8c06b80e901ce3d6434d80451db60be49c881d71e5547fe34d91feaab72f1c38a8e7eaab3277caabc77517b95556a4e90d31081554e1f78852aaa31e0c732554f8f0a1eeaa9fc3f710a506be9e281aea99b14142ec854ca4c70f245a741afa97a06ba810ca091c2106be0d793a513b22f8a0d7c6dd184e06bc4ba4dcba0422b724ecc3e907e60f749e589d8835f30f49dd86dd274a53344ec8bcd160a2ca45a08bf71866314c6258c8117361db43f493b3069e551ca9f8b630166498c5da83c918ea2b7456d8adf141a277c8018abd1c0606bc10a90171b95498e5fb93a5179a498caa3cc5318124da48a7553f870635fa931c6070d0a19a433392630206146424191cca99b1b749d294cd179a2fdc6198c5318124da46258c810eda4ecc2f6893915ba29a454d89df237e3b0c1aa953ea7eb1a14722866888c750cc1c9839508c64fd2a66c38319dd50fe1af860f0c1a439ca9d8ea0a867025c0c880cea7cb0fdc48e4b1d8696)))) (q (q (q (ReplayFast.packedGroup 6 0x4d14a8a8f15189e217c4b290a713c65164a3953a99d822f2c5fa8c070bda242461d937327524d167608be0a5df0f7c9774f9f8eda30ca760cec112be4f14760c26b1d823e7c9a28c3d1f3f50fc4b08bcd181223bc4749401287e23843b6896b06e6272c5fb87790eee23dc384942f184e0dcc9a08b051652314c6408b6312722b747c98a5d14d21b64979906109da03747cf543f977250041b988e111d24fbc4e587750eda2f8ca17837313962f945ec880f13162f72a00c95b27e13b067608bdb1f47258461e4ec19f463b049bbc96117993b06760895b12d64cf44b08c8126ed3e8e7d1933d122250027d1cbb927de2f449f88fa2a85f1a6c02288191ede1d140e281bb1db53e8e4848be517be221c7d15401929e30229fac69b1aa94fc64a78be2a7df25745f153cd8b4202028d2c33b04520dc214ac909234909ae14a826b006a29e2135c03517ea24245e58c3b26e609ac1b993cd0ed61db43ba8c3118860a54627895510be0c2c4e587bb09fa08a46509382a79b00d45fa8bcb279a0a529f6c909016a1b6c31153cd980e17b44848c3b26e64ea662793a912aa3144a4688871f794f0e4848f81275a323480280b50c454eb64288215199d4ea6627938d92ca31222dcc5ef0b71062e484818a88d3249c2345385892e4f0a9a8c90926a143c649990f092a30d7c4a8537b90be4e12933c01524cd44e649091388e47244439151b98c0e50fa3d4c01523711e9e3d487a69a5751dc695407f86de01fa947c6e9251d494e39a9440a487071c9294e55923e3952228c45124854de643394fea337242c8cd52138fda484a905c78f24153cfe4848f3e815f0d4c057438591820e1287dc89f21f548461b592109fff111c7ff45b9803e16e20c5cd29031501ee339807aa00f0f248034f9392123e4a815c07920554dde4849546a6e32424a7b446986aa11a2681c90f1a053f8e4838fe2a007241c8015365a7624ea29a8c9132a254c4e485942e9e373c6c02d4ef982de3be2878d33d27593b168788ec4963b239458e4417804a105a97ec93329211ede99f87b69d234d0474852f3a846525a933d26702ed4b6e1b18c94a273243489c47238a161c8a719c9231c6546e61b591b8a5671ba49a847a78f021e9a049c7e9012501fe47f807e89370d8424d529f837a4f32947d47d1fb5494e03692fc9cab242c72a524380aa490a874c67321d13a6e1b08e9a99e70dcc67942478ef2091a0d7c90d035d39de2428e76a47b2434a6d4e0f9226383a637d3df18dd466e3f5919a9f0324147c04c2d80b230b2917c63d29a1484e48993eea41f071c9bd520b91fa5002902c51925b522563ba8894a2ff006491e40af8be602ba822c26520892c0e4848b029db3240476c468f8d1e513a8a7c3d52a4144a62ff93129dc7242c771464d91621932893c33b2a0d0e163e28384a24b01549bb4fdd8c1a3f723fec7790ff914f647e853ca20b0d8c9b850fb85ea4a7a875c6052249439e2f792f69bbf1e346ef50db8bfe4812862c7812415424e2d39252a0b31e1c90750558c0248ba825c90f21253ffe1af91269fdf1e1ca574fdb8dd2540a203c587080d251647e89449f770f449f64eb586c64aca710c071242534962c38ffe969324cc75a49a1836a2682330c66121d52d1626890da913f0bd487d488b991a266c634824712f50eb64aa8c5086e30fc4894430b90be4152123c88b048e1f2214ac03517c106be38a8ee2815b215c44f4035870606bc9bc803512be02b414a8b4b0c0e1a14334891d0b7a441c8ec84610aad0a561c181af26f200d44af80ad0c0e257c4b086850cd2199c48e85bd0a2a47641858461205a4a5c09683f91c8a0a5414986c5194224bc49594f105ee0cd441c809f1dad0c2e3c1885f06163b5c04f83ad03f20dc2056c383015a2d140d780ad1c424bcc4b0937917be2d245dc9341267a248c45d89f1275a2fbc6009367175a2b742f68a691f9d2d261c181af006a2d2c97983d706be50fc9b292cf0d8a1b0ca1985731eaa0e4a4f8cbd117a6221c75c8add14d22d3c6e48ba0815b388497981af006a25849bc933d07063eec4c580ad2ae1262e3c1885f0f7613f47698961177240dc42f87830f761ef427984e312c22d240c6953b1316240c873929707c2246c559855513e2174c7864b4997a24d0475c8add17a629745348b49121234945a74fbb9c424bcc0d7896126f24cf45ed8bdf17b24ed45dc88870eda2f445c38fa397ae2f4c38a914e975f1db45ed4b4b8f06217c20d87bc815b0fdc6c04035a5e606bc1c1896112be00d405686070d1241bc6bf86690cce4f2c1fb83ef0a2a1464ab19402815b00d41c191e7070600d45a281af12be25849798c4117ca02b45dd8b8512123e8a056c1af12c22f6c0d7896117a606bc4b092f3267a4de45f284871d722b746208bd127ae17b45ee87752ade277a01ac0ad006a2d2c30386c5175e416404e839f1dae0eb46da4b4b806a02b40d7895f12c24de41c18b4b1fb63eec5dc4fdb87ae0d7ca1f86c50d863994a1991d9280a0e4c11587b11eaa54a48804fbb835e25845e981af12c2257c71092f317a23eecaab8bda9f774cf42f693d71fde2e1c56d8f1792123e72710d2f313ce06ba6a9c22b22352d2e0d7895f26f24bcc6a98b4b179d354e0d7896117a64bcc9bc81af12be4f5c99e896111762f949d68add17a2) (ReplayFast.packedGroup 6 0x21d40b392071a5e3a6c15e84a3038e01bc7464a9394c611241b083d71d2a3cac1c88e6d1622059c74d4a638f06217c73687c1005a1ef2057c0af17a5265e35c842c8e4f46f49a040af815e2f6a1c2d06b1f26083e03283511f4102be13580af041e2f8c4ae894f070a31343938486870b253c4ae87270709083e057826b041e2b745f18bd712ba253c5ef8be5223e2f74393c85f0f06253c406830b0f7613cc27e872724e251aa1d1cecf058d0bfe90b87bb0f86155c17882e51fde1e148a0802484ff0d9c1dd4215a37a2ed2107cbd1015e09ac52e8a1914d22a6c107821516d61fb49f78bde842b2e1ca9f8bd70ce6242458b8af1122217b43ca8b4f1e7e2f8c4a78be50e2a41848418065035a2e841a8836707c2517473f8d7117b9083e5eb867316662c5c5788b87122217b43ca81f327e22f9438a90610ca214141078b6b144606b45a791bd17420d341e380e9048a039c1d184731eb106b66dd8f3f01ba06b2107c80d01ae2f5c3ca8215169e4fbc107421581ae07cc58b8af1122236ec79f80e301ba1b645d08fa120ae1de46df420f87ee011434d8edb1bca15548e984fd00de02020f9c9110a12504a017c997133600bc107827e836303cc1cf405f900e017a0d6c6d91f4106161fb8d7a815f2e1c5ec8bd127de4fc499e93b504d610045ed8bd317ca2f5c5788b1716662f7c81b87e90bda1c54339821516d6084c5728a8315762b748748939128223cc17f8851015e02d436d93ed0ea6298c0c2935e815f084c33987150eda17b472e85090a1632344d1899b145e10e40578c692336090c1828a99154207cc505907312f502be0d881ad20c229ac5378a9d015e450a17fc6730bda1fa470f88c711922a2c54982ff065a29944c8906127da06c40304ae58fd219cc38a876d0bda3974284850b151e29745348a9b275a2b949e193ed20c2466c511899f18d203944c1421597a62f6c9f78bdf0fd22f445eb867327e22f9481b87150eda17b472e85090a162ccc578933d17c64ed4135840104e24cac5418abb15ba43a488f893912822f744798467259e2d3c0599397042a232442889a3145e10e44d98ba106ce0f84787933328ba0ef465085732751085617f821513394e5e36d81cf839e1d4a10ac7e9042a4eb416c8a9526bf284c1be532b96662bc45348a9b20c23b0c06b8c8b0472415c5d050a5951a296c9e1505786ce379a62ad0a50c9a473424a8c548c9b19341b7816f20ad31560b6894b00da1ce48ac8c54a59f1a6c8e7c81927c945662bd83c08c9b22c4160864d0f1e443e2bd8842a14b1cdc8528579115e32fc9ef93e30d961abc36f8423107d40fe35786de9f470d9c1de91cf0785360649e893908ce22047634d538f1e45625c2c8131b0125f62bc94eb12f92bbe036816d0d8a1b2c2cc8f310d5e1c1c217819f1df22bbc2bf8019058d2bbe2bd82c300cd0bbe34b8d7a84d709ac1778c3b17322e141778fa318a2301c61d8bf50bda2f2c4918c5704d62e645778723291a014c6129373207e313c4b284531696312462194cb15ba28645348a9b20c2035c887835f07a20e447958d52a21f30ec3288509167a2c045d9835508da37dc9098c8b07462d845be83c5008a558281fc923180e2fd42f68c5718764dcc61893d91f1e2ecc1af83d1189e25942298fbb189231641c880a9110e081c49c8add151e29746678dcd0c453e3e49183551f1d3e8e57782ef2a293bb611588110f7e3cac92784f328952e163b5876d0eea30c46218c4f10be106c5a5935f0f812bbe1778be093170a8414e831304dd017e3c1805e85df0bbc4b08c3d05de09ac90d83e91316258447a88e90ed623bc01a87090eda1dd44ad8f1518122fdc6138c5318663114339896b1e6a320449c880d15ba3cac7768a691eae4a848df874501ae071c0dd89ef097a2ed45778df7285e2d8a4c5cfa3243625845e6896112b625ac99e80350e12262c6138c5318963204491893915ba29a454d91bf01ae27bc66984670472460c3e48c330fda443c5bf498b92c2256c4b5933d006a1c246048bf7184e2c145a08c53189632045da85ed0ce6248c49c872315ba29a454d91bf1bee194407480e716c61424635942f0f921fb45bf42ef97b60bbc135876d0eea262c5c28bc3178e20345a58bcc93170bbc3ba876d11ee23d447488e111de00d4384826b27de4fc44c5897517b220345a58c47272e556456e498b91d2238401a8b9d1736272c9958b95101a50bc4c542ef97b62ee41358bd105de2f4c01a93f11e2a3a949f78f3517be4b3c5c383d722f227bc1348015040207f41d98d4d018a04a448e89751d2a48fc81f52cfa7de4fc401a8f151d4a0f848c98b8713de07146d393df17ae035c2f6933d0e1219cc3298a6915ba52d462981c51e2a369c2e6942f259e4ea685d86c891b32b74534906085df2f5c177826b006a4fbc9f88b8727524cf438488d9101a2d2c9eb8bdf17ca52cc56e8a9b287f2f744f8cb6b24262e8246cc2ef006a2f449f793f10e122f6446c87e929290bbe13593ef27e22e1c4f883ed006a3c54406822b1e5609bc14c90d9068a0e4417788ff196127c601a8bd127de4fc438488d9285e27c45f248d9a67a313449194b311b22b6a9d4d3ef268b4fc44ba4ec1aaa254da53cc3552a7a37da135cec104d629e49a2426b9d8230ec13593a90ed61db43ba8c311886)) (q (ReplayFast.packedGroup 6 0x203c1ac8f8310c211040b387cb085e119c1618831128248b43648add0d9a067c0cd8a5d23fe1d021acc7830f7a087c114922d162a49dc02d87cb135e059c23f91cd0af2429c36540af8f0611ec1b383dd1aa6063469683bb00723bc4a7184411f0502b6115936e806f2f4c9f793f1006d017e1ac8982806f25d401b826b015e0d8422480ad00be2f92056c0150dde3284110897280bf017c01b80af04d6112488284df17ae02b45e88bd9120a006400a933d1bfa0d848cc88451d6225cc103822103ee481c18091230b4a168423393a30946229c0388add019a2a3c3ce87e70a9a1a6c88044df806e02bc1358449220a02b4381933d00be0d841eb8b2107220e4c2f591b9044207dc0fa8ca1240e448c2178cd32332166c233924d0d7a035c09485a117a224742eb89490fce141432a8a6b14d22a7456e84df187e31346388c4689bf121c450934923c64d9a01bc975267a02b402f826b015e0d8422487371bfe1e4c26d880710d605b40b3897308ee08c4891805905e6119c8cc86cd17a2252401b84a317b22f5c03889050102137c56580a91bc629646748a97114e30fc6268c47176e484c5c048a78e2a228226fd107123624642aa403780be02b4403826b015e0d8439b8dff089221ac0b3897308ee448c2338bd104620bcc8cc86b30d9a081c0b6879309b6137c47e870307ae446ca628b2d091a035c6d380a917f2175c3f385d9267a2524453936312e2241401b4971a67a378c52c8a5f195625c461f8c35188e211c667497194ca33a42438e7122d925263398bd6914f17b48118a6714d2296c54186230ea2241460e4807815a017c39b879304d602bc224836107da4dbc1c982271942126c790942f28651cde13580af06c21cdc13580af089202b402f8361100e21ac0b3897304620bcc8cc86b71c992286243894090d70d8424d842f00b2015423b8970900f09ac224836107da4dbc1c9822709364b3ca1940ada7de02b239bc60f120519362f68d76815b017c13580ad129e3152056c26b015e02b447e878f0f2225d40d8c361089206c469d8f0f007601a4033803922b506c6650919910ca3c6a056c05f04d602bc0568975058600541b0844922464414217816718f625cca2f9518815b09ac0578361015a06c439b880707220e5c1f79433085e38bc15d82c1094619340378067241e22fc05f8edf00b5201e88884450ae61934539860f02de1ce436590a713c51cde13583610e6e08c423b82f305e2517c214473784d60d841f682270c9a29cc307816f0e7253b439b90a70e8a278c13d857322211ce643f86df19651cde0b7860f06c24a6456186cb082a15cc90083928c9b15ec30684ad10fe1b7c2d2914d04763d4c3a244ad8c1a15ec7189197293a51648eb41b186c202b422481b1210a0e441f794331206354c697860f2792019c25141b186c202b40d8823105e6517c78741b188920d841f6822707263284a9391992866219478d8d2f0c1a4f2490784a2815b06346a9803b278d017e02f895700be09ac05780ad03621934403880d0f0e1e1447e826b015e2a4c6f28737095a0fbc43580590d5e44ec65685cd0afd12b63c3878511fa09ac1b0930b0722444c05d8445095a13f47a587c30b42440239bc16f06c24dbc1f68445095a1cdc39c8949001e10c418883190531201e326878711fa06c413580af00be02b45498de5045a09ac1b0816f095a126c39c838f014e554c085464d84d602bc02f80ad15260d84481860f24560894406844684db015c13644478f7a1efc2d2897104db015443e41b184d602bc02f80ad06c20f5c24891af13de06c43c28787073e50ec0b78c2d206210c20d8c0af04d60f5c73c91bd237102b654983610f0619348a180ad04da06c43c18361044a54720d8c3611cd902b63c183d72a723cac450405f84d602bc549836100be02b440381b11b7e229c22388fd0f0a1e1c6f2816f10d63b3c436822d0d5e111490793e7194d37963c3878514e521ae1b084ad02de3d3424d838b014d111e1b08de510d600641128cc100ae48a42238167240e38bc15e84a300de15fc9d1486b9bca21ac6334de580aa08b46604c67a222016c0b3849a914f36fc057805f015a201c1358a931e56319c02c886b11fa1e1445384fd0bce08ac8808f4b095a00f2633c3612222444c1c9822d2866126a435c86b18cd36feaa980ae98cf1eec2cb91648363201c135836107ae3cac45088fd0f0a06c4453822b045a1ec4021911b21760e7c24d84ad22223d2c2f38550914f444c43584fd1d3106c640383d71e5622843c288fd06c2229c11581b12235229e720886b100e0f5c79588a71d3202ec2d18ea7285922861eb8361228639e40c6911b0c1a00e2056c26b015e2a4c4ba405f84d602bc54983610f0636fc6f28807015a017c42b88a10f7a08941169217298e444402d8c67094609ec033860f017e3be290bc57322cb13dc2d194dc9bcb02bc1358361152637947364e4187de41ca58ac78310c215cca4e89e31c62516472086cb02de2c528a1c80f07da493a839c3612222444c1c9822d018a016a736cd711aa64fe26f2c78306c20894161916510c621849034dbf8f060f5c0c68d5312ea201c42b8f2b19624fda549c3610892253c5318a931b7e24ac37686ef194239b44b991130c1e05bc8a089191a5e0acca3387c29b7f11248cc8b1110e6) (ReplayFast.packedGroup 6 0x49944ba86b12ade272ca54954d16d2484c5cf46b18e621e0c42f830b1dae278c0fc822f0d6234da62acd93040600d4384802f0c0e1a1440c8bdf17ca37fc56e8a19153631545ec8e6d078a247262ac2031b2600bc3428d0510d62f9440c80350e1236d41e28c5512e939b65ed8a870a0a19ac06b8e0b9742412c5dc4c55a79637fc56e879504e231549eb848717a2382c5ed4e318cf22d3a705d56719ce28346208b4f17722c5c5d08bdd170e4d94a368f490b7e40a414a80db049225ec21a89e10431315618582071882315456e4dff9eee2ee26f2c3f71afd364e4ba8203005e181c6c986851b7e37fc1af83d7234e379476b87a9298a07ec95d4dff9aee2f926dfc6850c0e03ec1f18d7f1b7e14ec3354de587ae3a5448e4d7797a22e1c4848d769b7f453c07d83e30f524e426c9c02f1b131a146ab4d779772350684d8bda9a6f0bc412845ad9c8a0bfe36591eb0d89080e4ba85ad005e181c17f95050d0a080a4b8c7310e6a197c7e09056840716b417f802f0c0e25c41018d370e121cd4082866b0a0a2f9461a8add15362f645ed8a8717bd34de303866915ca391408286cb0d8a01bc8f5420392e20bfc2d68703005e181c1b38e791aae080c659848d1a8219945f2802f19661c2402186071cf234dc48c8d3a9a833db410083c29a77154c26a91c89a6f123448e827f0fce08e4691cbdb1caa2f72176c845125a4b32101c6071cf20d9c78f84db1ea208041018519249a488421482ed03c132ce39887350022494a5fcc367091a47524b8cbd10b5a0bfc017860717f225c45ec8cb317ca1c244b88bd917423dac6264cb38cce14547a88d23196611245904d2997422f6c5c38b6b26a22f72691c3ef19672f945d08bdb170e2dac5ee8f6b26a12fe6435802e962b24c42d4927085ff0bfc342802e952708a43e147578eae350477142ff85fe1e1c3c288ff152616b401786071ea205bc58a87310e6a003c6598d2917f21e1430387871ea205bc58a87310e6a003c47f80f5014e36d440681371a4644ec74591d9205934a60b7860712e2040424680a70856067406a4cb3805e16b417f87850c0e1e1c7a8816f162a1cc439a800f0e122a4c4078f39078a0f841fb8d23227643746594d23994224bc1599140996744ec74587c3040e2f9461a8add18aa2e84638c34d170d30d661a8bda98ab2834a364c359dc62f7258ac6070cce19a46ec85cb0d950bfe0178685162a00bc3038e7915260bfc5fcc3f91af50bfe01785ad162a2a4c3038e7912060db41b78bf90e121cc461a86ef16221bb40408f51101a13cc17f4c358c0e240c1b7836d1ea239e45498c351622059c3648e8b1fbe1f9c5f28ba1189b2f6c5b58bdd188f091472a4c35a1aa24c42b7927097f3181c7a8866715ca133c7ef891910a52c560178a930d0a2c525c0c6ef19422c44596c2290f792c56407860712060dbc1b68e791e723d441fb80d115ca1cd403e81050cd6133c3dd8b11125a24ac8814ae58c0e199c33484d71c8a1b2a535c2f1046d297e17a84648e730bd439c49af81f6364a2d6c02f0b5a2f8a4b8c36720de03ec1f18fd90e62493488d45ad8c0e25c447f8a5f02de26bc691842f29ca16b252fc7910f1e006a4d7c92f24e215cc89d497192061a1440348a79a7a0efa450c03900760efa435c3f70d123552403c60706da0dbc7a8857b100e31ec4958f10900f0c54a808e368e6f265ca37403789ee1eea017c02f250600da2dfce0b1275137e6c48cf480633cdc23b402f806e25ac01b895b005e00dc1f4826b06c210f401889610bd230f42df8fff08f6137c596842927ea11da2dfc037005e25840188bf7267a0fa41358361087a0e4c2f48c3318a64da46258bb519021fa42df93f508ee2dfc214824508ce48ca2dfc5ed28662d8c63c908308ce29a4a9944df87d20d8421e839308f627bc6a98ee1287500be01b895b005d11065a08bb506562d8a057cb8122ae2d92017c03712c200c45fb8c27267a4ed401b826b080230f45cd8c33160a314c9b48b411652312c64080af176a0cac5b183f5005e4fd45bf402f95ca00bc2df432b869a17b48418a671416401a057cc5308f60f74696827f01ae08e48df8e5b1d8500c601b896b006e256c01b896104d600c429385e9044a08b41f48361087a0e4c057849b02de50cc840933d187a2fdc6138b0518a64da45a08c4b188a2dfc53985ed0ce61c8c0d687ed097e08546458e54815f10f41b0832b0f96016c45b847f08fa067c8e6857927be1b22018c03712d600dc4ad803712c230f4768803712c202bc99e8031184d06b68b78ee28063420462986730bda508c243871512722b7452e8a690062418432885090ce634a438a85ed0f2a2e6c6228e7f06a20d340d6821516c502be01b895b006e25845fb803712c202bc61e432b86561e0c4308573162a4f7c4f1432b90c253ba057c5ed006e258499e826b015e309c629936919022ed4339832b12722b745348df716c60d661fa8852865700dc4b08c2704d602bc5da8c8118962ca45a0936918a62c145cd933d0f0600bc5bf835912020db41b78a730af60cac7c181670d921b34642953f16c50cae2bd8e371e6a20ea017c8ef0ce617b41e382450fda34dc3e48e5d01c603a454c8a9f15422a742858a5b150a264c56f93ed21d20cac4d3802f065a266a1acc03712c24da4629933d04d6))) (q (q (ReplayFast.packedGroup 6 0x3adc5ee891f17b21dbca0c8bd098e312042d6807100de20046cd85c91156426c28d8979195a1b94361807f00d617ac8cb8cbb2482138c28185a518e246645f14c719d6e4ed48ee8be517b22e845ee876f123e31c47b58e82a3bb2f645ee884717bd47567918737207d1b96038806f0c1a1b9436151a797220d345d5519784c6377c75983bb0b9e4f6a8bfccad11564534763806aa163475c8ee803d004a42c28b7cac3131a42f40098011007a28ca240c48112e945b63f087dd064222f286ac80304b61f827adcec7115a0042519d2e91eb512064bc85ad21aa28cc3c5878d0f1245943768481010238e401e9240a2cb16b43c4878d0f1623f465686c3285a00f48ec9240946743542d68a3319421cdc5988e79120601fc400915b8a2e45fa64bcca116621cdc27086b9192e417e45e903c9937417c6144a33a1aa25e42d68cad1466200464d89010c1a3ba48ac88bd1dbe2514214844b224608da8acc7df04c207f49a39260a13b200487782631d660eec45e83e3213943564bc85ad1006435447e878b0f1a1e2488186ed0902453e0408e39007a00942a85103995a1b0ca16803d004a47642a850d58b5a200c8818ca11662240c39b807f0a2e43543f0825b07811cde376927119421bbc63d82bb0e6d440e2d68f33100632b45198c9b1202183477482570fbe22f40368edf062e4a8c214901d086644065e88bd317ae2f945c38ba1169e1c544d950a7923a14e414f4c9b92061b0c36290a700fd28ce5198901266621942b9893129b21b1a519c9031466326c86ec86712613cce1f08f32a1ab328426b86b90fba325c45e4e3798f638da853c4d702da3d363f08ff50fb925e64bc8974888f1fd43c08447044a3ba2184c51709e60c224bcc5ad0fea1e044bc806f00e23ab484d851b24ea17248538f49248232b427e8f4d24e23bc2853c7811702095c9f0509b8b9e172c3ee4f498dda32849388b311cf244da4cbcf4924da1eea4bcc5ad0fea1e044bc909b14c6265a84dc7f50f02426c65089d9166213cc03f8902a13741bc0b38b1128721eea4cbc85f0616426c4978ab3132e21024bcc7811702426c837816d02ce507458889790f7632cca16509b90be0944a1b87baa0df1b1c74685972931407640c83f7203936fe8168da71b7d40b61f08bf88b5b16b44b6902ca0af1dd4413503198aa45041b6806892f301b403893c9043e25e2816cd1f0b59401e5e98ba1169e3ffe2f690829fbb357c0344f4d98de13cc0354d5f86de357a7a4c7bf1fbe2acc1b684289e6b038c5a74a919dbe2a443624edf995a0af41598f2100d13a663c182bb1f0621026dfc36707c2415c69e83bc96d327643dd859b00b50a561a682949627121c49d49d98f7e0bcc3dd498d8f5205b4561894b00cd1ea6036806f22b116b6a00802e895b1a144538d57235e010c48c902c806b011428286b0805f00bc2d680350e6a1cc438482030c0e12b4342896b16d23a648e68877274a2764683891d0fce00b47a58dbf0f52120c021898d14e614542a791d90102167c02b8b1296d3080c017896b0b5a00d4398870912c22da274ac7851cc912b601785ad006a1cd4398870904062584342896b16d24e944ec8d07095a24743f38e9496d31a146da8359101a0f741f483f32796508c9328c3d18a6272c02188872766524c5b48b9f0d622b7412287ed0a0a547a74acc3d18a62dfc5da8c3319024cc4a3c437d81660df2256d1cd090622e44c68a731aa61e3c2bd84ad207e192c02b805510fd16b60178f350e6a1cc438486851dbe3a6474a85ad0406181c7a49505239a11f47a587e7123a12cc1fa897106da477a7a5cc3d16fe2ed41228d769e931a143038db519660d644b8836f02de003c79bc4b318a93cd601786851d323b7c2d682030c0e0ccc333866912d603e428c85151bb2369c3818a7308fa0af41b684290c0e240c25a820124413c7e2d3887c9e3700f401c866e9dbf00bc1018e991d2a3c6c76f87350d0a16b42008607016e4d644b88d531fba0d641b084e326d53c6e34286070cce19a428c8515016e181c19a943b29ce11f477c4edf8e6a1cc4a73847d001d3a664b082029d2b00bc68482029cdb0f247084d9384de0a7a450c06f00da05b403383c1058e16641da45ad840611ec2d6896106ce0f740178fd9008609fc11c88b91a5a181c73c839f040222846a984db0d0a52ac69d87090fce35de9dd935c8b5b00bc10183dd1a5a040c23d88b904fe181c2d68bf923263f0499b85750a3e1b2c361816712c21c1c2cf85a30bae0c244b58702914f03ec1f188a71fb134de12c829e9a3b13cc7ef4cb38f0e46da62ad511085d2b960818da692e33d440828d1c816f0db405b45ad87c22fe465983e117f225c2101d3ef04050cce30386670cd22b9428c85ac84072f9462a8d931a6e0ccc021802f040600d439a87310e12181c6bb8bdf17b62ee44918f4917b2395c28286850cd61ac408282df0692005448c8aca9a6f2f9462a83331b2600bc10180350e1237fc56e8a9b2ad62f7c5ed880d12ea2d2ca1f46b18aaa154c2ce808086672f94017868918aa364c10180350e121ac46bb83ef123a2f7c6ff8add15362a3c5ed8733287e181c78483328e6752045f6873323050cce3038bd9120a2a1c3b68505066619ac18481b28d63080c01a87091b264f2c6ff8add15363154017880d2aa6) (ReplayFast.packedGroup 6 0x70c247816d088e42042338e4d15aa2654365834b06de019c26b87dd19fe220475b8bf70902314ca11893b18122f6456e85ed276e277a240c7fb11a21eea223c95d0b5a1fec22393df12f9111e2d688a108fe111a01dc5ad007601c424088fd0f161e343c4806b02de32b4365859916761abc383c707058e06848a04b3b8076120447e85ad0f1a1e2c035816f0d96172c2e791d90f0232b4015807100de0b9c4b084a310022cc63f1825d2481120601d82e708ce16b42408b3b166211ec63888010b5a31b484086071d6e01c40378ead04ae07d42f4851b1b3622042e4924109c61c4c629934112762b7452e92f298db15e46364c7189020db464a85ac98db22ac65f4b3b92c22cc617384810b5a00ec038806f0946098c76f4aef8b9e172c6ef4945856e10ba240c2e7090200ea46ac52109c112069ef853512062354035403b8b5a00ec57788fd0f122514240816f14e329c471c4aef8b5a2004173803b0b5a228423f897495ab39345774ac3900216b2515c60d0c1e216a223c16d0f52019c307844691433d3469e8cb90fbd111e2d68e4d0d8a1b2c79885990af61c1c42d819f06de315477c403b8b5a20042d6803b0f021e243c6878b09021bb4015914e807716b440082e70b5a00ec1b68c95088e25243ef8d3d08fe05b44504949864622f2450c5ad05ce00ec1b68ed7192a111c8b68505249a119c0fe842f089249c4376906f0d8e15645f293b51d6e2f445ec91dd17ba247c3b78ba10d6a419c442834d180a4d8c4a492ac8d6b247c35a46e5910a247c423876f0d6b2094a2b8e70888f0db451586b5058624c4217816718f500ee29a84470dca240430693c9007200ec0338961094624641df46e58a6a111c4818e7908421b1436586ef0dca3ba426b905f06460c7c3f246e5883e258471b923f00ce419229ac60f1675111e42d860d12061b9421086ef0d9638dc26b916c85cf16b417387fb12ba2b0c450860718e2363c53b8535088d2286173895d158616b43fd898d114201bc0388a7b9146366a4c6c78b0f1a29ca450c96b131914d64ae8ac30b5a1fec29a885b0c1a1b9435788a10a2e3d324c6c95d158616b43fd844706da36b48ac8011113a05b4767842b086207dc0fe898d00ae0684746498d88ca45e44c683ef136704240f181c8931b2e14750444792ba2b0c2d687fb0a6a216c30686e5088e135c1e086cb114a059c3ef87070626169c2cf88da90b700ec01e87e08dcb1b0c362816d1e9a135c01e4535958626348b7889d10b6470c56a8167279233f2223c95d0d5e16b43fd87e10fba00ec4528ff50c1a0b1c0b68e4d1e6210b2173c5ad05ce25845618945088e181c29a806f0a4a199c337868922e6041229ac5ad088e181c53b85ad05ce25842238ac3128a14d4372860723ae477c59886c48dcb181c56185ad192e40fc361914d10563b1c78d45358c0e258456187f519662cc497586c50a6a45b2223c5ad05ce25845618945088e1b944d991d514f631b476fc8011d5931b600c802b1de2095c93b859f1523146c9204a7b928a16b49ef8ee923ae28d62908c6c936701c435787f51d5a26cc78f87bd0f7607d42d182c714f526ce4558ec71a32148456a49458b5a23f43c5878d0f0242c2372c4470b5a0b9c4b08ac30dca28d4400836d0b5a25843578f1f128a45b48ac87db117a0c5c7ae831d213a10a4219843d046e3b4480e89b2946b1b942d682e712c22b0c77488011467145c8b649458fea1ef43dd916d099e168c03f803d24ee3c12372c4470b5a0b9c4b08535207e20048b7453592c21fd48b788611f0653e40b390e3120220c4365444785ce16b465689610902111c8bf86e521023ba403f8535128a1b0c2f588010a363ab48cb8cbb2a763adc2f48c4512f330cc6258bb516fe4ee45cd494580e2173c84d856b0b96377c4019277226e1f9229ac6e5195a16b43fa8ead2a763bc43df84fd24ed12062d688fd0f161e343c491651006440a223c2e712c232b42d68481120218344bc8ee9088e21dc400916d22b21f6c45e8317128a0c7454884290d8210f493b843f0a6a08dc1f9829e888f16b4240860d195a25e477482e712c224043fa844722b20d6484e88bd063a10a42198bf713674da46048bb516c626cc5cd497989020b9c4b08cad0b5a26347ad860d0b5a4f2401e8ad5288a28ca240c2e7195a16b436186c502da1204a0e8a351dbe258479084d7087e45b486a84290fea3ca443b90a889030b9c65685ad229a4a6421f8ee1007600f456a8069288a1f82173c5ad12f212043038f4905ce2b0c81f91d718e247ac79191b6a3d716b4240860705ce2b0c638897923ae3d2481f8c97236f46dc8efc6af1dd24bac27085990e0e438c9fd82c6992f2b0c303898d217a004c0088f1a85cf16b42408f490c0e0b9c292954085cf1bb430382e70f1238e463842e799421bb430387371cf23b5c71c836d00fe2cc497582e7192e45b27a4c607195a1b145988c718f161e3478d4b31920639e41b692eb284112062d68481166223fc3c5878d00d605bc5618cad1d9e3282598c48100e201bc4bc85ad1002146c6cd85c918e22cc45618f49003232ec01592409e934f7c8eb8c6e966331c436685ad090201c403788011b3622ac756909b0a3625e43778ca11e92077c5988f331976240c365932506960dbc1b08edb18de138c5f29341276a)) (q (ReplayFast.packedGroup 6 0x4b0a81fc2e5058d40c611583eb072140760b38b109f5709747d54c6f90960cb44644b4d969a31ba80cc78d04ae3ab2803cc491fef2c9c5be4fdd802e14548d84cc1998208a402d47178e2e3fda7cfd1d926093dae3fa87811e993d6e3c4880313193d2642f830b0f661f02797c3551e5d3cde7b58bd89e6334fc5ec4f2f922a3a22796c5f30be2416c4c18a410a1a176c3a882db0db2267a794c805181522ce12e88b29dbf3b7c3654f23863210a2790cc3321162dfa78fcc3d1f3e1f1a786c81125153c166228c4b1e8630f277cc22905313bc63fb878113b13b7e2e584d705fd3a9e1f88f2c9d1b1e044814e63839a018271ccae91ec62d8271bd40127293756a00939299873a146618d248b1f52ec7aa92548b1b163c2c687509b5b31143b78c329b1f145c2704d319d5224c267fc78b0f1a01a267ec4b3096e44ba672c22d203132fe19e82270541088e3c382230f79329e588805b12620bc43de4c9981920e6264bd4f5118d05ae0b582fe98e31e2c3c680668f671ecc0164c6d8b3624c251ac78b146a004a62ec36d2191105e0eb8e62804b105c2788025007a1ac220bc6010c7e1b9c20b80810a2e1532605c25b0fc511161b0855d088a0b942174b9f89ae2caa5b2c78b12052d363c5806a96770da464a4b319e1a1ac2597d0bb07852c8e34a818495ef077c0cb819b0c812b563c1921c94e31a54300912d01920fbc9a6869507de3174016891c94671a44682499587da53ca4c6c8ad165d178612e83e1142a3afa294cead0a3617842944969a136135c7a648a5a57a2b2a451cbdd17b240d43b786b48ff72ef45dd937d173e420c5a647d7a00e2f42383c8ad10851afe35f895b00551afe9f8802a86830fb4853407f8a2e2caa01dc19903bd00ae2d6803b00fe1e2c3c68789005605b40e38440805700ac4b586bf0e0e00ac4ae85ad0ff601fc3c4878d0f1623fc01d83410e622634007848d25f50d063a28f151d4e17442e385d502de329c3f183a30d5e09741a09051113e236a383c02b12d61afc015895d0b5a1fec03f87890f1a1e2c47f88fd007626340b7873700e2229478a8c550fae19743f18d3d0e0d1976332865d014e0e2c48e47d792fa3cc498747398f0223f428e86851a7619ac48e812d00851afe4b4802b8b5a200401585ad00fe1e243c6878b11fe00ec39c87310d7e00f432e92c902de3cdc48e47398e7200ac2d6807f0f121e343c588ff00763c54753816f194e0e8c4b084a70d5e228a39cc96d005716b4400802a8e6f128c1d145358f1a03563c5801a805716b401d85350056174406a402b8b5a01fc3c087890f1a1e2c47f803b0d7e01c42e385d500d605bc65383a300562cc425146bf8d7e34f44a487e28d7f1afc93087e300d21c1e18c8d5e8d7f51fc18e8fdc8a6b16b401d807f0ebe1d6c39487810f121e343c588ff0d2e24744af85350fae00f4930816f22763154809857f0aae441c4be45358aaa15340128461227501fe29a896b00fd1106036806706de0e8a06ac51d0e8901fe01d86bf02da071c03f894b193200ec35f81c702da01fc4a587350e5616b406a8d7106de0c2475340d580761afc39a85351cf23adc0e3816d00fe252c2d6896118f2508c39581c50e121104033836f014e09eca7c80a9033a15cc06a823b285e1b34015859f248214145fb8c09132a1932220c07f0af600ec35f872b0b5a14d40e3896104761abc36f883b11021b340b68c790e6a1c2428b84e10b464d5c75b87131da211046058c29173a2edc6428b6488831004383893915ee33945cd8c3308823022383cadd14ba1d0203fc03b0d7e071c2d6807f00da01bc45e836d0e6d01fe2d6880100761afc2d6806d038e05b41d1807f00de28ca35fc03b0b5a1ce435f860d0c1e181c5388ea718da1d1235fc5350e72258401d85ad14e22b543fa86bf0e0e31b400847078b5a00ec29a873912c229c456a87f50d7e47344b087f50d7e200c3838b2295ab1af47a687450a461974a324a718b5a200439488a11e9a3d6c3948b3b15a91ce62d68801007616b435e941d114229ec39c890122ed1ce62d68a770b5a00ec35e88a1283a29ec6af853512da31c229ad3ef0a691af62e885d50fb914d601d85ad14e214d41b68c950d7a1ce403681c7129622f439bc80122b114d65f1853500761cdc306860712be3a9a39bc5ad17c614d4538803b192e05b40e380670e6e200465f47378e6e34c265fcbe314e2325c2d685351466019a64bc5ad007614d4561895f18e11ce600882bd0862200445046bfa17a22b416088430d7e15ec39c903098e31d149758f4c87470e8c2184b3b915a0b044218d5f0af600f256ac72b28c2003c42d4317862e0c4c3ef4a7b86320c743ef4a71807616b40388b230ba217543ee880314e2240c73c919c94e301c4037890127be1af4131915e91470b1c8a0485d97222ffc5d58dd516b11c1e73c82668a531a5c2aa828b1239111e15d885d107900ee01d896d1a3e00ea173c5290ed100ee2d6803b12ba0b9c47e878d0f1226340b78cad088e1b2c35780710ad61c1a223c16f14e232b2173c5ad00761fec2238dad05ce01bc53d42e785ce00ec4ae85ad0ff6228a4cac48117ed25f602b8f2e91472284290c47f17c5120661386731811111e2d6803b0ff628ac22388a321361f7436585212a5d111e01d895d05ce16b43fd88a108fe) (ReplayFast.packedGroup 6 0x1147bf9112a2ef096c19b829e825704a42de880507e2011498b812b073237046d380f10386019c95f84bd0a2e0a043f051138a3643ae2ef85509eff04a42de880507e2011498b869b1efd420e70a84fd1c8d16f62de8e9f8d3654522dec3f102521a6c2de83991bf3114c62745bd87e21a6c09486871bf2420c62792a11b3a3eec1b2810d0386105c14785bd1d3d37e647f8df8a1071a6c627821d210600e4343812907e201142298d9d1f76240408681c3082e0a3c2de931aa10704a434d83f11e593dfe27780391e5b0d946fc4eef8d9e306274fc687264a0874113822b0d3604a409586930d3219c41f880452542016c6e08e3903460cfc3668c591f3e3a7c2a884e30a06005c086806f038622fc4b78acf1a5e24ac9544e9f8d0e1a64040806f1d3e0434776c36520b93a7e1af905c9c73370414f84bd077209ba6e0c07100da0cdc14f8d3d0979365e1f880451e3a15542a981d90b3a2d56950930900b516f61f880450b7a03d428c851501f200e46cb8da68b7b0fc402285bd053e0dc40fa8b551b5e3a7c07982591b4e144c14e4daf84de01c40368dae96ab0d941af826f00da04322ded33d01ae0fc419f8337096a12ec84391ff231e3c7471c86710d3224041b2835f06c22d5401e84d70a2616f445f8f751b823a5e6218c5117ea30ec0d68c069c730fc46fc429d8072043410e8255053937e66ce8c4e9b5f033400b810c9abf03c40eb8ef29a571e043fb87ba977f0fa47b24b4d81960fbc34a925b028d2c9e4e190410b59270e1f98be48ba30d841c9911301960bcc02d43eb8b4a1a4431f42b591a224c2092c1ff120223fc75687df115a20ac11d8010809b1ba43798bbf0e1e2f0201ac1250cd900963848e37283e2f840128c4318a22ecc6278c49110a37bc4b38add184a2a6c15a8bf5006a1f9c1f58c570cf21cd43988b61265a270c61d877524262df419b804c87d700d43f38bf51c6e3144624941f0e12310c6f78add153629a44b38bb307d638dc6288c490e12310c6f78ae1150a2b7c55e8add153628645068967184a221448f8b3d164a2c04484834d0ba230ec3ba921329be2df439a8731265a0be419b804d16c20f2414a80df1c2210cc16e939700c22c9c6e68750964f01843a888cb0db22672026c687008a0fc4358829f0a0a08e43e7403597ea38dc6288c49283e1c246218def15ba2a6c4b38c25176601343388c570cf21cc45b089c3023a30ec9098afb006a2df2026ce3718a23124a0f8709188637bc56e8a9b14d2259c5d9804d07d72e6422983eb1876484c5be822b07ca0e4447f8eec87d72ecc3848e37283e1e043fb89c31e2a301ca3f85ed0996420c2828b610fc60f9c1f58f2b04cd013671b870918a23124621888512ce37bc56e8adb15be2af45708a8515362974612891f167a2c94580879512120d3481485d118761dd473f8afb1dce42242f68f2d0096013436d8fa126e1174671b8c5118921c246218def15ba29a44b387810fee270c78a8c0728fe3bbc26542b59c6e31446248709188637bc56e8a691432283462789670ba22e641a68b270ce219ec3498c0716c20f2406f8df701c63d8c2fc8df92316238c27f902701522cf4580837b056a079c7ac8c3a964f1ba471b8fdb13764a3c98e934b03222c424e1c7810fee06a671b9176834f06a40d383a48ba31ba430084530ba224c43c287af0a96389485a45d18dd218042298d2b1262140427c9013263a1ee4588942b216a08ec0b383631d2d0ad63c087f709fe1efc4e19026804b2f846278967188638dc6288c49110a30c448f941f0e1237bc56d8aa7197a0a8c88c8adf157a2b74423876f17662c94580869f184a0ad43e2802527b22fd484485d10fce2c9c7fb8b4d0e6a1cc46d4932d1e9a0be47948cff1292357c5e583551f1e0aa4156902920b6260c5018a4b065e232c2ed85dd0ac52d365fa8a691602301c62b85ed0996277c1ab8f888ba3221448f8def15b62a9c65e911915be2af456e8a8f108e1dbc463916f0f3a176c2738d2503d23dfa15acc49110a30c448f8def15b62a9c65e911915be2af456e8a9b108e316461d8ad7202e231c0498a8724260b4419785db098e0ad2012c6011862310c71b8c51123e3124442941f0e1237bc56d8aa722321564374823b15ba29a45478bb30d3e465c3f38ff7004a301c2e888e3120e2e648bf951b1bee2d82012cc490fce1cc46d4867b19c651a46d789bb012a00922e8c7c50c02310c71b8c51123e31244428aa722321564374823b0c2632f4423876f0e121a7c78a874528fe16ac2e88cc30fc61e8c12b820703d238e42298e25169a13c40354e39980e156430086e90d922c045cc92b3069a13c452a806b0bf243ac7c48e38a32f184c612891f110a37bc56d8aa722322b7c55e8add14d22a3c4238bb3118e176c661916f0f3e238c48382071732114ca8d8e2516c243d46038df722ff19c4574912d173145de398851d22d90fae1f58eeca2e71e043fc8f4ca2df1dbc423934f1bdd45966218ebd8ede3af4628514197422f645a783552281457e11687bca2b31fe4658514f8546415a4b9d22912e545065e98bdd122a3f143b78f4e85ff05b417f513790da236a881c4e30c4140ee07c903aa16307f4133443586e207d4137415992f6260c4cd89d1055210d40ac840ea13b1e345655067844a28aa82fc22b19be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0548453070e255439f8f75094a175c768849b110234dca9286cd0c462964674894118a1094e9b6828714c1047607b81db007a1a4c1f88045023a0cec19b805b025602ec14e90b5084e13bc6fd855109b2240c1af8387131504ae22980f107e201146ce8ef3210e0d940eb83352169047607b896508a6076c01e86870d261a6434d867101e20fc4022829f06e208e4103822b044e087402d812b1f763674779812311fe24041b2836103ae094c034832106323c5498d8505247e04749eb8c5927b24dcc7ba84351f4a21148b29360886b3dd462c93d926e624c42cc884327ae4d846218fa5108e3af2095c1db06e2089c02d821d07e2011414f80f708a600f405d81352a7637040958334884f114c2cf85a112610f065fb8c0918321b3c6c5433589de004c28990ea84a700f4343869901e2353c091807106420c7c296894c82570a04095826e83b703c41f880c503b23bca095c485082d048e1f88045086a0a7a07bc03d0d36313a01ec0f107e201140a181db02463a9c05d81d701ee04ac1e08253066a00f4213803d078203c475381d7008a0fc40a180c9100a45cc8bb80132391109e9d3912b0aa61ac42ce8cbf00b500f607b93a701e23a9c02283f1028602ec0ed8123019203dc09583c103ae094c19a803d0a2e136426b86f71342004c7f483370a0a072c895898b053e55842ec8227071e0e1c69e8ff506324e9402d84270b4220fc6278dfd27a6256c7ba8c09184e2ed45fb85ed187a19cc62287571e5e2f3a37bce37005e53a436191db22550cd6336851506690f0609580f11a860f040918045100a146c2aa85df00b612ee113833b06e10f0603880f11d4e075c1f88045078220646ab8cfd097644146c943c181ee313a095c0f7008a04ac9d38f6e825703c475381d7008a0fc40a180bb03b614b4129949f008a0fc40788ea703ae094c0ed812b0781094e10e825300210f0607b804507e203c40a180bb14e504ae29686090cd503de0788ea703ae01141f881430176032409181db08a60a7485a812b0bc603dc02d822706760dc44a8880510320f04a7489550e85178e28a85130a5b38dc3a2412b808a0fc4078814301760324091829d216a3a9c0eb81db0256145c28980131fd204744b2852c823b38dc0178f13023a089c4c5452d81e201141f8814301760324091829d216a3a9c0eb851300260cdc26d84d90a5a34f48da82968a5b03c402283f1028602ec0648123053a42d426d84d9236a01141f880f1028602ec0648123053a42d428a81db1d4e075c2898013066e114c4b089551eea268469785171fd24cfc26d84d70a0a0dc49a182970fce20441a5823906420c649ec884327ae310c9b08bf51a6e35e461d412b808a0fc4078814301760324091829d216a114c0ed866d01ee016c11391272686393c47f833b142e0dc4402826f06320e0c40b82f7008a09bc190831900e248fc9e68e1d06e21f9c408881918ae2fd40908ace81ef13bc2a9854f102e177c9e6859f126103c609580f1225203d407d80f9024614b414e80390a2a18248d8812b0bc603dc40c94e901e244a4091852d01ea0a7401c851512aa03e407d80450782259c3a143c180e2171c137854f224e13bc02d412387e20314086c1d91e3903ce6248c3b1912310a078c04507e204ac07b80f101e60d7c08683c1018a048c2968453053a4db4a1d8227051e016c25e84ef25aa144c793452da74e03da1e0c0f101ee20647dd8c4e821b04ac1f880c924ba190c82e85a32a3503c609583f101e2463c064925d03ae190ca8d810d0b463bb2078c0f7103204ac1f8804501e244bc08681231e5903c607b881910224f6499288170bc604ac1f8804500de01b407881c303ae071478e80a9018a16f402c8d950a0a14b42999145019a135c6d385a707821bdc62743c180322fd46fc83c11a5e1bfa6fccc570d9a4dcc1c186ff1a6e188c52c895519d23dd49118daf9e8a31426d3c1c30b7a07149928769293616a4627884518ae4f649b987e708a625546978c7b097a3dd46fe93d7064e0a3c9a18c4306962fd469b8a551d122ae46029443119136560e185bd10323654a1d84ef0a9e167c2d08c4f08a624c26cac8191b29365e69b8eef0c45365614e8c4e9a6f17bc2f68bfa853b08741b18453268503de2f1812b07e2011414e806f01f203dc0eb9561231e34dc00c91ca9a6f0a7409583f103ae3c74a1d80450bc603146fc855309ae01bc07c912b01ee262c113805b0b3e526c1c785e5070e463c06b8d052a2a315c99f8c4f1eea549474b429d82560fc40228d371b2e34146ca8da70a32144c796829c9b2b04ac6cb85e307e2011419b8371053e087412c8daf01ea145433186651e3534de2f1812b07e2011406480bb018a048c6ca943b1bf2154c28985151b4e043419b8d369b2b006410e8f2b1b2a004414e8519239137e6a1d84ef2542016c19d8e388bc704ac1f88045100a4c5c8bb85e31b4e146c6cb85550aa6032405d943b0b9213cc69d8d4b1a8a04322f1c80507e2011498b812b01e2070c0eb80671e3a145c06285550aa616742ded2a10a0732dc02d412b8d36140c0378df90255140e02283f10b7a20148bb8e9f02521a1c34986990d36369c28d8f7f2542140c1cc82810fc223fc82e4503900a45dc6d3851b210636cc086801706ca367428185510bc625ba7bfc5bd100a) (q (ReplayFast.packedGroup 6 0x2f4c007890300862dac79b8ebd15ba2a6c5e98bdf162e2bc41b08ecb17b640dc5438ec31446383c282823912fe2e8494a9179148209ec246850d0b563872765c67d0a3a200471d8ec99ede1ac275ecbdf1bde24e45ee8789206d3656487890b17422f6c1eb8ac895032f641b086bf17a22f5436789050cf21c3c2f7892115021d442ec8ebd14b233a451b90150d52243c485890d02922e845ed8bd3085e0f5c6ca847707213af630f862309c602a41c991071d73246448d8556950317bc367836115062a0453f8a5d14a633a431190150152243c1c98e9f87ae2e823dac7b5284900ee6ba8689007603ec29d866c960f249458344e590be1e0c2724e978ff21e043f04e8998f624c2740c6cf0bde0ca2730c9111d021f3272bc90d21661c747e44e398426388a70ed32d238a25848e64e0b8de619026ffc68b0de641ea6fdc80119dd34ee36e89749463190c2d18e928e5f1a548e746f18de228c2340c51d239234ec00c84d316561f8434083210e5d37e61af924e9b6719940e28f4c9b4f0d7c1f491791a02260613188a48b7324842dc893880770fbc1af89811fb206e401d4d9590060d7c96392df0bc1364e28e8e13080a17248b64d8b8f0234646bcd23b0fc135ae021855695cb3184291825d0ff21e047568fab2422216c1b48eb320b22b926afc5a3072e48a431e87009a9f0f8479c48938abe224c4124d4d8c0613e4322889f0f812ede38a8e37176d352e3468d6a9a8701543824d37902e2d6267ecc2719e3314c3878c1899b324348d64c718f1a31c467f806b24c132fe30189029913070c8bc48a5959602544524c6d86be0f5c78a8ea522f227bc1318833002e353232fd2a50d8a1b2432f85cd04a5317656e8a19209503561b08903192a03525e4c7151a8e33742654bc58e3a132a5e1c42f085206fc8324ba797a617b48a04a93952634dc5f34acf91762ee240ac81515b92a4e69b8eca94e722ec7b949a192ba1b724a6cadd14d21944604481594d21f5a0aec36502ba5032403c90f12762b7452e862117a103fe30580ff19e219a23e5c81519d91d669138c53190224e237bcecf23a210aa29bcba90e1e2e9a007c67d129e257c40c891d1bca0f8437b800e804f33e44878ba0801f003c27f881921fa1be44958a92801f19f440c891d07c233b46f28961129e25742ff800f21fa190c7ed92f10df61be44108015002e025404c948b1992240c28292150e121e4c9bc8758801f20646f2867d19da24741f0895d001e335428c894f1992257c28280270e86070424f84fb09e225843e592710a6e10aa3e5ccc90e1233542828758804f1c2427d8961129e19f42ff89bb129a1cd44109013004e1d665f28dff15ba2a6c3e589230eb11f2e5e48bc3150e2f123acc8bb17b62f6472b8bde804f201c93887cb18aa128a007c67d103224741f08ced1bca003c4dd86e90eb2071416f400f9032379433e8ced123a0f8427883c512c225742ff89a1252a14bc00780550dfa3a4c8cf90e528760b7c0368345255e009a04fc4871316013675c8bb8804f1bf449889030f223ac2007c4fb13424a5490a90db1c8a13c44b0894f00b6009c8cf80ff013e003c539892f18aa1272013ce4501ae253c4b0867d0bfe3d440138641125e24aca44894517ca121c7058a1915ba013461a4a73a1b6035c4a793cb12c217fc00a919f01fe027c007892b1d9e240c5f287931ef23dc44408e0b14322b74a59804d9d7201324d0c0d7129e257c4b0867d0bfe1c240e282df020a1d0c3208071125e128c7308be51bfe262e56e8a191c1525be48f8921182525161b6894492a3258c02d4379920e0de24a6c9bb0dd2336240bc0e3122a19dc85646f7a1ea338c71d809501fe26ec3a18f6f0baa0a2c95a4699909e45c22dec22d00b5167612e8cda8ad321a4991453786de317225dc20706e9073e36981ce85af333c464918705ae09cc10b412182422fd2252cbed181e1b3c60e448b9832309c3678bf689131df452a44359efa0324213c92f1eaa13ec323429d8f120a3e40185e0850f426c2bf4253838a14b20edd1a5286905de2d18700826b1e046a58c61090a32e207bc11d189d00f6078804507e245dc00984af096236cc14f83711f8242840e1847f0916071c0df86710d361a643498687027a434c4b780f7046a1e0408e803d2a7604ae28b84f30aa1047602d8b111d9103de054805900aa08a40698017013648e42a887d90fb648fc2bf8eb70d963dd407b8adb1b5d03de9ec8a5b17ea048469b862281e325ac4b28c4e807b0fc405c8d5e802700f434d8c4f03b603c402d801307e20114402931722ee109c09580bb216a145c277855081e3004c40284ba8027076c01e86870d261a6434d80f107e2011407b845312ca047440885410a8e14dc0098b5500b602ec09a8227224e0a742de92c31ca5004e22983f1002636748438365216a0cd42cc8c6c802753a43f3845307e202ec09a829d216a004c19b84bd06460c6c2448f75050e1e3c91f401381760a7485a813527b253a4229937307e2094c137801312aa1cfc1478d6d052e05dc25781c8851f53a44aa8f7500de22fc02c87e7051e12f423f828718f615c49544287a7b24dcc6218c49187630c483a8c50802702ec14e90b5026a0164229867107e2004c0b98569066a4094147828709790cd647f890109c10a1e23380bb216a) (ReplayFast.packedGroup 6 0x169c70a8e4707ca254412b821d0f1a081419f8877105a053c627433f8ffe0cfc14c4e15818618143224cbfa5aa4b2a4a8c06704b622763c58cbe90b70f947b292a112a1096e47f836306ca201442d84f104b6201444e8e4710ee0d941b188ff10b6145c46887dc84b7201444e836506c623fc42d890107ca25942788e471c2a21ec179825a9c2b240447f8e1484b721ec19d829904b6145c6c787dd213638dc45e4e7b98a22d8460b8bb31796301c38e85f51dd63cea44ec89d06c62404061878910b613c428b8d8f10561f7270ac59b1b1d22763c488051c2a263473d92511139385648086050c06528410e885a913b0f949228e1520ba21fc44e90f29cf70f949228ddb0df23674843890106ca4324717c4f10c8938960d181bf097936560b086c899bb1c7460c4ccd8f0e0e7c7b64c7398661fbc5bf4c61923a4a5c7b7434385c60d0a626d485265e1b2261fc3d51fb12eb6345907a966308e42df4acd83ea099a459d0af19ba42ca39bc1eb1979126671b8be481ff125c24c88b31c39006e28e878917ba247c3c6878b003623fc47e89331002045c3428709123a522c33583c501fe035c080809d1742243c49c8add1432412c5dc873700e231545f1895f125e1d0c74986be932b414c42147659f562b9412e8c611972070c1df852325f1056e92f815a861b24e4186893c8a6b20446a843eb901a2b0427f91070aae1d9432c864711fa39ea0d8c4991c3903562d2863e815b01c4251406981aa0fac3e2806b00d200544ae894f12c2257c29a8361089202b40d88043132a2b3462a8e2f1282217c3c18d71002a02b4134809b01420e4c66989191236128c3dd806f16612b3603581b112be14d42248361015a010c0348163012e2c441c991991232246c380859f0b46155a4cac53508920d840568043036201ac034801512be182c4818d711282058c04b8b11072642148cc891912361ec4380859f0aad25061b08449085e126c02a894087d701a44b0836107d6182c48180d50f022f6a4a0c05905d21c048cc43eb92c20fac5e9461187ae0e4a1f5c95f129e01ac7ba806912c214d41b0844901aa2f940d88bd517b61e0472580a5013638bc1c9846707ae205485741b180d20d842248605018638941c9822d12361be4320406b80d2005c00a894f12c200ac3008941195a44eca2681b1202501a606a8361089201a41c9891b07d501a6034919910ea217c224836100d61afc422895d129e25844af8535015250cc2178c551c5e126c151846700321e1ca9a822503fa0f5c48c87bf0946324427181c30c2233449e585d117ca25bc403c48712762b6c553905717b917465ad8c3f18222fbc5d68c1f090e248433c86cf100d0fae29a844906c202b4021806923320e4c8428919044a1ee43d78067120613642a9406b80d24664224806b162221cc06585d1210a246c3dc864680d701ac034919912ba0d8422489950d220fac02d887b01960b0c86643eb8a6a16942d08fdb07d6010c85b8acc932b01ac034919912ba253c4b0895f06c21124891842f037e26541c985d121da1694540c6911fb526561b0842f037e0f5c883891912362f0c251932700e24f3426d88fd0bfe1f7c89544db8c7e19042d288b680d701a48cc887501a901a64ae894f12c2257c29a8361089224ac4a090cf00d61be437e89950df60b9415b804307220e5c6af806707ae246c3198069120601bc26d90ca80d725cc0fb82e500ce2a040cf806b07261e1448c914b0f752a0603380cf00b60e4c86685a31232553a4a0c6e9005501ae02a819f219901a61b0817318aa128c717406780d601a40338e1c927f0d842248e9e8abb2504473893e8a6b554c06ac95d129e25844af836108922f5c5788b1717b22f945ef80d507de43e41c883930d7e2f4410380a917aa1b3c482870f0bde24848b08bdb206e1db43f4890b12722b7456d8a8f14ba2a6c4ef8a530f42188c7618a8703da368435384e70ce616d428680911f0903564b0895d129e2f944af8bd708922d3c54080d517aa1c3c4908d950d9a46641f58f37159a0f5c48d8ba10aba14d43028ccc8abb243c02b80551d62032c2ae82311d2619046c08bd30bd62b7433b8c728a6b25844a78be5121e24844af8bd70e1e0d8481c8c7b1272313456e853514d2240c40b85ff17a52b361b0844907220e4c566847701963a7e93d912287d70d8422483ed220a258c1c985d10186032c4328e9b02e601b40df82c722450356224896112be2f5c4a78be5169e2a043748601233203541f683eb0ba10356224896112be2f5c4a78be512ba2d3c5408f371da22f4c38a86910dd246643008961129e2f9422489bb1fb6030c06585a501aa31ec2e88c4d1d3d3b4602186e9233225844a78be512ba257c224867d21fa3a4c2d280cb1d96174463d83d717420ccc3848c4c9b2b11244b0895f17ae253c5f28b4f15020d8438789211da2365456d8a530d523bb40a48bd3085e3154717800f08ee127c1c883d709453bb656e8a690d223bb46ab8817174136564b0894f17ca36544ae8bdf06c237bc49c893d1d7a2f7481b8467120636044008d2f014a180c42d4eed8cee2484387836115ba2b6c5348a53102e42cc3548ba101ae05241eb8cd313de10bc56481fd21313b464b0894f17ca24844af8bd70e1e11244ae8b4f15022f641b085eb11ea23ac2fa85fd0bf6))) (q (q (ReplayFast.packedGroup 6 0x15c22d8393017e019c82e865a8e4f24cc89588c10e4e238c46e88df0f021e0c2d6848722363dd449c80d722cb2b74534865317a5457e8de90f7aaa64524499895f00d2237c87b8961159e2f5c38a88151a8d43de4b08bd293472b6c5128a53154e000c35390eb21ee157c4d1509baaaa426c5a2514b9c86152a8a4c9612277253c5f2512ba20a44a66249127989625845ef5105945e43e636e8c4ea1eb1e1c11750f38c1639e2876c36306ca019a517c95d060d268e6469095134628bc47288df087610340a990e4a1d7238446f884b0552209a872c8e511be266c4d18faf134e28bc155843b0815433e06283d50725357e6af8930a1970d9405f8396a19302fc03350b790ea457a85ac52b0fc1421e7218cb2a10750cc1c9507992c24e9283bcff117e91d5e3878756a0eb16f41c8505d8256145c04085c91a3141661b08365244613440335039901a0472812c70f0d4e43fc4a84ff197ee3f9e4b08bd096d31fd45b44fc991ba238435a4fc186de019a7d2c69115a93e2e5a285cf1079356e48e881312e91f5600c80152a761f543de403b86be0f8c7ec91ab1ab600ea7c2c0151bba43bc2e988bc9eff182c7464f7d837206dc1e14bb1900a0f8448e88c78d2e25d2444c7e9111253044634b5f96be2ec460280e30cea22ca056c06f01593dce342860b0cd13dc61b0842e8dff1bfc0d14f4f86aa3d3c7b94f6d91fa3c9641e85cf1081344e4558f24961f23f430486070e1720f4421859b0af917a61b085e9087a0fa423b8393085232fc217847b08fa3874a198e450bfe344a305c60b0c12019a32ac6510caa1c2c5874edb920212ac1f484b307ea20842154c77891a41da5c1c3d7237239a403494c518da2e0a2b2c06f00e21282066c69b008a20649c88edb002e474c03780cd0d610d064d0916110320d7c96392cb04ba45240e182270942428c19183410fc507b663b92a480f31db427384e900462a6c2f7892112163b0c4438a8713be00cc49c81ed15b62b7c5298aa7157a36843538079012216d44c189f7149615944238ad7197a36e466342d78fd24eb442882d686a70d4c1ae8b8f00d22f027aec0d719a53d461b791689e9b34245c3806917c53cb61f68d0687571afc37f80691e5a2e1c7968bd70d7e3cb45ea86bf0d9a1bfc796895d1e9a3d447ae894f17ca0eac2f78921080a3af667a8b4e880b296467486851aae2e84487893929663af444084049ebb21ac7a64f519e5a2f427a6c6bf0dfe253c4ae8f2d00d21b349678be5170e2f447ba8bd517ae2f4c7a68add14ba36ec5a74f4d921a438485784671e9a0e6c6424f4d97423ccc81b44a3885e10a40df84a29e5f221c8704c8597a62e1c5d08c85169d3cb635f89610dfd3c9e3468e8f0c8241e4060c0c100cd3c6e93b842a9cdb0d347364f13a29a32b403347598eb230f2777c5ad189d196e1eb8f2b04560e7c1af911b1ac2041c32d8e64873f0d7c1eb911b00da070c134917882533cac1af940503ba446c0948095287645241cf84f90f7d07763c08da30f7a1694886419983320772776c2c32a2d3bae3bb8fe69dd31814301806711fa3b4627f8f0c9d3f1e341308f5d0fbd1cb63c585230cce1cb46d9c66b1b66199a747d2372581391e3de87bb045a140402d4e258f021fdc70a4e1985e608c270ac6bd1e99332e4808cca9b5f1e244548995238d32fe23f842895d722ac4568e1c91ab487c18d889d88fe38720cbc013032d1a7697587e5050234f229bcc51180e395c60b433f8fbe3ab445e4197900a065a0e9c60f0c1a019a0cbc96512aa114c12d83e5067e065c0e98b210a6e23fc1af83650ffe4bac8b6806f0d7a2a2229bc45307ca2c84495896712ca25544b0825b1b3a0e444818e8d015250cc179878b27b23a6c180943b290a4b9414487090a6e2b7452e8c2516c2048460b8bf50cf23fc229bd41f1b5d0a2628e866e83a70f9447e89010c16493c6ce8eb1019d065e495845307ca1e2463d81d3017e065c1c88903043a1824864419798f624ac0e98197017e02a43c4898d12ce25944aa896108a6096c1f2890106c60d841af838721924baca0f952d113a1f743f0806f110220ac27084e3050212f414486b10ce21a7456e88d518a23de449d94a70a6d25467bc893891ab31449128e188d3b2974090862117e90a060e38e8e83a71e244c68c7b08a60f941cc8393210e0d841b290c925d622743f081d30502389219fc92b12aa2584229825b07ca2bac19f878918f6263434e8393210e3eec1b08365219222740e981a302c239ea34ec25b12c20cfc4aa8aeb12560f9434e890106c20d7c1c3952d1cf522763c48e1d12d23e2a34ec33f18f602fc0c8878904b625844aa8aeb08a60f941c88903043a28ac86484d90fba1f84416825d085e39ea19fc33f12ca2554229825b07ca1a7444e8781249d227672384f30ffd1a76758938910f50cfe4b289550b4a166c432869d067e23fc48088d50ffd0cfe02c869d00e2219480c82c70b36015c12d8961125625541f28d9d019e0254972833e8d3b096c4b088650b42166c2d2805712ce1a744aa8aeb1256259422983e5197e153428b87ff1b3a0e44a1980cf043a026c74d86c91cf51ffe47f836306ca3ba219fcaeb08a63674a1980cf085e026ca428e7a84b70f9412d885b0b4a169c70a833f08a60e4410e889d00cd0cfe12d885b0b4a) (ReplayFast.packedGroup 6 0x45c2ea8db2855f0d842249085085e025c0c8893e84d716dc15789f9149e018c390840682430d9c95583ba81bf014c319893080a741dc48480df189e2e6409087af08a6014c0bbc35f26fd014e13580df189e41dc4848b990f5e114c09087cf27b244ac029887302ee1dfc3e08c4311fe1e043c39257072e30eca74809712aa220c60b89410f6231420bbc0df27b2313c029887300ae09ac83b890917321ebc22981210f9e1ecc0bb8d5e80a7037c627907712122e643d7845302421f3c9ec8aad11fe014c1288f4909361c02029d07701be24245cc8aad06c22f2c1b289011766313c3d793d92256230447088dd1886014c4228b1118ce25545268c51110a11b462386b5182e1564012816123d1319e06f80531256313a623d12b110a1ec2556c0df189e41dc4848b990f5e114c09087cf27b2502c1c883e728662abc8638aac955f217c3c1877f1e92357a556c7af20ee242406f8b990242502c627845307220f9ca1993d91886014c4228b1124522932029c0df189e1ebc4aa826b0f5e41dc48480df1732313c9ec912b18a222143d88c17270600b4029878128ed09ae06f8c4f20ee24245cc87af08a604843e793d9225623041858aad0f7a1f0c47e88ff0f02495c27e8d5f28160e4404b8095142e12ac0128d2f1dbe19bc1354aada0ee037c9ec8c4f12122e6409087af0616114c4228873162221d450b90cb24ae1efc279806706c63caca0592291cce50cc8638a4da256037c6218c4f0f5e255462888851766230447088dd17961ec42368c170d6a0094a8749a3910a38ca4c5cd790fb905de58888ff0f8205dc49847af81be2f8224dc45b00aa217c128877f245210ee1b19058858b114c5f0412181be313c9c9849b01be4f6483b8909173208941168c4f225631440908881110e221461d8c430f02217c20d9555107a0b140388b451a55048606f90770f9e3094628849b12122e6462793d911c6237446f843b1886217c3c1841b2aaa305c0908559204910ee40e912b01be41dc628849b179624245cc93d9045a313c46088e111ba1ebc229843b0f6224041af8c1717660094650846d0d8624c42ac88450d691ebe06f87cf2a4510ee06f90770f9e126c4848b9927b208b462784530f62305c65089310f5e10ec76b935492a30f2c46cc2450b7d10ee06f87cf20ee24245cc93d9045a313c229849b0f62305c650893110e6399ca148b61162205ec422912b184a2f2c5928b01167a239447188e111ba237c6f78add15b62b845348a25154e2a148758825104e156415588070db240144c38a2d0876236484a90e5081a3e540a48c070c0e1b2246cc0df0f9e50a49ec87af11c623742da86511dae301a403c7531cc61d423d8d12b01be41dc3e78c2517962c945808b3d1212238c46e88df0d3e1b3c38789a312a1126e06f93d920ee24245cc8225045a1f3c6128c4f2256230447188e111be11241b0849b10be21cc74d8c4318ce22dc0a48c1702420e4c3d8897718a212ac387888505da1aa44ff8aac8f63037c9ca449b81be2f8447090772256037c9ec8c4f12122e643e787b1045a46646508c1706c211241158b7d044a309446e88df12aa314438788071a5e126c23384ab127a0e4c56e819f1536016c2d185990f7620ec3fb87e7110230ec70780731765201e06f90770f9e30946278909173246646508c170e1e1b3489588e311ba237c0a481950d52016c529859915b624e46f788811076310a3d8c22d2332328460b844904562df41128c250f021e0c92b87b11876310c24d8807012e2f844aa8fbb18a22ecc3878c46900f1f9c3f687c304562df23e7caaf01bf037c83b890517b241e406fc0df284641dc4848a4c8f6b038c1e58df71c02412a2d5c8d9223d11e61fb85b281bf554c06f41299c0e383a06fc12901be36d4132c3e917c5037e0948be302522d8c1f4953512da04a44ad8c09184e4da409483e912b6314c83b86750f6a2dfc5948b41160a44ac48488e311ba037c5da835f04ca2b7456d8ae114d228945538a850ca2408c7ca939721d2141406b911b13de34b468c92d5179a22042d588ab188a43ac8724265901a04a489588dd11be351c88f893908ce3114440888722f227bc3c18c3d04ca43bc07e8d9a81bf41dc33a8b29168244ac47288e311ba237c0718df7079629bc5348a1f15ba412c06f8fc5074e24e423c82391102431461e47b5901a04a489588e311ba237c1f6822b259e3ce41778db516c619c46138c0917c6256c2938c5326d21ed43298a6915ba351c88f9331188a1e0c6fc47b581ae038c5da92c3094e27ba32ec60b120505763da8f82825304a4034912b11822034aa98db50d0a257c1e283e9220e0f5c4a7905f21ee457c28285190a2a52e43e78d71100e035c334874303824c3466692190cba05741c68b111abe1f0a403cacf2256230446e88df17ca262c58947cf959e44ac46088e111ba237c47e860b044a0c2c66f87bd0f7e0e5c5f2884509c602a42438b130ba22b744038a9b054632d43e7515f9d921ac4333866d00de492a87bc685101a384c28e80750b921ac282fcdb507ae1a14aa9880d00d216b45a5878103520cca3d3c52326191c9e87f86a8825343dc1eb835f22be54d409487f5101e1e9c1cf911b020e02844814129a1ee0f5c8af953512be25841af9149225623046b0905f0252010c11687272072)) (q (ReplayFast.packedGroup 6 0x17342e586c5013a19bc54888030fc609745678eb7040610cc498884511462f92101c06b1c6e44020b8c59b1a61053e4af896101fa183c03585ad1c6e00ac3c0818d1c96240c05186c90d8a080c809805716d103f64b0806b0b5a25bc0b88e37005603f43fa814f1622192c65389310f7a240c8338ea8829f01ac2d680fd0fea25bc0b88e370056014c0a7828300320c5c35e8ead12be1b0c36381ff04c654ec303819103263adc1cb94a2862f257403585ad02e203f44b7814f0086015c4af80811c2638dc035817101fa16b4141895f0fea25bc0a7802b00a64fac18b86c320de24040b08e1d11423a7c75982250a5f3adca51431782e2257403585ad12de03f4141801912be1fd418b93411c6e00ac02987450e1214b478a823b03760584a3f8f850bd6068c8628eb7159e2f945e880a92a7624f46d1900915b90c5e4ae806b0b5a1fd471b8193125a1b1c3de8f1503ea51fc86242838fea25bc0338a2b04761b0c70a86bd0a460a0a0a7c95d00d616b43fa8e371282053c515823b0d861af4141c95f0a59053e3fa821f2032095c65d8f0d029e14bc45e8317053503f64ae806b0b5a25bc0b88e37005603f44af856b1d6224c40c986c70d921984303860d1e2a019ca3f8ea51d663adc14194028ad738dc035802b01fa257c2d6896f02e2192c76b89030ad64fac458860d2806019c75b8eb3274612824b7c78b0f1a019a2b5c95d00d616b44018e370056192c76b8903116228ac80c8257117a053a07ec17112ba01ac2d68e3700561694067864b01fa07842b545a580ae3ac4a5d40fd82e201ac2d68e370056192c07e856b80ce18345b240fd82e238dc035802b0c96033c02185ad192a49fc02d80fd12620e4c2d285a11d7103f603580cf0b5a05c471b802b0c96325493f805b1002257403585ad1c6e00ac3258c950bd61e3476b805301fa257c9a08b83159e2f445eb8be5116215ac03786bd1bd915ae75b874522da22f4282852b0fbe2f2448e8239078a15aa458ce3700da3c546f640fd925a03f22b5cba5206622c207ec95d00d616b471b802b0c9632542f5878d1dae010c029874512be16a45c18acf0ad624741e280fc91633d3c5de456b8a62444c8b6417192ba01ac2d68e37005622c4498896112de117402b856f1d52033c03387ff0f1a07842cb8b6902e107861f68c5e82e3257471b806b0b5a25bc22e856b0ade019c3c688b112be24c401589611d521ffc76b8c950d821aec02b85590e8a2e0c24e89b31c3a29ec13081e117ca22040268bd915ba2b6c5348aa702e244645ee496f80d62b0a458c95d00d616b471b859b1002117622e8b9f18e20a1a3a7c523165511762e788bd28a601b467f896886df0674178838f08b901ae0358a81245e4042035ca810dd225845ee895f17ae25745ef8e3717ca22c45e9911f15ba2a3c1b7806b170e1804271931d02ce1d3c5ec8907108e39f45ed8a7709e2019a458c6e912c22f744ae8bdf00d62e1c4af800f0cfa43f47498b6b12de4c7405480c702da077c3a788b117b22e84483821314da34fa458c0fb116125be3748601212d0dbe374801506dd22c61f1891d0a8a05123a2ce37210225843a2474f8a022c44939474597ba247c5f2436f8c0238dc0b7836f195a3e1c78a874524120e8a147c90111fa0a3a319cb4f170e0f345b5458197a23af45eb409f813e30820f0c325040a0bac0f0453f8c160afc5874291915e22c470e428384ae053a13dc34d1d01027e5568bf0808f203c6f280470c12006400b8d070d0a14541f086670cd607144b840479b12011c4a08961101e45244998d070506027c24e831f1ca60db43c381fd1b06128a04fc0471a0e0a0c6c4880f04f61e1c0fe81ff013e370c3de427b808e341c145880f12be36246f2895d0d0a457c28c800f128216b4305826f00ce0a44036831926421d0c7228f72808f3624023809f0c160a4204fc9411e5a09ec620800f12ba16b44b0880f1bca257c029821f061618cc5ee9149013e4ec4243804d0bd62b7452e89df0eea2a22202d263170d0a464a08f2d04f6003c4ae85ad12c2203c6f2895f1a0e1a1404f878310be0c2c3dd82912aaa13f490a915e813f257400791490b5a341c1e286851882014c04f8bdd01ae19a43848bdb1cfe17bc5ea427b801e3f9a023c00f128225844078de5008e1e0c202827b17a110164af874e84f7003c2d68bdd1e9a09ec5ea90e7169d0af63878ee284f7003c2d68bd512ba249489d870f0809011e034800f12ba25042d68961101e37944af8f5100ce32cc1b6821f040a295c2f5830b0f7e1ef41518047057a341c342811d09fa2114496829b129e270c1f085810a5e14fc381848712de4ec413d8e1d0bae1c24a658add15b629745538a4f1512415c6108aad96ba304c8738b9495132d6c6088c1f25ee2e4a527cbef20ae2fc213dc15f04f610ac0e1866c949b095c66d49f98e7a22f40378a8892831e0428e8d191976182c203473d8e7a51fa3e7c35f06ca4bac4c547b38abe49aa3d8cbe5121a2f4a3d7cc110bde2fba390cb710bde2db235ac46d1f89029e05380668407080c36486c50b9a15fc3c58e5881fb45045dc403981fa00e2057c0af185224345fe40af9f2e02bc5b5890d1716455c5a940af815e2e72319d291178e24a460945b787da0e4a24dc05317762f9c5d1938b14f1101e34288010a3a) (ReplayFast.packedGroup 6 0x3ec1f1836718c6118c29d8d7e8a4b27d427f84af92563ee4588447988b62c7a231c3bd028a050c85080c703bd11761a682132091101e4008d0d00fe03d607a92be880b200428e8d450fc22204598431787c603ec18b89011b1a182a18bc3e30d123fac63185250516071c18b88ff114d0a2e45c828a862f1a2463185251fd6071c4538cb906d20dac34e4299a5a612143f08e150772410a145d2eb0cca3aca143c51d0e723774305807e846b003c0b84223947228f44f989a712f6014466387110bfa000a0f0c60124be18fc320931d09f622da07ec0c91f8500ae40c801b00560fcc5f1402b8036009c01581e104464ff400d93ab1bfa03f461942239466009a0f0c0270d1a24720d4ce8b0b86011458441718cfa05ae48e814f87e625d207ec01b1c6e314c9dd86130d3e1d1407e814f26d103f66258c3d0fd2311463f916f15ba2b6c56f8a9b154e2af444480fc829f006c6258c3d0fd238dc62993cf188a4eec309869f0e8a1c242d892950a0a2a1c57e8a99154e03f66618f048057009c348802a819f10145d040a397522edc5d240958c020254365940925e100ae82083f30055027634a83f72081009e2d68479004d01fe2038d44804f009c4b5802a804f009c015c01b17c5009e4b68d0901460fcc03f860f002a009c2d688031c6e00ac00d8745013a09741b592e50532410485d82350d5e197a051c3f30b5a38dc015801b0e8a25b425780a311fe3afc06740a380fe16b471b802b00361d1405180cf9a0e0272051c80306d6178204ed34101390256307801700de05aa03fc5ad012a200c03f8e370b5a025406780a312de03f428b90d481fb16b4401896f1c6e14a445e40cf803225bc40192eb0e9e43543f0825d13f1028e00d8e37012a16b44b7880300561d1428b93410fc2097404e40958b5a25bc00d8027100638dc015874500ce406412b8cbb0fbe22f44a4806d012a14749a081071d66027204ac5ad00ce095c4b78cdb0b5a200c4b7806704ae1f7c4408e370056041c4b686971d662c9c5678eb7127601ae56e8a1928b5009e2d688031c6e268488483ed004e25bc03586bd22da14e428b931700cd01ae013806b1c6e16b404a86c7258a3fec051406b8b5a26844018e3708ba01ac02b80cf0145025601385ad1342200c71b9433014601ac71b85ad004e50cc051860d012a25bc00d91d71b1d028e4d087ff03c2019a04ac5ad0d2e4422035ce370ade1172013c3ed0b5a442471b802b0036183c1b280270eba1d8c4b684630d89009e00d8e3718a616b4013801506ca028c8668095258e38dc015801b01fa01ac5e640fd80362ed2035c5ad221219c400d83ed1c6e014c3a2890f1a0e36b45b1936900d5028e00d8e370b5a26844ba91090ce20fb40158745094e4b2c683809d98a63adc9b480531e8a2b7453487fb1b5a2d8c5da806ba70229e4604402787da16b48848803134238dc015801b00b2089c013836526de4a844634027844e015402c8e371d42033c22e8b550c961d8c4ba401b80d6009c65080fd0146006c22c809d044e0fb49b7839906ca4b1204ec06b0b5a200407e804300d6009c65080a3003611640b889610dc625742d68e37005602740a7890312de06a4a628c6d246a50cc3ec8f9f0d9506a6013806b12ba38dc01586e312c2027407e8acf1d6e2f7c5e88be504062b745a78bd3174229a46e4414f9c6e23fc1b187ff06be145c4c540af91fe0d8c3e740a381fa009c37686e30dde32844ae806b0b5a38dc01587f50f0221d43dd8223029e28ac0218903014643dc05740a3945638dc05184cf286245b2051ca2b050e019c05186ca815f3c5435e8e1d28fe45b43ef84cf25f2099a00dc961004e1b8c03585ad1c6e00ac05788032292006c1a58c410bc20f84147896f1d7e4a946c4856504a6376200dc95d00d616b4057880312c2009c37180fd1c6e2f6436680530e8a2f745e88b4f17ae2e1c81a876f0516181c00d81a9022d0a2e3d88bd30bda137a057c961004e1b8c07e8e3700d600ac5ec86cd0c66500c47588ed013a02ba07ec0270dc603f20b8c9010c1a183c4b9822100cd053e3c08b80804f257c01380fd80d616b471b802b00a61c4c8b085b3259e0f8c297809d92ba01ac2d688010c0e045c39c81a8804f257403585ad1c6e00ac07e801712c2257c0a780270ffe0274567817107da279c6838eb717be0c5c0a48097051610cc2db43179c6e01ac015896112be25742d680fd029e009c00b87ff013a2b3c0b889e707da341c75b860f17be080c56e8a690d8a1c243eb428b84062b6c5128bb91d762e82101d04f17b905c6035895d0b5a03f44b0895f029e009c71b80170ffe02743078e4b002a05c448b891b159650cc36287090e723adc5f2881519f105c671b806b00562b3c2d680530e8a200439c891d078a2f445d38bb8813b183c00b80151c6e00ac1eb8171114a0274401865f19d905c671b89ef19a6483c6ac402792be258407e860f00d616b471b802b02e21b2411d86c3014602740b289030406009a141c3e12081080e71b8801040622c42968ea523023182101d04519a1009e3b5870912ba01ac2d68e3700561d140138731100237ec28e873919a21a1414586b0804f31040298eb717ca2f4c0138add13be17b45e8417192c2257c71b806b0056053c07e860f002e25742d6855908c247640b894530afe)))) (q (q (q (ReplayFast.packedGroup 6 0xb5a256c3670959126e99f849a91131fa48524405921e101222ec90708b90d06949834089bf242426f41798ad605e2431c6731791215e3b6888890671c5466c482ba762524a2dfc90f0b7d06b648581ac8fff030ca4347fb80a64dd20adc60102b51f8e1cd8a728fb3243c7c747cfa1da20ca3b1c0531d211d864858f2e8d6b0d5435a47599202313239cc77511251cb64898c928e57243485c4717921a2f12388c9150e2d1c1e3048fdc8dff0da44d7437d92120df2220c169088119e633c93968deb1fa49d646e383a650b2370ce6b0cbd15ae300856a8d830d7c86746bb8c121cb2357c90d21c118363068a348d3b182ca5546558c0246e2302c36718ed152e1af8c3e8a7f22a4702436b99f6030a068c60306d5030e1b480d080cf030c033416382c6019a0b4c16900cd04060808066817302e403340bd817a019a05dc0bb00cd05be0b7806681330264033409b8136019a1b5c60500cd025e04b806681a30dac03340a18142019a041c08300cd005e00b80d081a7005c0694173802e05ca00ac01502e5041600a8104820f0054083449d803e17b43098053004618920aec5190d0e19b2090c56509420c8c29f40bf90be313c008c01110be215c05f80a5024205749e28be307e6256caae8f750916043c99e8741193a1d620aec121014a203c05f801110be215c6f2815d173630645fb8c2716c6439c52c8ce9297a07569dd8cf10eb1057642f93c4824302944078ee91f4902967c180a50242057437a849d0bfe2eb20c7c939296a505a0aec15d10ae217c2a5897482bb1abc090c053014a217c2a580bf10c63e0c430885708d62f8c1ee847b26ae49dc0c781210979029642f80110a96489c05f8857014a4f2c6298b9b187a2ed45bf8c810d39053e5448bee814b1aec029846702ba152c9e580bf10be203405292b110c21e0c93b8ee10caa35c2052c6bb08ce05742a580bf0022218442f88570f0602946da860b09663b840a740a586b224044068e431fbe13cc03380a51e36489c0ea44b99af612e4259896d0dfd1aee0ae86af901a1a4427f8fa506b217fc0218f668d3b0d341e388d88d2f06e40d1468f97aa17bc5e8465b98021fb45b746559a3a197a2a5c95b02b913664068fde893b46f4406869109fe010c7b38fa4821344d4084413f818e1a5409f40bf90be52f405f445f969e2dac1e58ba086cb2bfc6d2806686131c745e940bf817e0572092ca690ca902fe3c1812506c22184720911110be00444318f8310ae2efc1f48e172a6a0e4c05f88b712da019c217842b106220b423388d5279654d472684d90c161cfc2eb85d918a63dd42458053244e43c461e8bf7184e30245b18add190228fc3aa4125824a05741f48ac082bb217c5f1412590be2f8c092836306ca019c25f835f27960d2c029885f0022489c42b879507d22c146258c5316522f3461e8bf718322ed444385ef02ba24744b6867118ea122c6138add15b62b846788a5d13be294c54286a90d4e1d44311861f0ef2021c2c28fa082bb218495083e910be00449138857101e05740ea42ef96e61c3c5b8412590be004491388631f06218442b878322860994a13910d024a4a847338393017e196c0ea4299910e383a0ead3cb18a62f3461e8b7f16c64cc45da835519022542092c26505de25d2035cc53179a2ed46048b7f0f6a2d8a017cbf316be3052008c8631c6e1a74008806b0d5e0754092802e83ab1abc03587830fea4ef40ea83e91e560c2403341d59c6e217c42b801112e904963c18601024a2bfc0ea4261a7f61c1a035c85f189e01ac300886324be19620c6c18d04f2019a035c85f189e014c1308e3710be1a7443187830fea1274035814f031a4ffc5f186071dae0a641ee8b3b15ce4bac89e87351ed5053e0298c532992506a035c85710be38dc0088261029e1e0c431869d0fea127422f8f5b1c3a0c242a5868500d5053e0a7904080d73adca2a8c5326d24cc4035893c8a97097473b8bb088bf014c130885f10ae004434e845f1c6e152c307c71312e9152e71b8ab527aa4244a0f449d8af222ac4ca8eac88bf217c9678c4e85cf2634325426184c2217c77742bf9172464c033426190c6497c300885f0cb2313a0eac54b00cd059606b8ea682c3059403341258c0215ec27c815a80231abc43186e10d3a3e0c42f87830022183c0b286c51c96240c04c896d0ec2117c0d1401190c61b843c1801100ce18348a6857b28c23c9c2d687f514f61c1a008c69d1c6e3e0c430812500220d8c112910d07de0fa41eb849d02c216b40658d4a82c308941b1878312061fd474f8ed70d76042432581d50391049643186e10d3a3e0c4308783116e05846a585ad0fea049448186c1057e22ac55f8eac8023218c3708f830f061a3c30085ad0fea1aec36385791056394468c82610d2e07d40088da303aa0b9a35dc72b0e521aec15fce1d057e1c1a347c8630dc23e0c364908f134a20ac70e82610b5a1a3c3718d4a84c3098486246e390c61b8432c80d08d3b1abc35f8f8302ce218c34e46af90be313a34ec60124be1b242bd86619ae2197e1b68fc0897724c43e184330975192e70e88ab1b35172e0cf86f90dd2030c172893e80cb0dec3128065190516de47f83bf0402446a2d9c7810ff2065c658456b818e1bac320453b969a016a297c34d0eda0f1c3f58e388a532b6c49e44638bfe) (ReplayFast.packedGroup 6 0xbc406805313ce33e456e8ae114ba29a454d8a8517a212745c58bfb16de07fc32d449d9d4619cc2718751299a132a1c2cae1150a2b745348a5d1d4619cc24e90e9070919767ba8a93008619746068beb16ae2ff45c786af193a36ea32ec7b1127232749a0805312722b745708a69150a2f4c3a886510bb214142a884e30c3e2f422e8c96100a600bc4b7880d04062d142e8804312be279c4e5890b0cba43dc5ed465d80a62cea2e8c9e70ba2257c4e545d1a37a20349d88eb710a604b63c0812c840700bc02989e712c216b435f8781134a2cec4b7402f901a01a40178b4b003500be4f3806912de248c4068b45005e23fc3c0878712c2257c1018d6107ae446c338868501ae2a4c7ba933d22ca063a101c9e7182201341018bda805f203485b903908b600bc6e980690f7e13cc876839107d22b3c1cb90c90152138c4f38b451822554c021895f229643dc2e8804d04072b7454d943f17bd00be40690b72072015caa98043044a080c4af905d12c200bc1af8d6107ae0e7c88d8685241900be4af880d00d22d14aa980430cba00bc4f3465d8d0a14548af420380d2203485b8b45044a40e422d955321da43249f98611044a279c034895f0cba00be567802f1eea3adc40a8202968b1e0c185885f2aaa1eec5a284fd09e601c48698ca09a3f074c4814d1d8f062034640885f1aa13456a7d86e7178d342632f890299ff1f6c9204cfb900217fc03f4cdd86be456c8764cd98b3e153a668d18d114912161f4848519a248346664cd186be0fa41df911b03ea129c6e94ccd820e1f3a663c6030c8218fc0638c7b24dd2e7e0648b9e997321847c192a1196b43249f94cb18a5e2a62657c0bd0c8132b61eb835f13e62d92653c1bf00292ec61b38bb0994320f442085cf0af9326e38e8bd4992733746044c8388521ede247848d1c391d1e038806d0e8d08564f38c830c261edc029869b042a306448785ad0d7e45848e7941a9907320c9e28c8117d5320e3a48c8117ed1ede4f386130bde014c5d287490e1e1edc3078215188a30f461ac34d1cfd2e969e28c268f6f554c5cd46bd803625845ea91bd12c22f5c4f381ff0e1e09c461a8add153627c45ed41ff8d36203436789e70e1e17bc1b982710c26014c00d8c3f0e8a1e0468783c5025a3adc77f893912de2b7456d908714ba294c7ef86a909c63a8c0ff8ba4825b14746c9916d025a1af40ae41ff82921e044068271069a2f4c0ff851d080a240430587e108ce457232dc65b0f6d3206640835912e93206560897507d20fcc63bc043176d31c640684ff1a2a04dc83f4a9181c2037459c40ff81fe0f841b58ebe91b30f749208a910a2e2afc06191ed07760ef446c8e1c98db31c486249e793ce314a61fcc3f18d931c634892ff09fe03440fa8da298db3044633d4bd18a531965ff8907171531861f1895098bf019c1c94c4d87ea2542623c8ff0f1a1e2c033909c987f4524608cc11224d30a652c8a65216530464428c11188930563c5878d00cd30464b0903497cb30544428c12969b02a41b080b081fb0fbc34a8b4d01f928ae51594c4978f0d9c6a98bc69793320461e4bc78c0239e413c8f1302de18143648f871c3a483c7374ba9975230a464d8c74978b1fd47da4bbf977e315436286c90b9a38725dfc16d195d2ef648f888522312eee480863e8f572f8447e8b0d0f5640bc5888be28f572f843c2878711fa190c05e863f0f5624741fc82290df22f8a5cfcb9f045a349c321839309f243b25cfc395173e0e6224cc71509312ee63b08e071d852ede27f880d0d22155c2a985c513192ec689986be975b347c5eb461186be18425d3c355048a16fa5cfc8ff1a9a43b222cc6f908b22e7a4b9c78712e52e7e37e86f9162208b45cf839711fe43b45d1c4f90f812e7e37c822d0dfa2c4431e87c11fde25ca0ffc51d0f021fdc3f0898b03fe32423e8cd0d0d0e03e471286668f4f1f443d34b9d8f1251925c1c19d08592e06191944896d325746194b6592062b2c665809b2572445a5afd3fd12664ffa59dc933170e1ec477f4b318f120d9c73c90bd01a244541618aef249a38749948eb296571e2c0804b2782da31e2587c90d1e052c2639a87311c392bfe7048d8695cf220472b448986ae122207acac30cd6199c07c80f51c292b0e47e8c650c151c963929162957f120c2428e1c955b0d7ca3a4a81a5aa152a53cca79037a005253cd4a5037a05ca44bcd63112e41c2539ca15077529b64b78bca94af20047164a4f8d0a14744b6915f00860fcc820451b8fea1a4427f85530aae146c4c645258d2a149251ac3d706be0eec66981c3241927ce1eb835f04c627ca515c35f167627e6481878b00cd27ce1dd8cd31387070c08349b38d2a46124d7c1f5045d2696400860700fd26561b5829c91ef1fb439688f71c1d263627f93cd010235443e1805921e925ce3c2806692e31c3c36785ef0fd21d8456e8a5d00f2187a4b7d3771771254634a891c916308344588e5e92831ba49c18976927f43b41cb46838ae2488a340c6851a0a010c70988010a3a35842a9915f0d021d7c2ff8682924f3d7c11280d091b3098c01c48d58e36451a463c7f9026a455245cce3727ad22c647888f511f2400a453c9e9049d228e3c5878d2875224e33d921c9117071496847d38fa6098c16bc0d1120505664938158806700cc445404f809e)) (q (ReplayFast.packedGroup 6 0x2cf220dc30b168a298c20d418d90be0c2c3c4895d12be253c5a5881515660634643843b02592d2e3c4885f0f760c2c0348b4b2135063642f830b0f122054559883d190e22b45a681f5159a074c0c64b4d8f12217c85a87ba969316644204b3989e2190a445c7890a461f94333888b0cd52cde885832e961f30645878c08963743b442d4b0b8af6197a544c76d17fd26ee5928b01167126960608644922324445ed458787e63ce2287c3c918ba3cea0c6c783031913b626286a70996161c26685b509da3f5c287494d8c16411a46cc35f235642647ec489589e24614321482b9b4a019a3d7c65f085d1b8e0e986e320261b22386c5db0e1a1d42390c90122a6182a019c1cf01ba00ca158c4370561041671d8ce3038a041236bc0d10cf64c1c4e38643161a010c033805b0a2a336235ec23b0a5a1b0a32ec7bb13b221f232dc0cb162116ee28685b50b761a9a0d0c1d3034206746ca857b014d18ce8f694b70779174605e86428a5700643c88ca089731ba4498448585e2067402d443b8c0238dc48181f9013226ec4ba42118186240a0b0c16101824c74813420f83a605bc364952b177d07765e98c9b0fad0486107893880ff01fc5f140a5a31a04848bc407f92da019402989e700fe1f9c40085ad12c20bbc5fb8c27091633f4052881d160a2dfc6198c4b18324eec61e8bc903aa17bc3b68add15b62b7c5478a5d1536277c03c8a53157a3c8478f8a230c4e1aa435390170422131c2da8089161502964f3806500fe20042d6896119fa122c6138bf70fce014c6198c4b188a30649dd8c3d03aa45bc03c8adc80ff01944b082ef07d233bc03f8053123a19c434d80a50b5a2fdc5b18a9303ba0d7c242917919a227ba0eecf751812309c4f38b49176a37dc5338a6914b62b746cb882b1b022d32052c3e9123a1a6c677807f00ca258466e80a515ba297453481dd115612e49b4878907d22474338843b0d7e240c2f5806a89732afc6d3443b95260c2405493f3087a01aa184c48b15262b7452e80530c462fda0eeccdd0f120fa448e869b0ce233bc4b080530fba1f7c282852b0a62463446c80b11a3e3adc0548a931eea122c328862317cd029666e878907d2247434d896105de33bc05288810fbe46345b240a583ba0292177d2270d7e51520eec78913ce3dd435f896f195a31d4051407f93ce01944b0807f0e264da49a089e700fe4eac6088745014a2b7456f8ae114d22af45428b0516522dfc6198c4b17ee31146049381184e2d8c3f78f950cf231bc81540a593ce24e42ae8eb708ce369a03fc5ad00a62fdc6138c090ce630cc6258c1912e230f2032c9e7101a00bc09680650e8a085403f83e91b6a3cac0ee8a93014a2d244b693411eea4bf456e8a6905de0d7c88d80d70ca63022177cb7f18962fdc6228b631832302461e8bb50e3a3ffc72d9212814b04b403f83e91b6a0774549880d1e5600bc032821513ce30443a2896d014a4d047ba8eb71b1624e4282894c83bb01fc09683e91b6a00bc032821513ce16b44b680a5188a2ed46258bf716c6302461380e30b5502964068cdd07d2077411686331a5623642d0887c80ff00bc03282150086014c03f85ad0d7e0bbc9ff407f805e019410a8043101a279c03f82ef061101fe0178065042a010c3a2812d101a014c4f38bf70612306461e8db50bde0f745bf8c4b17363114a618bb480cb10ec09680a50f0600bc40680530ba21c4c25c83dd00fe01949ff443b825a02943c1802f00a616b435f89a527fd02963c1880d07d23cac32d80a50f7a1eec11684fd09e610ec9508cb500b5196e40683e91e563374687865b1b16145c2958cb91a55196e4068cdd07d20774116896d1a1e18cc69588d90a624f344558d188c6720341f48f2b09fa13cc950805b21921842032cd2d00ca42ec4309356897304b43898783005e20340298a4f1d6e33844b78065210e3e0c7ef8d8b09e614ac33081631a1e3b6c25c407f80fe14746ee860a8ba320340528064861330646258bf718122d8c622872b0cea2b7452e8a690e824bcc587848b09c642aa032c78300c90bbe40687811b25083e1848bd48407179427e8556825b00bc5f1409f96d62e845ed9037174d019632d87bc805f203402989e7005e080c4af85d112c22054032809f237a04b45c3820f16ee0bbc5b38721186a2de2107d12717a21af45ee412d9b6a2034096409f9b6a1a14406881518221d144af804307f243dc5eb809f17e62fc45b68bef041e2a6c32e409f96d620344af88150e8a30443428db5008643dc5eb83f90c66297454d809f224e19743d78a888cbb0d9c48587750fda1f1c2828ec90cda14f42aa86b1076217642ef927108522acc3de8845192e0bb2319cadd17b6242c49c870f1826083e56e82bd17a907fe3f68add15be2a6c55e889518de323a032c9e7101a00bc101881518221d144af89610f2a014c5498f7503fe4d04319865d16de2cdc57a8b1b181a2dcc5f58b5717fa2e3c63e86af1cae1b5436b890d15ba037452e8a0d14d201941078f3e96df2f443678bd483ff080c4af880d005e20544b081ff16de2f4489386cf16e2304c35e8b8c96df449c6108b7316de2faa0ffc95f12c220340178203102a279c8938c1103fe2f446108b7316df1af45c748158f060c2c42f865b95661eec7c5884083ff46f475b91270d36080c4af8f7512c2) (ReplayFast.packedGroup 6 0x20c0bd8b68964f014c27f8b270c8625cc90e4b2780a623f406882250f7d071e02984591622116c0e340e5944a294c55380e5104d1d9e02985010b521d9c029850100b2015c747864723520342584c4ff138d1a8e34f88dd11be1c3c5f2893881cb156c47190eb192e1a8c07249a78f0620ea45ac4ff0f0614d427241c79622014c49380cb038d21c628088730b51206e06381a28f5307141a4473b9fee1f9c62c873b0a3a22d460546e3832e3fda2d8c54d2675039647288df133632e420882ab055a269c072897a8a6713ec4e3452180a652ec2808053124e116432280cb12e6391c3e0822d044a016c03385a90a663eda0e3c1c70f72191223fc775123e221c48585b112722b7456d8a9b154e1f1c2da8f4288cb05bc3714441987e3f321d1c7850f0e02ea0e3d279019624fa0d0c811164a04ea0bbc07107b22afc6b7413b9dd2275a097c367025e3872018c36108f610f41e8817722420eec18c8030812b01b40b681a10032025409d844106c20e8c0e38d92888304ec0d0801902da180422086e9003608ec6db86e30ade490c012846524e221c44984441812a2f8a17fc60116123b7c94a413b834218043d4857b0f1e08ec92f82bb28de0bd47e9412f891e0e8a04ac1a1003205b423f8b2705fe04ec6db86e9025e075c04a82e38d22313a097c47f164e05b409d8db70dce0ed498c82e305fe1ba403786010d963a2c21f81a10032072425e812f0a420252097c12f024e190a09dc2ff08fe2c9c0d0801902da18040dd844104761b8c2b786450c7e119493b83b500aa0b8c8c2813b097911060d081bb08fe05b459386e924be1bac373843f076a0b8c25e84410a43246c6274441837612f43008c4f07ea225217fc47f034205b4300857b0476415492f82bb076906860b681a11b6e1ba498c865f0a423b3a0d0c2ff0cbe18040e381c51036068411d42ff8c02197c03782ff038e05b4218911d088106860b6842b1d9e15cc4a581a100b5119600c806d0c02497c163823b0c8a3f4c2b79271033a49dc2324d93a88e36da4ddc90b077e0ef411c89ba853b31445cc8bb316c2121c236829c9b17074c0b786c89b0738dca4646d38d5a1aac69886d3133d35fe6038b0116c22ba454885369a2f2df4a988bb286eb345c1ba4bbf8c022efa6bcc2251c9d1276542849c9ae732040324d63930626aa066c9e71eea52cc56e8a6915262f4c6b180d700a6277c066812d175f2ebc5ec4d638ca62f5c3398bd0819b0fdc0664c2f92ba30e43b68b1695132a2460049bb88ce26ea5b4c97b13352c5e5b48c2e937751c48be452f8a5e2e6a02fcb1700bd062e58b818a887710ec4dd4033887600ca0ffcb17087607fa1c2cb1707092a4658b843b1521088e58b843b04451ece21d8b170f65357e58b843b1ae509ae58b843b04d5013e21d804e8d3310ec34c4807962e201a2dccb17087616e20acc43b162e056210bc43b042d222621d8888865710ec1954d59962e373a6a6cb171f41267621d899c9a9710ec58b8fe288d310ec2344151962e10ec0a84d45962e3f420a5c43b162e052a0c3c43b162e061a698cb171fe5008658b843b004134b621d8f589a4f2c5c82d4d1f962e3fe268ec43b2009346658b906299c32c5c8154cd988762c5c7c84cd1962e10ec84a4cb988762c5c7d74077962e01da030cb1700c1261658b8984800f2c5c003497f962e25fa4c1cb17130525ee58b897a98d32c5c21d8c6893572c5c21d89aa934f10ec58b89a693132c5c21d898880c72c5c21d8062930f10ec4c34051887601424cfc43b133d323621d8c8c933710ec4cd4cb5962e3e6a656cb171f25326e21d8fe4992f2c5c21d8db8991710ec6454c6b887631aa24ccbd709322f4a647c4f100cd31f63398970969307ec0fb8b490a5531b688a85990a55270e1df89c307753176a078bca986b31445e58c3b18622ecc3b687d89853210c2e6870a98272f2c608cc59189230ec6188b7d18a22ecc443824508da48ca173c8050f120b9a5f2cf450e1e2f92606d11728752fee1f28b6c868743b41a14bf194f219aa59cd2a700b50d0e05d839286230c441a14b2b88a63a24128845094af1a4c52b4b29881610440c0908c94af16746f9454da1da2404349854c8b3b43b4480854d81922ce209cc54d027215420f6c51d100a0f642ce81ed1bba2caa3b2c3d90ec91f563ea87e081eb201428e868701e9293e400871314ae293a37fc3df0dfd2c9683e82290df12c5e5928b1712c22ca22e4c7870f0a17421abc7f70f0214746a287e10a9a368c0fa85c90c1636ca02fc35700bd19361eb890111fa32b4452911a831710ec328864d14ce1b545468a5b1416062a50ac35f04ba4b2c1e992c7142a228c1c94ba78fce1eec62c4b8d85860aec0b4815f0ae2016a251c06d00de320c2514b79a0d6039c61449db83ae47ec753474189161d02051cc75014624e214fc4b5053e0a8412b9258853b0f242df404d82421afc026404186ce0a7200ec43b003a276c0204b778c161f4628e87d096e719ec27f8ee9161924fe22c86450a0213e47aa893e96e33ba497f4b6f9dd241ea5b6c81104560e4447f8d9921d92d9e0b1805a96cb08ac5a648c786d6231a5abc36724d12d361af845326fd2d2e278863e96831fdc63688d113e92cf64a7806496671e0408e443b88762d02531cc6d1152347221dcb3312c2))) (q (q (ReplayFast.packedGroup 6 0x1bf45aa8cdc856b313c092890106de4ebc0b08387070243b41b0855900a60ad437c822719b90ad67aa81c700a61914a5d84cf248a1f7402d82b50b4a36bc4bb436fa1da24042ac805309ea363a0b0cc4f1eaa05841cc812517c20f9466e416182c22f820e6c4f106690586029812521da2404627855919ba065ca5d863d1b1d049662780531206034430085ff06de04947aa839724f2037c02d82e9040a095c13183fb12aa259c0b0412586de073402989030bfe301c3008c1701a2313c47288dd0df6049411c825704c62df45d9838f0c8e03245b080e307960e9c50e89fd102e4ebc612438f80a618bc00683950d260ff2092c05900a6240c068836f1d3e07342ff86010ab2313c0e38c31040a1cec1c78865024a0b243179084871f1cec37d8931233216a4229928d0bca14fc4bb412580a61bec32380c918921f8428287df11020a8c02c8c0711c6237446f88650b42310c164833f0aae32f4224895300862aa49618c2515d204921b7c1cd00a6240c0688c4f043a07d411087df0fc21be41b786470192032c1c7804300b6037c2d0855686df141402980d104421be42ff8c070ab2238c46e86710d2614c43458b61184a360c3288a6714d22a3456e83070b5252ea183c05301a2088410385ff180e07942ac81c718622c0406c8613108a1e7c74284c3147225ec06e829d10de21946248c43223e2b9a14ec88100a61be42ff860111be3d5402d82b50b4a22a429b41cd80a6240c2ff8c070c02305c0688559189e071c61880d911ba237c27186350c6249fc0e6820703ea1f7c44084fb1eaa52ec15a884510f61e7c4548a8b18a233a486f41cd80a618d4627839709f63d520bccc251892301c62888e316c22ba40718df70a1e29a45e58add2696447c4dc4161982e2ecc6038c5100a6237c4b28df316c22ba40718e7b116614dc2338f0f0881036602986e309fe148437185bd039a21a46248b1100a61bf414e80d902c230ec4968d950fce1efc10f81f903ea07dc0bc8997085e057c75688a082f31b8c2de81cd10be21a42908b1100a61bf41838c510882312406c8b09180e07944968c4302f621d44228b010ab2238446f8bcb02b6305c2b0855f0d5e2f8456d8967154e209c87582ab1afe1ecc0ec8693034a05e2183c521272616f20b0c0530fda3b445be40d98a4216f49c980530a42034462880d90a421b8c2de81cd10d2014c6ff897681b31b8c2de81cd10be21a4220805301a224b42908c4918862c4437e88451b2a2e642ac88e111ba237c4b38c25187237bc56e8adb15c228645538a85104e0a8c06c8bcb02c24b8c216842f1766119c25894d70cbe206c7db8b610a3e4ce20b0c05301a206448d1816281b3148437185bd039a217c62188df108a23844138053162205844348c490dfa156420090eb01b216242ad8585182e1d443388f4082c3310c37e84bf0ac2058460b40d98dc616f40e68b1102f61484580899f10be310c15682ab0802014c06886fd10ea156447288e316d2260c0ad8645182e02a406387b302a226b406c8b60853b014c47e87850f0e1eb44d241cd8a421b8c2de87e700a607346d3878118760a7462487ed164a2df214ec521060e16f20e6c5210b7a514437185bd0fce15640e687832aaa0c2a0e6c5210dc616f42ac80531262369c47e81cd182e521480d850127d1073629086e31b4e1e0461d87850f0e020c47e80530b7a310c4988bcb1b2a2c043f3855911ca237c2b0855f1b5a19143e1863f017a50ec242836f05e219c45b088710ece25544b284a7045e17646128c51227e1d5c5d9829d039a31aa6d6c6e31b5313fc0294da780a61b8c3f38d5096d30aa41568b689b2b1b8c2de8559038f071c02945218dc616f42ac80531b2a071e22c81c70a41365637185bd0fce014c6ca86911dd241ec6ccc92b1649365e9f3950c9b2b014c2de895f12ba1b8c63b80530b7a1f9c4af86e312a2364e029869512ba13fc5db81371a1f191c32186f91fde0342638cc71176d1b8e2de86e3291e33b6687890724362e1a371c5bd19da1b8c573d39318a11b8e2de8ced0dc62f8250ac78b1b1d1cee37d886f09f652fa2d8c053019216c2371c5bd19da1cec60387e70ab2237c22986e3182e364c4b28967189231647fb8a150f12004c0cb8bb316c22ba441d80e315cd1b8e2298ced00a612e44b28c490dc631626c9cced0d3e364c7fb938c9b2733b42298933180e1f9c46f801316c225944b38c5908822ba450a853701c62eca39dc5bd19da1cec5bd85bc98733094384870f1bd6305a5bdc30718911cee02985ff19da1f9c4608ff71b521cec62c867b1c76338c0e28e15114623fc70586410df6216c4bb4ad196f61fbc5684b7b96f61fac61c4ced80a61a443f3896112ba33b479b4d0f92c22f623e5c1370085146e28d8ef100862c9c09b86468b7b313c2de8c3d1a1e1f2c5bf87ed21f2312a3e5cc3d0f96161c5f14d6f89fe169c2cf829320f9343e5f28c4e8f97014c9fe8c330fd21fac6258b7f0d221f2a2decc4f00a616f434893fd0fce0996132891c8b7b313c2de8c0b80a6313c5b88be58d22014a2dec0530d22014c5a08d0f0b7a1e043f3805309fe35447788fdf164e191c531865d04da16848d481370aad298e9e28a62964f1e046a8923714c6424a2dec7e700a61a4459344978b7a285a0d8c49703612da628084f900b6) (ReplayFast.packedGroup 6 0x2b7c2368e3304e22a3c54d8a25157a10342c2879f1dce232416c821681cb014c06f948f125a211430086e90ab2521432284e30d8630c43848e3718a2003461d80d918863b8c56e8a8f0f3e081c1cb84f121d9037e2ac80530c021ba44eb86010dd21b24a428191282a2c4425c400d84ca039400687f7291d0036072880101be014c33d80df00a6313c166862f05be037c029868b180e0b245b08bb301c6014c1668601182e313c06f862f01a249fc315862d120223f42ac81c70ce2039447288dd184a205c2a3880514ce29bc5348b7d151a287c56e83cb074e08e4576829d0b520c1c1ca800d07f90b3606f855900a60b3431d8c151206363c87642cd989e0b3416fcfbb17c10b3660382c9189e037c33880e500a6150432290270df20b344978361185a0e4c2558be08593037c349805282c3114c0cb893081bf014c06f859d0986014c06f8161225a1bec7aa82651be62f820b0c2650986037c02980c91202034493f86f90c8e13ec7338be081bf0994072805301be301c2ff87a70cd605841af92df1205058602984c301ca15640e3826501be301c16486f30bfe041471d8ce3100a071416f83491596240c1fe878902c10b2602985ff0c8218fc96d8c8e840b1bec29940df84ca130c32480df275e2ba206fc51b0c92130c13280e500a6237c102836108920b243e98427182e037c46b838918a214dc459844108ce1e247708364871312445978d4881bf11241b0864900a6238c46e88df0d9a1bec37c86f3184a360c8568a6714a61aa40a4842f01be1112164c4c3040a11241b0864904ca2d8402988e311be2ecc16486cd0df61ba437c86f3182e30946c1881714ce294c3548149128a111406889f8859309945d984c3040a11241b0864916c215640e380e511ca238c8cc88d718922f844aa8967032e31446128d8316fa37dc1e58a6f14d2287c56e8fc5223e119c621912318f24cd44328477116e502a102c64904ca15642618521040a0b22166c64905932f844aa8e7a840b0994261864901ca014c1af87d3040a1bec37c8f5525360e2c16683ba840b081496592c703861492102c265098615641af80e500a61f4c232838b07860eec292806d1efa0b2429888fd01a208141c683890442191c49881a3253914c6029890311461902292c053020e48341d8c0d100ce19021c5c4c30ab2071c1af805307160ec40e18c47020e0b5a1c5c35f01ca014c3e9838b077d11961af90bb08c9148602986e91e81146e1328b6101ca014c06b80e317660d7c3e98465859a0efa1fdc78907f5109e02986010dd23f6c73c8ca30f1a1e2c232438b84ca0b361e88be081bf112402982e9056e037c033878b1cf10b260e3847706be014c1c5839701960b2402d82e901be328c481878d05990b2602980590df63a24164438b8716109a261c265189d0e060648b9f1d6a0342132c80101c9042e51589f301a10396072810b070209945f280e48703042c072838117490e3e1c7805287f722ac421438182164ff407287490702302c9fe438180a60e041c7c4ff0d22146c56043819682014a092c8dd11be24e44f3410b81ca04940858cec82eb24aca088c7a82170394029810b07de2542085c0e500d225841c78381024a014c4af895d01b2156446e84c300861a443408cdd129e0fec4818c9513ce3dd4085878b0f1233e4358806715ba14143218641151e29a4271892f17be0e5c103817517a62f5c14786772a921e7a0bac8e311ba19445e9410b80a601bc085852111fe1e343c5878900ce029c0ba86fd0b4914860388903233a3ab21fdc06900a61ba400d86c307f61e247848f5689870394519805287f71ba435e438f870204940728053071e28cc515438f81ca04946764381824a014c072895f11c6237446f88fd01a217fc1c08c6112c227cc1318ddd18ca1f7c282894f1102279c170893915ba29a4328838f073319dc5a7438f983a241c5c7438180a6039434880530c020494072895f129e24744f382e112c20f14676806907de25bc7bd928715ba28645d0836f8d6a2d3a147cc0f1a6e2eaa0bccbd9120e2e1a092c05309fe156407281c70f02014c4ec87bf0df2049432c80d1043e2b04292815b92c20fe2092c1c700a6257c4ae8c61024a0a3c63b412580a61e044ec86f90cb103965f08125291e1e0402980e50bfe224a072c125291e36a4072812502f2313ca47896700a625943c088df0f7627643df902710be1be460b8c430c8a191c2b0855f01a225540f281f50d2643147c2888105f235fa072c12502f2313ca4789671b06301c029896518921e04580855911c2237c1b787bb13b22114588887310be22dc0bd80c718864d5c5748bcb02b6255460b8c510ac2157c220872b0a6e039456d436f8f0213e431a930282f3523c3c08b99189e014c5d9836f09fe259c6c1805312ca1eec4ec8b110df2031c0bc436f9766313ca4789671b06014c4b28781173236a44ec86f90c8e1a4c0bcc95502f104960298c4f024a23f447f878d0f161e240338be1275e058215ac67b0c8105866128c430ab2071c6188b0100a6238c46f845312ca00347dd8d9d18920f9411884771c3201642c784b912aa1b342558c1718a2448c351844118722f2c56d8a53154e325c65e4125989e04941b7816106c615640e382b5070252ec0cb8e188703313c02982b5024a0dbc0b083870702)) (q (ReplayFast.packedGroup 6 0x14c48194c50b6e0b6416fc067073e483216cc10704023222166c05321fa040c065835f0bfe240c51980430d220f5c0cc82cd0e0a03942cf86d70a9e2c8410094830a32491c2568d5a859b014c3488d61102638dc0f086e712ea113c9cf8a170d3a494c175938527b9036627f85530aae17148a28f672439004606e802500a60e6c00880d927fa2dfc40786911dd213fc90e85870f550366012805301ba00445198b7e8023037401286dd029a09c406e8025001a03642ac88e511c223741668b6317c630f41e582450022302407183a714362a74707895b179100461cd805311ca237c2ff867d12b6279c5e480110b7e4ff42f4933080231e0c008883b1206278c47d83490ba619aa166c8e101b2009461f82cd1c1e2a7456f8aa1143e09140a680dd00a6239446e8b6317c60f2c1d380d701c63024664895b0e120492166c0dd001a30f20a6c02501ba05341fa8be2829b014c01280d9001a0374560814c83f71a541f78380829b014c39793fd07de05345c28c4a829b014c9fe83ef0d2a032453888c10a9a3da41ca8acb05e207ec0fa89030bfe053432386df246e2d24a5e88c113ce324c4ba8eab1e9505361f7895109f6151429d40dd804a053406e896102f207160d08052829b00944b0895d17be00944af81c501ba0034166814d08ce014c4b088dd11be01a44b7894f13ce22ec5ed8bd9110e45e411c8ec3153a2b7c49c82e10932003ca9b42cd804a257c4b08bd711ba00940e2814d129e279c2ac800d12c22f6c44380d911c2237c49d8add15361f2411c8a6901ba0b3416c8bd517a62d3c33b88171cae3d745d042d980d2014c3488520859b014c4a789e700d225bc4b0895d11be003c2ff953708be027a164c8fd201d07fe47d84a0838b00944a7802512ba257c02981ff029a2584034800f0036003406c912713ce30fc46e88df038a2a7456f8939058b2f5414ec70f17ad071646e8bdb00a619f42ff8c3f11c21f1c3e485050472392433581c50e8615948bc943e83ff00944f3801b12ba30fc06e800d01b2014c47088dd11be3dd44b092fd15ba2a6c0a68a3303422f6c3e4912717ba08e44f389f107ae4c4c8bc8a35038633320d0c6910a9a10d20a6c02512c205e406ec025001a014c06e81a1029a24ac0e3c4ff158219644068f670c8e3ba43e5414d804a05344ae855900a6257c0d081c7126207fc48e8265176e364c02141ff901a00920d0c0530d2200920a6c025101a00944968053125e196447e8d5081bb15640e380250066014a02ecfd30e8500ce007895d12be2edc6388042804b313c9c9803316fa314406e948f189e009460b800d18762c0406c855900a6237446f84ff09ca310c2b0855f0ab622440d0814d12622c245888869180e05ec624871d0ec207fc72a8be100ba08fc4b38d7f0d263ee20a6c8910ab6157c2b08b0101b2156402988e311c2237446f86cd0df21bcc1678fef184a1c3c15e8e5515ba2b6c11f8a9b14a61f1c35485051f6e020c64d897b029a266a0d0c03301ba523c6278053059206842b488090f0e403483e41a181b2003406e8c4f291e314461d85590066014c27f84e518862df49f486fb10e22c242ef85e51b0625dc4c68e550a8e08e41228bbb1d562eca019cc5101ba523c6278025182e003461d8b0101b2156402988e111ba237c14e82c9058a13fc7748811042e09940d088b50c7e37fc61c907d180e310c3388693184a24e424285610abe156c29b8b6115ba2b7c57088710e76038454d8abd150a176462482db00650b26588845717c10b164408891134e310a14ec27118a20374a478c4f004a305c0068c3b160203642ac805311ba237c7748dff187209944988251108a2c444348c43090e532c0bd8c490ab6395456b8adb05fa2a9c4ce82d120ad09964088d98842f20445848b7316222c9206ecc4f16f64e5406e41cd81a2191206fca9b01e5037662793af118225dc06e8c4f08a616c406f8c4f08a6003461d8c511862221c46e88df004a305c612870f12722b7454d8a87098e16d42828ec315be2b6c55380dd0ab2014c10b8931108a024c0e688650a66310c39b8d7e842f156402986fb039b2c6c0e6885a81bb2f8402980df189e085c2ff8c0701a207944808b7d1862009460b800d18762c0406c88e311c2237c4b284531be6259c6248b6115d2360c4aa8c51110e2ee472b8e5d0486038406e8d2c842f2df406f8c4f00a62f842298967042e1b3437c82cf075a3094627805312ca31246188025182e003461d8b0101b2156447188e111ba237c4438c3912722b7456d8adf1536294c55e8e0f150e288c35490171766131c0a4815125c62f2a10bc0df189e2f844b28c4908a609945be89551262314410b8bb3169a07ec70c42659cca313c5bd8c4f16fa2ecc5738217801a30ec12280df1862221c7618a9d15be2f84627855900a6237446f8967187224e2072c0591a85037e2ac81c7189d00966278e3718a2014c300800d0ab2238446e88df0dd21b0c38480df291e03941b091991e2231ec69c8c43090e0094a658adb154e0bb423d94d50e5225da072c05301be523c37480e5058a24c2072c0530c021ba42ac94850c8a138c06f948f0d8614843ae8bcb1862241c38486c9029238dc628800d18762c0406c88e511ba237c422892d01ca21647448c4912ee05ec4438fbb12722ecc6088add15b6) (ReplayFast.packedGroup 6 0x282c7638c6901a20b5c726834b17364ff46b28a5506f602ac68c412587662d8c6138677297a314c0b58bb501c604941fe92271cad04961d98b6302d62ed407183cb1896085461987ef04e2309c33b94bd18a624340168613160a18040928add15be2a3c50c8a69157a1ad432b8653202e2f3432788f50bf217dc11e897b07d228e45cd8d6509d64f02092c60102d62ed4625821518661fbc13883b316c6309c33b94bd18a62434016911f1b0e24e40928c45179a23bc4788789012a37dc1f48d0914ce2e6c6b28a8d27821e742718845217a18320b5cfa7005b312c1d98b63042a30cca5e8c53160a30f45e4876d0fd200b41fe922702d62dfc5f182eb18121d845dc8add048608fc54d923d03e625b45488c270cee395a175cbe312da52f462982150d222f8c1d9816b00862dfc0168c33189630f43f4876d17924eec61381d515ba2a6c8f18e0f1d8614145da823919aa39241ee8b57020645d43a1835f0b8e3aac6998d350c224e7c080416b97c602c61f986911aa900b6a5e8691278a00b440c816a805b52f410a86910c0230cc6258c3d0fd22f245bf802d17364ff42358031176a0d9c0588e7917c607841ee8b5708f610fc1008f2304d102c65e386e729f62f8a018c76d1962383a016cb7f297a314c10a86011866312c61e87e90eda2f249dd83b316c600b42998f09176a2f8c1e582451c1e2a8450f91bb179a0d846d28067016100b69e294bd18a608543488c33189630f43f483b3188a00b47a5870906664da2016c8770d2218041eb8d61262625d40169125006218fc321838323ca497c373939f1ec2113c50b82df05fe0bac9c284bc87674b3c5f183c118c220041e0896d184e25ac63087e707c6085461994bd18a64eec61e8bc90a5e51548ba8a7106be03247b48cf115963aac1d989ba8a5f30f44b58c4b12da31843f383e3042a30cca5e8c5316ae427c11c8c0926d22ee46bb8d1518310f065bf8695042a30cca5e8c53176a0f0461e824517c625b4613896b18963b0c54c8a9d15be07543008a710a5d0fae056870a878320046268be2842b52f410a86850b0e2f8a1acc5ff09fe172490e42158dba52f410a82ef07822ed46048c5300ca54fc5b180e317c625b461391bf14ce29a452d8add1a8e4cc429386bf0e8108561e08359101a52f43488b4115922dc42c38c8107d60fe45318214878352f41ac8be307ba25ac4638ac900c90d66a5e8c53181224341ac91bd16c62f8c1ee896b12da161c5608bc9184e4da433880530b5a2fdc17789390b522b745708a3f150a0f021acc359176a3024a5e8b6301c62f8c4b68c270b0e1a442d691bf14d22b744b581d48b0f25b44b585871ae516a6366848b038f1a440e345a5a1ae446a2cec57d107d163e48987e915322ae43d28ee710ae16264bf89b686330c64858456b8d0233bc88390f68ad307d4134435986b22f8a2a3c78509a21eea1b1c36322a514fe75b89ca87d30fa46238e4c8a77064c53c45338b5a18047604531801a3f22296c985114d149638a84b19c6e279a15cc3e719310abe229895512ce25844b2836104220ae49a586f905763c3c15784ab0b96367215cc36110be31ec4328f650196216c255908508ee448a108c6010dd23a240b38f1116162efa0bacc1b1ef22f3a0a1c211283d00d62ff867f02ea25544b3896102864d2c22186f90df61ba415c82bb006a197c05e81b3085212c428fc4ab028100d633f85ff09e214543c7851b20fe3b4c02e80350a9d050e33f814312c22f2a28dc51f1d99050e200851b12ce14941f880450a4231ec29882b90a5a1e3c05e81b3028514c6744853319ed14b637d82b91da614b483f814309e206ca296c0bd0a2a18e2292c96112aa17fc29289671396523c584878310be22d427f92ff0dfa1be415c892f0f82476468785d107020bac55985770a9e48fc09b8131117e4e8425e4525a83e411c9e84521818e043228dc6e90ad63d04744857319ed130e71d851d0e6a385225cc3d906d6097496e44ad92aa259c4b0878310be0c2c3dd850109f233dc4a08ca104a20b9437c449d8df61be4374927124ce251215cc6fb0df21ba415c852a87bf23f4320410d87e204320dec3df287a0efa0a2c1b5037a05120a6c14d0a1912460038a3c84a724944418f4320ae405c46482231d0906ee7b782530a5a06ec0a24485910e23da232c88d18d111261b380690f122cc416b886704c60b0c8bd444594ba29a424e443581ae16aa213c94f1ee91036918893a87fb2f544b08c18875b11cc58c438189ae0e021c6c9d90f76155c1c68db110f90e363dd85570aa62184461438ba52e03621c4c04712ba00cc09643818a3e278a19ac3350cbd002e1b0800a860f390c78442fd833e116c1c942f180a6217c4fa42ed87961cb20e7c3cb0d6a38248054189800606240e742d999ee4d4a166c2ab05521eca0a6ca43135503760ff88af036100961b489c28023030c080911a801b004406e802500a61a445da800d1af60f745f1400d804a014c00880dd176a4a4c0a6800d27fa0f5c1af82ed01a20b5c88d8acb0f9e54dc16c84d50d3a4bb416642ed804a004406e8bb500a64ff41af83d7029a0bb48bc8cd30386041c2ff8b211d562f8a176c0dd004a00445da80530d224ff46b0881318960d7c619800d187a08e410089030c0217fc60c8c091772319a16cc35f07ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122e0548c2c842303445a582108657204419543b181a22d2c1d8444f86ce320c29d843087ff2a9c414438d85820aec5c68e1d0ada38845b342e388fa2272099c163026506de1e8835f157e12f40cc81b715590a6e0688d21076109b646c80fb1502152c969860b1ea619ba10fc8c90b222672101c4290862113453c41b186ce0c741908605085214ec1e1413d87e202e409e413f84ae087c22784a9053504de1b6951c82632934095c51d0c1619ba07bc027189d00b63fb87811aa200b442f8136805b049c23584ff0fee1e04016921d0d223bc46a88131212604ec09580c101ed04ce099842c82571fdc27f81270262368c28b812b050a3a5a09bc02d05c64872099ca7b058d049e3fb8781005a049c66e8902825700b498884ff0fee1e046a8812b1b1e170c9e641278fee1e0427f8da31fbe07e43c08903005b13fc77887f7005a04c40938d0f0c8e2c9c6274127824e3ba427f8ef10fee368c24589af218a22043c085ff0c02354433886910d260b8c42f8bb3180e305c5b08c432726038c492853682631fdc3c081311aa1049e3fb87811aa2049c098c8691682313a093c90109d600b43fb87811dd213fc7788da3091626bc75785ff01a23544093804302621a441ff8abf0786041c0368c4f10be25547c2413189fe3bc43fb87811a1e191c91b838c824f00b427f87f718c21a4c6878c4e805b3ba427f8ef10fee368c24589af218a3abc48087811aa218bc0988127005a031ca568f8303622522016c9010fee1e046a88ee909fe3bc46d1848b135e43143178131024e13ac75780430aae2634016895f12ce0ffa016c02d189d04c627f887911a6031c6b541278c5e3ba427f87f709161e046a88127095e21cc0ad8043275e3eca093c62f1dd21fdc27f8781024e0e34021813710a6313a093c62f0fee122c77487811aa2313c4ac8587158204c41fc81370266049c09f8f82826318bc77484ff1de21fdc6d1848b135e431475785ff0c0203443c08d51117a09b432e87472352080c09886f089d71fdc3c08a7309fe3bc43fb8da304ba098c4d780d11cd112ee3fb87810a3a182c081810109e625a4270448b89fe03441128da28903210441e88fb0b9e3fd2235c7871da1113e10f87f923e90846068863f0c8213ec060805a841f1ba4108865f041d11161fa8bb2887f43b41b2443580862034560869109fe161c06c855307f217fc28a930d12e6074218acd7d12ba2edc34884ff08b2249c31f415b82b62b22130c75904c104b64a7812c84231ba4108892d06290fd66e58bb487e73d0c39c856104a509862bd8789229a406c7ab84cf04c238721f4c35f19450ad62ff82b487bf014c5fa85ef160d0f76117907c8783238400688248767018c50343a18c8a02a425d43838ab61b543534333890e25744a3432b845241f2184c2c31dc225f429542ef9306292a042c0850749034e06981b285d7084c736401f8046007c313428f994e10ba120c61326821d445e985d91b8a132a10aca371b4107561478bfe82ff454430f415792222f4a043c08702fe055a0c5cce9146e4052055c685031501fe3878e3d1e7501e652c8a091f9501ae33a87b50655009e36e80ab17ee014c10a8c33297a314c62580270d0a4f14613818b187a16b40ea8cfd00d61fa41fe848b15ba2dfc03f8d65151e01e4845418b949e25d2035c0270d0a34145cd806b176a0d34a5e8c53121e4f1461380ab05de2fdc0298215186630f42d681d50eda0ff456e85ef13bd01ae6c4802680571db47064027a78a02ac0c586bf0b5a52f46298c0927022fdc10a8c2709024da40138bb50c1e2d8c03580e30055009e35f802700fe2d7a0c5d4bd18a6302448680ab2702312c1778bf700a6085461983fd19262f8c0c5881912da0fcc613848b090225c461e8241176a0bfc5878fff0a0a2d8c0b5869b05d624e217fc90d14ce29a452d8add1bea188c27385b8848302ac5fb94bd18a626541b592a5086a31120c5cbe3297a314c6498c09121a02ac1778bf700fe2e6c1208b630cea02cc0c58bc905fd062e05594bd00fe2e6c5fb824116c602cc5bf821518660ff46049381189631cc33a805318a6324c48683cd031614145f1880102d630240558bf70cea52f46298c93121a0bbc17fc96d061224e2175cadd088a2b82120c24117c652f4625821518a60ff46048c330e262ee461e424197c60fd405594bd00fe0ff46298c09121a4e0462582ef17ee014c10a8c33047225b4a0d8c2709022d5c4b88bb512f230f462288010f121f843ef85051102218c1d08e5682e305a4215416b9102361461f4125a22e375a013c5ad132a009a082c88f048216fa055cbe312d600b61d994bd005a02ac33e812510060a0c0b886bb020a38ec67d8ce328761d6c1ef4125815600b41d980b180863b2c71d875f1c2502ae9e280ab16fe02c49a2402b976a200c10a94bd18a625bca2a93311b0e22cc4198add1832141450c802b23fa1e2489840aba97a25d413894bd26d2309c604802d07662d8c10a8c53024a22042208789015618040b58bb50796038c11e8bcd012a34242bd8ad310860b04306423d95fe412a0b5cbb102162d7a055c02d297a314c6049369024a1104625888d111e22047d48c09297a0ff42fa92270f1209c41d98b63184e19dc9b48c53121a08546198b0507360f2c071881700d622cc533846708ea) (ReplayFast.packedGroup 6 0x25741fe89e71242242c1008adb03c62a34535813717b22dac5ef8b871a7e2f7209bc791026d078e56d8aa7003e0d9c24e80691262078c4338791046e04da100cd812995078e6fe801f06ce12744b0895d12623ac414740a1804e25844ae8d7d07fa279c490801f06ce08e4131820103fa095448185eb05c217fc99e80a102d206c46c0848115b632945298ee11dda0ee41d781490d5a1564421888117b626ec5ec41b182d2348c4f34169804e25745688b1718561fb45ba40a1803e0d9c0138201120617fc131849d038d0246471800d0d4d00e656e8a69215a2f4a00fc02712c235f45eb896117a2007c048954512ba35f461f874512c201a401c86bf07fa02844a789e71eea4cf449c8bdb0d9e279c0298bd300ca31f41c28b90817f01bc036812e8143024435f894f0c1e279a048c6bf003e35f44b0895d00720ff404880a123ce253c4f38f7500862f5c5e890370c19028604886bf003e35f44b083fd06ce328c3c48e43017e253c4f3873f1242023c9a080a1110218444b08d7d01220d9c65187890d7e007c72180bf129e1cfc04780a1115600e4021895d077a0f0c3ed891b0d6102861b391f30fba366c28b8169014210ac0e4844d03c505ae282816a817f1e24048848f091a192a048c8010d7e007c6be896100720ff404887910f1e253c48c89e70b6e02fc06b943d08ce4d044598bd2812300e435f801f06ce240c72180911232446a048c6bf003e390c0488919017f00e435f8367040609fc160826881231afc1fe894f13ce248400f8d7d01ae2574048896108ce43c456e8bdf14d202fc0d842418d9e2f5a0d8cc1f26b62fba05fc05317a22f645e98c7d17ad024600f806900721afc1b39087102a35c43c1885f12321fd483683bf0142137426984e4803f253c4b0801f00d20e2200fc6491afa25844ae80390d7e0ff40298287017e1d1461f8dfd129e279c5eb870f036207945e886cf17b617bc485893915ba2b6c52e8a9b13be294c00f8da10d4e02445ec8ad10f4a16d4263858883630a1c05f894f0d0a35f401c86bf0c161a7473c92430f26178c3a184d518c6171c94040bf8d0a0a1c6be806912ba00e435f80bf036239e405b878f0d3a04043ff8519048201b424781691f4509066be894f0e8506c64ae84af0c16022492681b1129e22fa05fc867194a08dc05f88fd0c16182416181371dc2493474383b90a3219b42548c28817f329463d83671cf202dc020c78f105e058c217403987c2341c01380410d7e253c1208d57122e0d9c14180391ae2421c05f87831dba028201cc027259e0a0c85d80d71afa0eac02086bf129e09046ab89170ce23fc44b0806912ba40b41f083fd00a60d9c1a9846723263c3c215834522d649c465285430a920d4458a8e1d0ae200e21a9c9e7124243c44598add15c230145fe8c01150a189a141c027259e35f41d58041129e1afc7ba82411aae245c33883fd1fe217bc4f3892112c201a44ae902d07c2014c1b38de7077a08e4233848f21e236fc03e8add15b6297454d8a53029e0a0c1a88c7b194a0d4c31186a9015205240d1435387fa1b3c2528ec318450d46498844b24e243648b585df0ada150c58a4283817e1e0c9bd87ba80830f8435f83fd06ce01046c4828304ba3ccc9528671235e119c06b89e71166183c5f3424180a60ff44f3892112ba01a44b08d7d0e0618b43ca8d4f008e203c33890871eea1cfc99e8a9325fa0d445e88ae1150a2b6c5298add14d22974338902d07fa248436786a90d4e187c3a881490ab2138c2ec92cf025e090429c85d686a324844ae92fd15b6294c56e8a6914ba35f40298b8f183e30845f58af517fa2c1c1c192cf09960d4c1a887630a123532316cd7d12c22f5c4b0805317a2279c1fe870f12ba30fc4b0892117b6242c49c862b95ba2b8454291270c4f279c48586cf0e1e0f849678d57103233bc338875317a628fc63e8b588c1f009c4ae8c3f12c20d9c6be83fd0c2624840478801050e3dd49a0860f07c24a94308c0d71cae2f4a307c02712ba30fc6be804317ae18365e986cf0c264d04029890d0d5e2b745708a5d14d22a146fa84e304810a1e4008d89050d0a3e4ae8c3f0e8a006c1b38931108a0a3c151882717b90a3e14784288c0b006430182d709aa17de31f89b30c8917a600d8d7d129e3dd499e895d0e8a173ca658adb154e294c4b08c3f06ce1b3449786fd093a0b5c3c985e9085e0a8c5ef8bd9197a2f722f4c3fd029205cc35484a30bea0a8c6028c03197a2ffa224c0410891179638487491baa173c38783fd0bca1afc00d82e10dc235c22f2c7091b0650543038931203a1b122e8c9730499173e4f38c508b971be410845c9867a0bda2e2d017133516f61af83bf231a446a126c645127e14043dc94ba81131e448ca4005849a07ac002858a810b022404245a587aa0d7c7aa86c120e9074633d81d087471e1c3c083a3287a0f542d245b98a3238722d8c7851745158e17785628b5317744cd455b9256156a2c3c9310ab7359c15d86f8862312f44b283108aaf1e2412e8d13157e455485f80c302064b4497345538f921f343bb850c8a771c1c0d945378d260842297c43d06c20e5c1c983e5046106661af83d10a96340425e8103033113ae1e8835f077512be30582c31ed9127637e849c83833b844a581c103260052254c5d511f61d0a1fec3fd182d)) (q (ReplayFast.packedGroup 6 0x84404a85eb0c020ff40688ee11296064c0a48015004e25844a78c7b13ce3adc1709115124204842ac8a2915b50056050809501a2252c3008ee1032600540da81df03821a344af876912da02fc88885a10b2a445205fc94b1dc2064c05f409581b6028405b8109012a197c684816302de20d421481911afa080437d8026840349c43824191816e042404a8d09012e0b2204ac109014236943c7842503222104268809521c60dfa04ac1091b4a10943c78191108213442b88559016e02541b081491afa17dc1fe821101b6220400f86cd0e0a253c4f38eb71eea248435590ff127106460848da5084a02840c890e304ad06466d28361021213c4322863f032226ca084c0db01420b5c6d28361021220b421682f5113e329410084f509f2234443f42018c8a18fc0ce89b28213028406d82d71b4a042410082370c8a04dc013423789ea0a3c02d42018142036c16b81091b4a0d848c286950402009a04ac095190d08066638137925e1be415d842c821304240ce819f026d066e1d38f3517a5042605080db05ae0424268883721c61912084d4010422007c05080db05ae1e3c100869502121a3405b8841012a369420c949d0e7e04dc31b819b066a07242e98e1c8403015410086408423036c05085ff016e08dc108816305ad08462ff867d042108de13f85ff016e036c050828300b608dc148829305af197c70d8d0885270a0c02d84f5040243f2148c0971b4a1e3c2b894e0851f23fc32f84d128dd0a0e05085ff0cfa09fc141844b004d0a0e15d8429085a23fc32f946f190e135c5f8427f8bfe19f406d80a1105a43ec216825700aa438c26d421189e22c3206ac5a701a9036e0508ec701b60aec13f8691042109fe06d82bb040109a62fa953d0ca5080637c8026826f24c4013409585820aec04a94cf24be38742e68f871b1610946a940db81423b1c06d813711fe443c32f41379b4a05bc21840db81423b1c06d81371b4a025c2184137826e036c0508ec701a223fc1b0865f1086134431f8695230a20845c1413781b602848718201026e095e63d8026826f3b1c6b3883d222249c493b88ff0f1e025c37b40db826e036c100c5a70b3220fa06dc0a1026e438c06d413781423b1c068900e81b7028476380d100b6036c684923f088e2b4c32286430d1a1c1206dc0a100b623fc78780268143007c0508421084606fc6d280db02de025c16b816304aa080c1648027129e31ec37d80ad0b39036e12a80a1084602dc30084211b4a1e440df801f04061c2ca0080ac8143028410780db016e1e441618eed03be09a4295911501124e847b680590b2e1654171939b12fa257485188bf178a04dc67f8200826f32ec12b8803214e04dc348829284d3036c7768ca5004d077e161889f18d9036e050801f04aa077c6d2878f083e036c24f82031086134426b857721fa4a54134875b0e85036e0ef8da5083e104c3c7825501a2083c05083fd08ce007c013895f129e3dd44f38eb7124224f456d8a5304fe036c366892b0506210206dc95f129e279c00f8eb7124224f456d8a5315ba28645068da506961e3c25f83f508023a2412880550346206c05480cf19da2f5c42e80db170e0de41bd82dd0506210c440828f0ce2172a147c23317a50a0e2ac86a70bea2f4a13fc1b915ee1a5403e40db82f6068c40d80a9019e2f5c42e8ad9074a2e1c36883791c060dec16e899f1306039c06d8b5284d312542498e1c83bf0954068820f0142119c32f8d0904d220e4217827f004e10cc0688d090f1219841fe801f07ea25744af894f24e224bc4f3859703be24848788645019e33b456e80a9170e28348b3427f8cbe03446848269107210bc0139271125e165c87e4269a80209a40688d090cbe095400f80ad004e4de437c827f1c3a070c90580c118f63a2420a883e84ff0c6c62a8ca5107d09a60688d090f12095400f8203092a268447d425592c2009a11bc67d1461083e034802684070a4483240a18c0202dc1078026803f007c0508203178e1ba401342038142078e00d8026817f297c18440a1a802007c1b3802700d2028416b81e3040611243c580bf03be08dc4108255126210bc21582e920a10956013801f0142095422585ca84ab1a4400f4237803e0d9c16482d683bf034434a8cae817f009c00f86fd0d9a35f411b8f7512ba078c1018449187e0d9c05082d70f1625841fe89e712422f4c2fa86af15b6294c3548149017e077c12a83e3287a02f434a814084ab009c4ae896103c6007c1018449187e08dc5e98d7d17ae1be416786cd13ce0ff42008255046508de013801f06ce028416b82030f16078c22480d11afa19f411b4255804e25840f1801f040611245a78d7d17ae0d9c05082d70f160344338867717a608de0808cc90cd6490c4c742338e1e17d449086af15c227fc35386a9150a395c67387530ea205f47cc85850c52266a101c0271afa02840f1801f06ce0b5c068896100d2257494986910466172c02a82030f26181444a84630bd1080e225886705760bdc6cb834683c7009c00f836701420b5c034878100662b04348880d07150286013801f06ce12740508c910bfe00b40e340a1803e009c0f18a770f1a1124050895d10023e14756848d14f6113c56241e3803e4a4c01389611afa279c1fe8bd70e1e078c5ed4201826e29ac86e823683c70284013896100d2) (ReplayFast.packedGroup 6 0x447c4f340479afa007c0238373005e013435f83fd04aa12645eb8bd101420172026c6911afa007c1fa8047069a0dcc00b802f267e00543a2802700360ff44b08bd309322f745ed8bd70eea02541fb8b4f0cee038c134804d02f1025600a801b07fa00bc4b08bd30bea005c5ed8bdd1afa126400f83f5008e0d341b98f39129e05e473f89e680cb1a44032407d83ee40fa034c691101a0362026c265038d00be4d0807d0cfa17fc12a8015187e01340178017003e0fd4013816900d202545ed8b8700622daa04ac02f04aa2f6203ec25517a2009c4a78017009a00bc0b4806904aa005400f89e71a522f62033cee707e5013602690770d7e0ff400b8015005e37f43a2801f07ea17bc0138d7d00d2019c61b8b951842244c1a686cf09be21ac5ae4067804e258400b8bdb004e253c00f83f5004e35f44b086bf07fa17bc02989e7008e0d3414e8e7e808f026c013402f84aa00bc0238026805f36d4017801f041e0fe2017c02f0d120614013895d167900be01780190f0a13e403381fb16461362033c67d005e17fc27c8643161a083c8c2402f8bfe00bc32f8c90809b003c013402f805e17fca1d81d0805f00bc32f867d0bfe005c00a801f1992029c03380c1017a2b0427f880d00664bb40268e3703c2320421a886d0655013683d80e50e0a35bc06a83dc805f17fc017809703a100be2ff8cb2802f00bc0168016805f2684013894f002a009c00d807d187e35f4107802f002e1d1400f89e71d6e3dd449c8add151e056c4008c4d224e01345c3407d804e005c2ff820f005e007c203815a809b2dac7988bdc805f083c12a8027002e02744af800f005a007c1fa894f13ce00544ae8c3f00363adc3a2812115ba2f5c5c3834d14d20ff467681d517a617d440b89df0ede2d7200bc027129e009c4b08017003e0fd44f3890f20ee009c034895d0d7e0ff42f780150e8a2e1c5ee8bdf16d60d3459f802f17b1005e4f3802700d235f435f83fd12c2005c0238f75014201f200bd077004e258400f83f5121e00540348d7d0d7e0ff42f78745170e2f745eb80a117b20d34967876f09be2d3a00acd7d004e005435f83fd009a253c4f38921003e0fd448780950c16005c4b0806912ba02fc05689310756036c56e80cd120634241a58117217a02da08bc6bf00d20ff44f38921003e0fd448780530d1e2f6c4ef876d02130e245ec40cd87fa248448780530ed62e1c1a6868f13bd02b605f80150d7e0ff4026894f13ce248400f83f5121e02b404a860b002e2584034895d019a0424684878910d652cc56e8a5d0d7e1a3c2c08b86821349c43c785711c6a240a066d271089610cc05f80150d7e0ff4026894f13ce248400f83f5121e0254305801712c201a44ae822f01b6033433084f70efd036e30594b312721e2485e88811a12099c97340cd80a6007c1fa8add141a2e1c5b58bd9069a0f1c56340bfa292258400a86bf058902de13385231116245c4c540ad92c2005435f80a107f901364b080150d7e0ff402680a184822f4203ec01f17a22f5c02ed2cf190901364a780150d7e0ff44f38921003e3adc1fa809b069a017403e8a93002e258404a805308022f445e98bd717b619cc5bc8789217a02845338adb0e2e01342828881016d02863398af11242296c52a8ea327da138c2628bc517b20bfc65a409b92c201a45c3405d80fa005435f896100d2007c5c3895d07ea0d344a7805c80fb005435f842680bb0fd448987c507fa014c4f380bf12423bac56d94b2802f02546528c7b0082217c00a809b0cbe005c03e80710211005e04d865f097e0d2c00a86bf129e007c4b0885f194a01a44ae882d0142017400b80db1202045a00bc01f002a1afc4ae8069129e258404d865f097e0284416834b125602546528c7b008202fc4568e1d02be10b40dc81a3002e145c40092cf131502861a5890100de17542e988ab014202fa04dc961129e329400f809b105a2f0a04dc095194a31ec02089030c1625844a7885f00d2257400a86bf003e01f403880ad019a058c215404191fe010203ec92b18f6217c6528095002a01f41608e1d02be042432f8d090856026c34b410992c2253c034895d0d7e007c066860b12060d2c06d8523016d036e1fe89e7053a0ff449083f5121e52cc56e8bd107fa248448780530bde2ebc4ef40cd897e279c1fe805307ea033405f834d234e2e245c58b8f172631f45cb40cd8a2e02da05fcf7515260ff44f3892107ea243c06694b32682033c56e8a5d143229a40a78ce717a6066c3298723191501f600a86bf07fa253c4f38921003e0fd4487892b12c2217c63d8ca5012a01a44ae80530e160174421855909ba135c481834b00fa10b40a4815f284238745498f7505f21ab453a8a5314d2277c56d9127009a24f45ec888d08ea2bc45e88bd317ae31a483080e71a3101f61a586bf07fa279c490801f07ea243c210807d00da06e414081a3002e033405bd03d0fb901f61a583fd13ce24841fa890f1a7a1f9405080cd00fa005c0d140a18cce19bc3448348812b005435f801f00321e441618095194a31ec7708eed02be25844a7820307d5025600a86bf07fa25844a789e7053a005435f83fd0586253c4f38921003e0fd448791150ab202dc7b680891c8617ac3c8895d1b022b6c52986ad0292252c9d092d9170222fc3428d10802b007c05080db1102))) (q (q (ReplayFast.packedGroup 6 0x544b78929100200e41a78053002e2eb45a78b3b0f620dac26f876b0bc100e600b8b86805f4a4c017803b007101760a880948077005c6be801512de055c013894f139646f40bc4039808600bca008069004900bea008127004b2f4c00a896f13ce35f400b890d003f05e44e540179342009400b81a1012d005e012801f259e0fbc42980171bfa1d145d68d7d002a25bc02985ad07fa2f442f78027129e279c38787d907ea00ec0d892fd04722b746698a6901ae41845e9402b8bea09a44ef80e115520132012c02b004a20341f68b6d0456337c013402b9342010c0128027062a04b2012c01f17b6007c00b8dfd0e8a2eb400a896f00720ff401786130d9e17bc029802712ba30fc01583d706be01742de8169114a07948c69179004a119c0e1894f19de12844f382f90e1e242c0c791ef15ba2b6c1ae8e73151e294c57c8da10d4e054c26385b51ac501761eb802712ba184c02983fd175a005c3a2801f1afa0054683894f1eea4cf44f3862b031d00ae00b803907fa00bc013895d187e184c02985ef003e37f43a28d7d002a25bc1fa83551226277c56e802b07da341c4a780a313cd00ae01c802b07f900e600b81e2805f00e402e8bd10d2235843f388132802005c61f83d70d3e007c6fe8745175a35f400a89e70e1e242c0c78add15361f243e382390a0a334c8bc856503861d0c94a8107005d01765198bd080731a7c00b8745003e35f400a802b07da28cc6828d0716a219c45498be9093500ae5b5802b134200341fa801f002e37f461f805d0072383c3f68c4a80bb005c3a28a99154e2f745ef940717b100ae1fa8245122600544b78355002e1d1400f805d159e2f645ee895715a230fc5ef917d0056211c54c85fb0bfa28945539119197a1ce4352840308d1017622f801512de0fd41aa8017003e1cb450d8a9d004e00e66fe895d187e05a47074017802e2f4402e8bad1c62007c00b85ad07fa027402e8039004e029402980848057244c5ec802b16d502162f78bad0d9e00544b783f506aa24a44a789e7159e4f2c38787d900fe24f46178add15c2297450c8a850c46335c30f87e32096069c3868085022213146358b5a813b007c00b85ad00ba00e401380a507ea0ff40298bad1afa00544b783c517a2117c36785ef1a0e4d044a789e71eea1f645ec8a8905fe1db47e7403986be0f5c00a896f003e005c2d683fd1252014c02e8bad1afa009c4ae809d15264d0405280ad129e279c99e8f75031e2b7452e8a9b0072035c53089ef047209642b281ff094206fc05b8903241602a405e8bd30c462fbc5f98bb917d902f61fe86cf094a2fbc7618bf2816f23f4665822720a6120443291b3108500e69a08038815b16b4183864d2a6d029600a880d1689027602e8017003e0f5c013835f002a341c6da894f0b7a54dc08180a51149005e02e801f002a28cc3488043013a01a400b83d71ac202b4017881311fa00940fa81fd04be50146e980cb193e03744f781071c6e23ea00bc02700ba28cc22f809d003e35f400a896f12ba253c4f38acf1246005c878409d8bfe02b44d0809c815b02b4519801f2a6d02b6348880d15a9029e8768ed90a2a1ea466a409d8d2217fc78483b1004e00544b7805d1466117c00f86e9129e05d44f38acf013d005e704801681370e1c415409781921a541f789511afa03f400a854d0a8a3da41ca92490c8d0176a009553259e0fbc00f8015012e026c299802703420174a9b830718f623f4836839f2a8645e204dc027002a2b3c1fa801f012e25bc4f389231afa0fbc5d6895d038a068489390f10b5a2b7457083fd15263dd452e8a850fb2026c54486730d9e22cc6f1875301ae02a40e5869b0281025e00a896f13ce248c6be83ef003e2eb4344803b134225d41fa8acf224e07140d083550b5a0ff43878f4715b62894529805d18f6026c36785ef0d4e1f642ac876b13c620ec42085d51db2025a04dc73317dd025e15184771b8e102a02ec055018a11e200fc01f004e25746be805d0fea35d42b540958da61b4435540658cce1ea4335405d803e009c4ae91610d01013641382cd1049007e5e9802712ba007c3fa8781216e025408e845b129e01345b68064803f007c5e8801f0c9235f48b09341002a01741fe8a9300a62eb429286cf17b2025c8838043129e279c1a082ff03b9025e02e83fd0c92007c6be916126822a4c0299149175a1b3c400895d0a4a19246be890d05fe18340b58650812b24744a7804c80bb458471b804d13ce2eb4292801512de025c04a805d1eed025632a8094812f35f469d409587d2006a02ecadd14d2192400f8bad0a4a1f5a026c9e7175a00544b783c507de0f5c1fa8f350479007e4d0801f1c6e35f4300801522c2078c3c492db120643b402686e912e901362bd86010476098200fc027129e279c00f83f5175a00544b78d8715ba28648b08a3308be0dba00fc01f0f124584324835f13e60d9200fd1610c92013448689150b9e0fd44f980d11cd2458432489f301a2007c515404d975a0e64324804d01ae01744f992c701a239a4085405d809a3cd41fa404d87fa2eb48568a6915ba268461f86af0961011e60a8902805f0d7c56582df2235007e40180fe802f00544b783f506aa289c8258b4717a500560138961008e35f400f802f002e00545e98bdd17b62f5c013895d17be27c454e8adf129e) (ReplayFast.packedGroup 6 0xa0c31184670916016a10ac21501ed00467348e9500210a1e23d828f050e49dc9ab805b08520b9415b85b102dd0856174808f108a0854536834f013a25542e783d108a623b41a588f30076259449884410d9a116417e907701ba125c58e8261062329643878d1a842b025c1a5803b088611ec0398931085205240ca8ed50d9a25544b285cf08820d4410a82610a060c4210ac44312aa173c4988073032a05241a5847b08520f4404e8215056e0d221a8c8ed11f223cc387872712710d260b7826d0f0a240a10ac6cd11f223cc37c805b20ee098467a870f042a29621a3c26100b50d167b88c5500f9071e036807d038d05ce0b98260868300ec38785ef1cfd0cc62088829029215640ad432b85560ab407e410186be040218fc25f04ae387218dc35f08ce4b2c2a5802f07a234044c084ea862f0f141e68fd9012d0c5621b899a85eb339c6938d1f1442266c33c83cf203d040638481090482240c96d878b02020a22174c795220a0ba204aca53154e025435286a105e902565298a25081e208c156809486130a74a3d829e860f404c745939d05250bfe04b82f78d26273217ac8290d4e0ab42fd805c844f249452982270ac21a9a113ca5314aa36841ad8150824b0f4c1af893125860e4c17e821d044e182c37c812485d302848948847011d0b86029802d022d091e2868211948229144bf8247131106464928e2915fa2a6454d8a8d14a62a9c55d879d104a32f40c890171192158474281e904210b7e4aa80f685bb028401983330eea47ba09cc4ef0bce04e216cc78d04c629ca16bd1ab063e152a166c9090709084617d821080d71c74035404f8bda013a025cb37066101260258048841f006410742018a460802053c67b014d006e044801a83b7249c0ed41d5924a07520dac78503690b2602a8e98858b1a7c38041738d3e05ca161c69f0af90a7e36483fc853b1b0c1fe42938d8a0ff20b7c16f07f90a462ba83fc851f1b9c1fe42878dd60ff2141c6ef07f90a0635c83fc84ff1acc1fe416782ce0ff20b6c16d07f909b635b83fc84d31ba41fe42678ade0ff2130c6ed07f9097e39a83fc84b315e41fe42578e620ff212ac57b07f909362b983fc83a7074c1fe42418c0e0ff211dc60107f908de3c580190a46262a11ac07301ed088e460808480f3242403c421185a2088a0acc34f02b101ae2fa82fe809f1c5403540498092013a026c925009900c63f58030841f0f54136420392263832082c473020908063c7838083ff12cc14f41fd9216225a0fdc90d0e4900f6402803c814f153405341f789863f820f1c603112907864828c7c83bf033c7a241dd901633020edc459049907562f7838283a3016416c40d9805a03620dec0c30379071e65f84a2838b339c54841c19022076a0dfc9211cad008e0118d4c8373120c8fc406986d201a20dad0ed074506c63c7851a834f1a4c29041a1900a12e20cdc90f2375064e190873c8323249439c418f902246920c6c3e516a904d63fc8134830b241c37a409191be02420bcc5ff03a105d6161838c82e30db424e416b8f1a29320b4c78122b1057e36383fc82b71b2c1fe4157890e44a401980a1011e3b8c48f94571979053e3c287870201036e8948033014a1fb406d41438b9e00cc4438ce700a641dc07985f11a4e280c520850d0b5e1d2a0a0c0fb25dd04b61dd83d107b2272a007c00f128d049e00783de8243003c68b4117801e523a088c00f200d042e00781428213003c6c14107801e304a07fc00f18b903f6007843a81e7003c61a40e5801e2e9a070c00f1135037e0078ca881bb003ca1440db801e03ca06ac00f29bd033e00793be819b003ca0f40c5801e4f4205fc00f27a902f60078ab4816f003c9b940b1801e4d2a056c00f238102ae0078ae8814b003c5be40a3801e25da050c00f1885027e0078c56813b003c5cc4097801e2d82047c00f186102160078c5880d3040c6c6403b801e309201cc55913f627fc3534033801e30ea017c00f17c1009e4b380f6804b003c06f401f8cbe05c200dc83d071a20ea00bc9210d59005634980d8801f095400a896f1afa005c00783f500362e1c5e98499003e2d3c071850f0961007e967801b2802009400a896f2802279c491801f001e2b3c6be83f51342005c5c38b6b078e027c3fa838e803f006c00780171afa005429f896e8037500400a896f1afa005c00783f513ce243c00d89cb134225d41c481788037006c4d08d7d103208d200dc0170036007c0848be28037003c00b89a11afa00544b783f513ce243c02989cb10d6033c40c8923159e1a1462084050a3a2b0c3b587891a062954347801b0155007e4d08015002e2f7c029800f07ea279c487896f12462b3c6208bad0b5a0ff43878bdb17a2221c3b685ef23dd003e00b8d7d002a25bc017800f0c26014c00f86851aae50046a089e6803f00bc0078613050d003e017800f003e0a1c5f7401f801e2f6c01789a1062e4a4c058400f801e242c258400f8072009c0178017006600bc007894f002e35f400a801f12dd00e60178017002a1a146ab94010ff500be0178d7d002a25bc01d85ad07fa24a45498039069e014c4d08bad2802279c99e8f7517a252d45ed86cf15ba277c673876d195a2f4a01dc80100760ff471b8027003626540c68024807700bc6be80a1005e2f440478027129e279c017869f1526)) (q (ReplayFast.packedGroup 6 0x334465c898901fa292452282ad0b162aa45068a9b0a1a29f411c81e709d62c0c04e40058eea014c48f89df14aa39fc5548add15321c2438d871921822cd4668898900c6292468e8a4513d2001453e85050a1a037c260954a82e30284019907700a60d02005c00b005d04be12b831f0f6e4bd206ac24106ce39e4659834918aa04bc18f85190a79002e06a8a6d014a0284019800f12660314028907700a60024174808f0076002c1cd847b06ce03b484f80dd02e207a414785eb011e08e41e1814f12050a3e05080331dc62b7454d8933018a03c406d41e9a0ee17c42f9839b14da00ec673871b0e32326c0f48d5f135643045218add1536132453e41e9a0ee17cc673803b0e3217c438d8c9b00a603b484f809706ce11ec17c81e905462bcc07b41e98e1217bc2f885f30bd61dd448f8ce703d229f454c8aa71052162c2ac8a5102b6001c0b681e51c3a05bc28c82358f0a3c620f4c7090be217cc2f5836719ce1414264853d148239344bf809d0ffa0c5c104902082e31dd448f8e7f13be1c24387871b0e322aa456e82412182357c18288290ab2331414e86cd2a9503b6942810929a5002e06a8a6d014a02840198775001e24cc062805120ee014c48f800905d2023c01d8445048a04e4233847508e605c41018e551ba217bc2f985f10bda1c6454c8aa118d226ac07e8a0b154e287c52489c10b160a8c0f4800b013a04848c58e6d01d905c601980a50fda03c48944139814a00cc2228245001e24cc06280a1123e43042df8add078a0f2c0908a9b012e10f41b08fd501b629f46bc907307261f9c28281390175035605280a10066003c06a8445005e03dc4b294b10fda44a206ac0a100120144029907705d2023c0178933018a272c1e8803306be1dd449980c5123e00ec06a8add057a3b8c084824102e103561af80d513be17ac0b8cc910021014602880f681331e1c74e40958546002a028c02f05d2023c050891f1266002401d884500a2110c49889650d9a09a40b8870f01a200b401980c529962b7456d8a9b14a6024473f85f5250a0994030c0332252028405280db242608e4222847b1cf20d9c0a783c280a30ba40288235006501763f991290f0229b411d89310866114c67b809d0a0219143dd87c101520c243fc820704ce4c0c222812106ea402a028c28f14da00bc174808f1266002442287c512160144030823b12ca24c4381845308aa33dc22b84a7096a272c28086450612099c17f809d047602844488a6d123e043c4108d9f23520a4c16580990e12240c771913f15ba111450c805c80c300ec3878051014222443ba890b0f8a0a3c536802f123e0024673884512ca24c489494cb0866212c4248e7f012a2b6a028c0a1051e29b401782e90076339c422806100a208ec49882f719ed018605088910f8a0a3c536802f05d2023c48f8933001200ec6738845012e014411d896512621c0c229845519ee115c25384b3096a02742808645104246146cf91a901320a4c16587091dc62b7450c805d088a3eb4481405d88da0f242df8fc504724a14192831e80a3014456d82bc80a31c3c00688e311221dd4485891f14a62a9c0488017000620a42c9815305560b54156840900a23234030805d128631a4570850713690a3e53682e9011e0284499802d0066031401d82690e1e023c22c86cd12663b8c56d8a53012209944e5428b819a02fc1ed8d0b1fda4b4c14542878f021fe45964235805a023a119c02d0065085e7bf8108842b0a0c1a3420fa8660d120e6c21701ed0026004802e838f182c7f58669207614ea0dac7810fee2ddc03a851d0fa905ce1208e8c81d7212c424899a80a301445588854804b230408492850076173c0588def0d9a0b32004c2e9011e0094004817301ee03fc536834f013a06d41ed835b06aa0d7483b810f069600ec67384531f762d342d29031015208941a184bf09ee25fc10789bf250a042404f80eb03a6099c130830881d723b447c88e511e61b3c6f18a5914ca28dc81186a9035603aa0b9c02506960ba40478845039a11141a6809d1c9e10f41f38d7920e60d0c02b80f712aa24c40e38173068907360049077004a0ba401d80a1108a427c08481cd01ee38dc2e7909f250a23b4479808f088624c44b286cd04c244a42d28def059a02720e6c00920ee00ec36780f700e625540a489650b9e11041a84009908a00240e6893101ed0736174808f004a00240e6844301ed07361a58a6d01fe0d3c1ed809d1ed203249508eb50a020732004c02506960ba40478845042a09a41478009270e0274143834d0889002653680ff00120d3c04e421585d2023c10a8a6d069e0d4c04e4215804a4e1c04e834d088a08d40129387013a0d34222909f02124a1436688f911e602840a486a914a62b6c07b89550b9e1cac4b29128804b0ba40478215088a0d3404e802504660d4e22c80f68467085407f8445069a02744228232804b0854222834d013a03fc42280250467466407b402581ba085422282e9011e03fc1a6809d087a0d5401d80a10d9a009407b895512ca173c894844110960d4c11992850e42182c0cf950886a70a0c0e9950906c5009606e9077042a1114174808f01fe0d3404e8527014a0d2c01d80f712aa25942e78e8d22521b341a6809d11da23e447288f3014200cc12287ed2426009472a8a9915ba1c3c52d8b1304c2) (ReplayFast.packedGroup 6 0xc9c19b81b51c3a001483b81c915ba2b6c56f8a6920522af446481cd250a03b483085ed0fe2039c244897b1545073607c81c08393247c80589390bca29b20e0c6871d4d014601782df032a1e544228445024200bc1e285cf019a01443a49129013a0d341e48097008a204406c805320ee03dc42f8b11014211040ec891f1256057c9428109013e447c2f685ab059a2b7456d848901ae039c36c8a5d20523bcc0118b4282bf011403880f50a321a1c01981231e3a15547b783271dee17642e188cb02be049c55c41b5923e21144708053001a03dc298882510ea11b455586f914da2b7c2f28dee80a3014401d419590d203da0c9c46708da12f493b8a6c8313096441d404b8e361c6449a8937119a0b6c88583b300950606126829c82fb115c08e414581f2075c850814504be072206cc69306b20362069d19101a50596349816482e31a1c12081471dee0a7c23091d90a9d04ee31084e31c6e153c7fe85ce81d7091c54340c182ce0a7a05bc04509e603ac0e0402b8cf6271c983851d1c76010c2a7859f0b8e020200ad1290fda220c2e79285012e02ac01d810908fe06bc72a8ad715ba08fc121827713922a6c08f81f30389001601684ff1dd211ac40881cd016e005407b8dff04ca02ac09d80a9000a14d462d87bf108a2c4410380c1005602840199129013a4a140848775110600bc4aa85cf123e4bf456e8adb141a29a455388250ab200347db837b0a0a23e43284169801a4c7a015c02d039a005407b82650276204427f800518b6208429a88451dd218fc6ff80a1006644a404e8097250a00ec3ba8883079200bc222895500e6173c45c8a6d035e2b6c55388250ab20034015829e800b03dc132813b1dd2073400a846b0f0a1744060943b162224c4002809d012e0f240178445094e44fa002c0f704ca11ac09d878501822c4477485d1005a07346ff80b7102213fc0509129013a04241d08a0919d237bc002402b869e02dc338868b0066339c05080012252025c942803b0212220c2fa81890eea00aa00ac811005a011400a414b844a3dfa0a0c16f052504f62f78ce714a6089c6d08a6d029210ba00cc0190f16148c30584e08267097485f406d8792025a000c00100a303dc01bc967005d00263f680a480030004002ce370b9d0006174808f108a00143c08001013a002409e82250fee1ef2004c2e9001202840289077000a000404e8133108a023c051803700a601b40a0810880db01b40a0c7f7015d04f617480090142014483b8005000202740998845011e028c02982171efe01b6422806d09c634aa036c933250a02fc2f68df500da2962099c8450d9a03dc4988453005d028e06e81b5013d000601b800500a241dc050891f12660ba40478845000229b4882912901ee02c40518133017e0092099c781048239e4096ce8d0cbe1fdc11b40a386e61e043fb806f8f7a1eec55985a3125e0b1402a8195045e07e4217406d923e33a44ee881f1271000600282e9011e1fdc0178933006e0144029800105d2023c002884501ee1e043dd80cd017e01b44b2806e80db3dfc03684ab05b101be06680bf1202030c267874f22da1f840c9806f076e410a036cf7f1d1a37743318eb2806f24cc88280a3000a24cc174808f006e02fc3b280cc806f02848829129108a0ba4028800501ee00dc8278add141a297404787810ff21ef410387bb09c60a1c04c8169013a41dc004812d00e201b40998f3f1cda4a1422288a115c904ce3fc809707e201148bb412da0ee081c0509129209e2b745068933011e1e043fc80df088a39b404b8a19067e08e414283a901ae13cc08e80eb83b204f206fc25d067d00de04782870f021fe43dd80990017119c3fc8781034213cc08e844508ae11b40998a6c800b014483b805300120ba404780a1108a00cc007800b02e2001406f80ed01ee09043ba891f1266028c405809901d61c2418f8ee306722b6c5538037025a0a0c130892f00b608a415985c8825b24c414f92710ab2151c2ca88290cbe236c1518323086100de13f816f12621e1401b927081d7202c04c80eb02ce05bc3c285470f7607742d1829c81d7202c149815b050609842a3857f28a6016c2e1833d226d037e42282e9011e0024028800b02e2001405080330eea003c83b8053123e03b412080f7088624c4141826100b608a485481d1063e0a8c15b806308ce108c860815b15b615641ff406380c623fc1a4842a80c720443de400585d2023c0048051001605c40078933018a00cc83b8053014229b40028445005e03dc48f877518ea2b6c8448a2515ba277c8148a1908da00ec67389652252212c42480df1d76102c15582ad1a3e260c075814b0db605f403140df88da247c422843312620a0c130805b045207441518411030203ac3148d1f165209248fe40638e32176c3aa4005805e29b4174808f0012014400581710142003c07b805320ee00cc422893301da0904324839b04e21dd4062891f0076339c4b291291096212400285f30be2018c7718add15b62b845068a9b144a2a9c5428b65013a0bd415688290282119c238846f01be16d457d8a7d0fce08e409688ff1dba030a0a0c2410662102c12b825f063e10cc55f81770282434449840df931203f4528955e80c71dd448f87090e361c6403190c115b62894553832b0661018e38c871b0eea247c673846708de)))) (q (q (q (ReplayFast.packedGroup 6 0x486480928901a103c612d80f1014a24041e592db012e386415c40f1878a096c7b480a50796025a00fc88122521104443801f0065036612a878f1075034e23988990496103203bc02f01e2009c07b407183ae073201ec15f01a500a62f78170804f00bc013812319ee24c403b80510242011401783c5007a1be419d807105ca00a4402837080e300bc0908051004e259c01e8955019a173c37c81a700ee023c0918445078a0744103807103ae03643b5876d01c248fc575803281b300bc090805112ce00ec01e89550b9e09a43878921019a1b3403b808f022e44a4222809d069a036494285f52272277c10b87d908ce29d45368e27026d036608b912901ea00d411180011bd231fa038c03b04d21c3c49086f906761a4c08b8cf7008a32dc0c98ea7028e070c49e863d225e2b747d98035151e1f9c00080e10f3900f601789550b9e41dc03b808f022e00bc091812100a2009c4b380452252111404e834d078a033c06c828300b60cec01e80f50d0e070401481cb03a2086c0388709038d01c609081230506016c013802f078a0144022833b00ee00f407a802903a2081c04780330eda44a444382230d0e051406786cd022e259c01d807111e224e43aa8add0bb22a3c52e8a9b0f42186430a813a80e30484141805b004e00bc0e8821b019e24cc08b8cf7042e03cc03881e91e4a387201ec02f0242048c141805b0676033c4998077022e33dc028802712ce011489483c5250a04242f6821729e200f40798029044f07a479281e683d323fc3c7816f085d01c6141805b00e211f40f388ff1e1d00f6022880522ee1e240368ed31c3a00f420b40d98d9a00ec490870f0bde0b140b881d9033e00cc78e8ef301ea19c406b928500d642b203bc02f024633dc0908051004e259c01d8045225202740878445078a1e540c7881101b2255402d90770b9e03340bd81d912621b34141819f12421c3c78e8ef30ce21a1c06b9285215a0b3453480770839048e028812103d2048c02981170d262dba091c05900ae04840918805166601440f48121024603d49428237005e259c084880512aa03342e78057008a44a40ff8e89042f111404e834d014203846f7891f1f19048e0f4802f00ae0484028802712ce0f1409182170211048e0f4802f00a2048401383c5024620444aa8967044e4a1411b80b101e508de2f585ed05ee41da113c057042f08140e084b7126100a64e9802883831a1c02291e10381048e01981e9005e25542e7805900ae0484028802712ce0114222809d069a0f1410b80d9023a24c483b8783096a12dc050812301da01c40694217805e07a402c812100a2009c02283c522d612d449841e9805e255406685cf0242009c4b3803b2252111404e834d0d9a1bec130859f0b46014c83b85ef12421c3c10b803303d205c404788111ce9085e01d870f20ee014c0288121008a009c40280f51a561544942809f011e141403584ca83d300cc37d907704c2014c222809d069a00bc05089550682173a0f3c2bb28de0b8c14083b483771b6c36c8439130e28b20cac6d90b221882044c7811c7d007e85e8789011220ec12c8255049a0b8c70e9277003d0626447846481730eb477a8465127101de1d68ef51272223403b406d8f1222ac0c440679076093402d4027805e0144078802680a31114036809c804f00bc16f802f004e03342e79129013a339c028808f022e21142228121005e0f1401d80f7032a06ec05c80a108823ac4070816903ba17bc2fa870f250a45bc6f78ad701ea2b7456d8adf0066055c54d8a53154e2af404982d100cd07762f58045108a06a483b869304d20bdc31f805b09c60cec1798f3d05420a5c545880504722a5c76180328353339c2f685f30be24a1407a803308fe163c5468aa71cfa1e745de820d05de34920b4c34d14aa27744ea8e8315722b6c5458aab119237bc63a879d109a209c5de910b041a09aa05cc195005e04842228051011e173c06680f72252027408b8845078a31ec6ed8867034e41dc0b48283017105a60dd803b069a339c42285ef0e1e1b3c0b8803301ea4a1404f816916f237c40358a5309da29520b8c76d110e3efa05cc1a703b2011489480b903521a1c12081c102e24a7c3328292835329b401d8ce7022e4a14084809f0bda361c07987d915ba2b7c4028a69157a45ac8308711064e039c46788c91a32176c4478c68832b00bc09080510b9e03dc89483c50fce088c07a8195035206ee48f8923124202845368c7b1bb606d60ec8283017106a60908051044603d40849285007603342e78445013a0d340478117005e0f140b48a5b14aa03843cb8c7b1bb607640d39077013e37d431286cd01523bcc99281a2832b4a1402285eb0bda17d483b8269034e1a4c31f8c7b037606a414e416994ce2b6c6f78d4701420e7463d9061034e41da05cc1671dda068c0e980b904aa0a7a09fc8e102d1034e3438045038207340a38e1d01a606746e04051832a03dc017896710be38dc02881dd0b9e02840178445013a0f2404b8b1103b2110422b9129019a00ec9e681b508ce028448f8445013a0f2404b834d024200bc1e28045102200146e090771c3a073494281090bda0b7409f803c83bb38dc2e7885f0142247c0178445013a0f2404b8b1103b2110422b9129019a0d3467380510f2a21140908271078a259c25e803b1256) (ReplayFast.packedGroup 6 0x1cc1b38ee11e1e2bcc160817502da059c0b781d31c3a31ec02d878f107617540c040d180e6208406841e3805e17fc0a6867b04f22afc2e5851900aa078c3ff41c7847609a42788255061219120a6c02f07b219ec15f9193038e078a068c367005e01cc23d84431dc23c3c06886f9029a3a22036cc7b005e1e24058806d04c2079c02d41b5805e110c0da401984821e2448190ed015e095429180190a820192043c9210d9e3bd405c89cf010d090e2f786cf031508fe48f904f110a119c04a8cbc808f17fc0234227805e110c7708226846f00bc221836101820a0c130805b05763c3c7b884ab2105089e017836118f23c3ca19852e841f09a40604201842626a42c68ec4831b0904017816102d60a241418261181a0632033c067026222b418f41bb8376201a098c24102d61e2409882e71c8a480c12a815a83f7201477d4197805e114c1b08d6d041e3672033c02f07ca114c3c4819702c2036414190ed12c6019a0fbc24104aa07d610084e083bf077c060c02f0886030474481f503a5077e01784430506098463d805b05760ceca788226818300bc22189311d12030412a82591062197c1718af282471e245ce89030a460192090c02f08a60f9409181211d12032c7848e2f087d029e0178205014e216a0b1c1df0e1e07ea09dc8050f1207da020c02f0886161c763855b1d120104068823715e610ac0ba813b02c508de32f85171b7907ee5d48bc083e316cc01741ef99e607bc0cd41af92420e6c38e81fb215e0c342338d5f22aa3bfa0d6c0e72165053e6f7904f0e12119c14e9335060105062ac9188825f0604149828300b5021e2f78a5b010d0356120939906ce39e43c2814f02de0354097814081ab24bc06a408d923e00ec6739285021203b40d681af0e46023456e8adb14ba29a45538f810996415c412850903e2158a043ca530c46021c6d0418184c20602115c51d1bbe2532111c7f70a3a37747bf421b92421c7c2da86a6842f147483441fd8f12201412e836b14e507be0f7824e80cf31ec03341f582ce3bb206fc7810ff23eac572832301bd07a60b3927c8283074c0a04151869e34c40a889f70562267a0f2c93d1272119c440858683b7272c53641d7904246143d7419d8c7e13c427d819d104249c432f80c91e1624c20cec821039a067422591a90b9507367448eed038f01542e541658df608ec0c981650c81064e11d81930c81070e57783fa834b1abc49c870f17f9064e11d8309060e18fa0bfc65b03b505961268308829b38bc0b140f1873601dc22980f11261032643d80c8828f37f4673803b011e0284000803311060642093c40314d9032602d86f90c82067449840ad888a24cc0668a6d01fe47c202ec967007602b4387805c815b00ec48f80331216207419980ad20ee0004673893915b6294c55390570546017409385ef0d9e0d2c64b86a914da0524221842e80bb38dc01d91290b9e247c06280ad20ee00cc02e881d00021dd4673858301922b7456d8a69154e3d0c0a385eb0482074c52a92850212027c0f285ab0e46194404685090ac5051e8948033103a000471b85cf123e01740648adb154e3d0c2ac8add15362a3c06282610eea0a743848147013a114c4988873011e02143ce8ec315ae09cc00980a4828f09848948033103a000471b85cf123e01740648adb154e3d0c2ac829f02920a74384833320ae2b845428add15362834547803b018a02b483b87750b06051c53680b110e6023c0428e1f0f3a3b0c56b80a5040e08e4193804507e20a5a0a3ca2519ce0aa41568f1719e60bd468f83151d75032671b803b2252173c48f80c504c2207401981af1bde2c4c942870908ce090414e859b04ce02c44988a6d08a612cc80589cb057e1112056c6fb015a00cc4b389652252220c37d805d103a00043ba892512aa173c062802d15b62a9c82b82a305ee13ec34981470c8e032404e41478bd624047ce8a5514da0d34579847b0889017640e800111be014c00686fb12ce25948948f4315562b7c05682df005b00ec15e85ce804f25944b386fb005a009c4aa88730b9e0a2c058814d05e202840a3805c804f00b437d8117004e02b611d82f6804f00b44b286fb00ae051c0508e8918f6255401a84a7096612dc22185cf05164a1405e8a6d015a009c2228165047902b613887890f8a016405691930d0606f2016c6fb00b200b422983e70192058458f4147924a20744b289670df6027417b8205005a0b842f592850212051c04780e112aa057e40e91290b9e110488f8fbd15ba29b454789df1a7e0d3405290c30889053637d895510e6140404480b10179051e4aa828a827713c450a4137887a0d841cb839307ca11dc7b8407d8f021fdc28e898a80a3025c222805104f60272026c5cf0f021fdc28e87e103ea01d4190888100760284000807d123e03dc09b8a8315522b740268445019a2b3463a89391ce208a4536870f08ce00bc08e844302ce10b2026c91f16ee025c30587810fee14743f080750642220467384bb1cf219bc5368709063e385433c8939034a23a402641378f021fdc28e87e103ea2ddc04b860b00ea0c84309805314ba283409b84bb0cde51fc18f88690bde1b3c0bf4137840e11145668e6d04560272007c0010142173c0628033001e3b8c3ba938f15f607f441290570e360c0c263814c824723fc3c8878f18bd)) (q (ReplayFast.packedGroup 6 0x45c00e80e10b9e028448f84410002192404e9129005e11140188033010a05a433d820519ee00d413480c9038624c402a83f103b900d600080a1006611fc01d8ce7028e1c3c2fe85fb0a1a3954520824912fd00c607a85ff011e00742e784410142027401882690cf619040ce81928063025c22285ff0b9e247c01d9129005e1c3c6f78adb154e32f4151867b040a338c28e806519ee035c722850f085e29b200ec0310f06010c12d801d006a014c05e80c510be08d4120810b09e607da01ac02f0bfe00d412c93991ae208bc0618055230a05e2021c0310f06217c00e80a50c92173c01d809d2252339c0668077088a0d34021805320ee02f40f380b112421c3c2f786cf00de1f9c11a8033110e091449c82030b7e2b7456d877708ea286454d8a5323161f346d085bb0436022c1084043888a01dc0668031003a02942e7803b22520934387804314da02f42368f3b05e22b740198a1915361212021c031005e00d442f844301621be437e82bb03ae05e2018c01d0076027408b8031008641dc02880c5014a023c0888649005e1f1404083db129a01a4115408191da23ac4749077042620742e7803b2252339c04b80dd19d602cc1e68e811c220ca4427885102ea283c5048a1114261b6c68e899b14da32ac55e8ce913222a145208a470f42139c288856701021c6c38c874d1f623362040c0810aba32e42ed85c0810323146f0818880a3173c04e802f017a110c1b3909f02ea090c04b8a5921cd010e0188117003a00bc2ff80350086034405e80c50f124c0c291867b040a48140408d328063027400e80a5011e084c08881170b9e00ec8948ce7019a01dc22280bd13960d34018907700a200cc122876d030e3b0c54c8a9f15422a345059003150a287c0c282eb06f61cb48c580b50c36187449a811880a3173c00e8117019a02f40189077005e110c03b809d014a023c109803b049e248438785ef0d9e0144343851d023622ac57582e301f23b84305866a823714743c48111042e08e418c88430ab2476423086a70a9e29d401f89ed04f900c6222808f014a0274894802f0bfe00d433d81230066221c018401d8b9e00ec04e9129005e04ec0988557018a00cc443801d0f06096c536892300e241dc2e7809702fa0c44873401d805e04c4038809d026200ec2e7813b00a641dc0178557018a00cc047815102ea29b41a78923010a44a444382710c92339c04b80dd0166012c2f985f101d62a2c52c8a7f156e28244e28195003a03be05986db160619e431088d5041a1c643cc80fd166a024c56f401d848209e4894802f0aae00cc0c285f3016605d4536834f0eda0f641cd82710c92339c6a58699003a21144de8d1f041a4f041be84e30c2e10cc46a893101de085408d833b039612f40bb8abf063e14640d892d681d7248c6748a9723423c1c075404b8eda221c0b889df09be1d3455d8add009624ea0a8c76d2252221c017870f0bde1b3c0148fbd06a229b40a48072826304ec83b80530b9e00ec04e9129005e033403b8445026200cc443815110be1e0c0d981e714da400456e8a5d141a074401781c1031e08520e8d077012e037412a41b392421c3c49c8add102229743dd809921ce13cc04b81b3016d054689485cf0066221c1a6803b19ce023c042876d0052077c536892308da40042df8add15be09245478a0d13be2af40c2901f1a3e1712014c9210e1e00a2098c13b013a03d406690770b9e00ec04b813112421c3c8738a5928c607ea09dc81d0b9e00ec04e912919ce00bc12585ff006a045c04781e3019a01dc222834d027600cc04288870eda19ec0e1826912561be4490870f059e24e40b88add15b62b7c2fd8a9b144a388c55e8ee7040e405c0e88151057629b20e1c02f040a33dc33d808f022e17fc89489c70c8224c4271819d108a39f45368a8b19d240020dbc3d106be070c0db41a3857237cc0fc8e18800b092c0024167805e110c588892b03b2059c0d140d181a200ba0e0c02f07e224c422b84b70381099667b8e8884c31b3474441318f1204c4402851d04be3852114c02f07ce41cc43982610161018e017844308f601cc1b3816703022c44058821504520adc03141e790be00bc060821504c2079a126c269005e092c1288cf70a02093427242358f06217c3fb82a71a560c2c45584fd09e62acc161884082df00bc229885f0f06094491182fd0b320b120b6c02f00e60d9c0c0816702da2c440588215050209b415982b71c3a05bc289823482fb1e0c0178811061608a410a817c84b700bc221847b1dc243ca12cc4ff0efd095605982951cda10cc12a4257805e114c0cb8361095610aca198167185a2c4410a80b083cf1e0c0f382590591095612882070d9a440c3bf424f81820a0c036417f88b200bc229817f126105f60be825084971e0c42f853483d309040f4824b04520852125c241005e110c40881e91256085404c833b215209bc03184ab1df107a6017844303d20a4a118c313256d02ee37c8e8880b311dc05d82310f1e016442082c504a9091e16b85692355070e0e18abf0c65032e0178453019609a4744409b805e2d347dd8205273e026a0dbc3d106be070c55f81b723da4ada0e1c78908ee3c940e18e1880d301a4575412f863e04ba0c0c02f08f62bca038c0fb030201c47f485b883031bfc343860b18c505d6017844308f6) (ReplayFast.packedGroup 6 0x2140478007250a339c138891f006e00ec084911f1caa034c56b815715ba2b6c12482d115362a9c19781f3177a2804502800d1ab2017c73f403f806e00ec04f81e1011900f60178041000e023c013844500664a14894802f110e00f44b38109007e004c34981a7013a045c1a6804304d2083c0b28264808717d44908170807f001c01789670212111494280ab012e038c0df8269041e0484536850f013900f649980270066023c00392852252014c83b85ed006e00ec08481e103be03ca013c08f000e4a146739129005e1f1401b803b004e375412e90c30b9e29b4491803d000202840708441223e06841b58adb0f1a1e2c6d592e5154e06f4041846701ae2ef441380ab10660ab47c4403d804e00bc1ec81fc804f00bc020808f006e00f400080a101c200fc40284450076001c9429129005e110448f911f15ba2b6c5478a1914d22a9c5de8827001a010c1f88045004e1a4c0d38fb300b6138c19d8ee50f45010e003810900761f149428ce7005e02ac04b80e31bee205c7b185f904d23e240b080f103d6462c04e403f888a001c0849285005e00fc020c9550b9d00fe83b85ed00a600ec8948933123e16ac0af80e3013a004c04b403d900a111401b803b005e37542e7803d007e004c02280270d26069c0ff8fb318f6016c278833b29e2276c173403f8076001c942802f0156025c071803f04d2083c078823d14d900fe0039285037e22cc440846708da0104536403d806e37542e78805088a001c084803b0f8a023c9428ce7005e014c83b809f0bda002c8308fff0ca2039c04b8505002601147cf809d00ee0d3401a81df14da248c6c3846d0fb22b7456d87730ee2346450c8a25130627940cd89d103de0c0c59440358a0a339c894802f12421b3c018954b13be1f642718a7515ba29b419a8443202900c649084cd1a321a9c87f80b88017001c04f907700a6042401d92852252299c5348add1b0e29b404381de800f001c0178dd5018a07b40664007805e2594017800b08a62fec017800b08a6001c053867b040a3eec94d939f0b9500865538bbc800f0084017800b08a625542e7808f006e00ec1f291290c9209c402990770026025c06e8197006200cc01f808500521c2400382411f764a6c09294330602056a018c02f00160f9401080e112aa00dc01d9129011e173c22090770026065c53680dd012e014c050891f19ce07b422280ff20162b7456d8ae113be2a9c54285ef197a063415582a902c21c243668679100d008600580210136029a010c08f005e002c2298955006e00ec2e783e522521924138805320ee0084019808500260374014824103be001c1af8fbb253606e4a19812e800f173c5368923011e00cc3b6888720ee014c673844501fe31d40698add15b62b7c54d89df21122af45438ee70be2001ca7e81428053221c490870f00521b3c49c8c9d1639008683b8053005e002c4aa80370076173c2ab878902c21114366801300ce07ec0b58cdb012e0374490870f0bde220430582391272393456e8a6d14ba286403f8623022a066a005c037005e255400e85cf0042002c06780df0189002e010801d013a00bc005803100a641dc03880a101be00cc3ba8703005e0f643ca82710b9e247c2208001007644a4673809700a229b41a78043006a2b7456d8adf141a277c5538abd20ae0ab415582a91a3e27845008219065e2c0c2d488ca806b20441209399123e3b8c49d870908ce0afc3c2851509e6240c33787bf09c2276408183b723b20a4416585511c3a0a34192400b8042173c00e84410142000404e9129005e01dc222834d0062002c408803507e20174343818f00b60764086819f007900d6019877520ee014c222834d0f2a09c42e7891f2252339c04b803514da11b480585bf15ba2b6c1248a0d13be2a9c68f8e6d20ae27846c840358076173c48f80330eea41dc222834d012e010c06e912919ce10040f48709063e37bc17c8add15b62b845068aa7150a39b414a90570cf20b4c0dd400ba0ee11141a685cf0142247c220802f0ff21e0407a816b19b6037411c804d0b7e1efc3de8875001500c600280218b9e00bc01a9129011e173c00e80a1007600c483b811704e2247c0008649013a339c017802103da01c40198085012e03740288a6d069e012c2f985f101d62a2c52c8a7f141203bc6a54051805e0f64221847b00e60d9c5fc919315e63b5465b82c6807f021404780a1000244a467381571bde45bc56b82fb05a22b842748a850cf22672010d129011e173c00e8441014200ec0189077022e038448f80010c9202746738077088a0d3401f8033010a00a4069847f02d206a42f985f1012e163c01088b10e3603f201fc445069a41dc04782710b9e247c01d912919ce1f1407a880502d6147404b860b0166010c01f8709063e097c70a8def05f23ca418e88ff0f162b740288083141a28648148a6d1c0614b40cd4051805e11f4579403f81ba147414480d71c8a056c2ac8f9f177a00fc55489c9023d008648f8def22de2b6c5709003150a19e401040438bde1b3c26f40318b9e00bc0188035819e07b406240318c26023c08b85cf003a028448f8001007602748948ce7005e00c40f68071006602140a6846708f6120c55f8b1314da436c56e8adb15be1c2418f8a8f14a62a9c55e809302ae45bc0c282ad07e500c62ff8613011e))) (q (q (ReplayFast.packedGroup 6 0x8244cc8e6d2099005e48f834d0d9e17bc3878def15ba2b6c52e902914a61224835861f03aa008a00ac02f12aa023c83b8053013a00ec00280a5000e1114673802f0b9e00444b2801d225204449428109017a17b40278097002a06d463d806d003e00cc12291831d86398423984751532142c4448c68802b17b41a686cf124201ac5bc8f01006a00c401c4011a0ee02740038445000a01dc51785cf0142247c0708001014a023c109834d0076339c89481110882041459f8d3f0026400c77a89390be617c454a8ab90e3203f45098c6f1c0602d4670400d827e2b6a003c02f12ca00140178007001a2d341e88225002a182c0084015807600346ea85cf002e02848948001002a1c3c6f78441123e2b6c55383c115ba2974003802f1f7602a40bf92850bea00ec83b809f1f8d005600b80a1000200346ea85cf000e00bc5a6822d044a3eec05483d106be114c00280a52252074c10a8e69002224c4019810910e6002472a8b3915ae09d400a4017801a37542e78007005e2d3411682251f7602a41e8835f08a600ec3c1825102fe1b3410a805320ee05bc2f7824304b6296404f8622801b00bc4aa80070076001489485cf001a110400080a1123e005c942801b0e1e37bc56d8aa7078202f41b382230302453c019401b800a035405e805304d22c2200bc5cf001a028448f80010882001c01d8005225200bc88f8adb14a62a9c1e080bd00e60d9c0b68149030235a415186cf20ae08cc83b400d8b9e02740038005014a44a4017885f0f0600749428109001617d400d80bd14da2384029800d05e212b412c80330fce2acc4438761107a3c9456e8adb117e2a6c52982f9144607cc91e801702aa054c07e401b8b9e24840849285000e1e0c42f87950076339c017844308f601cc1b38f0f1262006c0a486cd0df222041a89077195a0692005c00503ce093402980bc800f00bc4aa808f000a044401d9129005e173c0038453169a081c0058441000202840708013223e39c49428467033208c4275401395ba2b6c5478aa70f3a00345de400b8b9e001c1af8005005e2d3423b818114da248c10383d11f76114c0478111007644a40db8033110e002c942809b048e16f4029907701ba2294014824104f1002e3b680a9005e114c01d8005014a192438a893915ba2a3c52e8a691536466c51181f3247a002c6f980cb0156025c0e290b280171924029809f20ee333c6e68de2800f173c0478005014a44a408b809d017a0d9c0c082a3000e4a1400e84410142247c69f950b1979001e04e85cf011e00ec00280a52252001c6ae80a0800f045c0478005017a05d42fa85cf12421924017807302920d9c221809d007644a400380330016027c83b86cf048601ac6b48a7f14a61c3456d81ae801700bc221847b1dc20d9c78780d10d26172a003c1750bea2484017844308f63b841b38f0f0e2a01cc0a4888702e207841a890770d9a14dc0684005800e00146ea80be800b28bc01780410026001c942802f000a014c83b85ed001602842208021088a009c01981f10ff2027403b8967004b0d3448f928520ee17b402989330f2a339c894803b0212027c88f85ab15ba2b6c6748cad01d2039c0719029144a122403c86cf0db21b6c04b80a902b229b40b38024804f001c01789670eea111448f8109015a39fc293834d0139008600580a1000a41dc0098007250a44a40178021006604d4099896701ae16ac01d4021805e004c5b2809d0016028400290770f2a001c94287750042259c38e891f126644a401d802d0d9e0b32010c02f00262d9404e800b0882001c942800520ee17b4029893312ce04240318fbd14d9002e00290770026001c942802f12ce217c01d8109004200cc3fc88c701120264222800b20c23ffc06b80b7012d0086009802f12ce001c084803b0f06217c0029077250a0084222800b20c23ffc06b80971022026405b87ba8043004c0178967000e0014084803b20ee1e54942912916ca02740be89210d9e0b343b04005800a004e0178041007a023c0039285225200bc009803f014200840068117177a114c1af8b4d2536216c555821d0df22b7c14d911f0d1600ea010c03f014200040098613005e023c0138033010a001c942802112ce1c740508001225200cc4438933011e1db40428ce7007600b472a8157032245bc23f8ad715b62b7c0f5830305a214245298aa7157a094a010c613250a44a401b803b0212447c8b7847f15b6330c010403f802644a40138033110e00f4042808f19ce001c138802f12ce00ec084803f041e071c53680c3124624e456e8adf151e2a6c55e917d04720114422886518f6024c42d817b022e1db4024821f0f35011610781c7018609a40178eab126100fe003802f0026259c084808f004e44a4019803d07b21db494285f512421d845dc8adb0472294c01f8a55022e0244229835f1eca098201fc02f07b20d2c01f809d08a64a6c7b280ba807f00bc1a78b5714d9004e89480270066221c047876d000e4a1402990770bda004c000803f0141004e003928520ee17b40299129004e00cc443808f0eda0214673802f006e00ec084809f03c239740ef850914da248c7de893902e2027456e8adf15c20d741ad8013151e297454d8abd150a260c04b8f8122fa012433c899e807b00f46ea85ce807b44a40138033007a02844418001088a) (ReplayFast.packedGroup 6 0x32c13482b4801b00bc2298a56800f00240018dd5005e002c4b285cf055e29b400384451e762b7450c817f000a041c23680a501fe0f2c7e2904b13624a12005c009000605fc00480031baa00bc2298007000a002c5178269047644a40888931088a0004050808f01c2173c44281a3123e025c0088361001e00340a7401181420014052826914da064c0e7867b2509003e48f888506c2003c0a7820715b635b455384ab012a209a005c0a1124a03840478001007600140528007088a000c017800908a6173c3878a2f225204442208def15ae295c56e8adb0026025c5348a9b154e09cc40b83c101b64a148b784e30055000e017800908a6002c008825100060854672822d155e13cc8764003805e0024229800b002209443668dd512ca44a42e79077007600140528007088a339c02985ef12421c3c00a80ff083629b43f387f708da1f6479d80330ef21ddc56e8adb15c22b8c1228887143229a454d8a53150a0bb48fe87cd00061aa404581ab043603f41088553061e0a9403d401580a641dc0038445007600240058dd50b9e00bc00889650e1e17bc22982510d9a1e0c42f836103162abc52c8a7f13d6081c112822d002a037404f83e71cce0d0c30585990b4607d200ac005014a00bc30f86230ea6138c0548d2b01ca367401983c507ce091404b811304f90046004800b1baa173c83b8005014a001c222802f014200445368015145e44a48058add1536484c01987810fee42dc66e811d02e6015c9428109013e399c2f687b5012d005683b85ef00761b3c00888b914da028400280a5000e111467380530b9e1c3c517912902c600543ec8adb15c605540a9877b0efa294c3538c970abe0c3c07e40118142002c83b803b001228bc6ea91290b9e00440a480150452095a00ac91f0d9e1c3c6d090ff1bdd00461b0802f08a634bc1a284ab1ad9002e83b803b000a0294003844519ce014c0178009011e002c4b29129022225542e7801101fe29b449180150036007c01980170212027c00c40178482005a00fc8870eda080a00cc007001241dc005802f12ca25540088a6d00a6339c2228005014a00ec04791290222173c00a801b020e3cec56e8ae114ba29a45428019021e2cac1f386cd042a188c3a982cf0152060c6ce807b1202005c9424019814a111404b80190f6a4a1200dc02f12ca25542e78005022244a405284450bd623d42f69285002e00cc44381292001005e002802f0f12006459583e7120624ac87680af03ee03642a08545028a2baa00ac9230d9e17bc38787d91e762b6c56f8a53157a000c354815502a634646a281890d3223241968ce08023002c0048005005e0d8400880c1046e24ac10a828307ce393c11080591b3900460048361005e002c22989550b9e41dc01d8053000a1b3c2f7824314b20044054862301ba2cac2288e4f18f60b1498a8058802300bc4aa85cf0e1e248483b86cf06c204dc6ce814907ce36841138a5308ce14a2005cdd501c20284000808f20ee00ec00280a5000e111467380530012173c48f8a2f22520444220800b002203fc536846d1346402c37285db0bba2b7456d8013205242241058562802300140888053005e114c1b0800f040e393c1c883972866431a007c0130f3a542c11f400b945e44a448f9077007600140528053005e002422980070d9e17bc38780ad1bde2b5c8b7836115b60cb42748aa723ee04f2004c02f12aa002401d8005014a001c222802f0b9e002c007896510be1e0c256824d225200743f3870f250a17d400a8a6d017a3cec47082f115ba00cc54d8298801f002c2e78009007600140528007088a028451791290882003c6f781c90e1e09a2007cadd1536484c119400b8b9e0024309809d000e11141a68005014a00bc08b808f001625948948111003a02f494281090886083c02185f500661e240078015108a31ec433892b002219c405585cb039a031c0ec8ee1264a147a008c109250a00ec6738010802b083c490802f088624c40f286cd0df22b6c0a0946e80231dc43b98921002202e451d8d19035a299c5348a8d15060802008cadd15c22a3c5348a85035a1244100400f841e24840178443069a11744ef884515ba0792005c09d000a029404782130b9e002401d80010142038448f8a2f2252044469f80131516447c6f78a97154a4a143848e3b001d002601789550016027c01780150b9e0044005809f01ba014c04e8007088a0d3400280a500ee028448f8a2f225202f400b82410fa2002200bd1290b9e028448f803b20ee027c06e867100a6029422285ef0e1e38ac6f7803315ba1e0405187f706ae1f4403a807d0a3a28643dc89011d3e45b43f0947f1dfa0572008c02f12aa002c04f802f002200564b2801c8017375400a879520ee02740038445069a00ec6738005005e173c00b8965003a44a4942810900161b3c4908cad0ec208d4019401780a600140ed80a10b9e005483b8053013a001c222834d00ee28bc00b80ed00661fdc0124017800e111401d809d00a641dc00a87950b9e02845179129002e247c1a68005014a01dc120801b001300cc0048e2a8037001c222803b013a014c83b80150f2a173c0508a2f2252005c12080050259002683b85f10be611141a68005014a028448f8a2f22520414000802f0066018409c8009048a11fc54c8aa108ea03f44d58a0b1326)) (q (ReplayFast.packedGroup 3 0x1c6ea85cf019a03143878100800f000c01780091baa000c0038a2f017e00dc00e8003017e03343c08a2f00ea14743fb916d1bba175425d812a800f001c001802f001325540624007805e25540018007012e00bc06680bf07b603ec4a68d0d04c624041df4007800637540628003000e41dc04e808f000a02941e68dd5017e17fc2e780cd042628bc088912911da23a446e88e7006e0074220800101424c040098a8b152a38ec9708aa514261c2473c882706ee049c2ae40078006027400280a5011e28bc0888ceb000200dc0018a2f1c6e007405f4003805e259c00480031baa002c01d85cf001a025c00381090e1e) (ReplayFast.packedGroup 2 0xf7005e000c0038dd5018a033405f835f169a052c003802f000637540668fbb06be02fc0628047006e000c51780071baa0334002802f169a02fc062831b08a600240db8a2f000a0444001808f000e00bc6ea80cd169a081c2e7912911d20004050844100261572004c0030076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  intro h32 h60 h62 h100 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u100 Z2681 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3545,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2806,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z978,Z3759,Z978,Z978⟩,Z1564,(R u100 Z2254 100)⟩,⟨⟨Z516,(R u121 Z2944 121),Z516,Z516⟩,⟨(R u7 Z1120 7),(R Z3933 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2377⟩,⟨⟨(R u6 Z641 6),Z3320,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4047,Z1297,Z1297⟩,(R Z1903 u69 69),(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2706,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3582,Z876,Z876⟩,⟨Z1466,Z4142,Z1466,Z1466⟩,Z2139⟩,⟨⟨(R u65 Z409 65),Z2836,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1003,Z3792,Z1003,Z1003⟩,Z1584,Z2283⟩,⟨⟨Z553,(R u57 Z3117 57),Z553,Z553⟩,⟨(R u71 Z1155 71),Z3968,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2398⟩,⟨⟨(R u70 Z679 70),Z3376,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1339,(R Z4064 u32 32),Z1339,Z1339⟩,(R u70 Z1947 70),Z2565⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2751 u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z903,Z3644,Z903,Z903⟩,⟨Z1510,Z4158,Z1510,Z1510⟩,(R Z2166 u122 122)⟩,⟨⟨Z454,Z2859,Z454,Z454⟩,⟨Z1045,Z3833,Z1045,Z1045⟩,(R u1 Z1644 1),Z2320⟩,⟨⟨Z576,(R Z3236 u64 64),Z576,Z576⟩,⟨Z1210,(R Z4011 u62 62),Z1210,Z1210⟩,(R u100 Z1839 100),Z2431⟩,⟨⟨(R u71 Z727 71),Z3425,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1979,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2785,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z937,Z3713,Z937,Z937⟩,Z1530,Z2209⟩,⟨⟨Z481,(R u57 Z2916 57),Z481,Z481⟩,⟨Z1079,Z3885,Z1079,Z1079⟩,Z1687,Z2357⟩,⟨⟨Z610,(R u128 Z3303 128),Z610,Z610⟩,⟨(R u121 Z1249 121),(R Z4029 u60 60),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,(R u128 Z2471 128)⟩,⟨⟨Z790,Z3488,Z790,Z790⟩,⟨Z1410,(R (R Z4099 u32 32) u60 60),Z1410,Z1410⟩,(R u100 Z2042 100),(R Z2644 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z2685 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3563,Z847,Z847⟩,⟨Z1442,(R Z4130 u62 62),Z1442,Z1442⟩,(R u121 Z2104 121)⟩,⟨⟨(R u1 Z376 1),Z2812,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z983,Z3767,Z983,Z983⟩,Z1569,Z2259⟩,⟨⟨Z524,(R u57 Z2956 57),Z524,Z524⟩,⟨(R u7 Z1127 7),Z3937,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2382⟩,⟨⟨(R u6 Z651 6),Z3328,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1306,Z4052,Z1306,Z1306⟩,(R u6 Z1914 6),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2726,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3596,Z884,Z884⟩,⟨(R Z1476 u125 125),Z4146,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2143⟩,⟨⟨Z421,Z2843,Z421,Z421⟩,⟨Z1013,Z3805,Z1013,Z1013⟩,Z1618,Z2299⟩,⟨⟨Z557,(R u57 Z3124 57),Z557,Z557⟩,⟨Z1164,(R Z3975 u62 62),Z1164,Z1164⟩,(R u100 Z1826 100),Z2410⟩,⟨⟨(R u7 Z694 7),Z3384,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1348,Z4069,Z1348,Z1348⟩,Z1952,Z2570⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2756,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z3663,Z913,Z913⟩,⟨Z1514,(R Z4162 u60 60),Z1514,Z1514⟩,Z2170⟩,⟨⟨Z463,(R Z2881 u64 64),Z463,Z463⟩,⟨(R Z1054 u69 69),Z3840,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),(R Z2327 u125 125)⟩,⟨⟨Z580,(R u128 Z3247 128),Z580,Z580⟩,⟨Z1215,Z4016,Z1215,Z1215⟩,(R u100 Z1843 100),Z2435⟩,⟨⟨Z735,Z3434,Z735,Z735⟩,⟨Z1378,Z4086,Z1378,Z1378⟩,(R u71 Z1994 71),Z2616⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2790,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z947,Z3719,Z947,Z947⟩,Z1545,(R Z2219 u123 123)⟩,⟨⟨Z493,(R u57 Z2920 57),Z493,Z493⟩,⟨(R u70 Z1093 70),Z3906,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2361⟩,⟨⟨Z618,(R u128 Z3307 128),Z618,Z618⟩,⟨(R u121 Z1257 121),Z4034,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1879,Z2483⟩,⟨⟨(R u1 Z798 1),Z3505,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1414,Z4114,Z1414,Z1414⟩,Z2061,Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u100 Z2689 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3569,Z858,Z858⟩,⟨Z1454,Z4134,Z1454,Z1454⟩,Z2112⟩,⟨⟨(R u1 Z385 1),Z2817,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z991,Z3780,Z991,Z991⟩,Z1573,(R u100 Z2263 100)⟩,⟨⟨Z528,(R u57 Z3013 57),Z528,Z528⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1770 u36 36),Z2386⟩,⟨⟨(R u70 Z664 70),Z3337,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),Z4056,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2736,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3610,Z894,Z894⟩,⟨(R Z1480 u125 125),(R Z4150 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2148⟩,⟨⟨Z433,Z2847,Z433,Z433⟩,⟨(R Z1027 u5 5),Z3817,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1623 128),Z2304⟩,⟨⟨Z564,(R (R Z3209 u122 122) u125 125),Z564,Z564⟩,⟨(R Z1189 u32 32),Z3987,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u100 Z1830 100),Z2419⟩,⟨⟨(R u7 Z703 7),Z3390,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1354,Z4073,Z1354,Z1354⟩,(R u7 Z1967 7),Z2577⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2766,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z924,Z3670,Z924,Z924⟩,⟨Z1519,(R Z4166 u60 60),Z1519,Z1519⟩,Z2191⟩,⟨⟨Z471,(R u128 Z2887 128),Z471,Z471⟩,⟨(R u6 Z1060 6),Z3866,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨Z590,(R u128 Z3292 128),Z590,Z590⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1848 100),(R Z2456 u64 64)⟩,⟨⟨(R Z760 u32 32),Z3445,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1402,(R Z4091 u32 32),Z1402,Z1402⟩,(R u71 Z2002 71),Z2623⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2794,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z951,Z3733,Z951,Z951⟩,Z1550,Z2223⟩,⟨⟨Z501,(R u57 Z2924 57),Z501,Z501⟩,⟨(R u70 Z1100 70),(R Z3913 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1721 100),Z2366⟩,⟨⟨(R Z627 u69 69),(R u128 Z3312 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4039,Z1263,Z1263⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z809 1),Z3515,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,(R u57 Z2072 57),(R (R Z2671 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u100 Z2693 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3575,Z868,Z868⟩,⟨Z1459,(R Z4138 u62 62),Z1459,Z1459⟩,Z2126⟩,⟨⟨(R u65 Z402 65),Z2824,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z999,Z3786,Z999,Z999⟩,Z1579,(R u100 Z2267 100)⟩,⟨⟨Z542,(R u128 Z3096 128),Z542,Z542⟩,⟨(R u71 Z1148 71),(R Z3954 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1777 100),Z2390⟩,⟨⟨(R u70 Z673 70),Z3353,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),(R Z4060 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2745,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3632,Z898,Z898⟩,⟨(R (R Z1505 u32 32) u62 62),Z4154,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩,Z2156⟩,⟨⟨Z448,Z2854,Z448,Z448⟩,⟨Z1037,Z3827,Z1037,Z1037⟩,(R u128 Z1632 128),Z2311⟩,⟨⟨Z568,(R Z3232 u64 64),Z568,Z568⟩,⟨Z1196,Z4000,Z1196,Z1196⟩,(R u100 Z1834 100),Z2424⟩,⟨⟨(R u71 Z720 71),Z3413,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1365,(R Z4077 u32 32),Z1365,Z1365⟩,(R u7 Z1974 7),Z2586⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2781,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z929,Z3707,Z929,Z929⟩,Z1525,Z2196⟩,⟨⟨Z475,(R u128 Z2903 128),Z475,Z475⟩,⟨(R u6 Z1071 6),Z3881,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),Z2340⟩,⟨⟨(R Z602 u5 5),(R u128 Z3296 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z4025,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨Z777,Z3470,Z777,Z777⟩,⟨Z1406,(R Z4095 u32 32),Z1406,Z1406⟩,Z2011,Z2636⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z2801,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z963,Z3741,Z963,Z963⟩,(R Z1558 u32 32),Z2236⟩,⟨⟨Z507,(R u57 Z2928 57),Z507,Z507⟩,⟨Z1110,Z3925,Z1110,Z1110⟩,Z1727,Z2371⟩,⟨⟨(R Z632 u69 69),(R u128 Z3316 128),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1292,Z4043,Z1292,Z1292⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z826 65),Z3524,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1422,Z4122,Z1422,Z1422⟩,(R u57 Z2080 57),Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3546,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1430,Z4127,Z1430,Z1430⟩,(R u121 Z2098 121)⟩,⟨⟨Z368,Z2807,Z368,Z368⟩,⟨Z979,Z3760,Z979,Z979⟩,Z1565,Z2255⟩,⟨⟨Z519,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z519,Z519⟩,⟨(R u7 Z1122 7),(R Z3934 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,Z2378⟩,⟨⟨(R u6 Z644 6),Z3321,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,Z4048,Z1298,Z1298⟩,Z1905,(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2710,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3589,Z878,Z878⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,Z2140⟩,⟨⟨(R u65 Z411 65),Z2838,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1004,Z3793,Z1004,Z1004⟩,Z1585,Z2285⟩,⟨⟨Z554,(R u57 Z3118 57),Z554,Z554⟩,⟨(R u71 Z1156 71),Z3969,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2399⟩,⟨⟨Z682,Z3378,Z682,Z682⟩,⟨Z1344,Z4066,Z1344,Z1344⟩,(R u70 Z1949 70),Z2566⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2752 u125 125),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z905,Z3645,Z905,Z905⟩,⟨Z1511,(R Z4159 u60 60),Z1511,Z1511⟩,(R Z2167 u122 122)⟩,⟨⟨Z457,Z2860,Z457,Z457⟩,⟨Z1048,Z3835,Z1048,Z1048⟩,(R u1 Z1647 1),(R Z2323 u125 125)⟩,⟨⟨Z577,Z3237,Z577,Z577⟩,⟨Z1212,(R Z4012 u62 62),Z1212,Z1212⟩,(R u100 Z1840 100),Z2432⟩,⟨⟨(R u71 Z729 71),Z3427,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1374 u123 123),Z4083,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1988 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2786,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z939,Z3715,Z939,Z939⟩,Z1531,Z2211⟩,⟨⟨Z484,(R u57 Z2917 57),Z484,Z484⟩,⟨(R u70 Z1086 70),Z3886,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2358⟩,⟨⟨Z612,(R u128 Z3304 128),Z612,Z612⟩,⟨(R u121 Z1251 121),(R Z4030 u62 62),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),(R u128 Z2473 128)⟩,⟨⟨Z791,Z3491,Z791,Z791⟩,⟨Z1411,(R (R Z4100 u32 32) u62 62),Z1411,Z1411⟩,(R u100 Z2043 100),(R Z2645 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3564,Z849,Z849⟩,⟨Z1450,Z4131,Z1450,Z1450⟩,(R u121 Z2106 121)⟩,⟨⟨(R u1 Z379 1),Z2813,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z985,Z3775,Z985,Z985⟩,Z1570,(R u100 Z2260 100)⟩,⟨⟨Z525,(R u57 Z3010 57),Z525,Z525⟩,⟨(R u7 Z1129 7),Z3939,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2383⟩,⟨⟨(R u6 Z653 6),Z3331,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1307,Z4053,Z1307,Z1307⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2729,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3598,Z886,Z886⟩,⟨(R Z1477 u125 125),Z4147,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2144⟩,⟨⟨Z424,Z2844,Z424,Z424⟩,⟨Z1019,Z3806,Z1019,Z1019⟩,(R u128 Z1620 128),Z2300⟩,⟨⟨Z560,(R u128 Z3198 128),Z560,Z560⟩,⟨Z1170,(R Z3976 u62 62),Z1170,Z1170⟩,(R u100 Z1827 100),Z2412⟩,⟨⟨(R u7 Z697 7),Z3385,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1350,Z4070,Z1350,Z1350⟩,Z1958,Z2571⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2757,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3665,Z916,Z916⟩,⟨Z1516,(R Z4163 u62 62),Z1516,Z1516⟩,Z2179⟩,⟨⟨Z466,(R Z2883 u64 64),Z466,Z466⟩,⟨(R Z1055 u69 69),Z3841,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),(R Z2328 u125 125)⟩,⟨⟨Z583,Z3257,Z583,Z583⟩,⟨Z1216,Z4017,Z1216,Z1216⟩,(R u100 Z1845 100),Z2436⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1383,(R Z4087 u60 60),Z1383,Z1383⟩,(R u71 Z1997 71),Z2618⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2791,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z948,Z3721,Z948,Z948⟩,Z1546,(R Z2220 u123 123)⟩,⟨⟨Z495,(R u57 Z2921 57),Z495,Z495⟩,⟨(R u70 Z1095 70),Z3907,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1715 u36 36),Z2362⟩,⟨⟨Z619,(R u128 Z3308 128),Z619,Z619⟩,⟨(R u121 Z1258 121),(R Z4035 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2488⟩,⟨⟨(R u1 Z804 1),Z3508,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,Z2064,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u100 Z2690 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3570,Z860,Z860⟩,⟨Z1455,Z4135,Z1455,Z1455⟩,Z2117⟩,⟨⟨Z391,Z2818,Z391,Z391⟩,⟨Z992,Z3782,Z992,Z992⟩,Z1575,(R u100 Z2264 100)⟩,⟨⟨Z538,(R u57 Z3014 57),Z538,Z538⟩,⟨(R u71 Z1142 71),Z3950,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1773 100),Z2387⟩,⟨⟨(R u70 Z667 70),Z3339,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z4057,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2537⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3611,Z895,Z895⟩,⟨Z1481,(R Z4151 u62 62),Z1481,Z1481⟩,Z2150⟩,⟨⟨Z437,Z2849,Z437,Z437⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,(R u128 Z1626 128),Z2306⟩,⟨⟨Z565,Z3211,Z565,Z565⟩,⟨Z1190,(R Z3989 u32 32),Z1190,Z1190⟩,(R u100 Z1831 100),Z2420⟩,⟨⟨(R u7 Z706 7),Z3403,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1356,(R Z4074 u60 60),Z1356,Z1356⟩,(R u7 Z1968 7),Z2579⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2778 u62 62),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3684,Z925,Z925⟩,⟨Z1520,(R Z4167 u62 62),Z1520,Z1520⟩,Z2193⟩,⟨⟨Z472,Z2888,Z472,Z472⟩,⟨(R u6 Z1063 6),Z3868,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),Z2333⟩,⟨⟨Z596,(R u128 Z3293 128),Z596,Z596⟩,⟨(R u57 Z1226 57),Z4022,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1849 100),(R Z2458 u64 64)⟩,⟨⟨Z768,Z3446,Z768,Z768⟩,⟨Z1403,(R Z4092 u32 32),Z1403,Z1403⟩,(R u71 Z2003 71),Z2624⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2796,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z952,Z3735,Z952,Z952⟩,Z1552,Z2224⟩,⟨⟨Z503,(R u57 Z2925 57),Z503,Z503⟩,⟨(R u70 Z1102 70),(R Z3914 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1722 100),Z2367⟩,⟨⟨(R Z628 u69 69),(R u128 Z3313 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4040,Z1269,Z1269⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨Z814,Z3517,Z814,Z814⟩,⟨Z1419,Z4119,Z1419,Z1419⟩,(R u57 Z2074 57),Z2674⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2695,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3577,Z872,Z872⟩,⟨Z1460,Z4139,Z1460,Z1460⟩,Z2132⟩,⟨⟨(R u65 Z403 65),Z2829,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1000,Z3787,Z1000,Z1000⟩,Z1581,(R u100 Z2269 100)⟩,⟨⟨Z549,(R u128 Z3097 128),Z549,Z549⟩,⟨(R u71 Z1150 71),Z3963,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1778 100),Z2392⟩,⟨⟨(R u70 Z674 70),Z3372,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,(R Z4061 u62 62),Z1322,Z1322⟩,(R u70 Z1941 70),Z2562⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2747 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3633,Z899,Z899⟩,⟨(R (R Z1507 u32 32) u62 62),(R Z4155 u60 60),(R (R Z1507 u32 32) u62 62),(R (R Z1507 u32 32) u62 62)⟩,Z2158⟩,⟨⟨Z450,Z2855,Z450,Z450⟩,⟨Z1039,Z3828,Z1039,Z1039⟩,(R u128 Z1633 128),Z2313⟩,⟨⟨Z569,(R Z3233 u64 64),Z569,Z569⟩,⟨Z1200,Z4005,Z1200,Z1200⟩,(R u100 Z1835 100),Z2425⟩,⟨⟨(R u71 Z721 71),Z3417,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1370 u123 123),Z4079,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1976 7),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2782,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z931,Z3708,Z931,Z931⟩,Z1526,Z2200⟩,⟨⟨Z477,Z2908,Z477,Z477⟩,⟨(R u6 Z1073 6),Z3882,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),Z2342⟩,⟨⟨(R Z604 u5 5),(R u128 Z3297 128),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R u128 Z2464 128)⟩,⟨⟨Z784,Z3472,Z784,Z784⟩,⟨Z1407,(R Z4096 u32 32),Z1407,Z1407⟩,Z2019,Z2639⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z2802,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z973,Z3749,Z973,Z973⟩,Z1561,(R u100 Z2251 100)⟩,⟨⟨Z510,(R u57 Z2929 57),Z510,Z510⟩,⟨(R u7 Z1113 7),Z3926,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1730 100),Z2372⟩,⟨⟨Z633,Z3317,Z633,Z633⟩,⟨Z1293,Z4044,Z1293,Z1293⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z828 65),Z3531,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1423,Z4123,Z1423,Z1423⟩,(R u57 Z2081 57),Z2678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u100 Z2683 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3547,Z840,Z840⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R u121 Z2100 121)⟩,⟨⟨(R u1 Z370 1),Z2808,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z980,Z3762,Z980,Z980⟩,Z1566,(R u100 Z2257 100)⟩,⟨⟨Z521,(R u57 Z2954 57),Z521,Z521⟩,⟨(R u7 Z1124 7),(R Z3935 u62 62),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2379⟩,⟨⟨(R u6 Z647 6),Z3325,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1301,Z4049,Z1301,Z1301⟩,(R u6 Z1909 6),(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3591,Z880,Z880⟩,⟨Z1471,(R Z4144 u60 60),Z1471,Z1471⟩,Z2141⟩,⟨⟨(R u65 Z412 65),Z2839,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1006,Z3801,Z1006,Z1006⟩,Z1586,Z2294⟩,⟨⟨Z555,(R u57 Z3122 57),Z555,Z555⟩,⟨Z1158,(R Z3973 u60 60),Z1158,Z1158⟩,Z1789,Z2401⟩,⟨⟨Z686,Z3380,Z686,Z686⟩,⟨Z1345,Z4067,Z1345,Z1345⟩,(R u70 Z1950 70),Z2567⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2753,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z907,Z3651,Z907,Z907⟩,⟨Z1512,(R Z4160 u62 62),Z1512,Z1512⟩,(R Z2168 u122 122)⟩,⟨⟨Z459,Z2862,Z459,Z459⟩,⟨(R Z1051 u69 69),Z3837,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),(R Z2325 u125 125)⟩,⟨⟨Z578,(R u128 Z3245 128),Z578,Z578⟩,⟨Z1213,Z4013,Z1213,Z1213⟩,(R u100 Z1841 100),Z2433⟩,⟨⟨(R u71 Z730 71),Z3432,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u71 Z1991 71),Z2594⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2787,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z942,Z3716,Z942,Z942⟩,Z1533,Z2214⟩,⟨⟨Z487,(R u57 Z2918 57),Z487,Z487⟩,⟨(R u70 Z1089 70),Z3897,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2359⟩,⟨⟨Z613,(R u128 Z3305 128),Z613,Z613⟩,⟨(R u121 Z1252 121),Z4031,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R u128 Z2475 128)⟩,⟨⟨Z792,Z3500,Z792,Z792⟩,⟨Z1412,(R Z4101 u32 32),Z1412,Z1412⟩,(R u100 Z2048 100),(R Z2646 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z2687 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3566,Z854,Z854⟩,⟨Z1451,Z4132,Z1451,Z1451⟩,(R u121 Z2107 121)⟩,⟨⟨(R u1 Z382 1),Z2814,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z989,Z3776,Z989,Z989⟩,Z1571,Z2261⟩,⟨⟨Z526,(R u57 Z3011 57),Z526,Z526⟩,⟨(R u7 Z1130 7),Z3941,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1768 u36 36),Z2384⟩,⟨⟨Z656,Z3333,Z656,Z656⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩⟩,⟨⟨⟨Z88,Z2730,Z88,Z88⟩,⟨Z889,Z3602,Z889,Z889⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2145⟩,⟨⟨Z428,Z2845,Z428,Z428⟩,⟨Z1022,Z3808,Z1022,Z1022⟩,Z1621,Z2302⟩,⟨⟨Z561,(R u128 Z3199 128),Z561,Z561⟩,⟨Z1176,Z3977,Z1176,Z1176⟩,(R u100 Z1828 100),Z2413⟩,⟨⟨(R u7 Z700 7),Z3386,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1351,Z4071,Z1351,Z1351⟩,(R u7 Z1962 7),Z2573⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2760,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3666,Z919,Z919⟩,⟨Z1517,Z4164,Z1517,Z1517⟩,Z2181⟩,⟨⟨Z468,(R Z2884 u64 64),Z468,Z468⟩,⟨(R Z1056 u69 69),Z3854,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),Z2329⟩,⟨⟨Z584,(R (R Z3263 u123 123) u125 125),Z584,Z584⟩,⟨(R u57 Z1220 57),Z4018,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1846 100),Z2437⟩,⟨⟨Z746,Z3441,Z746,Z746⟩,⟨Z1389,(R Z4088 u62 62),Z1389,Z1389⟩,(R u71 Z1999 71),Z2619⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2792,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z949,Z3722,Z949,Z949⟩,Z1547,(R Z2221 u123 123)⟩,⟨⟨Z496,(R u57 Z2922 57),Z496,Z496⟩,⟨(R u70 Z1097 70),Z3908,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1716 u36 36),Z2363⟩,⟨⟨Z622,(R u128 Z3309 128),Z622,Z622⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z806 1),Z3510,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,(R u57 Z2067 57),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3572,Z863,Z863⟩,⟨Z1456,Z4136,Z1456,Z1456⟩,Z2119⟩,⟨⟨(R u65 Z396 65),Z2819,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z994,Z3783,Z994,Z994⟩,Z1576,Z2265⟩,⟨⟨Z539,(R u57 Z3015 57),Z539,Z539⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1774 100),Z2388⟩,⟨⟨(R u70 Z668 70),Z3341,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z4058,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3613,Z896,Z896⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,Z2152⟩,⟨⟨Z440,Z2850,Z440,Z440⟩,⟨Z1034,Z3824,Z1034,Z1034⟩,(R u128 Z1628 128),Z2307⟩,⟨⟨Z566,Z3227,Z566,Z566⟩,⟨Z1191,(R Z3990 u32 32),Z1191,Z1191⟩,(R u100 Z1832 100),Z2421⟩,⟨⟨(R u71 Z714 71),Z3405,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1360,(R Z4075 u62 62),Z1360,Z1360⟩,(R u7 Z1971 7),Z2580⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2779 u62 62),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z926,Z3686,Z926,Z926⟩,Z1522,Z2194⟩,⟨⟨Z473,(R u128 Z2890 128),Z473,Z473⟩,⟨(R u6 Z1067 6),Z3875,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2334⟩,⟨⟨Z599,(R u128 Z3294 128),Z599,Z599⟩,⟨(R u57 Z1229 57),Z4023,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1850 100),(R Z2459 u64 64)⟩,⟨⟨Z769,Z3454,Z769,Z769⟩,⟨Z1404,(R Z4093 u32 32),Z1404,Z1404⟩,(R u71 Z2004 71),Z2627⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2797,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z956,Z3737,Z956,Z956⟩,Z1553,Z2227⟩,⟨⟨Z504,(R u57 Z2926 57),Z504,Z504⟩,⟨(R u70 Z1103 70),Z3923,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,Z2368⟩,⟨⟨(R Z630 u69 69),(R u128 Z3314 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1290,Z4041,Z1290,Z1290⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z821 65),Z3519,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1420,(R Z4120 u60 60),Z1420,Z1420⟩,(R u57 Z2076 57),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2700,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3578,Z873,Z873⟩,⟨Z1462,Z4140,Z1462,Z1462⟩,Z2135⟩,⟨⟨(R u65 Z405 65),Z2833,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1001,Z3789,Z1001,Z1001⟩,Z1582,Z2272⟩,⟨⟨Z550,(R (R Z3102 u122 122) u123 123),Z550,Z550⟩,⟨(R u71 Z1152 71),Z3964,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1780 100),Z2394⟩,⟨⟨(R u70 Z676 70),Z3373,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1328,Z4062,Z1328,Z1328⟩,(R u70 Z1944 70),Z2563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2748 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3641,Z900,Z900⟩,⟨Z1508,(R Z4156 u62 62),Z1508,Z1508⟩,Z2161⟩,⟨⟨Z451,Z2856,Z451,Z451⟩,⟨Z1041,Z3829,Z1041,Z1041⟩,Z1634,Z2315⟩,⟨⟨Z574,(R Z3234 u64 64),Z574,Z574⟩,⟨Z1202,(R Z4009 u60 60),Z1202,Z1202⟩,(R u100 Z1837 100),Z2427⟩,⟨⟨(R u71 Z723 71),Z3422,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1371 u123 123),Z4080,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1977 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2783,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z933,Z3710,Z933,Z933⟩,Z1528,Z2201⟩,⟨⟨Z478,(R u57 Z2914 57),Z478,Z478⟩,⟨(R u6 Z1074 6),Z3883,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1684 65),(R Z2354 u62 62)⟩,⟨⟨Z607,(R u128 Z3301 128),Z607,Z607⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,(R u128 Z2467 128)⟩,⟨⟨Z787,Z3477,Z787,Z787⟩,⟨Z1408,(R Z4097 u32 32),Z1408,Z1408⟩,Z2025,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z2803,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z975,Z3756,Z975,Z975⟩,Z1562,Z2252⟩,⟨⟨Z512,(R u121 Z2942 121),Z512,Z512⟩,⟨(R u7 Z1116 7),Z3927,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1731 100),Z2374⟩,⟨⟨(R u6 Z635 6),Z3318,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1294,(R Z4045 u60 60),Z1294,Z1294⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z830 65),Z3534,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1426,Z4124,Z1426,Z1426⟩,(R u57 Z2083 57),(R u100 Z2679 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2684,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3550,Z845,Z845⟩,⟨Z1439,(R Z4129 u60 60),Z1439,Z1439⟩,(R u121 Z2102 121)⟩,⟨⟨(R u1 Z373 1),Z2811,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z981,Z3763,Z981,Z981⟩,Z1567,(R u100 Z2258 100)⟩,⟨⟨Z522,(R u57 Z2955 57),Z522,Z522⟩,⟨(R u7 Z1126 7),(R Z3936 u62 62),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1758,Z2381⟩,⟨⟨(R u6 Z650 6),Z3327,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1303,(R Z4050 u32 32),Z1303,Z1303⟩,(R u6 Z1912 6),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2722,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3593,Z882,Z882⟩,⟨Z1475,(R Z4145 u62 62),Z1475,Z1475⟩,Z2142⟩,⟨⟨Z417,Z2840,Z417,Z417⟩,⟨Z1009,Z3803,Z1009,Z1009⟩,(R u128 Z1617 128),Z2297⟩,⟨⟨Z556,(R u57 Z3123 57),Z556,Z556⟩,⟨Z1163,(R Z3974 u60 60),Z1163,Z1163⟩,Z1798,Z2409⟩,⟨⟨(R u7 Z691 7),Z3382,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1346,Z4068,Z1346,Z1346⟩,(R u70 Z1951 70),Z2568⟩⟩,⟨⟨⟨Z188,Z2754,Z188,Z188⟩,⟨Z911,Z3661,Z911,Z911⟩,⟨Z1513,Z4161,Z1513,Z1513⟩,(R Z2169 u122 122)⟩,⟨⟨Z460,(R Z2880 u64 64),Z460,Z460⟩,⟨(R Z1053 u69 69),Z3839,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R Z2326 u125 125)⟩,⟨⟨Z579,(R u128 Z3246 128),Z579,Z579⟩,⟨Z1214,Z4015,Z1214,Z1214⟩,(R u100 Z1842 100),Z2434⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R u71 Z1993 71),Z2615⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2788,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z945,Z3718,Z945,Z945⟩,Z1534,(R Z2217 u123 123)⟩,⟨⟨Z490,(R u57 Z2919 57),Z490,Z490⟩,⟨(R u70 Z1091 70),Z3901,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2360⟩,⟨⟨Z616,(R u128 Z3306 128),Z616,Z616⟩,⟨(R u121 Z1255 121),Z4033,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1877 u5 5),(R u128 Z2478 128)⟩,⟨⟨(R u1 Z795 1),Z3501,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,(R u100 Z2049 100),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3568,Z856,Z856⟩,⟨Z1453,Z4133,Z1453,Z1453⟩,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z383 1),Z2815,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z990,Z3778,Z990,Z990⟩,Z1572,Z2262⟩,⟨⟨Z527,(R u57 Z3012 57),Z527,Z527⟩,⟨Z1132,Z3946,Z1132,Z1132⟩,(R Z1769 u36 36),Z2385⟩,⟨⟨(R u70 Z661 70),Z3335,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4055,Z1312,Z1312⟩,(R u6 Z1923 6),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3603,Z892,Z892⟩,⟨(R Z1479 u125 125),Z4149,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2147⟩,⟨⟨Z431,Z2846,Z431,Z431⟩,⟨(R Z1025 u5 5),Z3816,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1622 128),Z2303⟩,⟨⟨Z563,(R u128 Z3200 128),Z563,Z563⟩,⟨(R Z1184 u32 32),Z3986,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1829 100),Z2415⟩,⟨⟨(R u7 Z701 7),Z3388,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1353,Z4072,Z1353,Z1353⟩,(R u7 Z1965 7),Z2574⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2765,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3668,Z921,Z921⟩,⟨Z1518,(R (R Z4165 u60 60) u62 62),Z1518,Z1518⟩,Z2185⟩,⟨⟨Z469,(R Z2885 u64 64),Z469,Z469⟩,⟨Z1057,Z3861,Z1057,Z1057⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨Z586,(R u128 Z3291 128),Z586,Z586⟩,⟨(R u57 Z1223 57),(R Z4019 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1847 100),Z2439⟩,⟨⟨Z752,Z3443,Z752,Z752⟩,⟨(R (R Z1400 u32 32) u60 60),Z4089,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u71 Z2000 71),Z2620⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2793,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z950,Z3724,Z950,Z950⟩,Z1549,(R Z2222 u123 123)⟩,⟨⟨Z500,(R u57 Z2923 57),Z500,Z500⟩,⟨(R u70 Z1099 70),Z3910,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1720 100),Z2365⟩,⟨⟨Z625,(R u128 Z3311 128),Z625,Z625⟩,⟨(R u121 Z1261 121),Z4038,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z808 1),Z3512,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1417,Z4117,Z1417,Z1417⟩,(R u57 Z2070 57),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u100 Z2692 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3574,Z866,Z866⟩,⟨Z1457,(R Z4137 u60 60),Z1457,Z1457⟩,Z2122⟩,⟨⟨(R u65 Z399 65),Z2823,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z998,Z3784,Z998,Z998⟩,Z1578,(R u100 Z2266 100)⟩,⟨⟨Z540,(R u128 Z3095 128),Z540,Z540⟩,⟨(R u71 Z1146 71),(R Z3953 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1775 100),Z2389⟩,⟨⟨(R u70 Z670 70),Z3351,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z4059,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),Z2544⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3620,Z897,Z897⟩,⟨Z1487,Z4153,Z1487,Z1487⟩,Z2154⟩,⟨⟨Z443,Z2853,Z443,Z443⟩,⟨Z1035,Z3826,Z1035,Z1035⟩,(R u128 Z1629 128),Z2309⟩,⟨⟨Z567,Z3231,Z567,Z567⟩,⟨Z1194,Z3999,Z1194,Z1194⟩,(R u100 Z1833 100),Z2422⟩,⟨⟨(R u71 Z717 71),Z3410,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1362,Z4076,Z1362,Z1362⟩,(R u7 Z1973 7),Z2583⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2780,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z928,Z3688,Z928,Z928⟩,Z1523,Z2195⟩,⟨⟨Z474,(R u128 Z2896 128),Z474,Z474⟩,⟨(R u6 Z1069 6),Z3880,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨(R Z601 u5 5),(R u128 Z3295 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z4024,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1851 100),(R Z2460 u64 64)⟩,⟨⟨Z771,Z3469,Z771,Z771⟩,⟨Z1405,(R Z4094 u32 32),Z1405,Z1405⟩,Z2005,Z2632⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2800,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z957,Z3739,Z957,Z957⟩,(R Z1555 u32 32),Z2230⟩,⟨⟨Z506,(R u57 Z2927 57),Z506,Z506⟩,⟨Z1105,Z3924,Z1105,Z1105⟩,Z1725,Z2369⟩,⟨⟨(R Z631 u69 69),(R u128 Z3315 128),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1291,Z4042,Z1291,Z1291⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z824 65),Z3521,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1421,(R Z4121 u62 62),Z1421,Z1421⟩,(R u57 Z2078 57),(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2701,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3579,Z875,Z875⟩,⟨Z1465,Z4141,Z1465,Z1465⟩,Z2138⟩,⟨⟨(R u65 Z408 65),Z2835,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1002,Z3791,Z1002,Z1002⟩,Z1583,Z2276⟩,⟨⟨Z551,(R u57 Z3116 57),Z551,Z551⟩,⟨(R u71 Z1153 71),Z3966,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2396⟩,⟨⟨(R u70 Z677 70),Z3375,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1336,Z4063,Z1336,Z1336⟩,(R u70 Z1946 70),Z2564⟩⟩,⟨⟨⟨Z141,(R Z2750 u125 125),Z141,Z141⟩,⟨Z902,Z3642,Z902,Z902⟩,⟨Z1509,Z4157,Z1509,Z1509⟩,(R Z2164 u122 122)⟩,⟨⟨Z453,Z2857,Z453,Z453⟩,⟨Z1043,Z3830,Z1043,Z1043⟩,Z1640,Z2317⟩,⟨⟨Z575,(R Z3235 u64 64),Z575,Z575⟩,⟨Z1207,(R Z4010 u60 60),Z1207,Z1207⟩,(R u100 Z1838 100),Z2429⟩,⟨⟨(R u71 Z726 71),Z3424,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1372 u123 123),Z4081,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1978 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2784,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z935,Z3712,Z935,Z935⟩,Z1529,Z2203⟩,⟨⟨Z480,(R u57 Z2915 57),Z480,Z480⟩,⟨(R u6 Z1077 6),Z3884,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2356⟩,⟨⟨Z609,(R u128 Z3302 128),Z609,Z609⟩,⟨(R u121 Z1246 121),Z4028,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1866,(R u128 Z2469 128)⟩,⟨⟨Z789,Z3486,Z789,Z789⟩,⟨Z1409,(R Z4098 u32 32),Z1409,Z1409⟩,(R u100 Z2038 100),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z2805,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z977,Z3758,Z977,Z977⟩,Z1563,Z2253⟩,⟨⟨Z513,(R u121 Z2943 121),Z513,Z513⟩,⟨(R u7 Z1118 7),Z3928,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1733 100),Z2376⟩,⟨⟨(R u6 Z638 6),Z3319,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1295,(R Z4046 u62 62),Z1295,Z1295⟩,(R Z1901 u69 69),Z2511⟩,⟨⟨(R u65 Z832 65),Z3543,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1427,Z4125,Z1427,Z1427⟩,(R u121 Z2093 121),Z2680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
