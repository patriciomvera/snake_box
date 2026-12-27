import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2457864 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 42336097181763) (lf 1153045214564843680)) (node (node (lf 1695889) (lf 3211577) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 128108608430249)) (node (node (lf 101165808402580) (lf 3506533) (lf 101165808402580) (lf 101165808402580)) (lf 11437233557518980268054) (lf 5704933443) (lf 17114718439)) (node (node (lf 1319071) (lf 12214902838) (lf 1319071) (lf 1319071)) (lf 16980091061) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 17046839422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840344261) (lf 59930430971941)) (node (node (lf 1812111379) (lf 3424579) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 14765695172) (lf 17248919785)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 139103053717709) (lf 17114718431))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 109963242962996) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 61029942616103)) (node (node (lf 10182981046450943836164) (lf 3490127) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (lf 7449747535) (lf 68726792429613)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 189122443116616) (lf 811059)) (node (node (lf 99517145063587) (lf 12483354682) (lf 99517145063587) (lf 99517145063587)) (lf 12819308721) (lf 12913153249393756454942) (lf 17249067233))) (node (node (node (lf 1679493) (lf 3522861) (lf 1679493) (lf 1679493)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 10671546515) (lf 3539291) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 16040845519) (lf 139104127590573)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 14967070875) (lf 2072795)) (node (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970560958624) (lf 1843297) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 15033573472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 12470404363979179180050) (lf 17114718383)) (node (node (lf 15100813469) (lf 13422862408) (lf 15100813469) (lf 15100813469)) (lf 9298010295745849426076) (lf 139103322218715) (lf 141304224522429))) (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (lf 8412634141899923931268) (lf 13134550210374361710628)) (node (node (lf 5570224147) (lf 3342661) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 120960574849172) (lf 17248919729)) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 9298167940976811344028) (lf 1153061708313116862))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 125356405981236) (lf 102816082665643) (lf 102816082665643)) (lf 13893165251) (lf 13208337187768711561254)) (node (node (lf 14295408787) (lf 3277139) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 138553901154406) (lf 3691421747) (lf 3691421747)) (lf 6375989319) (lf 15906726117)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (lf 34638576115755) (lf 52233044189211) (lf 8658034793)) (node (node (lf 125906229436579) (lf 14228185172) (lf 125906229436579) (lf 125906229436579)) (lf 17248542897) (lf 123710025195679) (lf 17249050873))) (node (node (node (lf 918828892453732484) (lf 3309873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 139650191573046) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 1302679) (lf 3277151) (lf 1302679) (lf 1302679)) (lf 11363446580124630417428) (lf 53331750412361) (lf 61030076833871)) (node (node (lf 12819112095) (lf 3244417) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 53332555817037) (lf 2089147)) (node (node (lf 56628540137507) (lf 17046757502) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 70925010329681) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 15436226662) (lf 31338833174565) (lf 31338833174565)) (lf 97926681115941660810297348) (lf 6913024035)) (node (node (lf 270353) (lf 3178813) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 1053962173263995074) (lf 15638012073)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 104465886920854) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 121510733455517) (lf 70927023726655))) (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 3506547) (lf 2214830101) (lf 2214830101)) (lf 1515701) (lf 1818774) (lf 15638077617)) (node (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 1826911) (lf 70927023808609))) (node (node (node (lf 368657) (lf 3424553) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 131407143297191)) (node (node (lf 12147990677) (lf 3424597) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (lf 14027448523) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 3473789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 52232909905947) (lf 17181909224)) (node (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (lf 12685025441) (lf 140202833862863) (lf 17249018081))) (node (node (node (lf 253959) (lf 3473717) (lf 253959) (lf 253959)) (node (lf 7315365933) (lf 123157785346106) (lf 7315365933) (lf 7315365933)) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 12282224791) (lf 3514795) (lf 12282224791) (lf 12282224791)) (lf 101167217803412) (lf 14027448521) (lf 69826438291535)) (node (node (lf 14966579355) (lf 139269) (lf 14966579355) (lf 14966579355)) (lf 12685107381) (lf 68725718605909) (lf 1144052859522465978)) (node (node (lf 88859811120685952352403462) (lf 12080783412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570650179) (lf 141302345490653) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 16644186232) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 1876069)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 61030211084387)) (node (node (lf 87421711769747) (lf 3506539) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 6241820693) (lf 16040960177)) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 139103322218709) (lf 1720445434923302974))) (node (node (node (lf 188423) (lf 3457315) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027628456416746422278) (lf 127558718357668)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 6241624093) (lf 3408249) (lf 6241624093) (lf 6241624093)) (lf 1515689) (lf 6510256201) (lf 1153052362329948336)) (node (node (lf 88255274378863047984037892) (lf 12080021511) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819341497) (lf 69825498701903) (lf 1729453183732744288))) (node (node (node (lf 1286289) (lf 3195179) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 116560447045686) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7047028805) (lf 127558852591782)) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 13893198023) (lf 15906676909)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 140754200363192)) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295642878112) (lf 14967070879) (lf 3162371))) (node (node (node (lf 647199) (lf 3408183) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 16712016103)) (node (node (lf 10805747849) (lf 3375461) (lf 10805747849) (lf 10805747849)) (lf 34638441930791) (lf 15101206733) (lf 16040943847)) (node (node (lf 8191210140627843104918) (lf 11275378728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 100617059377319) (lf 12483436602) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 1153045214564942032) (lf 3227913))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 14630469649) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 1153045214430625952)) (node (node (lf 1302663) (lf 3277113) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 123158724870216) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 16712016101)) (node (node (lf 101165137297544) (lf 3539301) (lf 101165137297544) (lf 101165137297544)) (lf 11437260579666835849238) (lf 5704933395) (lf 16040911055)) (node (node (lf 15100813471) (lf 12482723845) (lf 15100813471) (lf 15100813471)) (lf 16980091053) (lf 105180088500219139439820828) (lf 17249050845))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 98967321215016) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 3422724115) (lf 3457347) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (lf 12416639157) (lf 120960574849172) (lf 15906709713)) (node (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 139103053717661) (lf 17114718399))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13893181639) (lf 61029808365607)) (node (node (lf 10182981059645553156100) (lf 3178833) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11879686313) (lf 139653278580836) (lf 11879686313) (lf 11879686313)) (lf 5302214727) (lf 13429720636300764741676)) (node (node (lf 14832345243) (lf 3539321) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 189124053827656) (lf 679987)) (node (node (lf 125905424130211) (lf 13422362631) (lf 125905424130211) (lf 125905424130211)) (lf 12819308705) (lf 12913288357932668928030) (lf 2105599))) (node (node (node (lf 1417373) (lf 3178801) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 128655075131446) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 12282159251) (lf 3178845) (lf 12282159251) (lf 12282159251)) (lf 33538930286629) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 999920078253801626) (lf 2072763)) (node (node (lf 30239724216359) (lf 16912449543) (lf 30239724216359) (lf 30239724216359)) (lf 1153024871049330848) (lf 6510338141) (lf 3260675)))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 15301640209) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 1695919) (lf 3473723) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 32437539397651) (lf 3457383) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168982) (lf 1744981) (lf 131407411994831)) (node (node (lf 15100813469) (lf 14227767301) (lf 15100813469) (lf 15100813469)) (lf 1564735) (lf 123709890977949) (lf 139104127525053))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (lf 8412670170696942895236) (lf 13134568224772871192612)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3391859) (lf 1946378261) (lf 1946378261)) (lf 12416639145) (lf 120960574849172) (lf 15906513073)) (node (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 17114325175) (lf 9298167940976811278492) (lf 2105473))) (node (node (node (lf 13490266249) (lf 3326247) (lf 13490266249) (lf 13490266249)) (node (lf 129204361732267) (lf 126455917625396) (lf 129204361732267) (lf 129204361732267)) (lf 15503777987) (lf 13208364209916567142438)) (node (node (lf 99516339626131) (lf 3342675) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 139653412798566) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 16980484331)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 51133398278219) (lf 70926621024313)) (node (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 17248542881) (lf 15101321423) (lf 17249050849))) (node (node (node (lf 253969) (lf 3375413) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 1044949476249747652) (lf 66527500738633)) (node (node (lf 1499287) (lf 3318163) (lf 1499287) (lf 1499287)) (lf 11363464594523139899412) (lf 12396576851988690042896) (lf 61030076833839)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 68725987057755) (lf 1925339)) (node (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 5570601027) (lf 6510321745) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 15704342545) (lf 57728185999399) (lf 57728185999399)) (lf 112713432342723) (lf 7181459523)) (node (node (lf 401425) (lf 3277117) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 136904835670185)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 139103053766861) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3359011) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 43435608825923) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 128657893703776) (lf 26941189365801) (lf 26941189365801)) (lf 14832738501) (lf 1941613)) (node (node (lf 4093911069) (lf 3539315) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 1622166) (lf 1153052362330144976)) (node (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 53332690034767) (lf 70926889590881))) (node (node (node (lf 630801) (lf 3457321) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 139650057355316) (lf 129204361715875) (lf 129204361715875)) (lf 4899528773) (lf 130857454854342)) (node (node (lf 14295474325) (lf 3490133) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 138555109113976) (lf 3691405347) (lf 3691405347)) (lf 14027448519) (lf 130307900350637)) (node (node (lf 1302559) (lf 3506557) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 50033349713947) (lf 140754200363192)) (node (node (lf 6641602578041397330052) (lf 15301640199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248526513) (lf 140202833862815) (lf 2105593))) (node (node (node (lf 385031) (lf 3506485) (lf 385031) (lf 385031)) (node (lf 90673421238059478307651620) (lf 125356808634426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044949476249747592) (lf 15638257893)) (node (node (lf 10805764245) (lf 3260771) (lf 10805764245) (lf 10805764245)) (lf 103366241058964) (lf 15101206735) (lf 69826438291503)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 51133398294557) (lf 2072701)) (node (node (lf 96218610196643) (lf 12214255633) (lf 96218610196643) (lf 96218610196643)) (lf 6644392003) (lf 123710025113761) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 16912449553) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125907840311491) (lf 59930430972003)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 61030211084363)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 5704818709) (lf 17248936169)) (node (node (lf 6644097059) (lf 15435874309) (lf 6644097059) (lf 6644097059)) (lf 11732412989545260630046) (lf 123709890928797) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3522851) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 12027736542807803314182) (lf 129757741613220)) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (lf 1695823) (lf 68726792478797)) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 8120967253) (lf 1153052362061512880)) (node (node (lf 88255274414894044026257412) (lf 12080701492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819341489) (lf 69825498701855) (lf 17249067261))) (node (node (node (lf 1417361) (lf 3244331) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 119858981978166) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4899512329) (lf 130857387475110)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14966972619) (lf 16980484301)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 140754200363192)) (node (node (lf 8412526040113757855876) (lf 15704342535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153025970829459632) (lf 17114587343) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3424567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 15638257865)) (node (node (lf 12416458901) (lf 3391845) (lf 12416458901) (lf 12416458901)) (lf 34638307680295) (lf 15101206729) (lf 17114718443)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 68725987057741) (lf 1711438235534458972)) (node (node (lf 127005338443943) (lf 13422362641) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 1013431976714698912) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 14630920282) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150531) (lf 6913040483)) (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 15638241481)) (node (node (lf 101165808402568) (lf 3359079) (lf 101165808402568) (lf 101165808402568)) (lf 11437260579116744491030) (lf 6107586627) (lf 16040911023)) (node (node (lf 15100813471) (lf 12483338298) (lf 15100813471) (lf 15100813471)) (lf 16980091037) (lf 123709890978005) (lf 16980484285))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 13134568226422340206660)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639145) (lf 14765695124) (lf 15906709681)) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 9298167940976811344076) (lf 17114587327))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 119858847760436) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 13208364209916567371846)) (node (node (lf 10537312403) (lf 3162451) (lf 10537312403) (lf 10537312403)) (node (lf 1450157) (lf 128658296356966) (lf 1450157) (lf 1450157)) (lf 6375989323) (lf 13429788191944845393964)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 1794139) (lf 203416228479026)) (node (node (lf 99517413499043) (lf 13422878792) (lf 99517413499043) (lf 99517413499043)) (lf 17248542905) (lf 15101321435) (lf 17249067233))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 136351656640566) (lf 7315234859) (lf 7315234859)) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 1237139) (lf 3277149) (lf 1237139) (lf 1237139)) (lf 11363464596172608782372) (lf 1712209) (lf 1957999)) (node (node (lf 10805829787) (lf 3178881) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 1810525) (lf 2089195)) (node (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 6510338129) (lf 3293443)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 15302008932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3506491) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 16712016073)) (node (node (lf 50031738724379) (lf 3506535) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 5704933445) (lf 131407411994799)) (node (node (lf 1843361) (lf 14228168788) (lf 1843361) (lf 1843361)) (lf 34638576148527) (lf 121510733455565) (lf 1153060608667254972))) (node (node (node (lf 565253) (lf 3440925) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 119858042454056) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 13134568226422339960868)) (node (node (lf 5570256915) (lf 3211591) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 4093878299) (lf 3424627) (lf 4093878299) (lf 4093878299)) (lf 16711622839) (lf 14966907031) (lf 17248886993)) (node (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 9298154428528259072156) (lf 70927023841401))) (node (node (node (lf 7379454313395251101828) (lf 3375401) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 15503843527) (lf 13208364209366475784230)) (node (node (lf 117108525670547) (lf 3375445) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 136355146301546) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 15906726093)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (lf 34638576050203) (lf 51133398278171) (lf 8658034745)) (node (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 12685090993) (lf 17114603743) (lf 2105597))) (node (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 936859236700815496) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 14027448525) (lf 69826438324303)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 53332555816989) (lf 1925307)) (node (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 106390194929471084095471648) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 15704662122) (lf 57728185999397) (lf 57728185999397)) (lf 117111478853827) (lf 7181459491)) (node (node (lf 663569) (lf 3309885) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 9150634525732254580904)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 46734814781461) (lf 17248936173)) (node (node (lf 6644080675) (lf 15033475168) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 139103053766813) (lf 1720445434923434078))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 129757943210180)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 136354475212896) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 14899789974) (lf 1153052362330144944)) (node (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 69825498701915) (lf 1729453183866994784))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 130857454854310)) (node (node (lf 14295670933) (lf 3178841) (lf 14295670933) (lf 14295670933)) (node (lf 3691405331) (lf 139654620758136) (lf 3691405331) (lf 3691405331)) (lf 14966989007) (lf 16980484325)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 17181909176)) (node (node (lf 8412490009117514285188) (lf 15301927012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248526497) (lf 14967070927) (lf 17249018081))) (node (node (node (lf 647175) (lf 3522869) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 10134659209) (lf 3309923) (lf 10134659209) (lf 10134659209)) (lf 846777897163456660) (lf 123709085556937) (lf 13503516619794991923246)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 68725718605901) (lf 70926889492573)) (node (node (lf 100616656707747) (lf 12215001142) (lf 100616656707747) (lf 100616656707747)) (lf 97322144410151951708749891) (lf 141302345490593) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 16912621692) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377182403) (lf 59930162520133)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 1405189058262908968) (lf 12544200348022960848916) (lf 16040927441)) (node (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 139103322218701) (lf 17249067247))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3457357) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 128658162139236) (lf 11879702697) (lf 11879702697)) (lf 5436465227) (lf 68726792478765)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 2039993) (lf 8120868937) (lf 1153051262549885104)) (node (node (lf 88255274414894044227608580) (lf 12214255623) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12819341473) (lf 69825364451407) (lf 17249067257))) (node (node (node (lf 1679505) (lf 3260715) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 7047028745) (lf 1908841)) (node (node (lf 30238650327059) (lf 3440987) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834789) (lf 14966972615) (lf 16980484269)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 12765570287405265141786) (lf 2089213)) (node (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 17114587295) (lf 3195139))) (node (node (node (lf 1302673) (lf 3473719) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 15638257833)) (node (node (lf 828750302433935496) (lf 3424613) (lf 828750302433935496) (lf 828750302433935496)) (lf 11437260579666835947558) (lf 8265082710607389065360) (lf 16040943823)) (node (node (lf 1297054836638056464) (lf 12080685108) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12685058221) (lf 68725987057693) (lf 1711438235534458940)) (node (node (lf 127005875314855) (lf 13422960712) (lf 127005875314855) (lf 127005875314855)) (lf 111063963566275) (lf 1153045214564941984) (lf 3178765))))) (node (node (node (node (node (lf 286727) (lf 3326221) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 15033171985) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 7181475939)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 15638241449)) (node (node (lf 101165808386184) (lf 3408231) (lf 101165808386184) (lf 101165808386184)) (lf 105015642742935) (lf 6107586579) (lf 17114718415)) (node (node (lf 1319069) (lf 13422362629) (lf 1319069) (lf 1319069)) (lf 139100905971885) (lf 123709890977997) (lf 16980353213))) (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 7822338331541218279556) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 58830516477995)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515703) (lf 14295793812) (lf 17248919761)) (node (node (lf 93469629776035) (lf 16912449541) (lf 93469629776035) (lf 93469629776035)) (lf 12819292335) (lf 8265136760400524181660) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 123157382692916) (lf 96218878664867) (lf 96218878664867)) (lf 15503794375) (lf 13208364209916567371814)) (node (node (lf 12147925139) (lf 3227987) (lf 12147925139) (lf 12147925139)) (node (lf 1450153) (lf 136354877866086) (lf 1450153) (lf 1450153)) (lf 7449731147) (lf 13429788191944442740780)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 52233044189259) (lf 2039929)) (node (node (lf 125905692565667) (lf 14227767303) (lf 125905692565667) (lf 125905692565667)) (lf 12819243169) (lf 123710025195727) (lf 17249050873))) (node (node (node (lf 1679533) (lf 3244337) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 12282224791) (lf 3342685) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 53331750412365) (lf 69826438324327)) (node (node (lf 10805829783) (lf 3211649) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 53332555817045) (lf 2089179)) (node (node (lf 56628540153895) (lf 17046683655) (lf 56628540153895) (lf 56628540153895)) (lf 4765294659) (lf 8657838175) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 6913024067)) (node (node (lf 139273) (lf 3522875) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 1053962173398221003) (lf 16712016041)) (node (node (lf 32437673615379) (lf 3539303) (lf 32437673615379) (lf 32437673615379)) (lf 855785096552431766) (lf 5704933397) (lf 140203773452495)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 139103053766869) (lf 2089087))) (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172896167501956) (lf 130307766132933)) (node (node (lf 82814444134824463330082835) (lf 3227975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 6241361947) (lf 3473779) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 1818822) (lf 17248886961)) (node (node (lf 55528894275619) (lf 139271) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 9298167940976408625308) (lf 70927023841377))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 100949364644900102929465414) (lf 15906726061)) (node (node (lf 14832607389) (lf 3441021) (lf 14832607389) (lf 14832607389)) (lf 32439015923739) (lf 52232909905995) (lf 1693423836756508728)) (node (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (lf 12685090977) (lf 15101321375) (lf 17249050849))) (node (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 119859250413626) (lf 7315234853) (lf 7315234853)) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 12282159251) (lf 3490145) (lf 12282159251) (lf 12282159251)) (lf 103366442524820) (lf 123709085573321) (lf 69826438324271)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (lf 11658900734477227884572) (lf 51133398294605) (lf 1794235)) (node (node (lf 88859811084653856798556166) (lf 12080021521) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570617411) (lf 123710025212113) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 16643981329) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907571876035) (lf 106993846205060452603936802)) (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 1925227)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 6241820741) (lf 16040960209)) (node (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 123709890928845) (lf 1720445434923434046))) (node (node (node (lf 73735) (lf 3424547) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 129757943210148)) (node (node (lf 84672462880915) (lf 3195211) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702701) (lf 138553498501216) (lf 11879702701) (lf 11879702701)) (lf 15906611405) (lf 59930565189709)) (node (node (lf 6241361941) (lf 3375481) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 14899789974) (lf 1071986469257216176)) (node (node (lf 55528894341157) (lf 11275395112) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 53332690034719) (lf 1729453183866962016))) (node (node (node (lf 9887797121271134814212) (lf 3162411) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899528713) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 3342681) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 139654889193596) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 15906676941)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 16712007864)) (node (node (lf 8412526037914533249156) (lf 15435874311) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248428193) (lf 17114587355) (lf 2105569))) (node (node (node (lf 385055) (lf 3359031) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 128108608659625)) (node (node (lf 10805764233) (lf 3342691) (lf 10805764233) (lf 10805764233)) (lf 1499191) (lf 14027432137) (lf 13503584176538449985582)) (node (node (lf 14966841503) (lf 11274616837) (lf 14966841503) (lf 14966841503)) (lf 16980091067) (lf 68725718605853) (lf 70926889492541)) (node (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 123709890896033) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 17046683665) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 12416639157) (lf 121510330671253) (lf 16040730801)) (node (node (lf 87650737709102135901454371) (lf 15704342533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325111) (lf 139103322218653) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 13490512067) (lf 1892455)) (node (node (lf 46732801187861) (lf 3490125) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450159) (lf 136354743648356) (lf 1450159) (lf 1450159)) (lf 6376005711) (lf 68726792429645)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 8120967241) (lf 811091)) (node (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 17248542909) (lf 69825364451359) (lf 17249067257))) (node (node (node (lf 1286277) (lf 3309867) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 125356540198966) (lf 3288703019) (lf 3288703019)) (lf 99135754491495030974873608) (lf 66527500755045)) (node (node (lf 1252017190627065862) (lf 3490139) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 33538661834773) (lf 16040714439) (lf 139104127590605)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 14967087323) (lf 2072811)) (node (node (lf 30239321546787) (lf 16643981319) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970829394080) (lf 9371954918371161129118) (lf 3219847))) (node (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 136904835915945)) (node (node (lf 87970997764232) (lf 3457381) (lf 87970997764232) (lf 87970997764232)) (lf 11437260579666835947542) (lf 6107603027) (lf 16040943791)) (node (node (lf 10805829789) (lf 12214255621) (lf 10805829789) (lf 10805829789)) (lf 12685058205) (lf 68725718556749) (lf 1711438235534327868)) (node (node (lf 100617059360931) (lf 14227767313) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 9445746397716005126304) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2457864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c5088c7118e714ec50c4c71813a026c3e38c6f8cf21cea5b0c09d0136255c3fa88f90a7628643e38c6f141a1a0c5b04c6f8d2e027404d808100fe181c3a8865d0d1a19e44fe871308161ce4636c6b30c4931ae0f3864698af28042f885c5140a13fc62b8a190eaa1d445ba8ba113e21a0c635868f13d931ae5088a0d0c0a19740da868d13fa2c9c47c87f512521d14164832d13e931a61648b7383ce1d143238b731255319e17e8c6592ba21ee49e887a98c7257462fc93d121131760da82e516ba2c9a62bca0118a217c42e28a0509fe315c4f88c5b13ea0c5c164853d13fa317462f867b0d221a1450889ed141a18140da8c618e8a24a43fa886b11f20ba428d862898bf027404d8097010201fc239873d0e76111c365871298bb027404b865d08e6111c2968a1117fa199c4f64c5b8132025c62cc0eb064e0412629c099012e0c4c6294c578be2314404d809907020cc41f14c5581721472629c0eb0209314602e80590b5e17142d64c4f8daa18da626c65d0e761cf438086d51422197c5064c4b8dca19123fec05708fe22d43fe4c49961e189a623c2030cb1311604d80970cba19b411c89ec98871b9c3224ae195c223f2620c6e70c8d30fe18f83e2987b10243124c3b88fa157261cc6b50ef930de0f38648986b14042818af498672bc417f4aff8c0e1adc20686248fbb251c3ee47df8fbe101c57f4afb95f601ea618c2c905fd30be35786ab093611fa612c09b01320c5c6124c2d8ffa015a615c65d0e7930a62d8879a984f0e941ef4af78cd6102c31247db8fb62bda612cc2513e9301604d8c04984b0eac1f04c2380f61bd440888eb1245308611e82410aae1554086811308fa11e457a48b5928a22d260fc3f9095210b260ec77f12921fd44ab8ae8976f13e45db4b5f870a2d7a60dc4b1095a18d260cc7050402195260bc325061130560c5859f0bf92f8e2268be2982712dc034859f0dc530462598426981f112c60686530a6e1c1438180f101193036010844b0ca619643828206981712cc2164c098e0a1cea603c099013a18045044c0580b6017404e86e30e79300e16482cb14aa1da45344c018eba1d8456a89118b6a2aa22cac16702e60f7a2c9c5950b25153e3c089490fea244449486a90a9e1d125ffc70709e21cea5fec33917f706340824bf987020bba5fbc4450ca52fd62e585f896371c1458d4bf38cf619525f8c93f0e9d2fbe0c68b668fe721d43f9874e97db0b1c1ed4beb89f617e25f4c1f3046922ce49388b297cf172c5f2c4430a692f8e381865297c319f432a4bdf933e1ad44cb4bdd8ef62f6e5ac894897b3256447c4afd95fa1e525ebc7d30ea92f5659488f897a7266c5a78996913301ec1cd880f12422262260c1cf0d0e18da25fc4bf09812f461978b7e979f0cbc5b347f38fe6250a5c0c37105d9204e1978b808fd301ec3f48812979b0d8c1a94bcb87ee113a5e4c6f10f292f1e16482e8978b1b5c03448558fe62152428c93d10a12f0e5ac88f897831a3c3ab4bbf97661dfa5a7c02d00562d3a5dec6d51777108c31a4bb98db61b740a28068976f1b5c39e4aed8db62bb25dac3ab16dd2ece570886e976318143224baf8c0a19225d6c39f06152eae0fe865497532e644274ba7888e194a5d2c2a901192bf657e8956974716f4376879a898313043ca489191220dba5d0c3330ea92e7e4a6886c973b17142984b9b8d1e1d4a5ccc94d11f52e5e3468750972b1b9c3264b93883e14823f6c7ed127520964a2882497231e642668796971f01ec08b880b104f251c4134b8d89060ff25c5cb5b0f312e26341875090a7109403447ef8fde214a5c3c74510d625644944b858dc201a233fc67f17070cec3a94b81858e0f625bfc2c707c12df63bf8b7b92722de64a6894a96ef173c2984b758cf21d425b9c7eb120d2dc63d885b50f312dbe18f830a96db13ec3004b6b8b9a14c25a6cb4d10a52da62ec853696cf0b1c1f14b658dca19525b1c7f310e92d8636a873c96bf0e0c03448d39272253443682e88fe31fc446948cf929a233a5aec8ff10e12d6e49b8b5992b2255a5abc2c704612d56594893696a715ac3bf4b51886e19125a7c6050c512d36493893e969713cc2ff4847926a211a5a4c351110b1fd44424b47805600a41744b4586521d525a1c4470a652d062188532967f1a1459ec42308e92cee19987d30ea52ce62238658915f24d44574b378c1a1d1259ac6d50f192cce3e285cd0c012c36586886c966313fc4c54b2f8fa21d4242ec92110b92cb6165836305c92cae3d6874e965325644824b27881618a2592c6050c4d2c8e1be8068964313fc3a242898512090a58fc6390c6e12d436c8068963b18e431b84b5084d2c4e26f8b1296371c0c0464b198f5a1e5a58bc6070d6a1aa258ac95912212c4e156808c9623181c3574b0f91f62c364a6893896170bf43238b0990fa242e493890a960f07a40f58ae595ca003a582c1a90c752c0e05c82e891ff1fbc47f4b0183ce0bf257fc7dd001d2bf63fa88cc8b27164c0344afb90162be602b87df0ffd2bde3ec800e95eb003c02b87d9128a1ff2579c2fd15e324dc577c95910ed230e461880895db1b740344aeb916a230e4a288c295d30e443cb4ae7888e14ba572c07b0fba251c4054ae3901601ea570c7ed129d2b7e075853295bb07f432c4adb88462a0a56cc0d50a4d) (q (ReplayFast.packedGroup 6 0x1a2c6868a431a0a2964164875715360c5c3d5874f12722534436804b0206041405c83d705d206a411c49058dce1e52461c4eb118601ea47dc5b10f291a4e54a8877131a012c685804b020a060408181451a0a296431f89c90f560f5c1ea869315361f0c34887cd153e08dc11c8a9d03ba068410681a9054623ec18b8a43018e0d6c3b7812691f718145958ce7127210c44a6847111f60ffc31446938d261d5a43bcd0514b2036c482868b1a1a290c1648769153e1d5c54d8b03062e34043a78939126e25344ac886d10ee0c040ee82c707b608c41ae8d0f83520b92581cd0514b2036c3d58d0d14861a2c025875715360c5c3a782c9127224dc4a6895910da21dc18081dd046e08d41eb81a91606041a686c1cf17012416482898d0096342e163869107b608e411b837106e606840ec4d098b6214ba482ca950ed22a7c68286050c7e27244c6804b01ca0b1c3488239046e06a40ee81a10046083421f82a3055611c423983ff183e1c9c31486b111f22a644ac86e7120a191a67ec2c70096061c11c8bc5039a33f2344c6890ea5341e34987589a0b0c945d6c0eb1759340e3eb84fb0e7534063d587ad153a0b1c1bb83da99ff2f1439e4cfd80d233ee2108634978b1b645e24cf9862e0e7c52c48ab928a22aa67bc6270c5a18242074cf583fa0c22679c2d107220d4a678c17302ee14c2677c35b0eda0a9c12c4ced961a0b92675c5a30b4201a2674c59d0b3e01a2673c65f0e9e2d543244ce58752039c1854ce38ece1dbc53e4ce1955a337e3b48a6e963b2c7466ec0350c71336e25884fc99b324ac3a24cd783ce2c2e3068b0a99ab070c31b4ba580862e92669c2bd0e121cea668c031006a149a667c2cb05922952590c40b1642189447f892e999b06d46638c56999727840464cc98c0a181c5624809928a2022663cb5d05c9330e1fc848c97ab19145ea8624998300c401a8528997f0b2c1724cbd96120bf2656c6b50ef5328e359877a98a3027404c8600980f1be432948d1927a234247ec93d11f9017602e87610f15285665f895e80bb1e2c2f88a1d00ba1eac60387af1959017665189f5143a314450c878b0aca01744f8876b0ede28544fc8cad06c630743738a1118f31f4c5ba405d80ba314463c8a1899571f4c5d0405d8be2314450c809d0132016402e8cab0b5d32b63b38a2097af0ca45eb4c51997a3144651c5f1190b03ac2984c51995a288450e85f1013a026402c805d0aca33046428c511422331c5958ca31985331e3d6809d0136026449c893b129a24f44a5895d0ef61dfc359835d0e721b9458c838b07bd321666089f50be2027404c805900ba32146614c518f1617c46288cc10be2027404c805900ba330e30085ae998317c46608cc3140214bc223853d13f9330e3c585f118a316146288a08998327d46568a210f1633041c88cc2998b18343738c6a9983284466089f499871dbc4fc4cc1995a288450e87ad0f16016402e87d70b5e3214651874f127624f44ae8b190dce1dac50a4cbd997a1e2a43fc89f10fd32fe4858644997b16242c78a09197714ec5004ca38cbe328c5064cad8ece1e2a652c32507c5326e19c83d892132534652478b8be2027404c805900ba1e2c2d38c9d0b591e2e3c58a19195a166450485f112123146297844718a1242664d8908996b2d6c3ca4c9b8f0632b2484c78b1432284464d8a0d0c0a197c6568599141228142f887c70f6216d465a879512ba24f44848cb98c8a32de218852e996b027404d86e50dce1ce43658a148f1732b43c587c78eba28823c5c7c7195a1e3c3af878a8f8f1f1c6564cb398c61e52658c1f70ca932be5bd874e9937326c656c05900ba16ac2f88cac994719743328ca2995b027404c87d70c01314e6428c5313e932ae3e8860099530e2c1844ca78f821802652c94b0ef5328e59e89fc99432d6c3a74c9b8be2027404c805900ba1b5464d8a19193a28242d3853f13fa327e3428bba993b1f2c3004c9b8daa027404d87c719331a0c39e4c978daa027404d8738992b1a1439e4c938c0e189a406c80d00f532463398634989b027404d8c4c991f1b9439c48ef91e223ba63fc0b90a4d31e604c8097066e320a63ac6b30c6d316e06a8331020d2d861b1877e967b027404b8b3c92af1a3c3a847f5942a1bec39c45f198ea288463c8a1d0be21eac3d68a190fd70cf43aa45f18be21fd43f5875514311fae2f88c5b13ea31d463c8a1d14422d842d88565190a1faa3fac5f118ea31e450e8a210b621594189833d14321fae04e809b18fe19743a7893712721fd43f5895712961e543bd8c8d8dca1acc39c4c7f813a026c63f4c8b8c0a30da2f8cc75010201f42f84c89813a025c32e866d08ea108c5064c8787160d741ec4c858132025c189831713e2320e06a810699032f6c3bf4c7f8e7a1cec35986e518fb1dec63dcbdb0f2917c62f8855f0bbd31e65b0808100fa163c2cc85de9683036c5a04c4b8862312a63bc0b918e131d602c805d0b9a175c3ae85aa98e30ffc2934c57836a2c925eccbd910ed314629f89fc96c3017402c8b610b9a175c2d34b6198a228042d88c57141231c45b04c7386261d52638cc710a762864346853913f931c6365809d01361cf43e38c7296c328545b08a210f561ec450c878b8ea2027404d8099010201fc33c87130e721e2c19e83e296c328845b087950dca) (ReplayFast.packedGroup 6 0x22f2416c93d1059205649e8814918f253466c4817929a205a057c94d015d23164a688da910f253444348a392b2228a407c959101d227e4ac88d884e7227c1394811913e2042403c89f100d223e44f888e899f23c4267483391e220ca460c8f111bd129649384a487eb249c1fa419f924e067a3a2c9330e8922fe4988744917b24b43a248a392521d12450c92f0e89185e47b861690c323cc30b483b91ea185a284c8c90a1120e64628508906f232c2844835918e1422267c8c1099d129645e84a4906722fc25243f591460fd2416c8a107e909ce4308272833f20e40cf4817906a067a40ac837033d204641d819e901f20cc0cf413b905a04ea057c815015d201e40b80ae80f7204403d4803901e01ea02bc80700ad200640080568fcf200c02b400f8fce003a3f2c7e5001d1f8e3f1800e8fc31f840074c118cde31725eac60517a9303e00d8c0e981b006c6064b0780762c1a1ebc02b07ad302e3028ce6972b18345ca4bcb864e339259bc66318ad1eee3dd8c4c89d71f3c60a443b8626309206fc03901bd0ad604982b482fb02440be40c1805203020ddc02b037506f601581bc837300ac0dc41ef807607ba0f6c03b03d907c601d81f0887300f421c4411807a10ea207c02d081d01260168410804f009c02440c38052030a04ac09509d52c0e13a8b029637027466d4b13808a2f2a27ec0351821113e01a8c0a88570114227404d806a10aa01fc03f00990a2604e84fc81b300c406c425f84be0a224abc0451625081e0218206884f00d421341db8066076a105c04304150836021820c8413010c104442d806a10b2214c035085110be01a842e83b300cc0ec41d5806607520ebc03303ad074e01981d2922f12a466147d999c6338233fc035183d0f5e302860f0c22003c0dc87d9128a20f219dc3d7139228041d083a3011a245c19d82c7163619f439d84f109e629fc549867f0a7e2a6a49dc44d0cb51a4e0c6860286770f5c1d28a9f139228041d083a3011a1a4c49d833b07862a6c3d687b1153a2a4c27985cb193924ae4a6892b166d24ee34982c7122e0f5c1d28a9f12762a4c4ab8a9b0f5a2a741bb8b9b831a0f8a49dc7b117362a6a349ca97122e0f5c4e48a0107420e8c0468693152613cc4ab8a9b12760f0c2e58600927733e44e48a0107ae0e841d1808d09e60b1c1d28a9f071633fc6838d0d0e9e24ec49e895d0f2d3436500898d0cba197c5c18bc5152933e61eb8cf914860dc40c68bce9a0f28044c686e50dce1ce46968a9899ff0dd40c583e28d270ce41eb89c914020e841d1808d19fe1a4a682c18707c51a4e3498a9a99ff245c5cd4cfd89c2135439d4b838e6a135c39e491787ae1f4c54d89c914020e841d1808d0fae2a4c349cd2f0d2213c42218689809611ca1ebc6890f560f5c32e8b8315361da454f87ad0ec62a72344c2c7067233f43498a7f0d122a5c50089c91636245c1f0816b02ce14c248bc69314fe1f4c6948a9a8d130f5c332866115362a5419d87d30d111a4e16386929017249c48b469386721a4c4054cef888e14da43ac04b020d202e1eb865d1402263454b880b10ea0dd41b980691a0e2a6c32f82c709ee33fc54a487590160b1c69a480b9a0a296454b8cfd10160f5c32e8a01131a1f4c54d865f0f861f343eb8715152a2a7c54e8a931a1a33bc1ae837106ea0dcc52180690592108431e81a905ca21d444f895512c61dfc2f1879499df2a5c1eb87d31536197c54a8cfd0e2a19744e48a01131a18d431b8417084207340e1802300d204746774cfd87ae1974500898d19fa34ac53f8d37152e34e454d866b152a0b1c39a873b178a0dd41ef818b17c6336a69cc65d170534de1eb865d14022634332866115362a54163873506762f141ba83da9a5733f41eb865d140226345c18a9b1a560dd41b98069174e0b1c69b4d2b858e33f469a4d078676341a67ec2c70fa62a6c67e8d2a9a1b0c4c18b8d0c99fb1f4c54d83d70cba28044c68cfd06ea0dcc0348d391a6d21be49e886e9a7313dc39b84b51a4134de32e8a01131a2a5c32f84f7152a2f1439b4cfd87ae19745d387d315360ce41eb8a970cbe2a5432e8a01131a33f41ec4913929a244a405c2c710161b941eb865d1402263469b837506e612c40344d37901634d619c83da9a43111c235480b8fa62a6c3eb8a930a7e34d23ffcd250dda01ec40589470ffe348435e86bb00ad34d63e18a9f0dca0f5c32e8a7f0eda2a643738d33974e2a5a1ebc33907ad34c627c85fe9a5b1b34367806887af34b41eb8a93058e34560c683e09013202403d43d79a2a2a6c1eb8d2f8a7e29fa696cd1515360f5c695ca7f1a531f5c693c53f152534962be8d2386d61dfa690c77d0ef60dac1b4857b00ad347e14d829905f934761cc8d1b8b761e6268cc13705cd201602b88eb1009345e2b58a909a2b1f4c4ab44b18e6a12c439d4d0d9a1a290a1ebc33907ad344e0c583de9a23181454a4d018b8a14ba3eec7dd001d229e49a88a69607068c0ec494b809603f243bc04b020921b62b5877a87af0b1c1eb8a970d2727245008681088e012c11b847303f614cc29780e909aa02321ebcd0514b221dc349868b1a1a1d5c5218a9b05920c5c1eb8769153e34043a78939129a252c4368b0317d9342e0f486110c8d2c0e500898d06ba0ddc1ba837305ca2a7403481a908421df4359863c87af))) (q (ReplayFast.packedGroup 6 0x32e63f58ad498ef2e645cf862918ee0ba2638c2cb158628ec0da8c1f06361d3c49c8b99173e0ba467f80b90c0e31c43144b3d97122cf42d88cb91572273c55b8993140e28bc5508ab5148e1d7c18d85bd0b7e2acc6bb8ae71b0a2ac26bbcab5063628245038993139e2a0c338874f127224fc6ad8ab10ce635da65ccb3d0b622e246c385b5145a29145558aa906361d7c5538d8915ce2a9433386e70c1a1d3c49f890b1971362629f8a809b0f2cf42d88b8915aa26ac4f38a1f14762b5c5568a530ebe0c6c2d985b715a235f45738acb1b0b199c3a78d839272356c49f4d818c26359e28288c69ab7242c165860d118e141c2828bbd0c8e1bac40687e1048206ac0cf4bbd83ca07845724b3d97122cf44d68ad51572288456b8a53177a356c29f8d67151d356e56a8a3b06362b2c333874f12722e7c1658a21135a360421185271ab602e467582e90dc22c126c0cad51afb14fc5474bbd8ce635ec3398a211aed2cf65c48b3d156e28bc55a8a470ebe0c6c5598bbd1562199c6b6c6e7196b32d43a74bbd8ce635b44ae87ed0e9e19c45de8a829adb28243ca86e5174e35da59ecb89167a294451c8ad3063635b456486670e9e24dc5ac87950dce2b3c3648c9f1a7935b63398d6d12ba1fb43a786711af62a326b6c7950dca2e9c69ec53f15192cf659e8a23149e1d7c5268d3d1496199c373860d1ad71e544ae8c5f0fda19143a7843115be336269ecd3d0a7e29046b4c4231686111c29380f508e134f633a8c978a7e290259ecd691a7a325c4ae8c5f0fda2cf451b8c6514ca28644d28d2b0dce18346b38a8b0cd235f26b3c4231ad52cf66688d6708462cf46b5c52119d61b8431a4d67989a199c6b64c978f2a1b9436a8c970e661cd416289bb1acd34f66b48d3d12ba1fb462f865d1ad628dc6328d2b14ca35fe373860d1afb19146bcc43115bd35ae32e86851ad934f63ca86e70d0a34f429f8d469ad335a46b58d7b1af214fc4fe8d769ad733441658ac7146628446b5853f06362574543886f084614842938ceb01721b8417481a90c7935ee5738b43174e13840ba85de9af328646bbc9bb0daa2f8c31a8d6f084a1cf45af82c519d61e326bac6390c6a35ce14081d29ae31b543994d6f98360a226b5c7950dca267450886d50e661cd41628d6799d6306c6b34d698cba35a44ae87ed0ce635aa6b6c74f063631326b5cac714660c6c3a74d699a7a14fc3398685150d359e5af878c9ab7356c2924d658a421e342128b5e9ac703ac1854d6186be06c41724d5f8a0e14140888ae49abb22d46164d5b8a4202e431782e706ba1e326acca590daa1cd432a8637058a080c0e94d579112237461083509aab299c632c9b707220c540f38c649aa721ec6664c6598ca33326a8c39116011d6e19e875a9a9f045c060881d105135361c882fe9a97183437388c712b61e526a4c6e50e65351e3af8a889a8b1d7c5624d4388462a3a6a0c41d07f934fe33986529a7b1e543728d2b0dce2b1c36a86730c6a1ccc3298423084a34ee26982889a73189c57186b715f134de3cc87950dda1adc35c83611a6b0e541c98afa9a571d7c5664753936e1e5452d86e706521d4c5524d298f2a1b9c33c8a4a9a1b044c57a4d07903a20023a9c6790ea533fe3af8ad0940b0e443af8a629193281400d80170032232267cc87f05f9339e16588c699c3208c4064cdd8c0a231a66dc82f02f9336666c8319063628f266cca23062e2892600cc011569333616882fc9987149c1fb8532993b2ad42b58aa89917135426e847298bb035c1bf82ee98af298c35a8a5e989b28bc29f8a289883295c4db8a6a984b2ae42b58aac983f2b0c3368a3a982b2f1403484250c752c0e100865a93d3299453c89b715a9279633d865293c3018402f85ab1981277602280410a6527663068c4093ab2acc2b58aa6939b27344e8cad10d6a2b0a4e6cad113822b0a4e4ccc9138b1ad431249c18c0e18924ddc03319b926de1c8879893672b0c51d8acb191629a24bcc097007d2566557856b154524c649889590ef525d6293814d0a4125be077830a92b31df41b18a470ad629124a6c0650249251e02280430cb524ce0d18932928b06d4596493d865a297a49ac2f105de09fc0ea493192621dea499c27503a524c6538856b14dd24be0d98b24925b198c6664023931a008a493c9a9124d24864ca892091ef269447b48f5935a23d2479c9a111e523c64c488f091d725f447548df933a237a46dc99911b523664bc88d89197261446548c993222322046c975011922764ba889c925300cc581403f805e00fa013c08f006e009a046c96f0119006e00d808c803300640464017802e0232011c9c90045249e4f280229243274401148f793c2008a47ac9e9004523ce4ee802291e3271401148eb9376008a46fc9d90045236e4ea802291b326dc01148cb9382008a464c9cd004522764d98022810b021401140838106008a022c0450045010e0218022808301040114057913a015a007c89d001d212e44e884a80f723ac03d47e591d61f9245cc8eb11711fee47587fa90c3248443048039242200a3f3c9210fcd1f8e49087e2906b24d441a47e1926a1f82420c9351081208e49a8822903b24d440e47f9926a1fe245bc947116d21664a38858907f251c41f481b928e206a41cc9451071225e4a2889690af251442b48bd927a) (q (ReplayFast.packedGroup 6 0x1fac55a831b1b562abc139886b16c62d644a1874f0cba199c3388ab115062e9c6d686e511f509ce5498a2f154236ac557831b09fe281c4c989cf15720b2c6ac82730b6216f42df8afd05d206a43af8ab30a7a2a0c6d6874f127224fc4678d5b0a3a2ac41ff86750c712bf655085b1152628bc6d58aaf063613fc5038993139e0b2c05e853d150636bc4ae8dad0e9e24e44638d370b7e16f46c08afc9b5b36b45174daf945e1fb43a78dad8cba199c5588447174e1b5438286590a6a18dc0d080eb040d2bf630a87dd1b5a2b8a139ca93154228bc6d58aaf1ab20c6c27f8ab9059609cc17481a90ebe2acc29e8d4b15062ac43398639174e0ffc3728afd0a3909ce5498aa1145e36ac5578d59157209cc3cc89b7071612f452e4273952602f405f8aa109fe281c4c989cf059625744ad88bd118a155c2aa811104e634da6acca2f059635626d6c3930dde1e5a6acc565063614646ac4dab863613fc165866d0e9e24e446386050c0e2ac4559853d150636a6223867b180d369e5c48aae9ab30b9c1ae8b3485670cb41598a9f0fd614ec56a4d4597122b0a159c32d1a8a0acc6ac85b51b4b14ec5484da3863635861658d609ab314ec6ac4d6b85d2145639f85150c5135666a2831b153a125449b8b59136e1e546ac8d6b15293566372875f15321b9c54b86731ab135ae4e389ff131619b441c8d6a892b1d3c32e866d0cce19c454a8a9714fe111c5d386d50e0a196431b81a115be081a159c2b3153a2aac56985b5092a26dc6aa44958b6a159c27f89a713c60b2c4ae895b12c222f446288ef0aaa155c0868113022212544f4cb8915810ace15989e90b6a1fac5544c35835606c461a4d2b96ba0ba24f4c79907160d043f589e9097b03ac193830a8567256c462895d05961fac54d89a313be285c55484ff0ace16d445e85570aaa043408981111a5609ce1f9895b118a258c610861508f211ec34f87dd0fb630b4571835f03620acc139449587e6181c30587dd001e20bc45d817d0bda125425e84809b432e245514d9f8a02140c3ed4d9d8cde2c9a6b5c75f1531351651587eb18e314ec51b4b3d81d60402196cb3d065a2adc5178aaf148e06d41658c71156a0c6c336874f12721d7c559860718ed31c63aa875118e234de3af8ab298e3197418982cb145e06d455c860718ee21e44ad832914ba26dc1c88c6585fe205e2d8834b81b614c2196cb3d18e20cb45248a51148a0d2c3af8a4c869716d4511860718ca293c336834b0e9e336429f8a4101d614cc5a1843114961b9c6598c428697181c4f789b912f624e449b8b590f3226dc3ca838b072a0e4c51e86ed101a0d2c16b81ad0482205c0ee8c3b864e0c221a5c8c51a6e1d0c16c834b18761f8269bcd81118e34a628387e098cb16d43aa87511a520c4c4ae887b0ea70ca451e8391199a079c5ba8a4a865b31c459e832d0ea6319469b8d6b036a0c6c165866d0e9e24e45cf82e5126e2d643cc83451a8a36645554d9b836a181459b8bc90c522b8c2508af89b332e7c17480b9118a149463b85650e7e155a6a2c1b5063619b45cf82e9017223142928c770aca1cfc2ab8d449b1f1b1402b891c98cb319469bcac119871d7c55e4c659ad6319432e86630cde34dc6a38751198535ae2da8aab1a8b1d7c5534c65940a31945698b75159131966958b751a8928166328a0515a635565a28a66940b34ac30281b505961d541898c7712b61e641948a048ea70cb451c875f14690cb66388b3d0ea628c4516832d0cba1d4451b866b0cbe28a46bd8a32865b16d46aa8a370eaa0cb45ba8a32865b0c4c30382cb0dce1e544ae887b18be1914218853301b635341968a249aab16d43038d551466363c6b54d918482205a6c7cc4d1b0f03ac5a14d6b99b228943a78b5b136d35562da86e71ad51d4e6388b3d0ea62aac56085b5127b24f432e866d1a6f1d44569493d934e286c4f1883915a62dd43aa8ac90652355241cc1b50c0e0c6c3a78939126e2e645cf8b590c4e34dc65f4753859620e43a985b10b6a2a8c5548607036a1d4429787550cba10c41898c77120e310c5ba8aa48ea720e43a9865d0ea22afc331866f19862a2a3a9c839127a361c4ad87950dce1d4c5cb8cc39b1e2b1a3a9c7950dce1bb43cc8393072a26dc0da8607198621c443588ff113e189c31486b70d721a6c01683ff1b2214842b287530ab22dd40868d95941e275c57d4cc39b2a1e5437282cb05d202e42928cd10a4e168c2d0805d19d610a41fb8cc30a5e05d42ef84d515da365e16287389b0f20e449e8d871b2b0c4c18a87551b2329940758c850a6613745e585de9b0f06d430382cb18ed24f655f8755127a2dd455d493d98ca24f241cc2cb0a160c6c6c385b51546263c5018607036a19b43a7893917322e7c46386270c520b9417480a50d6e1ae41f58361107230b26c3cd871b22197433686671af62aea6c8c31b05961d3c49c893716b21e543738d910c0e364e0da8c769b232aec6c7c67b1af5361e6c3866d1b1b19c45424d8786360b2c285874f127224dc5cc8b9f16b21e643ca839507261bb46c38aa31396280c5408607036a200c451862905d2029420185089b0f0c6c3a78939173e23145cc8d871b1714fc5424d8786360b2c30381b50c4e0b94359869b06ba0d143c68d858aca1562638cb3d18e135de3a78c77127131c65298ad718e2) (ReplayFast.packedGroup 6 0x27cc595853f0cce27ec6c38a0e80930d8c165819b129e21bc17380b9197e06a44a2895311de25245ac87ed07260e441ca85450bca2cac29f80490cce0154094857d0262104429f85eb0bda12fc46145eb8fda2cac32e85b1190a17aa417c4230c7917ae4fa8981163e297a2f2ca9b14ca2afc293842312f20c9c273c0eb020501264a787ed07222cac29f8667009210464de89c31b0e275a024c363129e21bc65f81ab128a0b2c1738d61168e254c477894916b222144a88393072a01242bd85e31bd22be4616879506ae2b8c42b86ed048901261c9839500922be44178ae302fa16e425f85ec80930e4c1ca82cb06c601243ca841109ce1bb42f68db119b510464018ae3103e36c406080a5014222f43528356809314fc1c9839505960d8c2dc85e510061fa4571881f115236c406086bb001602940508049117a0d5c35384a483370e4c1ca82cb06c62d84692877d0aca15ec321819b10de1fb45a38cbf1ac20b9c4a281ab15f220143f380b9115a207c2f185eb0ff6030400580a5117a00142088ae28ff7149454d4411965614fc333841110761ffc34f8795099e2582321c363142e27fc3f98a0b0a7e27ec30dc4230a41185e65f8d6108bb06ac57a419b87220e2c22e819b097a26f222ec4bd12fd09ae20e8520833725744448b610af60d8c3be8d2507260e542a282cb106a178c3ca87ff03360d5c132880510be246c12286c3033a2e1c4a2419b8f2a0e4c1c8839505960d8c6f4887110d61fbc451861b03621b04135819b022e00240058643179220ec30b87fb109607c422e464380f6203441d87f90c8611720cdc82910561fe44238803179211740cd81f08c372be440287e7108a2194571891b10562f2408b82b50d8600240da861b03e208626f4c2cb1ac20b9c3f380a11056045a41ac95d11122d842bd83630efa34941c983950596178c3ca87ff106a0d5c13288050fce217c122850980120034284483587260e441ca80ad022e20a441587f9108e20d440187e7001a2f240d88d6104d607c443887ef08bb086410b845d004d36e61398db9157228ec6a2cd451bbb0c6c65c4d458af22d844a7886f0a7625146a28ad49b7309cc6ee8db91bd1369e4a28da698eb0b2c1b186f3052a2ac41a886791112223c4378955197e25143be81a918ea2aba6f4c7eb1bc9377e1658363100620244158ddf16c21df42bf8581185a379e6b08265169221aa6efc2cb129e252443788851bbe0d4a6f2ca2f05960d8c55a831b1bc624e449b8b79110e2d643be83510f2e1a743b58ab29bc72ad45178a09132a2cac32e86670ce22ac45418de196862f8c6c38ba701d203946068705003201026dcc2cb06c615e45b08949110a2d641a983510f2e1e6414a87eb104d31c63528244904f16e42dd85b118e215e45b0894f10de15141b1853b13be285c57188271bbe0c546dc4ddf859620e417380bd022d377613987eb1bb930463028c108eb31a343ac4ddd9bba31c45174ddd87260e441ca85450652273c4c98a0714ba2ad418d8dd91bb72cac29e86671506361c5584dd986360b2c1b18939126e2de45cf888716c21df46d18cbf10720b9c25181ab017a144c61688010fc2228c41288570c26045c122835686530e441c5853b097a2992139c27306521d845284dd78c0e29326eac53b148d374e33d8ba69ba322dc57147df9ba2228c31482d70fbd374630586090fb90ca613983290ec22ada6e5c6e7156537263f488ed0b810ca61948dc91b95373e28085030fb937360d282569b9714ec3f58ad2902f21e44ad82ff102e1e626e4c76104e5371e45188f90c4d37166e182030a6e17546d54dc3840611346d54dc1811e024c1104dbf864e0f6a147c28f053208626dec29515f536ee17f8d1f19c3338406f4db9990a29926dbc5010c2622f241cc2cb06c202fc173432984e60ca43b0883915ad36ce0b583de9b57006c00b8042907320e454e8a3915a616c418d8d59126e2bbc1658dab0f2636ca6dac2e702560d4a6d9ca3915a60c6c6428a6706960bfa6d5ca3915a62a7418d8d59126e2d645748d73990a299a6adc6ab09361aba41cca9d14722b4c18d8d59126e2d643ca86e510722b046ad865d0cce19c45648a8d0846195431c8635034235ca6adca9d14720c6c6ac893716b21e641c983950f2a24e45cf8da3127e1fbc6ad8daa9b63209c42c824506ae028408b4dab936e36ac5334d5b947206a46ad86e51436278c37386ed1592202433988630caa0ad40ee82189b5736ac3ca4dad8d9235a26d5ca9d1b5a26a45678dab1b5f1b2431d4dab953a108c69e49a98dca26a43738dab1592033433986550c72080c20e80428da71b4c31d4dad953a14942c88d5b1b5728744d486e715922f146b4c6730c6d20e656989a71436278c33688391ab71dac5674d598e9e197433686670ce22b045648d69151934e630386b70d552e5e30386ef1a711fce0da866d0fe632fa57ec1b50c5928164ae89e990de24f617388fb81721492194c2730ec22a7451c8ad7127a16c43a8853101b60ca43418ac0865319743aa8a05059606d41948a6707220bfc43c8c770c0a23ea49ec93d13d1281618a8d54927b28e454e87470ea224f432e8a0511f719e4564432d852a2e3a139c32d04e6290c52388fb0a76293a47dca4714860ace29c8b97148109ce19682b315262ae455b8a2f1542)))) (q (q (ReplayFast.packedGroup 6 0x292430d8a409713293c5238b89106b26dc3cc88351479309632e866d0ce229245dd8a409713288c2d88c85147a336416883910a7e29045738a4b0cce079c5798b2a8a931dfc3bd836506ce1522471c4a7051121866428a3d05a2205a159ca471baa0acc52745eb93e2005c00d801911d5152652385b90b7627bc4dc897b0bd62b8c57c86bb0a9117ae37785498ed62932208c2730822152451d8ddd14760d8c6128b610bd62a7c4a787ed10de2ae465f894503522b0c4308b8915a921863a7853f0cba238c54745eb9a8a2ae22a4c41104e615242f58a2f145a37ac1c58391144a0c4c6b145eb8a9210441398315063617ac4308deb14b62d14554486190c229722f5c54906261d542a48313062a0c6c2f54d178af2345a2a4c41104e615245178a2d118637aa5c7c4ff017a22f42aa8195171d152620882cb04e60d8c6d08aa11b62369c4358b63110a2d644aa83530f3215245b04da79b62369c6dccaa105960d8c55a8ddb1b722d8465c886b110a37da6dcc94f12921fb45ac8b2b0f2e197433386711b7137e649c8937110e37de5ac83530a921e626edcab5152615c45b0894f12921fb45ac8b2b0f2e14f432e86671b731b945418ba7156136c61c88a5d168a185e550836306822ad43f98aaf1b62185c5b18955128624c459586b30cba19c45dd8a828c2f0d8c55a87f3155e2a846d88cbf0352185c4a787ed165619743388a8311c7108c31c461786c632fc0d581a905960b9c6b08ab50fe62abc5508a071326273c1a0893116c21acc2518577100a217c48d8db911c6185c6c086c29b7324e4595865d0c6d238e44388e29b632ad41c88a5d152615c45b0894f0fda376a6d0c41104e636e46da8deb131e272c50189611be62aa46d0886b16c62d644aa8db10f3136866f589451b4137ce595853f0cba199c5408d7b154936e63f58391071636e416583630ee60d046ef856b0b6a2d844a7894910de1fb45ac82e7128a02e46208df3157d37d621185269be729946f8c3270a4a149c25984230b5625e40a4810698832cac29f86671bde149c21184bd188137be52f8a851b0e2aea6efc391106a296a6dcc2cb06c636e46f5898f1396280c548857916c225244428b5906a21e5c3cc8b91052a16ec6ef4deb8ad616d45b08de797b61e62488c57916c225245ac853b12221e626dcc7eb1a65350e24088bb00ae26bc0074d339a862a4454d856b0b6a2d844a789490fda2d6459587950a7e197433386e51a6629fa6a1c393072a0b2c1b1857916c214ec4a789491552268c4ef8a1710de227c5ac85b509fe32fc17387950aaa22f40d580bd171f131c1f98ae48823104451d8ddd171d341e0ac80a7022d32e61b182cb05ce02e45b08c758aca14925c7cdb908222ae41398a3b140a32e256dc6050cc618a2502ca9f05960d8c3f98ac3140a253c43782e7017214fc6a18526940b0d8c3f98ac3153e2d842b2853f0c362a3a472c2cb1279238e05080a506ae231c149819a882336e42a28273082228bc47188e511cf281c4c989cf05960d8c4738ab5140a253c4a4886f110a2d6417383530f2e1e645c8812b014231d40ae8b8e940b0b2c1b18b610efa128c6838583025e04dc1a982e710de2222473ca93140e264c16583630016239c4a4888516b20d4c0ae879891cf0b2c1b18b610efa15942518d0713d2160c444812f06a5238e47188e586361fac55a48e3872229741ca800b10c32d1455a45838b061f9c472400b95260b2c1b187f3155e002c4a7886f0fda0b9c59580b90ce22b6c293400b95260d8c3f98aaf140e264c1658b610efa15944f48889001604dc1738b6312862cac338861b1505002e25182cb06c6160c47188e711ca209402b8d6104ca1af44358b6306ae250c08b8b2b0012002c056866710c2228a208cdb90a8a09cc2088a051bce0c4c6f58ded862627b466c8c851ac617642ea83a70036005c00c88d89bd71d5451b4de792ee27ac16583631b6a379c3cc895d12b621bc5bc8887197e0b9c5b0835306a209840c980a10af6200440287e71082217c41581b9022e30e403b82449bcf36d44da89eb05960d8c2dd85b91bce253c4a4886f110a2d64173835306a21e5c050832c9b7b0b2c49c8937173e221c5ac8cbf06a21e5c1378dbc940b2814189831506361d545328ccb943232146b185d90baa0e9c6654de9803223da6f0c4bf14c928166f0854505960d8c6da8de905960d8c5b085651bce28143cc4db585960d8c6da46438a8a0b2c1b186431bd3253c4a4886f110a2d6417383530f3202842dd8d4e8c870b2c1b18b610efa15942bd8d070c86379c3cc895d12b621bc4438b4705ce0d4c3f380a1103e03026f3c5e316c137863f58b869b6b34944a7894910de22146da4db18b7216ec165836316c21df42bd8d0715f22014571891b1b621e5c4ae895b10de221c6f483529b630b2c1b186ef052a0d44361888910de2512683c2cb1bcd336e68380c0970f27fc4c5898d1402151454d831b12c22cac29f865d0cce29fc6f08a9692c30b2c1b18939126e2de45cf888716b22d8469283530f3215ec2dd8de888231044461c391144a20d61c584bc882336e4139841106261d541398db908220c6c189883490970b1439e483b8dce2b1a41ac3910bd729942f2c38b1ac512fe2d88c8488231fac024419b8d420912024c3910336253c3f68049142e) (q (ReplayFast.packedGroup 6 0xb2c49c8b9f124a2e5c6d08d35103636c42838505018215243ee4b9786361bb426385590aca23ec6a3845112f237fc4d4c7cb0f1a1b54661492592722e7c5cc838b07220d74704895d0f2a0d7c1b0831b072a0b2c6a98dfb124a2e5c6fe8e051352299a492c393072a1fa4492879506be0d841ae86f51b36380a704ca9d14b2381e3e58c409aa724e45cf879506ba0c6c1c882cb0dda380c0da82e90172354c59e8a669c070e4470184511aa625e46ffcb8714cd361637684c71b0a351e6ff8d470c36330a701ce0304e737ec1398e058f961e343b086d5154509ce5558ac104e62a32701ca9d0ec22a42700c1f1056a08626ffcac10c362a326fec5251bf716642c28aaa9bef14641734b0d961a0b9a6f9c19304c209126f8c5c5190937b60ca81b89bc7378c52d4de59bc629626efc88912ba377a6f1c7d51689377e1a8869d0f2d2cf60c68b3c9bb315945b04dbd911e25526dcc113021a030259ec327167936d60c685fc9acb118c1fb84289ab316142924d538ebe1d845534d338b9e172c6d54ccb91fe2282628c0370076274c607c1b5043926862d889a10ebe2e16544853d153126862cc89a1013202742ff49a18ebe268460784eb0dbf1b7c5c24c479b8206d45054c41831a0c9c1ee4c0f8b3235922f8c5f118a12e260188035131a166429545f1813202742f88602970f063462c4af18b321492145c221043a0a2c15a48fb836a23ec17442738b0a186a0ffc2730fa607fa418c57d105f0d9c3bf41ff906220bc5298a4704e6293c5788b870b62325c5278a23188e2e2449b8aef16b21e5c0ff8a3d19b233340f38c4083ff1b946078a4b0dce29342978531087e110c07780f111d617ac0ff82bf074e094c1574c479446199c620cae714952e1e5788a4f14461e644ae87ed171219c45c38a4097132e245274c2586ca1df2607c9f10cf6111c6078c470a6e03bc4754b87949e291c5118b870e2a30945bd4b879446293c3338a4b0cba2e9a418c82f106229425bdc53b14852bc61c58391097a28f250ac1e71999281630881e10c8d25861fc84a90851244633a8bba905f09cc005882f147624443e98ad482f705ec47785ec92232ae418d853b1409239e29d8a9e9187184c3f0482f801620c456b4827817214a2321c09f01bd188648988c50aba1cfc357419b833a066a30bcc85137917965d98b6088232ecc17342b38de210dc50a8bc8809300a401582ea801709cc3e9800b146e0acc024831514ca0c4c55a84110bca2aa224ac6c90c69104600582b3146e012418a8a650626332a024cab5146e0d8c165841100922a6c488857916c225244428b5906a60d443cb86210f31104655a8a3706c61dcc1658495155232746f58b610722253c532886f05ce251405c8df1157d002e1598411139e264c5038a2f0636185c2a2800b1526378c6f283950726376230bc6171b71002e285831b0a8a239c1ca800a8c430a54413441188220c6c66c83130566188451685e58bca37aa310c31b1bd9104615983630a7610444ae895b10de1fb45bc8b2d16561df40d486210cba1acc3218a2b189a20bc5184643856610444ad8b7916c214ec3218049170e345a321c2b30822256c5bc8b610ad625743f684951be510461598411136a25dc4f588c30f2e1e645c885b10b76190c5958c4d0bc632145738b61144a28cc4a786411aa5190e6da836312722de45b0877d0af636f2208c2b30a7610440248deb170e2a42194cb7b16c1012669983290091104615984110b6a12546ef8df3131e280c4b044958a1601246da850b0092190a208c50b06c61fcc1658341136e1e641c580491bbe15ac5b0894f10de1fb417380b918810ace13982b30f9a2ada159caf11ab209cc15984110a762a72208c95d0fda104418d853b092935661398d590565313e3398c4e9bb715b46ed4ddd959a181c55f4d599ab22bc44ae87ed106228e418d874f0a7e19743338a8d1af62b226accaf112ba1fb43b08a3915a60c6c6ac4af195e220c455b4ddb821a155a6d8c55709321572578caf1136e20c45338327136e299c2f287989b37199c6cd4b978dda2e5a4d4c0b905d206a40da89a9158120c63e6827282fb05f440188309a9b081432d4af195e230045694af18b6214fc6a68a39151a0c6c6428ae714ce2b241c8866703ce1d3c5788ccc9a9b14fc2da8d4d0ec228b26a6c5b1063635343a786670ec22a045738aa49a9b16c4165893715de1d845408c8515ce296c6a88aa4906b0b2c41a4b97836a19b45cb49318cea2e9a196c2cb05ce0d4c1a880bd02ba0cb241ac3611a311d4e29d8a588a9306ac17444118a7628aa159c7cd15a509ce139841114a6288c2a482b30ea6291c52285b51a990ace1598a4314460d04527883512ba256c3f68b7912621acc6128b8996560c4c66c8d63190a03ac29983a7075213742f54835948e29142da88348a9310445298a23171215243a9c95d10f61d4a6d3c3650efa09941a84da1872a0e4c57147538eaa0c4c3a94549882209cc5298b89148e15242f18d4d936e2d1451e4d458d8224ba430c2d11a9915265a28a3d072226dc57485b10a922de46398860971310441398a530566290c5c4895d12b61fb45bc8da70aca293c5118da10cda19c46a24da7949e288c3bd86b3184a3686595831319b2358c64283a7075217542f54b89882209cc5c48a529a8b) (ReplayFast.packedGroup 6 0xd040a2877300921f5c1b1839107160b2c28a89790a8214ac4a7886f0fda0b9c59f80b911ae295a2a4c18d020d150652c827b864e06341f0810704f61502295c3630efa1acc18d83410ee60e442958b6312862cfc52b8549064e06346b4810704fe15060a583888a572d841b185650636239228ac1ff06821dcc3eb85f106c60b2c27d89e9129e21bc59682e7035202e428a8a59064e06341f0860304f6053c1c445158d0a1504211802f0a5618f42cd8bc4879f16f45e441498b962c4a024c14506c60e441c581ff00920f3c3f98148879f1f5c3ef4049879e0e441c581ff009205263eb8b7480930e441c581ff009214f43eb89a880930c6c0a2836307260e441ca838b059607fc4f4894f129221bc44f8b5900922cb41738df703521f5c2f8868509f618dc4dd8515178a05242c583dd0c0216c43ca8327137a27cc5c78a5a93d307fc3eb84fb16c2159434947f386361fca4c8c6f90ca90f3e0ff87d7028a0d8c1c8838b079e1f7c4f487f316e90f3e0ff87d7028a0e441c58991079e26a44f48b75167e24e45c4cb79173e32e25bacc4114c92cfe3388b2a93d30c4c0c683dc9353310452b4991988229621e7c68509f61f5c2f88541005e0f3c0c6873d0c060b142cd859700d11f462798bf48f171dac48b85628a932a2c54386671655137e26f8b12879f1f5c2f88bc50b3614520a2c1ff04e605143e883911aa905163c581450a922e241e7497f87fe14821e7c7d10be22d7c27c8603079e1d520a2c3910f160512413c2e916ba2b6a3c5c7d116ea0e441658b45137a25fc4f98a610ec21d7c6f18a6309fe18343738d4b114622f42de886b11ba24546d08c731ac220e457c856f08f2356c1a6855a828b1f442f88b891bca2bc42cc878d15da1d440a287230c051e162128c908a9316642ce85890f1626345af44eb87fe209a139c391071607fc13984eb134a286456987cb0a922d7c2ce87848a93381c53244eb87220e2c1a084eb0a92287453387d7007f063419383e104f60e240a7814b0c06041c27d803e8a930c6c1ae87f3072215243e585f113320e0c4c8818d19d2268627c86028a931e1c2a4499196be00bc018898111af063419381068a930b2c18d87cb0be215243a7865d13762d7c27c8bb70c430f4430145498f961b542f8835d127224dc5cf8b5905ca06a431d803516be13e42fc86030b620f44647879489d70c6c1c8838b09d61fcc31087cb0a921f7e6208a5e8a930b2c18d838b0f961b543c685f10a16264432e86850e9e24e45cf82e5035218ec01a84fd13520fdc68444eb87220e2c27586208a2b1f5c2a48bc489d70e441c9835f0a2a13aa2a4c18b0a91145618d82cb0c3206d4336874f127224fc49b8b99173e1fbc5a382e918a202f428a87df118e2114432860b0c0a3802275c7cb0be20e4427585b111ae321452f48d786360e2c46b89390e9e19744c848d78f961b543c68565068a0e2c1658b9f118a235c27f855b118e16f41658b470f960d7c1b08393072a0e2c4c886850ce6268423c860d1b2926463e586d50f1a26ec67482c507be17dc39e48d78b121f2c4c88ce9031a0b141ef44eb86360e44275874f0a7a19743338def07161b544dd89a889d71f2c1a2835f06c20e2c1658939126e2e7c4628b59168e1e5427585650b1226c455186d511ad26c627f855691af26444d444eb8f1a1d843af86d515462af44e98a0b09fe1bb46d88d3484e70e2c0ff8273134a28645698a9b0f96166429284eb16be1e1627c869289d71f2c3c688d715d909ce0ff831b04e616c43c28a9d140226343e584eb15da2cfc3f98a9513d21e1c4d84b3f953a0c6c1ae836106be0d0c4f48a950cda1d3c49c89131316271c4ff87930ec21d7c5488a990b7a34e469a49e98f962634500898b138e27fc18d839507161d7c3b08a9915221e342de8ce9058a0f7c2fb873d0cba19cc3a78d83152d1e162d8878513d20e4425f8a6693d31f2c2cc8b890be226c62fc84f916bd1e162d88391071618843e5859917122bc42f885fd17721e32139c31b059607fc1398a1b13fe1f2c2cc8761140626c43f98a0b0f0a2cd24d8c31b05960d741a2878d0daa282c0da866d1b32249649c874e84e70c6c1c8838b03fe09cc3f98925153a28044c68a59152a1f2c36a875f13520e0c5af8ce909f2180c2fc83cf07a20c245db87390c9e0aac270871293531f2c3c68ce9058a0f7c2fb87390e7a1b9432e8cb4924b0c6c1c8838b059607fc4928785097a299a3c2c7cb0b322e242f8878513d214944ae80b902961e5417386e516c6250c3a7865d0e6a1ccc13d84f900d124961c8838b0c4216644d4462194ce1f5c620454189f62cfa139c31b07220e2c165835d06c20d7c1a28343124a26c42a087ed0e9e197433886670cda38241c5892504e618845cb49a98f962e242f8878d15da034c29246218dca1e544ad89a90c42330c23c8d34935326a456486f9159d26a62cc89a8998711ec3104b97972e2b24560893115192e5e3e585990f1a1b5455d8ba7150926c618d89a713162d1c3e5859916c61e344a186d50e9e19b44cb492592da26c44f189c70f9616643c68aed0a4a235e0a2854987be1cac301454192ba1e5446e834506ba0c6c1c98391072a0e2c2f08e090a921d3c338866d04e636143f488d70a8115261c5839106ba38244ae879511ba0d141af83610636))) (q (ReplayFast.packedGroup 6 0x1dfa715c099012e016408381051c5302c406c4e2781722612637c09d01361c046374e25864a33d2711c6f316312b7633b8adc9c4314ec5044229862208a41854e1f8d6a189a70ec53f1411386e29c8a008feb027404d86b30d6a1fd2613c09b0132309a70cc3151259385e1f083a50711385606a85249c2718a43a082e89c230c7c1774e0f858e1cd2706ca5514fa331453b4e0b861a249c1854e0585e20bb40a58e049c130bb41bdc37906f601a2703c2f105da18dc31c814b096a381614180689a5312dc0a7806882cb1414694413d8ac61dbc0b2813d0249380e38185cb09c5380647e886f170218a26ffc67d1bfb07ec32a4c3d8d7e30f26fdc36306d20e6c44b8c2c9bef1f346f7c2c70e79379627d87d70c05378e016802b0c59371602b891d0d85145630f8b808023004428a4d33802234ca024c01100911b7e00886de8a5700442954dc38022370a6d5c0111b5536be0088dc4982b004460a408580220212041c0110105010600880408087004402149dd80222772022c0110089251e008894699d700446754bc580222f12674c01119d134b60088d2c982700446094aed80222bb25afc01116bd164e0088592963f004458f4069802201a26c2c4b50851360e254848a9aa70504092425784ea095a69cc75d0ec60eda676c317059233b43a74cf98df2195a0d6cb25125e06b2668c1e5051e191a660c1b3035b06b457a4c65864a0e7c67a4bed835e0b341744b4b864a0c3a2f2c5e516592cbe38b85fe935b19f45d549a58b7e1e624cec0f1062126661ee872f07b1265637387969303100c304862882af13cc399415582aa055c3cc497d864e2eb2493c2a9041123c619384e7831a0f62008c011064e139a46fc5650ef506660cc819105c9236616a8503118d1d662b8877e8a931324322445d9042037a0acc1e719f100d62b285fc804706c422e40158f322e446e4401381b62daa008c013002200546a98023134a00540088013006a00cc47840358a7205644ca4033867a1f4c3ac403188221df2011c023006200cc01a897d06e20bca02fc2590e0a0a8c32a40359302017c4d68023002a004c008854911b2237c4cc8763006a249a479c6ed101100d601a803311e62674339863891e70c5c5978b2b127e242c01a80150026004401981e713b236bc4794b2f806a00cc32e863891bf0054009801111be1d8c493498d898e15724c4c39905fe05843cc49738d7e2bf44b6c49f0ef5237e33688df0f5a0c5c595893916f21dec00a801300221ad43b688f291bf0c5c0da82c90cda2cac49c8b9f11be0ba22a4c96d1312152429f899492db1a4419c8d3891270dbc3f38892805f1f345f64023804625b4017454986721522017c0110026005449388f712e614ec4ca818d0f9e00d4018802f002a004c008853d01fe23c427d8d8308d9261606d80fe92e7004c00880151aa525b60088013002a008c49387c98f921faa0acc33d0a91008e4c2898d1302017c0118b4b12f900961c882d116b22bbc63289b6804726b41c882d112e625b400a8013004a00441b18cd1004623dc3d6815905ce21ac4378b5915de22144a78b19136e2e4417f8d1f06a6369c5b0877d02c22024251812f185905661b1839105a225cc4b688df16c230744a7894910f62d6444282ff17220d4c04f81591b75237e00a80130022159428c8cc0865b0cb42c1402399a20b445978363006a00c400a80130022237c29380228a9300c4017854899a300c401783130a9126364ca898d134a30463e987ea969700c401989e186620bc23dfc2f107720bca3cec3e908fd023643f830080bf005400980110f7e23dc02f898d1329017e2e6805e80c30afc1ef405f8f3a0054009801100be1d74493405f93c226543b987c30f520eb41d7808d00be01843b3818d19a22d2a4f0c7c31bc6263600a8013002236121b6c7e711260db23cec75d0f3a1d9c608899513c2263429d8de38fd62692608c76700be1e843ce875d182201840c285fd19a333442d64d1b872a346a6d8c1fb05760aba6cdc1f9074e0c3a6ccc3971a3e1e5a660ccc10045361629d8d529b0714b43004d39805e00cc69c4d5589f611d2624c66d036a31243a74d5399a2008a608c7091821352632986590e0a081a6a3c6090c161f6a413c1b5104d331e6638afc89cf00c401784e69a730b1c11c48df8d06237c4cc47d58faa2e82608c7070119237e00a8013002219e4347868d11be23646088988998710342038af49973228c4a44c93836e324a639c0d505dd310603280630dc52fd643f874485230a440cb82429773073c31b4b9791fa21bc5c7c62717031d041724b75892e103a591cccb0c4924865048019002e24824f4c7971377077465449a986d21b043be48e58c160b3446347df807a2be43ef485386622e023dfc7bf0fd51f7e264816315c5150617f8297060114ae2928527029e214a28acc5d164509ee0258470828b19b43a740498032006c020403f83fe0d040a2877300921f5c1b18391071617c401f87f30a2900fe13d81ff068205143b980490fae17c41c8838b007e297a13dc1ff068205143b980490fae17c41c8838b04f6145601f8a6484f707fc1a081450ee601243eb83910716145429589790a7a09ec52b452b83fe0d043b987d709f61a144f4894916b206343018601029e16c41c487950db2352228ac31b03fe) (q (ReplayFast.packedGroup 6 0x6273ac5fb0e5a17f2739c37506e601a2738c675013939be23c8afa9cdb0e7c1844c238f2e2e446114e6b86260bc466c4e699cd228c43338aba9cd3197c3368a329a532b043368a3880b301646944e0580b23812704c0591c11381e02c8e069a67016469946df80b21b7a295c0590a55370e02c8dc29b5f01646d74c1580b2305200cc0590031005e02c80168037016400d4ceb80b233aa5e2c059178933a602c8ce89a5b01646964c1380b2304a576c05915d92d7e02c8b5e8b2701642c94b1f80b22c7a4abc05912ad01a602c80689ccf09c41b64e658a02140c5834af38cce079c579874e9cc7197c0db8b2504e20b92730c70118a6194c22280809cbf181432f86249cbb01642c8858d00d1396e0a38c729cb31d743b08aac9c3f181c70f4e5784fe076272ac32b1ac537a602c801b1bd1394e02c81cf177218e425a8e049ca329740f38ab086f701641bd401180b200446394e4f85060a0417a4e4d81a2392e19882ee965f1c545974b758f5e38fa448c059061a19645ba865484d30c540f386630c0a06d431488f912062ca4577885516c638f432482fd0602334410c82e505d2132c0af8269026a20244484e4980b2165c2cd80689c8b318c71e48cb80b2006400b801b119538d602c84230c3618d431c8975096e0a040344e3183ce19a432443fb89b20fec2454b398d022ce2715c0ef06212eee0b68bba9c4317f439385fa9c0711342798e029c3b19cc5f14e1b8ae21dea70bc65f149537fe34884729bf71a446454deb888614ba6e6c6e7149928763488a1c9b571f5c7074d9b831a18026cac6910e7917ae1d783ad0bd5351616283e29a2f14f45214cc18a7a290265dc0590e6a1ccc16284f919d22d7c3c648e389a2238a64cc95b15d1324e1c882d106093226070808298f701642f9818b1a5a1ce208ac1f9182d02ae0558114846b07dc11a4bd588162f52637c2050ca9316e1c88c49918e310e4ad879a986b31ec6564c2789ba0202602cb59113e1e643ca85550536131c61149c58c0e27125eac66117a92fde51f82d114792fc665c877a977b29cc0da8a26977702d4092404980b2005c0244bb59a2e2a4c2b88aa0974b03a42984ba188e211cc256842c96eb05cc4ab4a21809608e250ec04b046d2866155805c942303c4298405d80b20172139c2db04e500fe16d803e941b1ebc6f5400b85b6002a4e4c697139116a635c8c928b4b169403285a884e71e3c1394a0986d637ea01fc20f007d28060158cc093fb00ac61a400b8f1e002a4fcc03b177905f618d8c48812302440be49f5933636523c2c6d70f0924be331892e93e3183462149ed8cc635124a3c7051bfd1fd61928d9a87d30fa45ba419b84ca066a3adc2a31b9917c626c8e3084af068c12b409d97ee025a04dc44513c9025e02c8017003600644a3408180b22e9202ec0191b55016602c875b143101662f88a090fea025c50e805d0d6632ec04089fd00b22eec50640978fea027404d80970f9a1cf247dc31f07560c2244ec39119991fd602c8a0d01021a144fe4081812e02043e9808100b2283404e809b193102060408a18867b03ac191830c812f016450686b30daa287402ec05d00b2283404b8a190d062cea04cc7af0ef5017604b8a1900ba0cf4715409780ba3884500403186c600c203ec5b91791017603e833900b2283402e807d012e070c44e80c90131025e03e833900fa0164506809b012e1a1c11c405d80b2283420e805d0a411f1e1b1877c810317c470e407d93da01f43ad8a190ce232244fe407f84da09a410c407d8eb628644f6807d18b627c203ec5f114121ecc03f807d01020c6c3a7893916f21df43bd83630ad627e43b788c88f7b19cc32a408d811a243a3adc059141a1a0c3e9875a80b323ec51080590f7a01643e38c050d1a27f42f88a091c361fd4040807f00fa2e842f587c7180a016434789ed11f628846378a11166e240c5b181b500ba2d14292875513ea02e41898bc697432e8402c47f591f628845da87f51c69026604c8097020d2ed602c88fb0f7a28823fbc7f7004e087a3ddc0eb1769016647d8a210f86286447d8a2100b219743dd8c0480b328643e380590be2282429d8e448877253c3be405b91fe2fc202cc8fb1442020403f807d0bd610ec2f88a09143a1ecc02c833913da309c49240598136026402d80591c2e0f8a613cb9f16f21fd447d8a21128a309c3be41f583ea0c225c7cb99173e2e3a3fac8fb0fea28823e3c8fb0f8d301647d8a210c32027404d873b0df63012613c9f906ba309a723c0210859390e164830098df1ef463741918c1606443134e358eba2872717c3ab182d321e33e823698a71c045f94c458de62c6414b8e3c91f7311449b8aef12722e7c040807f00fa390c2f58c11143217c45048099012e14ec02e8a0118b2314c4fa82c9190e0ce447d89ec990f026c04c8097020a041c06d8e2f190e0bfa622cc11143217c450487b1188a14ec3a78c53140131167218c111432186402d865d0cda27b419c8e351889390e7218e459402316e04c809718b5390e6088a191c4317c47104e4199021e5a71fc5790ef538d671a81d89c7b18143234e3b8d6a181c61c862706ba06a41764e398ad632b271bc1a103a938d604d80970472068411b4e33847208dc0d081d89c630fec2154e2f81720b9c06a89f08be31f5c2f84e2d8b02) (ReplayFast.packedGroup 6 0x1fb43a78f008ac31e7c33f85610a5d19fe78c867f0ac604940bb8f2b8baa3c8600d801713b904fe3e68738816702cc09f4bcd979a223c3a24f199e320ab414f8f2b0fa61ce278cc7610f3e0aa4156865b0ece0a7c795838b07fe197439c87ab1df63c841d38f2f1e3216c479a879912ba23f43f68f391e5a3cdc3488b849e732a7429d8ab69e6f27247984f358ece3bd2799c9cd15ad2536026842f003e2532790c2ad053e3cac39c87ab074e3c8478c4f2b88ce12b42174f219cfe1d9c3cf82a9055a196c7758761053e0e2c1ff865d1df63c84348832f085e0bb425681a91e5e3cac798ca951e4714ec5574f219dd60e2c1ff865d0d2a119c1e082ed03523cd47958f329e331e7c2974e7f853e0ab474183bf095a1ce2581c22715291e7e23183f7009904963b78f19085a00641528081024a18c40d3478b8f3e1e645ad8f2c885b05dc0b7878a824b1dac092868d085a021c15482a5024a069c00e8f19122e3c84233846316061d9c1ff829f055a1974798852507161d8477d81a90b623bac2e2853319c61e644ae88fd0c522abc73f80eb037e3cca671c3a701aa338a790cf210ac504965818f19122e1d9c043842d004200741ff842900ca019c25681250ac63c8c79b85250d1e03540ed4f37835216c43b08eeb053e0ab41c5865d0d2a1ce40e087ab1df60e9c671879912ba23f43148a7314be2b0479c8a4896070ab479b846316053cde78c8917085a00842148067095a3cdc7914ce38ec2338c56a8a6915ae294c79cc36319d93cde14f82ad0cfa1ce40ed83bf1dfd10b63b7842c9e6b2b0c5688ad50c0e3caa799ca3115762af452f89951e4f318c662442d9e323c9c342842c9e5b07fc7818a788f3f28ec56a8a53063628ec5658ad515e629a2216cf191e4e119c231802107fe10b433f8f2500ca3c8c033801d024a158c3b5879f1e593cc63d587389e5b006414f82ad07161d84346801916063cb2797c7d70e713cb677585b103521974348873903b61eac77d8f2b157a28c45618abb1d0232ca795c5b10c5223e45ac87991db33b6454f4efb9df62b52794c8f911fe2d6449f87990e9e2b523cfc01d024a158c00c829f055a1e7c39c4f2780420134213863109523c8e7918f2582ee05bc2b14f238032020415281a69e4304fc2924f1f8baa14ba78ec7d717d504fe09f81249e331dbc3b385d50112022c78c4f1b89b214ba78ccc85076d3c1e7798ad51e0e2b5a78bcb5913293c5656b8acf19662b22789c2cb17993c4630686469ca339445174f0f9d063c3618f82ec9e17008400e8563024a01942138f0988c614ba783c7b315713b967728a949e0b18a44e48a4d036a28d2781ccd90e9d3c065668abf138a2b4a1e0c3c507821ce2779cf011de62b4a780c7ad0f622ada77fc33118e53bf635a817c9df72b3455f8ac715a626545e189c8907720ec5664ef9957a1b9c55d4ef795aa3bd676d8a9e9ddf3bbc56b4ef38f5e2ad2778cacd13922afa777cab915aa28ec56189d114a61ecc0be4eed83ce32ca134c2c904d13bae6648abd0c1a2aea774c60702f93b9e16082849dcb15e45574ee3895a109a770c06500ce0e2276fc7d71b353b7632f8e3d16aa1d3a76dc53b15713b6629d85c515713b5e1c6838f15c53ab60f286eb0c8d0df63eb818d06620df41f18bcf057e0b1475685fd0c022db427c897900d205340834ead8b9e172c47a437d866206343eb8e8306fa13e44d0860100b2173c2e588f5057e0f84756873891eb006447a49a18fae268276ac2bb1da70e9c1f04c87858e321a768c6fd0dfe0122767c0691d0617ea11ac1c104693b362598e829d970b644514ec98cee070c58e4ec783960bd2762c52f0a621134761c0e900913b0656c8a589d7f19dc32a4d0d821a343274bc4471d2d3af615482069c5719d471a40978bba176c3d287a1012e08141888e2b0a5a2c0a75dc3630f8e36f41a94eb9857608ba5f0c70117c13a3e22580449c573abc1888e2b1d1e3ad40204eaf876a2672756cead1d5d3ade07883a906213aa622683a9074e3aa275ac44b0cb522460fe83250cfa2242759cb5f0f1922464488e249d630a7c39c4eaf82ee138415688f5802e006c47a4ead89c205dc15680189d570ea4040831f074e01241864ea980323a82753c7030e0a0122752c84110013a463808e909d471f0c1ee4cf5864233d2750c44b089a005c02244838f821ea21fec48309c612b41fe4e9f80d23a7621285209d372de44364e9987563a4274bc6810cad3a5672485249d2707241784e918f861ea2747c70f0e220122746c979020938160e88e050c753a2e72787369d130ce40c6810091e71bbc4794bfd8cfa37da46dc7b1001517ee06882ee844f1d3c29d83130a7a2abc542822714620c6452f84f5867a03ac6b18bcb17ce0202113c31300962ff40c680e910ea034411382bb0582012403484430b9613bc23684b30bf5089e0258bfd01ca063443a80d109ea2e1c52f80db0f1e08bc0ee822707b20dc46498a7289eb072c0e0806911b613d421f841308d9089e0258bfd01d22e1c04082a9088613bc1db8473044e214a743c74f0a760c5c5578df114bd3a162b8855a8e5f1cbc39082849d070dfc1be80689d0307740f3833d14bd39fe29f8a850a42149420f8e7d81a601a273dcb5d128939e60e1863899671b9c65989d89cef166c696425384a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c53c8f331edd3c2e2c28f3303fe3da25cec52f086227c25aac7610ece013432e876b1f221a1433986871e162e740778f071ec22d547cf4d2f91ea318c7b24b5581de3c1c70a81ff16aa3c0a5cecf0b009a1a1c33986850ed61d9c32e8f37084e01945ce8f071f2634bc7cfca79159a28dc5638a650dce3e766628c6315d134be7c98f37084e01945ce8f07142a16c47ac4a159a5e29d45308a331ef60e4418c8a149a5f3cb46598e510a7634ba796ca77146a3cb45314f93884e019456a8ed91f252e762e2856317762e72785c767009a19cc34386851f221dac0428f0b01de3c1c7b587670ed6013434286730d0e02147c88e151e17197478585b10b8a3c1c7cd81ff078229e46b6ca77144e29d451f831b1ad93e6e18f8d629e17109c0328f371e16158c5dd8537062210ac04582089f3316c42fe4f978dce27c44ec8795007a0a5c26481631b913c6e54b853b15610c3e02e8049061d245e26e842a81df17140778f1b122d3e5653a87c714953e4e79b8f58816b02d40204f918ed6013404489171f1e1a14339842b16d12d565aa88ca9f1f05d40b685629f1b17cc1ef4f8b86c62ba451e4f8981a63a52796c2d106323cb25a5c04100862d2a7c3c32105d93e160ad81169f070d5c1a9829304893e0637d87a89eff0b445324b0d961a1d3a7beca7315d2297a7bdca75136e29827bcc33902053dde57087c69eeb072c1764f738f8e291a026c76b0099285650a895c961f2c3c7b7cf0703fd2c3e53c8a73144e2ef453d8a3f14ea29f418d8b0e9ebf0d8c1ab4f5d8a6602c605889dc9e5b0e445794b0f96562c3c56d4efb81660bca5fbcccf17ed3bbe0f38a649cd73b6456a404d8ec23d742e2804c978706346f249c58e0a0afc797467f94f22afc5668ad314ca1ad44db8bc31381118e33f874f1ece24e45cc89c4809b1d9c7838f5d0b6202141ff865d0abe0134234846308ce19ec3488eeb15be3bbc77d8f711e5a1d3c70a83131e7214cc58180f313320d747358a7314be3b9477c8c1c9cd739ac47c88ff16b22ca44a88799119630e41c88a629cd73d7c4e4831914692c0e3a783131dd616c408382ef07aa0f4439c86e50f2a257447e887b1cd62c0a777cad51dde385476c404d8abe3c1c2d883ff0cba10a40268f611ede19f42ea842b1caa3bec7b8874f0626149470a853301e63b844cc4f71927224dc5cc8b591eca27143cc4f6f809a157c70a8f6d9e0e3dae0ff8a791ed329ac29f8a709ecf29ec1c88a66938b3d7c1c889c49ecb29ec5648acf14ce3d8e3738ae89ec32a3c3df8ad4938b27145394f5f9ebe297a4e2c9c514ed3d7e5318c5713813d767848961085201947adc4b31eb3158c5dd85309df729e453283911df53d5e0da8a509eab0afc39c4e6b939218a45668a35035239ac0a24f5395323d4629d8ab289c7171c2714f49854a0a7c1424f4794ae3d0e29f8a5c9e77297c18b8a488f7f14fc55c40858ede02123c4c173009102163b580848baf16141e245af94f22d84527459386322bca042cf3b0d0602121e0c1ff14f9021679d87bf1e8e05dc04286310baa171400d8f01054a0a7c1e08593050a1e2475843c19e8e17142eb8f491e761efc20b838b1e86021479d87bf083a12cc7a385c50b5e053c0a681770baa006c1568f010c620f0417a4f4f8b1601a27a1c6871e853d365468f4b8a7e2ada7a4c6731e75175e2eb8f479dd21efa7a2ca3d19c62ba27a0c14d029e0bca75dc0891d751efe3b380851e82163c28f8f3b08461614318838b0d0e19cc34187bf1e873c1c0ff8a7714f629d453c8a2714fa28fc53586e706361e5c5ad8b3e9e833cec04283c58d0a13f21e1c3c3078a18026cdc7c51b353cfe19182f0942b21ec3f6874f14f228dc5638a1514c93cee79d855f01093cf674182ee9d630ab47584f3b810a12cc792cd650a5d3aee04583b6827f0b1409f40858ed6021273fc041008a14d2042c76f0ec20212706cad5126a1d3a092c99514ea0b2c1b18ddf0f8d02160428683024923d65678a671592331451c478b85963aea092c767024a02141c588f51c1a16c432e86870ce61714783878b03fe333c51f4e0d810a1d9c09288f50ece3c9409283b701160ab404286311cfe0bb41e085c51e0123d679283b7011619cc34288eb962614ba465ca751c1a289a092c0850d0602143b38c85024a3c941d385c50baa23d400d8017119637a4755892111d61a1c46d4f3789520fe42134f35962614da799ce8305e53cae53c8a4f05960d4a794cc6313e13c9604489171e493ba61fb852e810b1dbc0424dcd8dce1e6a042c76101092ef65de8a3e81df3ca42b140858ece10b404280ef076e17147994ce39b9a292a49aca69062e294a2b0c31f126902163b38561085a049407783b701160ab414f8f331e020f0439c87ab0fa616c421683b705520ab41c583ff0cba3ba477d852519c6118c20a853301620212671ceeb053e0aa4045838b07fe197458986950a6603d411781a919c61e644ae88fd0c522a1429f8aae9dd319f4292865b07ee01140678ee881df10b409283a71e5610b41d385310a5e01240778449008910b6044842c9e67022c48b85630ac2021c794c0b30a493bc63d68ef09dd307fc53b8a7314f629e45138a3f0d6a3ba278ccacf0dce2b22780c467095a0a223cfc1d7050915863b785608cff3ca4799879912ba) (q (ReplayFast.packedGroup 6 0x28ac7b6c53d14513d8e78387ad151a14f454e8f2d8b8a3c5e2c28b0e99c30d8c165835097f714f45364b55947229ec5648b5514ce3d9c487831903ce21fc6664af394f228dc5668ac714ca0b4466281e70722243c43f82fd060a0c4c06d8bfa871b2b2c5688a3b15aa279c50f8a6905a20c640f38af30e9e0e3c1c68939127e24dc495890b15de3c4418086e901523382760c82301bd34261b283670686356c69a4ca1916e3682476cf9f0b83170459588ed063228a4626853d1456161470a48ed94ae14f476045c18a8a24e449f89370fda2de44858b59119634242e08ac514c20b441c888ed1bbe1df2476cac5126e2d645308ae913ae283c1688d0906322bbc4c488f31272221c5bc83911b4e266c1b38ca1185a3db42bf85651c2a2a5a2e0cf2d198a1b9c30689f1132a26f44f98a570f2a3ab421b83950fd223b429f85c09e0718bc0264d09946628d47b18a249943283c4eb899b158a298435d82d113122ba44798c2c968f1714587432d959e28e4528813d06361784196874e84e704941398a3f168b37c47b7432d927e24dc4858b59168909ce092827316560c6c6f88c4c84e7151449c893f126e1fb45bc8b9f110e242c5ac8ca11ede2d843e385e1094609cc19689eb168a28d2196c363059600fc6d1831b132a2c643cc8b91168e20d450989db0659328649f890b14ea289c53b831b0dce27c4484ccb5065310c468441259e0624e449f89370fda2de44858b59119604945268a4b147a33145114125824a09ce5198f8f1589049679686e7024a2ba401f8a2482b305641398df11e0d09ce2b2827315aa29f456b8a3b14a62d8418d8cae84e70ca45648ad314f62b3c51c8a5104e60c6c6508994865315941948ac7159a16bc51b8a4f14f2252401f8f168653056417b85650a8a3e4c49c832912113e4e5958f93063628a4626853d0b0a28aa7c9ca3f14823dbc29e858514850ca649c893f126e1fb45bc890b16b21dfc1948a33158a292c53a8f8f807e0492194c32913de28fc5268f6f0bc22d12194c363130627dc5138a7706361b9c5a2860d0d763ab44ca8cb50b7628220acc56506523c1c2c2815915aa3e2e5478cbd8a7a2a7a0accbf7183a33645aa87ad121e2b2451c8a671ece056260ecbf7158e2b3451b8a4f14ca29e418a8cc503ce0e4465e4329983a29f456b8a530652383260ecd2f1f163c0c5638acd149e299453c86e706c630727c5c939127e24dc5bc890b16b21dfc4658f8b06c6338a7b8c9130d513db649c893f16f2242c3bd88f49ed729fc2bc8a829ec31c2415f82ae9e9f1c1c39c4f4789da1ce25eecbdd0f2d3bee72e85209d9f0cc47674de9802e37a2777ce5d142a3bb62c38f4e80c30e840304ee986d21dfa73dca870a7e2ac2735c80910c60ad26a9c5850a41349e0d582cd03c2203a5aac7ad11e92d167cb8994961f063473a441b8d7a2bea1e2c4f30785021656389f115990136026808509660f14217841b1e110c3e5e5830e878b1dbc1e2841b1dd12c0e54e894d8a7a2a323f5c71d0c011d562fb83de8d1f28ac0f38a588cff1834324404d810a106c259804d1e49157e544853f1565013620e804c88d32a1c29e8a9688cf313418c8f4688c7293c5698a7906c63e4a20dc55f010b01340428ee8878329742bc8a5881672d545594085810a02cc199c7ab0fd502ce3b785c50166021209ec1ff14f502ce33c868f0fa602cc3b3875506660f02059c5b10cba1e3c3aa8b4506661dac0ff8a7714ea289c7768a54810b01341fc80850ec21d9c00f813d01661eac2fe8f0681670134042841b1e120fe43b783f708c6158c23380b30a4a2532231c3f90ece1dbc2b183f7003e18c43438f6b08c6119e7c78b6888c7354c77d441b809a007c1fc8085027a39d2117c6b514ed02163b080850ece3e8a042c76f009a1714117865d07fe1d9c3b5841b0cf61a4458784150826119c23483f7010a3a0c2ec85331cf62b7c7358b0f0b6219fc6978f7101e62c0a117c5c5009a1dbc3b3876b0836021432e83ff0ed61d9c7b085b107ee08bc693867d0baa176400d87050cb6081433f84631f5631346b6c31914b1349e32e876b0ece3d842d886950baa176400d81150cfe28567d58d2714fd08be3b38419045e19f47b685d79d063bfa117c65d07fe1dac3b38f610b620fdc0108695058e17542ec801b022a19fc23183130a4a14cc70a80f501e63ebc1ae8e570bae08bc18b81dd14c632cc530441b8b6219743188417083a106c33986870b8a39ac50a8a79159a2b1c51b81ff19663c3c7774a15942a3c3c0ff8d6c9cf716c432e8fb1133239ec33d869106622c3a73dc999062619747d7867d1ec23ecc53c8ad3159a2afc51b867f0d6a0c7c4e08e7b149d3ece7b0831308c60c7c7b64fb18fae171c1ef82bf00353ebe32e8695058e0f7c1ec87d706260c947b084630cfd3eb652181b514553eae29d8fa98a7a2a0a2ebca4914a2175c5264fa7836a28da7d2c4d509c21ce2026c76f00993e8e2e28f069f4307cc1574f558e121f0c7aa4f93959a2b4c2eb8abe9f232b3455e8a4d146a298c0da8cec9ecb1374270865a9eaf3d5c51c4f378fae17e2785c3711dfd2d562bc8a988baf27245708c38809b304402643c58d0601360268b550bae163c1e245d796aa01343b38f0b0bae3c1a785c76716aa12cc02686310d0a1a1c27e851f0b0a) (ReplayFast.packedGroup 6 0x1dac092438d86d638b2108c4c91b91049606786950cba3bac0928211157a0e3420684c30cba1d3c1898ad9100e31ca261c93917322b64243c65d07fe31b4026440d946a2b147758761090e24dc5ac8a99081a2b3a243c74f1c0a130a206c799071624e429d8ab30fae1034189818d1bca0f742c38e82881b284c4ed87950de61714206438d84222b140678eeb0cba0e342d88a3509861d3a1c6c5b1146a130c2d8893f12160e3451a865d090e24dc577893f1216079c32483030862036c29a438d8cba1e4c1c644c38632121e6428a62881b1f5c27d8b79090e1acc46f85f88737103435f86248423049406786950cba08445198abb0736226c26185289137197449c895b0e9e1e6418983190716358c53044c397322de44e48cad07fe145c56c8a9687372aec32e8545098624e41cd85298ec22b22261c5b10e9e0c646428a60873716c44cd89d7141e2e645bc89131c3e27246568c3904da159424f813900ae30b445d8227162e23cc2dd8f1d1561089e262879c8423049406786950cba15143738227042225dc4f5839b0f2a257462f89f107da1d8451c43ed8f2a256c4898b7912ba23f461a8e1f139230e458b849f04da04e42618d5d0f390e6e3b085b113d625dc51c83470e9e0c4c476890717390d1e49c893f126e2e645bc890b16b2387c4e48cad187227c4622899504da127c09c87de84233bac22888a50ec20c641898eeb04220e6c4f983471435084637387951966257410888fd18be387c31488f507fe2b64294439b86321b9c77584510a8a0fb4483895b13e2265447b88f911fe2c541cd43ed863216c42a28b9916f22d3c6b989c913da32b461c849f0bc6145c09c8582873713241cd82931622356c1f6843908fe22dc456439b899200f40b1807b101a226c457839b116a10e445083ed06921aba47bc5b113b2084470f8c8511e90d1e1a388ed97322de471d48a58ec22292454c76313ed22963a7893716b2265449f890b13e224e45cc8b4f16f21b9c76e81e7196a22a40b184c91226079c0f2803b00f6203444d88af073622d445288c6916b13241f78438915327cc50d831f1c75229616c834913f20fb45884227819e28c4092865d044e3bfc56c88079d0612d40264227952a089c74089d887d306345b64227921e242c43f893f044d08863e5878c824b1d84092415993e213244ec874f127224dc5cc8b9f16b216a457f899502c60a5c3ef807b15c620e405f889b17da0e6c6e782c9118d0496067865d024a278c50d8ac915822b3c51c8f1914a20c6c3a78cb51dba24fc49b81e503ce242c5ac88ed13e104960678eeb0d2a19740ac8125157a2b145268a35036a0c6c595893f12161fbc668893916f205f435f86c10d66267c5098451071a1b944038ab31a4a201440088690ff20ad40138220871b32d41948644824b3bac1c6812505ee142c77584510a8a1b9c47b89e917322de44898f051c3e2d3c6568c39162e127c136813907d2229445488b500ae01bc3ce49e98dce241c4ad89f106521e5247bc6e71416274c5188a4906362cac65a893f126e242c5ac89f11d5a23b64ca84c902c600fc44c41599dd6056450989db157a2b145268a3515320c6c0be81b516561acc49f87ef1216334429d8ab3090f151440386e5090d201e3eb84fb0b8a365c77685f8890f2cac49b8b59127e242c65a8645163213240b1853b1b9105667758159071b28cc5258efd1575056609282f70ede05641a3c9071272256c4ec874f132a07741898ca882b31b9c7758b9916f2244c0ac86b51e0a387c6568c390d563eb45de83470a2224aa0acca4902b229cc3eb84fb0b8a37642fc437d8b620cb627d8ede82b31b9c4cb8a3114922a545578ee51d0e0c6c49f8937196a242c5ac85bb1d5a05644ca41258ede0492139c1b51c3d05663bd877f195a1aec5058a091491033e067876104e63c1c1be876104e63c1c34386850ede1dac32e8159168d09ce067868714761dac3b08ad715aa15143ec8f030cba0e341398a53063e34bc77d80cf15aa1a147c5427386361d3c5828938819f1d843b7876b0cba033c78386870d0a25e41398df115e509ce343865d0f5a37c45aa410f8dce253c4a48c5f16b227a47884045887e0112067c76f04e629e43b0876b1e061974343868511da2d1418f8d2f021e317472e80cf00d230540e48e0b11ee2eec2438d410a5a158a087c65d1e061dac3b082730ede29e4343868511da2d1451b831f15162b1c56686e70c1a2b4c50b89df13462a6c60e8ab50af20cb44ae895b12c6317c5bc8a051d5a0214788877f1c7e20c421a843703ba0d741b286bb10020c341778af9185a1f8406d80b915c6367c16c810f100d0cb6373860d0f2a1e5c2dc838b065a241c5bc89131a121dfa60ec2730ec23c0c32e876b0ede1a1c3428df111db2b4c4768c1c9c0b2a642e28f508a530c7c27a8f3884e71dac3b7865d1e061a1c34282730ec214a418f8d2f1dde148450a85c5196d34be0338e04996f1f5c77785fd0bf2062c27c806897f72fec535432d861207742d88cb70c9509ce3b0876f0ed619742a2827314360cb456445c194ea1b9c53b45298b8234ba067c0cf0a513ebe405895e9f570f5c46340e381c60102582cb9f16f21f1c59686b316093e7e3a78f970a7e14f47c985210b0a291c18b8a5c9f2f290418b8a569f27290c18b8a589f1f))) (q (ReplayFast.packedGroup 6 0x1b9c5474e059df22b0a6f4ca990dce2a7a6ecc27904fe0f7a6d9ca670f6629726b9ca7b0f6629c26b5cab10f662b226aec315149d0236168808c9aa722241a94d2f875a0ebc6f44141828201a2294c49f0a513426524860514951b4e0e686d2996f05a40b9810499530b041ec4ca18e120eb43d4437987c20f741628388849b0de41264c7b85a20d8c70c4c6386362512618c6b9125d02ce0598ace984b062c2ff4bd586720f825ddc3ad1ec12d560728040968b39fc0728530810b1d9c04247bf9c9e3972397cad91c2a3b3477f425583e63ae20d3c3171861033e12a81a6810b1d840428ad5019e1a44547872f0f7d2bfe05280c0819f0214067876f14fa17147b78aff1ded1cbe2e280cf8ec2021456a872f15722eec042872f019e1dbc53e8f6f15ff38547b78e5d15b203541988e4f00991cbe78b80cf810a2b5454f8edb15fe021454f80cf15aa1cbc3eb8b4495ff021454f876f14fa2b5c0678ac31596181456a865d17aa294c1b182cb16aa2bfa5eac085153e2b545ea8eda983b367c76587da97ab1f5c2c38eed1d060b144f480cf065a1a525ddc6911af92bfe51d872f8d222362126c24d038a1cba46cc53d151d02163b080848ffb05dc6d940ef859218140da8315198a25bc4834085810a3c1c2e280ee8b830b2c45140ef91b20d7457f8ad3010a3c1c0678abf158e285c4d1865d0a8a0cb4545876b159a170453c87fd01de2a6a2e0c3731ce63bb42e04b15962a1aa23fec6e70d6a18142058bd51de210dc21a88f911fe2c544a886a90d561e0411e85810afe1ff25cec2bf0dfe31ea46cc0851e0e171406780851e0e1eac46c869517370b1c4f440ef8b0a14c473a81670b0a03bc2904aff8ec22bfa5aac1b506360b94438886b11fe228c2868628969f2bb4582c18b0c052bfe582876115fd2d2e58a88f8968f1b741c1878c968b2fac34a492180362482582cfa301092c0e73983a107bd2bfe57f8f6301092bfe3b088d892df2e645cf8d6b118d2366042832d1e0d170627c8f36890f14f44ff40858ec202121a3c38b07220d1c532447f864a07d44b78b4a87db29c41658a46868f2d7c192802e824b18a425086c4810b033c32e8545010a1dac0928abf11b22b4a092c76b010a033c09286910cba0d1c55d8ef9150a2af43ca895d18be27c4218853f1a022aba1a3c0cf024a1a44042876b1dd60d1c78c8b031e9a1e542c2895d11fa121c2904347824a1a441a38a870a7a14fc54b8f2d15610d1e2a2865d024a1a44042876b07da033c3b78eeb0b8225744ad88fd18be1fb45bc848708fe0d1c4e4845313e10d1e2af85c5068d11fe3a78313142a2e1471d847e8b831e543cc86e70b820e442af8df114c50fb64c389fb15121b9c3ca83ed1e5122960d78f8288ff171457f44638e5a22920acc2c7065e1f5c74183da810b033c09286910cba15140ac89df142e2b1c55f8a8b15a618143b58acd0d6a1b9c5828a4f0ede29e423187c70812100c4a789511292317c4058b59010a1aa43cb84c9194211fa582cac70dce2b4c3b78a79065e23b4483895b13b21e5c57481dd071622b61848a64885f15ec35f877a842338f414b879682b316c406781250d2205641088a850a7e3c5c557421182b216c4092869104222a3429f8f17156d08460ac876b019e0494108842f1cba148402684b50dc510be06785b1024a019c792865d0b621a4456c8afe868f3c5c2af42119dd624e45cc848716f219742a2876f085e084435a8f9512722e6435a8de316f230e449b8b5912261b9c1a389950d560d0c4fb421192722de453b872d058e0842217c93916f22e6432e842f065e38ea217c93916f229dc217872d8d823092217c65d1159084649b8b59127e242c49c8b790cba284c4ed899f158a29dc52684c3188a084449c8b7916c2159416583630986267c5098887173e142c2f0842f0b061cb441a812f06260d4c1c58d14915b24dc5ac893f121624e45bc8a1313b6267c5628a77098631146a98b050b7216ec4188afa885f16c479b4211960a16e42dd88ac82b3033c092869112da1dac06785b1024a1a4432e82110e421c8c5818a150bf23bb42c3842f0ede0562108c0cf0ed616c409286910cba01341088cb714292c165588ab31326281c1a342118ede2c0c0acca151dd616c42a285e1168a2bfc49c893f04222e645bc890b160a189c6f187c70efa0b8c53b8a6d137e27dc0ac8a74968b0b0c03387d71d0627a2582c6b51709084649b8b59149629344f7821113292bfe6428f9e95e71f5c5e74a099a2e29024f4c339173525b6542853d152906b63728b18824b1d8409280cf157e2b1c34a865d0a8a2b4c3b588d90b6206b4784896c9377146c174496d959a19742908565195a2de44f448d9958e2b343738a1713460fb43ca8c63010906b654d80cf157e2b4c56686b5146e2b1c32e876f14f206b45278f77166d06b64d189df142e2b1c56681ad14ca0c7c476890712b627644dd8994835b1ad43028cc5120e2e645bc88d913920e6c65684070b0206b247bc31f0611237e4f686c115c238fa45bc76d14e922b66928afa914b20c469a489b8dfe0afc1d08c7b07bd0a361478b19051a0a5c10c480783ca1bcc71e45298946189225cc5870971130e5bc8b990d7e25b472f440d807a00ec32442118c0a24dc5ac893f121631143c981631c7a191401d8210824b) (q (ReplayFast.packedGroup 6 0xec72189bc9fcb1e5414d87989eeb0cc41c083dc96ff0ce45bf43b5876a0062790c66d04e53a9e35e83690ef9224e17482e5026a09c44494e7f8632079c44e4e3997921bc4264864a9c5f0e7c1884e2d8dca1e5a6ffc7b31c7137ee27d8dfe99f70b1c3488d0299f319f467c418981a6062407f401980323c82654c4ad096617fa643ca9f0af22b5a62bc44b0a62039607480e51f66010258dc94b05421c1458d4c098a5a05d47ca4be99686374c0748ea6976b11ec37486a896fb2df43a7475794061d9c50f4337866e1d5c56c8e15096616aa21dcb9708752eae11f835087830f045334ba787ee352259cc76d15652b7662b8a6693a3274456b495795462aac35a8aa692970a8460448758cf22cea0fcc1f91c5d1c9e3bd877f093604b473346c38aca1482328cf7500d110a62d0842888e329a456581e71c8511be0e88068887b07f459c43e78daa327a12ac435086e2b9211ac3e7087108965da8aab156e159c54e41d99a8e184c36141c18c2a231a07ecbab15ba0ea44ab40e180d21b7c67d405d80960ce480582c7190e288402e818101c20a0413a827f196e0892070c04b00860b1c19c8c87144207dc070818100d207640e08e2d0882105c23782351fd60f8c0b9814b01f908d63938ffe83830ce4062894a81c3019403384f703b210845e2865108dd020e1638a1c808b0ce47f2404381060ce4025810310ee031c0c080450086038429a843f1cfd010e041804b0672040c06386910672012c16384f1046e288423981a1087a010a022c04b1bf6020c43b818100960ce408180c701c20114041853281c3070412a80188163176c29740838d2203a404190050162110c02440b1a00a0aec51081c101ca10fc2968e7e8107020c19c804b01aa034407982350162038421f8470846b00840e08e0717d200642218ba081c302c42098e8300d20b0480440838672012c340900b01060124222847309ae2e9a041c6810672012c11a80e102e606040418875088203442398471095a3a0c6548068a01707ec15d8236a013401c11b83d9060e0832803c08b010e0aec11b808107b1401619c804b10ea11cc2388187095a3b1e7418ec700d1400e0b983b6929703840c0894aa0032e6470f81af0b522de43038cad187214a416e836b118e20040b285829fff19d431a4ffd89ae13843004e5b814604d457a414f829e149219bc0d7066e396c0834ffb89fe2ab2747c0e51d1e196a7fcc53101d2005a7fbca6f0f8e2912018ca790062293a5eac38b031a2f527fac43103ba19323cec79d1fe7090c3564fe19fc22a6a7f8c1d10c6d3fbe08b8f82977319dc5dc4fed8d761af44004feb83022f527f4c44315152f8636c8736803707dc5f04017802e006a7c0c7c31f0106960d282069fcf079c10f4fe5943a28840d0820c9fc7045c1ab425984ea09627f0ca8b08162afa7efca6d0a7629c27eecb1f039a01a27edc3db07c239cc74182831fb3051c1c44fd7956219945414fd59f762a1c7e9c66b157522ae45584388f7f1a043df4fd1955e1ecc56040fb87be03ec1ed4fcf9cd21d3a7e6c1fb009608ca7b1c67b01090cae195804b1ec53f2e4f78c4713d53f260408faf1aca196a7e3cac115b628e27e2cac117622b2273cc68b1cf13f0e0e6823090ef0ce443b4fc1959e181c5604f859f0a0d5a7dfc74306a53ef60e386369f77197c3328a84866b0cd47294fb9889a14ba142cac114a205f451c422585820f6411282849ee73dcc5384c9b8302326a7dbcacd157e1ad45694fb58cd619b45144ebf83f63afa3dfc1fb0cad1e7e12d879e8eaf385406a83370f7e0cdc56c804d0ead37f63868dfc9f67306400c4c8199021e527d8c4dd09c2194a150c2a1053a1952328c6510e6d3ebe7ca808112ae19527d1c6a91f5e1e5a00dc01b003239fa7cfca490592297a7cac6591432194a705ce0b150d3b467688d2d0d613e1e6898bc497b71e645ed877c9efb0a040ec4de99bd22a5a7bcc99f13b6284c57d4f77932e274c5058afa9ec70af40fc82369ec31ad45264f5f978a18d27a8c50f05cd3d360e6863698cf319c3cb441188221dfa79bc2d50fc13cb636b8cfa9c13018c0e88b1e86f70dec70482ef03a203440344f298c76013431b4f258d661cd278ec7d7057e1b2437f87349e2f1cec58dcb1b0e693c2616081cd14413c1621080688d1313ec34447ff8dde1ffa781c04b1ef1237e3d788de89871eb426148db8bc2236a726c37f1c993a1627f8e8488c71ebc23147ff8f5e1ffa67bcde319ed00fe3c7803e9cd7024c7354c45889614ba5cec65f188917d62fa8b9c900f198c4034ec980423b22756c60d1d5913d619184f499771f5c65d4e618cf63982018c2cb006136be1028dae9a4f1844693413f8dba04fa76ac2cb1ebd370e1928ed49b0717346424ca1840a370a5a3c7cd168d125e3e18ca0822b0e9c08a4227892e089a5fcc31f17f11e7624b879c87f30fe46c140598506016265cc2cb0af232e45b04a2186722882368c6d10c6d3bf637581eb1e213bee0508f829df31cf45c182889def0b9c778c5c110d53bbe1208c2e9db7073c7c34e078392381a766c6e71256256c3cb4ecb84f21cf275cc1c916393a1e39e82a10e253a063318e1e9cbb28ec4308a2481df198c0774e4f896e12bc39e4e3f92921e0271dcf7d158538b60d080429c33338c5294e0b9512) (ReplayFast.packedGroup 6 0x3d1a5f2c16d20a230447db831915ba2f94754c0eb1d5214ca5f2cf3902da41446088fb706322b7418986b31f360cf449381a117ca0efc1764be5867a3e6c49381a11d5603ac5f283bb05d92f965c18fa517ca1a52856cfd10f6642ae35a8ab2a1531ad43608a1315f62b1279cc16d20a23ce47b050a795321ad454a4f4b95121ad4542416d947205b45288f39863632ae6088fb682db28e40b68add063232ac7db416d862632ac7db816d0fae3e6c1df8c731e7105b60b68eaa9e2b0e9c1d480189d573aac7cd416d8f763d2c6558fb71a521acc07584f5067a2f9478381dd0b6213840b68f149e972a344bc8cab1f6e2e1c7a54f619ec22922852c7d71d060f741ed818b21470b1403450a18ba21ea20b6c67b09e21cca093c7010ce635a43e187bd1172403a00ec12702da0072093c0b502da049a82fc18520bd2f2676f8f550ba115265e486f10a912c3651f8c1114f229545fb83171619427e18b909d8592262284dc6f116a13466164831706d634645be50998cfa0b1c70787370fae238a84bc18d0fae2dfa7efcc111fbe29e284ac6c11001424e5f18c08a12306840e94d01888e3402847c56512fd394e3458e52a10706bc84188e4a11b063419383e0a1170eac19283da8d970b1c27d869119f61cf436586d50dba2bb46099089984a062c27090878ffa0f7c15680189c4b2edc36a8b5f1ad21e340e68ce899df173c0748cee95f7130c5ce8afa81fb19dc07e8e24a10b0b3c05e82e8a1071cfc3a1896ea0e705740b18f2a9b7b1f1c6de8ce097570b443f087dd101a3b5c5d55035888e40d2578caf10b32034c13586df1d3e3ef40644ed9811241cc64440418082046608c80b683b3149413580c88007000c0ec4e5b8052396a5dac747007d2e9e0108ba6868f1f241a34b098cce2c224eec60d176904863b38ed8823b04744ee41198232277206cc12113b9031606289dc819303244ee40c7818e277200fc01f01b1049e00f8126803b007409350818f8217fa83fc0d30b36108c2914c87990e2ae283ece0701960bba288c73f0ef61444312507b81aa2fe279fc0d51e7d31f62b58c7ca0f30b2430283150cc6364a403c66303ce213c43c890712b608644c488071c7239aa607c1e7062a198c607507782222bea83ac07700f21bd26e3c2c9036a371a5dfcbbf05c941ce2258c089b972ac46e58ab88653241419489f0a0e3112c3294a0d87222832837c5b5120939be23d8e6ea0db0b2c45f506b8b3a2d7a672cce5003136460f08d90a0d328b427f8a2aa0cf019c03185a7168d419677588c6a0c702240438712a0c3289c1658a22816f02dc4ee4dd79bae292282fc3af07bd03b653e82cb14a5010607680409ff73fec54f4dcd8722373245cc2ab053a1cd2113c4c50486217c45c807b0b7e089a82ec18d0fae0f8a6d7c33d01d62f2c6d74f2d8d0a3cb282dc4b7050234b45e286e2a0b3173424b5053857e0eb41f040e781ce28bc82987b30f6228e482bc75d1475414e0738cd90626414c51381ff20ab0eac6b1505399b20c4c5d643d38e6e0f4c3995051946a1ad451840e799b20c4c3a687d7031a039c8288d459a8a33a2828c18d1da6339400c84f301ce15945118a3920a20f741c583ab073e28ec5138b6112922d643cc85b11dbd414651c818d1da6339400c84f301ce15941ae80591ac60e2c1d583bb14763cbc746c6e51c81039e0c68ed30fa20064073818d1bca3a326a2c3831a893b4e15f8ed2a09306343e6833107020f8c72682c515da33a4824504f8b320882826c3592086156a825c8c1123141261c08220a08f04341a94eb980423ae2822c33105d91b1e48e86c68197032c4ee46e18dc23fc2771c4611dc517462e885d30031410e460888c97eb05d400c46ff8dfa1bfc00c4bd9862a2f62202c7dd080a2be25ecc2c9166e2f64580493b85a22fd4666470b8e1624ea820c1770031053e069814e98fb1ebc2da8c7ca07f050c03440cd819a277281ec6f307261e5a612c7d7184940ee3b583fb0d61359e3078d66a0730ebc1d6801888831104386c41508d5080600c820104a61c341575037889640d629785cb181314cc604852e9d3f392474f50338c6e18d40e8842500d140c606b859b0a4940be33a8fb19f623e52816c77b15ad40ae5618aaf0b6a2a8a814cde3132d409e3868018a04b0e8c00c4b578cfa2d5a67aceab19e9408e328901f896a12dc2904651865e317474186509c1b383437c8ab915aa14fc81144a78df2019c3668737094e407a706c7d71c19408e6e98a8ea03f1db480f86b09c1b0b1c80e867d0df2408c56a87350e761acc36486cb1a5a13ec5618ad7151e19ac812894f0fda14f43a78e0d153e0c4c62e50258efa0d745cd50238df219f432a875f1e0e1eac5cd86f90cfa383c6968059058e062c39d84f303f600645bf81770bf9408673983a307bd407e3ad8990a03b07f433e8990a0372a6c2b88aa8a0331c1480c4d339a6614da80cc70300310fce0f38c0a833b222446e894f06a60d442aa8781033a0fcc24d82651a191efe2ed85dd088e1efc00c50178f822dac2e680f30bf9315e5f18c570a5d40563808dd2a0271f042e687a89bf7012c6fd50118d0a38d2807c1a1040d403627f8bf08023385456c84b300212c266628b091cfd402e0d7800917da0b9409a8cdaa01303a45a150058bba176c00c4fff8072)))) (q (q (ReplayFast.packedGroup 6 0x17443d583e889b31eac3b983331f6e42b4359804d0f5a274426c84e308c600642e88ba489c73d5438484fb0d2a1cd226cc77306663edc3d689d1215a4164359877306663edc85687ad13a20b1c23187ab09230064246c3af1fd5121600c846389e61062117c663059206d4172887110d6242c5778c6b0f222c02026c773009a32aa03acfb90031013603a804d17ca14fc8048f4a83c7173c5d2404d809a42d20b0c60101bb06143eb871f09f2408203cc5d3216d01d680c86b3009a055c5f2853f1ba63d2a026c7731d522b7431f86b30cba19f433d905102da3d2c11780dd127224dc5bc8b5915de01d43b3804d13a21eb40b0848d0b6212445098abd00f2406400c84bb03c612143c98be50ede118a03cc49114261dcc7548add0cba19ec33e905102da3d2c11780dd126e2d6457780750ece27440b087ad0c7e054c3c9839100f112463b98ea915ba197433d867d20a205b47a5822f01ba24dc5ac8aef00ea1d9c4e881610f5a1fb486086b50922054c26c85c70dda1dbc71d44d98ee61d9c4e887ad0ede34641c882d106ce377a248c48d0b621dcc7548add0cba19ec33e905102da3d2c11780dd126e2d6457780750ece27440b087ad0d66013449c8b792182406400c84bb03c612142e38be5106201e2246c7731d522b7432e867b0cfa41440b68f4b045e037449b8b5900ea1d9c4e887ad136e01e63b78d1880eb01e43b9822f091a006403a89d10bba3a4203ac491045e123400c81530ee6255c32e867d20a205b433d8f4b01ba24dc5ac8939118a2e7c3a38ea915ba18fc86087ad1fca32d44db8d190972171c03780750dda267c55e86c10a7a20048538f0b1ec23e44164900b0ef2059460244b9809e15dc5be812d0ab2155c1f884c70d3612044ed8dd0892308bc246801902a61dcc4ab80790cba19f4828816d0cf63d2c06e893715de2d647548add218216c474889d10f5a16d42de8be50fae06140b085c70aee2df41ae83df0e6218020b0c7ad1b320e5c1688b191a321bbc0b0448d891a2f9433d8b6e891b1c0c25d877312ae01e432e867d20a205b433d8f4b045e037449b8b59127223147548add21821f5c85089d10f5a12347f287990732171c2bb8b7d025a156423b8e02891b13cc2d88c451c06124425585f880f3197433e90510ee605b433d8f4b045e037449b8b590d660e2c03c87690746274480c80190f5a1e642d8848d0d6a12e481587d709e63114701873909220f1c25585fe8973197433e90510ee605b433d8f4b045e037403c876913a21eb41d18019126e2d6480c838b0f3216c4359804d21561216279848509b212e2246c65d0cfa41443b9816d0cf63d2c11780dd126e2d6403c876913a20e8c80c80190f5a0e2c3cc81e315de3aa456e863f142605843c941e38ee63aa456e86b30b7e34744ab8be5089a12120b0c7ad1b320b247b08f0b170901e61c5865d0cfa41443b9816d0cf63d2c11780dd126e2bbc5ac8939110e3aa456e863f1a320b4424689db142601e466681e302c227443d68c2282c32af4360838b21821dcc3b383af12ae006425d8f7906ce411a06ec7730e9e2cfc85689d10ba23b1203ccabd0d82267c68c838b0ee62b74860815300320edc3b3895700f21d3c86190ac80f3044403c82d1127224dc44388c515de0d4c1ac8ccd05fe1de41b3819701ba05842ac855707e2350a246c77315ba3464168838b21821ad424689d10ece0ebc4ab80190976431449c893709c6221c4628aef02220bfc1a9835902c21de43518558a18b1dcc3a78fd1218717447acc4f31dbd138e35a8a0b132e274c35e82d1127224dc4438d8115de33340f181df09c634341b38352891b0b441c5878f0f5a2cac1db89370fda054c5ac8aef1bbe2e446cc836709c508be3b9867d02da19747548add0c7e4304143822f07160e841d689d10f5a2cac49b87ed16b22bbc5c88d1905a226242e3804f06ce377c3c9422f8ee6123411789d0891b1c1433d8f4b202642aa117c2bf01161dcc33e816d0cba3aa456e86b30f5a2cac49b8b5915de08bc68e8399213e2f943cc8f610fae27142d885bf09f231144ab8e83091a0f7c3b785f703163d62117c67b1e9608bc8554d1994ee1ad4539479393b6308a117c7730cfa05b432e8b2b12722e7c3d682871d522b7486086b3138a13e411785c71a323d8419890a4845f1acc4e284f90ee619f40b6865d165624dc5ac87ad0f1e3aa456e8b9121860e443c985bd12ae1dbc1178e3aa1871f5c595893716b21eb415f89b7196a1bb453b818d1605430635f86bb15793aa65e58ea915be328461d50bf860e196a7e9c5cb1e9f173c00c44638d6a1afc4ed8a13133e118c53b4b8d9f763f4a5b7c53f1e9510663e18f4e83eb194408a832516de07d407880e30032112420c8b8ca17b1cd45c18712a1772aec35a8ac4a1731dcc0b690ad1cd22df26f7c65d1bde39a2858c2c51c91055e3eb901902ae42c285ac6b30fae42d422690b121662e9285bc3af1d2142d6359852f21671f5c2e585cf2163406400c82bf0e69070616981c0a15714fc5f24f39895e0a22072c44b089a0392776d0190e6d2f968558aae8b8f138c55e86c11ef1138e35e86b51eed12163eb84f309c6171c6cb848517c912e63eb84b91b2e2f960348eed184905b60b690511e7230447db831915ba2f947cd50af8a7a429a7a3ce830776) (q (ReplayFast.packedGroup 6 0x1f1a4b8c26f1d4a37b242ec78110531d940b3461f884a3be228ac077022d012642e8b9f06c60b2c28a80b905ce01243d587ad0f66287c4148a0680932e7c1b182cb0a2a02e4029804f00da01bc028806b00923ddc17581af135e25c44438b790f8e1dfc61c81670c3e231c3b58a030a9a05945b0c85b1f0514561b18b79009214544ff85250aca1e045b081670f5a1d9450f4f618cfa383a024c51513fe2e7c5bc83630596012450187570f5a1f1c3bf86b30aca149405c82eb03523ca2024cb7906c637c40248a069be31ecc5a940498a2a27fc5cf8b7906c60b2c6f88f610172149429385651c92108c5b082c50f5a287c5b585cd08c6125c2978049216e2c4a7b0c2e706360c5c4f58b6713e537c635986d9178a1f1c724818b0f5a38842e68a1e90530c6c18b89eb13e61d3616383ab211914565bc8363059620a43c08b611822285c3d6875709fe231c28a8a0b1be2282c342853d13f514565cf874d0a2937c66088a1716f220a45b083630f021acc5cf863703521d3465f4829905221766088a16905315c45018579140e2e7c1b182cb1052144c6f8482990ba0b2c1b18571140615e45038b9f105202f46f8c2e7062e37c44f948298596231c5bc87570f5a1f1c036806b009e221c7b0882910b6045c0cd8ed49ec30b2c46389eb135e25c40288b9f06c621046f68cbf062e27cc7c887e10c2223947b04f918c12183c7b0ca0b01fa283a6f6c61f1bd921765bc85710eae1eb43e3874700da01ac0278887173e0d8c165831b007e0b9c6708f13017a144c08b88c7105621740cd449f8942127c3c04d278482349a7a5c57716f93bee15f87d7031a41741f080591d613ba619e89271ac532be657877a9d8b199c3388a8f12222b2a75bcc1114760c6c56a4ea994d20c6451d4e938ce6021272bc67d0109380e1b08f829bdf11b423a84470109377e7498b549ba30b5c45141fd83fa08c26cac0c90a4d23c678a88f08f271aec3c94d4384fe052c0344bdf8d7e2f7c1cd411999120462691c0d50a55346683c890698eb02e463a878098e71acc3c04c45830a4082252cffd0e25100620084a48f7f1efc5734be589fe24aa5efcae10ef52dbe069852296cf03ac14c8c850fea172c00c452b85e2074429582ee967703040048efa95bb107431d4a138ad63ba24cfc447168603a4817852e92af1d74528492983ba1c2a409c57710011ffe38485d08fbf15945f54789855a1e22386c18500311a363c0854b0d51135e3d7894f12ba34743ff44b98d1a2cea20ac5651c290cce8028deb1ff10cae21f870c8533173c50842378c920a64322417ba02e14920b6c32318e5059e3b98cab09722f945b78167009a135c0b6865f1c0a39a4163865d0ee6274425c8be506660cac56e817b008a2884021804b067214ec045808712523e7c11b90a7010228647d081dd1cae319c1c88d1906b609ec05a80c9020509ee21f841504f50cae0b6804d1cd2197417dc04b065505b63b9816713a212e45f282fb165614ec0b690a70d221cbc0258f61062e2b74195cc8518b20cac645816b00310bee0b3877313a2114425c8be50666135c0268eeb17be430449c893f126e2de44858b59081a01f44098abd14161af448289d9132a27c42dd82970fbe1fa441888b1113222d417d88c6902712e45f2877302ce274419984d700fa2de40268bdf0a76429c3978f611a4a42a468d8d1d1a3225f456e417b80863cea0b3c17b092e1f0c199804d0d661dcc4cf8def02ce1d3c0b682c70d22321402241678d6601343e1899f1bde05ec3b48d1909722f943b9876712ae15ac1998939127e2de4485877f16c20d747b08deb092e1f0c26b804d1dd61dcc81c80190f521b94323864503ba10c475b853715ba059c635881320a1267e0bd849709e23fe20bdc4b917ca1dcc3b389570ad61f0c199804d0d6616c44cf84e509aa40e480282bf0e121cd432e869102da42e43a7835d128205ec1ef499f8d663d5480247a78fae0b1c27147938d7a24144ca87df13e1171e7248bea89c713ec6ca44d98aee348a26bc04d2175131e2b28b7c89731f5c199804d0ee6063425c90a7098e0fa43c88db51dbe3d2c03382c50aca13cc5c684d909c62dfc4f48f1506ba3a0c56e84d716f9138e0268f4b171a1d1c19986b30ee605b434a8b7d0e6a42f41ae82ad07bd13663b984b9214e1f5c2638db507d201347a58b8d1dbe13cc2b28791058a0634199849700320ebc82f8b7f06ba05b45be44c7831a1f5c3a3804d0d66131c2e882bf075a2dfc27144c78d6601343eb818d098e16c425c90a70e8e0ccc3b989d109b205b465a86e50b8e180c2eecd971c91171e3eb84f909f613cc34a89790e6a0b1415f8069003205d40c444d98ee62744359804d0fae063426385b106660b1c5bf8fa513d20e2c78a81770f322b7400c895d1d621fb427c8b2b1d06135e18b8f60897306343eb804d0d66177425c84c78cba39a46f78b7f1c1e135c15687a70e2512e62ee85b1031a1f5c19986b30ee617144ab84d909f62f244e884b9129224dc3ac8b2b06ba0c4c5b3816c897313fc2b8833321821dcc5ac889f0f2a1e647f289b10aaa1b940ad84c719f6171c0b684b88bbb1f5c1f484d98a7a3d2a199c7730f560ccc7db87ad215a274426c82c5057e17442ee8f4b215e1e467248db48bbb1dcc1998fb70f5a274485684d9057e) (ReplayFast.packedGroup 6 0x2a6c7f08b270c5619747924cdb957e181c3028acd158e33e433e80e4965f0b2c608801706c62e7c17580b9026e1dcc59e8f0695cb063428a905c8fcb15342c146118ee63c1c16d87ad167a24d228ac4f317061cec67e8059165d04de5cf82cb06c60bac0148049110e2de43e3877f094604dc28a86190c221f943f38dc51056207c46386a106a20d5c0ad80a115ca045a59dcb790f8e304444382cb118e00fc3508ce08fcb2e7c165836305d62de43bf85190fc9206e16d831b01ce0c5c59d47e5973e0b2c1b182eb110e2de43e3826506ae02840848da702b60e2c28a877f026e1acc05c8cbf0ee60b6c3f2831b062e039c0608819104a045c2a28b5310362cee84b8a5c9037206c1128959858e22063eb908c90371a1c31b86350386107407180b68fcb2e7c165836305d6221c5bc87c704ca0d5c0508da70efe04dc65f801718222b541c880c11036220401f831c8c232e7c165836305d62de43bf81370f8e01244438513014a18441328da706ae056c2a68d4e8c2302942898137094600a466d4515973e0b2c1b182eb16f21dfc09b80290a2a144c05280c116f20d8c3bf87c70946005c02488870596206440f88250fce26a41328da715860d5c1ca854d022d145616588c716f21f1c0b38697173e0d8c175877f026e128c0148cbf002e3044024888705b6145455f89d31586371418d8f3b04ca369c073901d06ae2aec05086110c1e1f8c3f2882b103e217c4ac8ae58eb2030228acb7906c61dfc09b87c7094600a40248887059626a447287e7100a20ac40f885f16763e0c2b8851493ab17842c1451596f20e341b1877f0f8e221c1658513017a231c08b815b0a2925661c9839503363f8a28acce11e2614540cd482996f20d8c3bf85770f8e128c0248887059620a44ac49af9be633824acc971118d24f675f90a0924301245bc83630f8e1dfc2bb89211fd9230e46188c69243128c024888706c60b2c3868829118d217682985d08e1b185435e885c828f125c386401796f20d8c00b86b30f0215940a385cd092e2484386c7070e1a2cba490cb7906c6005c3598781028e17342b287c1202640e4279818d0bfd23ae2798fae802f005c0a388ad8e121fae2e887071ff1065638485d10e0e065400c45db93be268c5724017828e404c2e687c1092e0ebc2ed80168e971f043d4903908c613cc16283c71c9217fa353c07902ad176e23184f308370f1c30041958c6e1f040c287ea828f051c0ca8765156506563538b9f06c60b2c6088147156a176c517831b05ce02e459681ab1ac206543a58aaf0836264c4e7876711921eac02488c5110e2de46c088ad0f021aec42e8d0d118e0d4c76a84ff07161a8c54985590b6235a424b87a90a4e0ccc38388ea915b264c4e78049110e0b2c2ba8577100235a4414892b15611a9e0a385db145e2e7c6088ab506362cb40d58d610e962abc4c989cf0ece06544648773009223144438b7906c60b2c35986c9178a1e044ea81290aea36044008d0d10520d4c76a892b118e0e2c6b586a71d2216c42ae45db9822051c55a874b155e264c4e78767032a23243b987ab0092221c5cf8b7906c60b2c34382c70bb60e2c1d783ab075a33847898db312420444089831709762e0c59686b30d92064c3c089d51b022eaa2edc773032a0b1c3a58147155e1eac2ed86d706723f6a2edc2c70d0e383c5c187091fd6248220dc7ab06c61dcc16d8341035232fc18d831701ce36cc16381cd0756422c7ec8b7e828f30440ca87b3028e25620e9c6871c1d051e20d893d06262de41b18c110ece0654464856b0f021ecc3b987ab05b60d0435d86bd0bb634bc0e983e107b6051c13f838883a70c4c16d82c7058a28dc0e98315034222b22edcc110ece065446487ab09761c1c4d7838b0bb526be60889a313be01244438ce11e2608fc0869076883724f45bc836318221d9c0ca88c90ad61e04359874b0f662afc4d189df0f5601244438765159a1aec4d784bb1bda0e2c6708f13047e0434088841a9bdb1c1c2edc5db0f5126be31d86370d0e3c0451b8f55062a00645e58a64927b30440ca87b3127a25663b28acc927b2de41b18c110ece0654464856b0f022e7c596826f03521acc3a587b3157e268c4ef87ab0092231444386bb127a13fc28285071536256451b81ab1a1a1f7476a86a30ab208fc2db85b315c5256634382c70c7a2e0c39e842508460a22187c3270756125c3d48707061d24f65cf8b2d03520d8c1658b7918221d9c0ca88c90ad61e04359874b0f662afc6b4892b158d232655487b3154106563a5876718222e7c5bc83630ee60b2c3e3877f0d6615941128959193a1f0c0ca893d0ece0b6c18d831701ce296c34382c70756383c5c18feb0e1223220cac76718222de41b1877f193a1dcc1128b53032a0c4c18b905514b906561b18b7916a6264c4e7877f0aee142c3e384a30092221c5cf82cb165a0b9c13788051002217c40e8829118e065459d885d910e36043508ea4905315340b281931da91d2e3b3861916f230443a58aa915421ecc4d7474b8c322de41b1874b0ad621723a5cc111bda1d9c5cf8b7917320d8c55a88290f023e440db8cbf0e9616a43b289d49f232de41b188290f0215d42bb8993139e1d9c0248913059620043b289d50c0e231c2a5816504821ab2414c61910513a9668683569bdb18645bc89af9052))) (q (ReplayFast.packedGroup 6 0x2e7c16582e701721f5c16383d686f3005c0028363026e06a46088b9f05960b9c1bc80a101721f5c163810b009206dc0d7822b07af063419c909715ca08c4040817302010de61b182cb110e0d4c183c38b212d08ae10789e700562e6432e8e570d0e1a4433e8aad15862a3c56583d71ace30f457a412f8f4e01646f2410b802e30444438b9f06c61dcc165810b0f563c1c163812f05ce04ac5ea8352825f005c0028c1102160b1c3b98f070f562b5444382db062624d44ac838b1e2a3c4c572810d1cae2ab2085c017000a304456a8887173e2de41b182cb05b61dfc418812f106a2ae41a989350716256201acb7906c61dfc09b888719c23c4c0c9854d135d001609b802b0352005c6088049110e2de446783630ee60b2c16d8341000a0c743d58f07031a0de451b82c706722dfc82e838b1dc23384789819304c2144c01a8abf03721a1c41e884315ca08c4510808102ee042c402849f045602b40898aa9060e2a6c2bf851c860f16146da422b831a2dfc16383390d0e08c4572808102a620944ef87db19f2045a085c9df0252042c0868bc50fb62aa431e83e5084e16142164035910e30440c68a3716fe0e2c7898b7906c61dcc30c822b006a04bc086878115521dac7db422b910e0e2c7898c11059602b408988c71552181c3b58acc806b04dc4438c11031a28dc5bf838b19c209840c98f13002e277c0248b7906c60b2c1a087e50456054c0bb8307006a1e02183c6bf171108ae0c68a3716fe0aa419c82c701020edc572830704560412289c137110e30440c68a3716fe0e2c670826103263c4c00b81a9068202e409580a10a262afc3f282a91d120c1c80147e5982228dc19c813703520b1c4ef804916f22e641b182cb143a08c45ab8a8b0cba336c5638aa907ae04445938c3d17121e02289c0b9031a2dfc19c82c70d0e2cbc572808104610de6107836316f223140248c11026e06a40158005063a1eac3b980171e0e06d40d88b9f05960de418982e70172221c1938a6519e604ac1c88ce10a2625e411d80a1157e06ac0c680ff0fca2b3436487fb0a161dac554901b0f02371424d849309fe15542d880e90dfe40ec29747fb8d92277c0608f2910322aa467c87da8fcb02e40d581b113be2de43f287810aca230c3fd47e593be1aec3508d4f13fa231a289cabf031a13ec1f4868518e637942b287810d661cf415f8f4e86f3304400b8137000a1dcc18e8f07036a2afc0c687ab173e2de41b182cb06f2299418a82e70172040428984fb07d21a146398de51df62fd2289c20f12f2041a1bccc11002e04dc0028773063a3c1c10781b5157e06343d58b7906c63b4c5c3897907d21a146398f4e863b304400289df026e00ac024888716f20d8c3e3877f04de128c1bc831d19c2064c289820f036a3714350813700562de43e383630efe128c1378049185a005c608877305960b6c49088c71ede367c4ea451396f21f1c1b1877f094604dc137802b0092200460889df059625c441489af118d0c7609b802b16f21f1c1b1877f094609bc024800506f21f9c441881f18222e7c1658391007e25c418e82e7118e144c57f43799822221c5cf83630ee60b2c16d8341025215f40978835156a0d4c18987d7031a0e2c1bc4005910e2e7c5bc836305961eb43bf80050afa04bc41a835306260e2c6b1881a800b2de43d687c706c61dfc251813704de00ac024888705961f9c40088051056210442f87e50016083c4b888c7000a204c4d7800903260d441ab8395022d26be09b8b790f8e09bc1b1877f09460124015880510be200442087e71056221c16581b918723e0c056811700ee056c4d74005800a01c400389cf037237c461c8fee8fcb04dc0158b790f5a1f1c1b1877f094609bc02487e7105630b444382cb05b617843eb818d0fca25c459d88c701ce2dfc1c58ce11e26064c056854d0b06045c0388d9e83fb0c940fe4da78d923ca26a7ca9b036a2afc4ef802b0352008c67c8d59155133e66b38d81158e36b45664b8980561f9c400897110561f844638505022d2cee1658049026e00ac5bc83630efe1f1c2518971118e09bc2f08b9f05ce144c2c188131712271a3f2c13716f21eb43e3826f06c61dfc251802b0092221c5cf82cb18c62ed418d8f1305ce20d46e28b3b0a261f92409c13716f21f1c13783630efe128c01580491052204a66dce931cae3e9c55f4b278aea15dc60889df026e0124165854d02262c9c51b86870cfa2afc56381b71f552c9e4ef802b036a008c55f86731ace2b1a308c739058e28da09bc01718220b2c1b18b9f197e0bac05c81370c221dcc7838b27146e0c5459e8a6498e713cc1f4869309c215946398732964f1dcc00b8c11026e3c1c0c68b2705960d8c5cf8cbf05d602e430889df0f560c4c024888716f20b1c3438b7f15ca0e2c6708f1302560284597801901020ab478e8fc30e6a2b34359823d04821e044618e951535230e014857f0a26230c4004b2f831a336c5bf4b27802e30441658363173e32fc17580b9026e184456a87731e0e1eac1898049110e2e6416d8341165e299467983150256028451b82c7031a0f8475d8b2719b705cc7444b27831a0b1c1f0905d0172006404082ad164e336c7444b27943a2a2c55f80b900522c9c28580c1103a33e432e8627187a425267cc2310e6a3df402c80211b0a148a593ca8b157e) (q (ReplayFast.packedGroup 6 0x14c02489f517ae27cc0f389ef05920c543e98093011e27ec334821f109a2ca4577830101b614cc3a884310d062ebc7bb41938ee6083c25c89fb12f21f5412740e183420cf2024c37914360144029806b00da01bc02780e11eee31e450b866d009206a40c981d713de0c6c2898c4683af0de450d80e118f2285c02481a903ae4124503875d0f62287a0ebc05100a601ac036806f009e3ddc336822b063227cc0eb8bf886f30144029806b00da01bc02780e11eee31e450b866d009206a40c98f790126023c3278e1f13de240c42a8dc104360c641bc40e181c231e450b40e18c1e03844fd853d13fe1e1433c8659143d19e63d587b10f5a281c50d85990daa3aca32cc6730a7e281c32bc5cd18ad183e07089fb0ce201240d4822b0ce60124189831b063227bc4f981d103922f2c767901918361b5c32983d30c6a0bbc1fb80c681c3083c02484470cea279432c90190e0a403c078853280930144037805300da013c03581931ef203844f78c79142e183c50d864f0092282a327c31b036a19b47908ba91b81012663c8a170ce635a431c80490ce227ec21189ff0a76281c24fccef093d02764a5809c809331e450b80e113de0c6c3078a1b0ce6024c0478049127e2cac50f87010ed219544fb81dd0006213c10f40498d6631e450b80e113de0c6c3078a1b0126023c3f7821f03ba18f44fd842313fe314c50f87ad165624e402489f7195e15c43b78a028c7b14f429f89ff0046281a307c0e113de31e450b831b00a201bc029806d009e01ac0c98c4f1eee06d43368dc10a27213c3b1805100de014c036804f00d63de43038b990c520ffc5cf89f7059625bc1748c7f13fd13463e48a1a81c3038443a8a1681c3038418c89f3092b0fe45038b3d03af0fe4503819b09ea27ea070c05100de014c036804f00d6064c7bc8093011e278424a819b13f6075c50d80e11eee19b43038145127224fc3f7821f03ba066c4fd80d5067a27fc4f9853b140e340450184ff118e0b4442989f681c319d406886e101c1075e4f0819b13f612540c980d513fe14ec5038d0119de280c2b881d7093f406449841d780a201bc029806d009e01ac0eb8f76833714f40cd4495892a286c3d687b3143e281c03ac0790b9a125c03a449587024112244c75d143d075e0b3866d195d064e107819303ae21d450b83fb142e40d44fd89790a7a27fc198818d19050fee1fc8a06845708ac3a741d783ae0fec6d68a0a885b0c6c3d6814487f727bc3af8a1b07f60774216884f00921db44fb442d836a024c047821704360c6c3378a17006627ea1fdc1931321075e0c9820f12660fec0eb81db0342019c14086f92076195a19bc6c9066e12521fdc20f1266064c24a81930c660cde37c876b0d6212a41fd8c0684572d346e041938456064c19b8a07063627bc1fcc53b0e5e27fa0c9c22b041e19e450b8319063627cc4f78e4d179619ec19e8d2d12f2064c46b422b84560cde33c8a16849f281c29c833713fd08ae339865d041e024c047824f127e1fbc7e5821f04560de60ee833d13e5093e028805300d601b4037804f0ce63ddc0a287650ebe287c3d68a1a845719cc32e820f1f9637040d4822b0cba0bcc1ae876d0eca27dc3b5875f143e0b445018a1b07221eb45958df916f908ae32e8093011e087c0ee8673041e3f2c38580d513fe14f429d89fb140e111c67790270cb5066e06a89fe8327193c1018205018e006424486b10eda1d6c12b80671e1d04de56b8f191f890486001831b1249045e0c285f70dfe3cba085c33120b900d654f8c1115aa048429d853d15720cb45474023978a1b647c4400386c61dcc16582db16f22e7c44380491822005c09b81a90056001456a89e7006a28ec75b8f6f18c606ac1738ac30172000c0948835107204ac05d8bc50f022a7c1a98ed51d8a06346fa82931ab22a3c4bc8d69155a03fc46b8acb01b629a46b3847103ce0e3c3f0887d04aa216c485819b0c91000e5cf83630596005c00280351d6e0b9c05c8c1115aa28ec6318ac3026e06ac6d182db0ee63dbc4f3802b035201244628b790006008c4008165118e042c3c085650ae2149454f410b8e1a3712011c5450fae3adc17380b90aea1e0435986bb09362b440118a9f1ff615542d8853d07d22a3a011cdf512f218ec20e818d01fe14945aa80e91d2a166c12786ff058a3b4479784d107f1000e5cf83630596005c00280351d6e0b9c05c8c1115aa28ec6318ac305b61dcc7b7813703522de4556800302161e042bf802282171aec6d38ad08007005c0028b9f18222b5401a8a3b155a0d8c1658eb705ce02e409b8da305b61dcc7b789e700922de408587810006008e6ac8a9e800700ac402891b185a06ac6cf80bd118e000c011410b826e00ac5cf80171822001456a80351476368c02487e71056201442f8c2d18c62b0c5568e9305b61dcc7b785e106c60b2c75b82e70356279c44385831b3e02f446380231186183c5688f8315961b2408b815302ad00d6115810b041e005c608800515aa04dc0158049110e2de41b1877305962ae47838df10f8e1dfc13784a30fce25c441588c7006a26bc00481931f0908ae00b8005058e042c6088ad5026e012444382cb05b61f5c1bc8313126a256478a838b15ca33847898e5703260984556811304550f5e2cd8b1e86f3005c002837915861a1c1b181370352) (ReplayFast.packedGroup 6 0x197c5d7890b127e05ec6058b2b0f62278c4e784fb031a0c9c6a28692890f0c6430b417b82f626e43e989df0fae273c29d872f138d0dfe29f89c2867f14fc4e7431d865e193c34381cf06fe2c7a0bdc17b0f86279a0bdc7d313be05ec1898317063626f44da8bad137e1f344f18003120e1f5c4e7831d0cba199417d89c2863b1f4c4ef803b007a14ec5d789c70a7e274c4e1822b8d1638d20bdc7ab007600f43eb87cd139e278c1158939127e0c74485817b137d08ae01e803b0fa6277c3d58c0b13a61d3c29d853f0cba271c71a89c282f72e543b689da811f3ffc4dc406f85a63cda036c67b129501ae5368a7b0eb229ba029c6911c1d014678b84d30e75013e31c83f7163900ce01989eb009e285c19f804f142e00cc5e089ea809f0144029806b00da01bc02784871eee023c33589fb0cbe283c223865d2125023e31e84b913ee183c50f849513e60b443d5822b03ba023c01989eb0eba286c3d98a070d0627ec29e89ff16d6036c0bd83010b2e21e4328801713dd183e31e87ab0456125401989eb0f621eb43078a07143627ec29e89ff0b32425c6da82a902ee34e225cc7690972287a31ec05100a601ac036806f009e121c7bb808f0e9e24e449b8b9916f22bbc31e8f790c0e19643b787631406286c0b38cad0c4a386c2b283ff0a4227fa33cc7d707be1cec0c287c88cb30144029806b00da01bc02784871eee3de45bc822b03ba12544f9808f13ee0b4444e8301143e1d5c06d8b6b0eba281c6ff8a1a8c7b023c3a7893715de08ac0ee849513e61db43b289f7113a287a243c487006627ac343822b092a1f5c32c8a1f0c7a383c45c8701041a06840ca463d806627ac24387d70cb2287c341863c8cb3121c32c89ff006627ac34387d7058e2edc33c86cb0db22f14724818b1bca18f631e89fa8da31c5c30146cb8fae00cc4f582c70456077424a89f3011e383c5c1873d0dca286406e89f705a20e4463346898daa2d7c8274659890e00cc4f586870456125429e89fb0d12111c1638cfb05560112243ca07006627ac343853b13fe14fc71a89fa845719644fd84870ea2286c365822b140e1eb450f876913ee12544f9803313d62dac06d817b0b2e19444f7801710f21b440d347518d9608ac3a88a068fcb13e45fe479189e633f42fc47518f5600cc4f582c7031a27a43868b5e8dc33f0c3c846cb8dc219644fd853d13fe1b2c50387510fab17345b58d9b092e03a43e4c4f300311d4601989eb0672063424a89f3011e287c163905d0e1a2d7c7398e83143627dc4f78bf70006205a386c59713411b863658a070da30e2c019909713d51b2e32c853f13f51a0e34884fb19a6174467d87a7058e1c1c00c818520be01642ff46598066020c4f5464f839e0bb2307c7ab006627ac3d887ad140e286c289c7a70d961b6c5af44d181b6069a041c339010512e63d684b8897f3a540698e9e89731d8c50d422b8f661ec411544b789e6172c76f4495806627ac244c0eb1caa14cc64283fb89ba3c52047c08f140e0fec4f7831713e600cc4f5853f09121a444fd4489806627ac29f82fb13f50fee04783fa86f3159425b8c8f1c81066e27c87d720a60ebc2e880190bfe12dc20c41938e0633d20a4c7d7058e24e449b8b7916b21e5c1c58bd1214a0f6c0c2835d0dfe1df40b380938d0e2eda047c313006627ac04789fb0a7a27fc5b389f3062e27bc0cd8e152062165c763408f806627ac04789f3062e010c4f7408f806627ac0258b86809335146f240338066285c024831913e60c6c24a89ee809301ac036805100de013c029804913ea024c0478033142e199c0c9814914362cac49f87ef043e079c4f981dd0f5a0c9c19e8bad13de04844fb414983260144037805300da013c035814913de1d7c7bc8033142e01244fa876313ee2c244f986e70cce0c7c0eb81a91b8221345ac8b2913b20774184838b097e1e6a0ebc3811e1905260c9806b00da0144037804f00a601244fa8033142e199c10782db06f224fc3f78dc11f96075c0d489f302921eac3e5800b115105260c98033142e083c0a48a0711b622a20a4c6d503261e3c02480eb091218ec642814915bd122636a84fb0d0a2f9c6b886d11d0d0de60198a1705b6064c035806d00a201bc0278053009227d4333820f0e9e1ec4503875f0ec63de44fb8b0913e60de46e08fcb03521b5431b868507f325e45c34379832601ac036805100de013c029804913ea00cc50b8667109a2ca46bf4193832608ae2448a1a832700cc50b837913de287c035806d00a201bc0278053009227d4333822b064e27cc0eb884f002e064a115c033142e08ac3d98a07031a1eac50f820f20a617441f48edf12f213cc761810486f30cc40198a17041e287c11587ab0f66281c0c690530ba20fa44fd89790336041a127c31f049e0c3a115c033142e287c035806d00a201bc0278053009227d4333822b0e9e0c4c18d831913de27cc3e183f9061e281c127c5d1031a3b4a115ca1f0066285c11589ef049e0c643dd89f2849f08ac4f7893f0fde287c035806d00a201bc0278053009227d40198a170cce024c047821f03ba079c47d89f28457287c035806d00a201bc0278053009227d40198a170cce04840c9c76913ed00ce26881930065075e035806d00a201bc0278053009227d4049808f062a3f9a019c03300d601b4028806f009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e459587b3093d188e4e181ad13be144c4f1831b0c4618f659f853f093f279c24f89ce8c4706b44ef831b138619c401e851313c6080c0bd89d7007600dc49c893f126e000c3f78aef137e087c6288fff05621e145e2839f064e39cc0c383d8897306b44ef851313c605ec4eb84870e9d117e0d689df0636117c4da4487927224dc0018aef137e31947ff445f835a277c18b8b67137900f64e181ad13be144c4f18757139e00f43d6849f13cd00f64e18757139e078c4e18757139e117c01e801888bf05ec4eb81c38b963ee201ec17b13ae270c0e18757139e055c33e89b52032127c4f382030fae06b44ef89d30cd600dc01e89c509ca13e424385ef0a420ffc6b2845f1a9a22cc25c4487840606b44ef89d30cd6144c4f1803b006e00f429784871aca05142908939127e15945bc87ef11661dec10e862308bd127e0bd807513ad125624b80188387270c0d689df067e05ec4eb8673092a080c31a841d1ad21e144e1815700f2279c24f80690386033474a41c38352070c0e489b51372144c4f181ad13be00ec01b8671063608745a68b3e893f1f5c162827f0ffa36d224ac17b13ae080c6b484950f5619643a8827f1c911256101817b13ae19cc31a851f093e15946b481a90f0a144c4f1863d137e179424a89b88c7b080c0bd89d70f0a270c73987510fae18f224fc203035a277c189852b13720c6c24f89b48eaf06b429f89de8ea315940bd89d7040635a40d486730f0a144c4f181ad13be19640ab8e4900f206141628e0913ce0f8c81089b90f5a0c4c2f289be8cb3270c31ec1ad067e277a289c20302f6275c289863d0cb224443e687850ce62d7c369cef90f1a0b1467546598daa144a327c20302f638ac4eb463d8a26080c3e78599166a144c101817b13ae1e145af4513840618f44e785990f9e144c327878d16be19644da817b0fca275a289c659136a18f44e787cf13a606b44ef866b0a26270a327c6b30c7a273c10185990ec626fc32789b9059619644da875f13b6274c0bd89d70da61b6644889bc8da706b44ef8203007600e418b830110f22e644bf89c08cb3274c0d689df0cda080c3b189bf0ebe276c303864f13720c6c16581b50cb231dc427464f8c7a41244e7463d840606b44ef863d0c9626d418d8319137241ec4de463d8c9e26e431e8fff10fa1fbc32c86cb936a192e0d689df02f6192c4eb465993a606b44ef866d18a1193e1c08eff0405192e29f840d138518f60d689df02f6275c29f8d8713850dfe163867d1c49080e4e381ad13be080c1bf449f82f6275c33e81ad13be03f44de8317066a26e2101c17b13ae080c20689b48407271c0d689df02f6275c10186710cda270c4e9853b093e273a30bc2c519d1139e79684959c123b3a101c1ad13be05ec4eb849506320c6c4de89b901d63aac19e808b089a080c6998d87142912560bd89d7138e06b44ef84950a7a1d3c4e1853b0f56111c33d89cf031a13ec69083e919de40dc6f2902f089d125601d8037127224fc3f7821d0352139c4de8495137231440bd89d712fa26fc0018c4f13c5125627389bd006e00ec49f87ef043a06a449c8b7902f6275c18f81d713c612546d789ca892b12544f381ad13be1eb44e3875906ba0bb2273c037007624fc3f7821f056224dc577849513ce271c0d689df0072324c7218303137e26e41c583710a76273c19884e6892b06b44ef89c702f6275c29e901513851036340844721250dfe29e89c2853b174474841ad82f631e44eb417b9822277c0bd803b007a06b44f3876513b6183414e830f137a0dfc4da8339058e103443e890b0c9a1924372865d0cca197c707873b0962270c4e986d509e240e47ed440d937a00ec01c830105a21da44df437f80e600ec01b80710072199c206890f10aa21fc10f821d04ce0ad4431889706060c04168839c861f0c9c82a429d853a26d418c831b137a1eec4dc429d82f61d944ed860d0ece272c31f829d137a0c5c4dc876900861d7418e89bf1386278c4e981671f760b44590840d138e241c56c8b9907fe272214ec0eb061e1fd480241ad853a26f40d689cf092a0c5c18c89b9136a010c1bf44958f6200ec01e8c0b13a614ec29f89c72022270a0d6c29d137a05ec01d8039007a125430b865d0cca199c32f89c3136a274c31e8307060621f443d890b12ba2e544ed86c90ebe1ccc0d689e28c7b26f418983171ca626e230bc17b007600e431e887d127e324c4df861706260c5c18c89b9136a0dc45f74617807200ec64989bf1656185a31ec17b007600dc01e87ef12162e545d7864b13b6274c37286c90e721ccc1588687136a0c6410f4495853a26f40bd803b006e00f427284f909f6270c33284b90fde22cc485849508be2e545d7853d07fe276c4e989c70d922b64724863b13721b4c0d48317043a26d225cc9bd007600e443e893f192626fc25c87ad0c2f1d8c4f144b98e9e0c5c18c818d1ce626e45e789b4892b199401b803d1166117c29e83ff0a42271a14ec03b092a12e414e89cf0f6214ec4e38c8515be108c2d8843f15b236544dc8e79001638d44df865d0eda32cc4ed429d897203ac0bd8be7053a00640c1860f8b9e2db214ec4b901d62f9c0bd829c892b274c24a84b9938614fc4e78c850532172c25c4495892a0c4c56f84431e2a358a25cc17b00320a7678a8c3b053a423224ac03d0076) (q (ReplayFast.packedGroup 6 0x840e481a30342007472581ad010a10c4221817b0e8e3c1c07c85df074605c41ad40859cd216c43a3817b1e0e1d3c49b8b59010a14ca07ac4f708d502163a38f0701e603d40428ba0835b111c2998f650cb603a43d085de82f72eec80241518e7e30dc834412f830203a4080401d834607240d680b500ca00d404e8039007a010c3a38f070a622e94297801d0862111c22180f900320e841ad40b5806a04bc0bd81c504ce02d40c085df0406322a05ac1c50a66099c0e28035025e05ec04e872f0b4a010c19880e90bbe322c26a84e101ea11ac17a827500d2082c0a88e07082e02d213ac33105ea09e474542678a5e071601a812f02f6027401c803d00860cc42188447087e110c13a8267030e01a429880f316aa071417a42678e8e3c1c19882671c0e03e429880e900320e8415f83d884eb0cc42ef852d030205dc08083d901a2428a0bdc331035a40141d68275030e01a415b817a84eb40141d683311d45082e72381d4835b14bc5d28274825f06b40c3818100d204bc105852f04eb110c24a420b830e01a41989005056e0eb40bdc7c307b504be04e87471e0e060401a8039007a010c198867b0d0a0b1410583db02f6177c00c812f0742093621880f882f7110c097817b05023e92105c2c50d0a19ec01e872f0cba02743a38f070e9e24dc5ac893f121624e401a8181030e00e402183310e420f2c38d820b025e16c42ef84db02f609d43588eeb05e2093446542f185a226dc7fd88c682f705ec17a424d86b60074299420b8e361a1433d8431088603e400c824d0492082c15741ad866206b421f844308ca099c082810701d2034400c8069056e07141ec83e30e423d220d6c09d06621d1c0d687ab1e0e14bc8299004835b1974397803d0e9e24dc5ac852f066216c40429005075a2662042c99907161e6477a40358e8e3d8c1988035035a3a0c04e87470ece3c1c04283031e3e00643b7872f007200f40218be9057e0f641c5833f0ed638242998e6905e2036c3a782d318650cfe2fd8068860703a45b442f18e8e3c1c734874f126e2bbc5ac893f121624e45bc88cb006e2744643902c810b1d9c01c803d00860cc43a38431088e10fc04282671c0e1dbc07c41ad806a02743a387671e0e06b2133c0c7043f2d5408041ad8ede2fa427b87471ec61d9c01c803d00860cc40d68101043e11ac218843f1bbe03e210fc4f70e8e3d8c3b3803d00860cc41ff84b508421dac7348eeb05de1d3c17883d3127224dc0d486e517322d643148e3a835b13dc3a38f630ece3cb407c843108e603d429940f98066001c734874f127224fc49b890b16b22bbc4d980f905a22ba44db8391006e262426680091b7503e653a8a7307e6289a01bc033000e221c1688ae9136e0e444308d99131213346dd807b0152029c42f88c719e60d641318c70806b02743a387671e0e00e401e80430662061c0c08f630ede06b42188447087e110c00c82bf006a03e40638e071cd21d3c49f893712162d644d9821f09ee37bc25a876b0e6e00dc465421f9d0601a40e282ec806b0cc479e81810886006415f84470e8e3d8c3b781870e5e00f4021833109ee00d42d8853101ee37bc2548f5a806b0bbc3b383d50e7a12c45e286e51cd232d401a41ad9ec606b427b8473040703dc29941ad86623a0c177817b81e614ca097c53501e60bba04ec76107021cbc198875d0f9a419c1778ecf0db613dc3c684b3013a3dd47588cf11a7102760c080f901e611b429884430bbd023e06382ee80e728e43d98a2e80e30d441ac812d1a0d00e6038803900e6159470a83c080e700e4533803d066201cc04e8b7d06ba023a04ec043144a1974336809c811f3bfc07e407394ce023c6d9403987023bfc52c853b0072297201ec72f007a0c6403940fd8ea6297204ec4e714bd023e0c687ab0f5a29a442e83e880e72964038853b14b901c6198803b831a00ec6f2403d80861cbc515853b145e063401e8de480931f142e685fc807b010c3978a2b0a7628bc198803b89f63b7c77d8fd28073063419887cf009100de3728ae8800f00dc1018007139e117c39789b8800f080c01b8007035a277c0bd89d70e5e192c6c38cd8806f001c101817b13ae00dc49b8aef0e5e361c0474037806e26d401c89cf000e05ec4eb82c70fae13ec67d9019030a04bc3fe860080731b2c01bc037000e06b44ef866d0c9e274a01bc007035a277c28989e302f6275c595874f13ce1eac3d989cf0cf613ec38080790139001e0d689df0a26278c10189c3007a03f44dc9023136a001c31e81ad13be00f410180fd1372408c4da851306260c644de80d51e7e05b462e905b1d0612d42914007835a277c4e1803d040603f44dc9023136a19c428989e312722e640038313063226f479f8c5d03522f1469689d31c3e276a003c033126e2bbc49f87ef12722de45cc81ad13be270c01e820301fa26e481189b50ce21acc28989e300e600ec01b800700e200e44b5821d043e06a413382b510c6219444b883f03760cfc4de830306021d041688c3d073a2be43d6877b02721df219fc20301fa3cfc4dc40fd8a26278c0bd89d70c4626d425c8487040605ec4eb81ad13be270c25c849f0cd6274c3c28623136a0b1c28989e3067203f47ff8879000626fc739905d067d12e631189b502f6275c0d689df062e1b6224fc623136a06b44ef851313c6) (ReplayFast.packedGroup 6 0xc0c0d684050aaa17a4419409b811e1d743b28acd00e60ee41ae876715a6327455a87a3074a0eac01e8a791a5e0e2c55487ab0136268c0e88a9a8137348c058814f0712134c5e28d96811f1d945668d2f0c1a377470e8ac680e71d94566875d15a61e8c1d28a79075634bc3d58ab500e62b1c04d8a8b00a228dc0478abf0cde14e454d8eff146e293c3dd8898811f387469740738eba2b4c4eb87770eca3edc1c58d2f09760e9453c83ab14ca00f40398767193a2b343d18aa90f562ad44d1808f149e000c48381d11536327c54580b10862134c718861083a313fc19f408f8eba1d944eb8fb70f4a1e8c697833105da07440e48ecf011e11241fe49d7875629943b3875d15a632743b28acd0f4a2ad455483a514f200f469784bb0716179c77f8a9b0a723fa429740738c7e1d9c3ae8ad3193a1d945668aa90d66179c4eb83311dfe0bbc1768a9b017203440d488bf11462f143f888f900e614740218fe093af1d9c5548c9d0bce13fc77f8a9a93ab154c35645e79346293c1b18781129e252445e88850a0a141c1a98ce1022209043a3433f917a13fc2f3833e93a72f9454d49cf96620592024c18d0091272e0c6832306e20e7c3eb83dc938f1f0415f8719214110660c683ad075e006427985d1194d0eee1d683af00320eec02c84188b8f0b14810454185921502242c4fb1eaa17442e38601058a061424246df92ea1b7a2b7c4790ade15524e1c3391a0926fe18f84f909e63c5485249bd89f6379409fc13f19d126e60c685990e1a2d1c73e8524936b24dc5778b59127222740ef80368e530f6439483dc90e71f5c34382c71f0e383a04cc57b0d76026204fc09f05fd12de25b80188c3b0ba4435887311461fc430e851c8817102c33789c087830f0440f48939126009a010c021085526be2da8b59113e1e647f2807d0aae056c38d499992660d6a4b8c76d02cd25be3b687e692db0d9c1f9496b896a18a24acc6051a3231aa186c4dd061a05dc04049259c92148a490c76d14f51e4e164879316010a8e5e28c9e834b0a8c0d2491b8342082242cc859056d244605e80bf0bb523ee3678ff091e7099c3ee4051858e19f40288652820703245aa810291a72b9c22385d91f61232e2d18aec91870c6c0da88d3028922ce34884f708e922a63728bb0913325145ae8272912f3cbc27984f9188a0062217c7af085d1c86331896f0e41224e3fc8274910739143cb487d95d2217243ac76d154d217613a884703d9060e0c18c8901fd1b4e1f386d2866f19cc19b422196be0882429cb5f1dcd21367938dcc8da71b543e687850ce62d7c34486d2908708fc11e8726907f090417848358112021c2158021041920a60bb8c26902709041ab480d848212e2404c44b1a8109e60318be104f22c7a295c81d03a911be06a83230a550ed62378f0e87670ecc1da480796b62ba2402cbe3203231bc00c480394821f1c53541b183620da4676480184da1fee09c83d48feb2b34526831714c51fa67348cae8fcf059c3bd47e595aa2b0c76e8aca8fc700f445147e18ef620c43eec6bd0d7606b23edcddb0e4d1f4e2ae855902ca15b40ea47bb99b228dc6ae8a648f4307244294793a0f221e23abcd11152d192e46e894f12ba155c2aa89b70c95176e17881ac80df099c0d64007800e01ba019c0330bb51d4e0198dc48ea300cc3c94015800e00cc00a44d7800e00cc26b4747800e00cc5d547278066001c7374721800e201a38dc0070066226236cc033000e2bea113c0070066089a202c033000e1012365c03320150956003803304a9067600380330339196600380331cb5193e00380331985192e01987268c7b00cc00390008c4700cc44945fb80663fb22d2c0331b1d160e0038c1c86db00cc1b6452d800e39aa289c033000e372226dc033000e308a266c033000e3b5a25cc0070066343225ac0071a8d12ae003803311e509a6019800704d112a60198e66893f00cc7324495800e00cc6024165800e0592243c00700662802239c0071b9d11b60038d9e88cb001c0198da088bf001c01989fc87e700cc0038d3487ab00cc2c14091800e02421e5c007006636ea007c007001d0f0600387e2873b001c3ee433f8066001c6ab4303800e00cc6af42f5800e1f82178c0070fb50ade003803315c509d600380331019099e01980071011093600380330fd108960038033100501ee003803300f5082e01987e6840700cc40240578066015a0eac033100107160198af8835b00cc616417b806627e20a8c0070066308207cc033160d03de7da8d8d146101360268caf1f6a25b205ac53d1509027635884ab207501ce51b8abf158e3a04566406b8cf640d201ecf7f14f100e67bd8aca806b1a44235401d866200ec00e8e830662010c01e80390e5e027401a83711e5a0d745f482251cd201cc3a7893916f21dfc0358aab153a2b2456082d101f101ce3a38f071ad61d946b982d11fa2332403981e71cd213dc11280b50a6614c42189005175e3d5448386b317322de483287810c4a143454e40b59ae60b443a38f071ad61d9403981e71cd213dc06d80e9060221e443e906512160544218852f0162401405a8f5501ee12d423640f989fe337205ac747003202d4042852f1e0e093205ac0190bbe02163e19052803b0cc417680b500ce010c00e8f2d03a90076397809d006a00e401e80430662))) (q (ReplayFast.packedGroup 6 0x158400986e518222aa40708a450bc224e449f89370006242c5ac8a6f1e22191421b87a30f5a32d43cb8163052e144a0a4c7d700261b946088aa901c229143af86fb0df21bfc5558aad154a06142b087ad0cca042e3a78cb5127216c4001816114dd004e0708a4518222aa40098159155605240858873145a064c55386c9049e2a9433383c28327004c0a4810b10e628b40ac8aab18222aa40c9824f154a199c1e383ae879313ec3428732878f064c1278aa5002605240858873145a056455587d701c229146088aa9127224fc49b800312162d64537829f155a1ea48508f550be6018214fc6671d5a18343d68549198a265448281630e35093e0098149021621cc516815915561f5c0708a4518222aa433981570e661cd403c84fb09f20b145568a8100d21eb4338812114de046c4cc8d688327004c0a4810b10e628b46088aa9032619c43338a8112622a920c9cc111552056455580130fae05240858bc503160f7c4e38aad0f5a1cac3598561049e32ba085c1591556004c0708a450bc230445548aa3053e042c54083af1272000c1e38aa70c0e064c3d687d8878f038452281591556004c551829f07870ebc49c80030eda29ba085c29f02b22aac0708a4519f628b408589391732000c139887514dd042e0ac8aab002603845228c11155210b4085429f98222aa4335866d150233ec516414982b22aac00980e1148a052427c8e7314de000c49c829f075f15846088aa91656042a14fc14909f62a040098c11155219c41d7414986ba1f5c14f86b300b205245518b05178905260098149075f425c516414982b22aac2b0801318222aa40708a450cda06d45cb894f02921df214fc35d02b22aac2b087d70026304455487330e7219741e882bf21422ab43d68b7d049f15943014159802605643eb829f075e093c2f9872b07bd0ebe14f87d7027e2d3c3c6429f8fae2d7c2ce84f90db6188439c41598fae05645af859d09f21b6c2ff83d10e7105663eb8159049e2bb43958d12849f13e43eb8cbb04421cc43aa41598fae04fc3c68c2515d9004e07089db0716038452285e118222aa40098aad049e2aac3d6815909e63c5400b8a5b14de333c001887912b6427c6cc801482b31f5c6088aa900262ab41278aab0f5a05641c580e1148a1784797873b0d6619745958939126e2de45ac8aef1fee2c641cf8a5b0592262468f8014849f05643e7824f1e5e04fc5a7424f93722a446088aa909f614f4540401787424092009c38b07560e94537875d14b6304455480e1148a2aac00b88790026069a0acc29f02b2093c1d787c8849f0564556829f01c229146088aa9058e13cc27d87310e5628b400c8a8119760e8c3388aab14de1eb4090415982b20a7c7e94159878e0f2430040e18fae304455489e101c21eb455681590e121c1c2e88019030a180427c871f1d06417a0acc7d718222aa44f080e10f5a2ab42f483af075a05642e8841b18222aa44f080e10f5a2ab41d685d1075e05643eb824f0ee63cbc20285f907862a442cd805920b60bb22f4cc111552278407081498f5a042e8098aac81c31f5c2b08c1115520384556824f14b60524516810b154a199c0f3874f127e24dc4858aef0bd217343d48f810dca3c4455345e987160e946668a6e82171f5c0708aad0e0201e40ac810b057e174420d90a082170384556807902b21d9455387010fae27842f0810b0e7619ec3398a8115460cfe303819282b31f5c27984f900323a0c24b83ad057e3e320a4c0e1155a1f5c1638149154a1c0403c867d09621cec475815882931f5c0708aad0d062a044f08c1115521784332831d154618140a4819398222aa42b0874f12722e645518c3d16f2263c55381670fce30e44008e1e829303843b28aac81c31f5c4f0856118222aa44f28a5b137e064c5958939126e2de45ac80e1058e0524797873b13d619f44f98af3154a0e2c0c589951a5a2a9a070c9e501c2296a0c9c9bf063e1f5c6088aa90cba064c51686710cce19b45408aa515463cb44a5833f075242920c9cc1115520b1c0858193154a0c742f449e585ee10144f249f59546197c55249f3858e0cbc1ed49ef823a017a0a4c32f029127ae1ae8e830efa13e43598f2e93cf3f4c76f49e38d7e0712085c65d0fae12c4741810a90032bdc40049e1a0922aaa070c0e115223044554853b13c22a82070c31f1a4603822b0c9db0ac2278c4f2ca910baf063438685d693c715844ed89e198222aa429e84f51501052637281488ac3276c6088aa915422784516831914b6278c6d280e181aa3cfc070856093c730445548aa113b60c4c29d8d23152127865508c111552362402189da93bf18142a486d893b730445548a4506360c5c516848914b5275e5508c111b122aa2171c62705c61df24a9cfd3190920ce554853b15411e96163905c8f470d043ec461183220b4c17e44f589ea00722f4c65f154511266779018880b3044554853d003a2a021fecaa30ece2b0a02fc05f06b50cfe80c8e7084671be439b41d1809608cc7e681f7003203240c14169858e0f6c5e78e0f02d24062058c605175e08dc42e409b88061892047c411017237d2039c76715522ad44d1838b1a5e0e941d584bb14f200f43ae876515a62b3464e808f00e60d7404d8abf1f6e1e044a48953110a227c1a98351021a0444089823d047e090413382b70e4e) (q (ReplayFast.packedGroup 6 0x1eee60887ba8fcb30443f247e398221f8a01ecc11007900ce6088032931f30446ee4931982241ca475cc111c1900c6608803091d330447f048c9982234ba456cc111e0d21f66088f2a90eb30447b745af982216ba439cc111de500fe608803e90b330446f0484398223002419cc11146d20066088ab48fff30444d147d998222b323e9cc1114c91e8e6088ad28edf3044545476798222a6a3aacc11149d1c7e6088ac68e33304455f469598221a52388c3ff1cbd1bee2c98a54815715542ad815d01551bde528856b148d1bd60f48d0b1816132c37b46d19dd63f3c49c89130d5628d455e817d1499031606280b68d2714fc6e98a8c8c87404c6f686218e12006230dcc11134629e45668113021a05aa2f4c4b90ac115a63b380128ac31f4c2b4855887d31aac42186a8856716e4159435582220d5212cc1a304b10f1e42c824287731dbc00943af819a046219fc8210c850a6e1658111117a354a060c0c105d5066e6088a78832f304456a416b88fa11e42ed40a38a7e1034547400d83da065c0068c2e813f028c04f400997220b4401b8009079501c61228070828f003c41b408f859e0bd2009c08f154a004c19f410b8b7641d43ca40e1836a0a32009c01302ea023c0b58aa4802716c46088013011e2a94554810b155a177c25d819b15460384336866b145a103454040e1811e2a946088013028e2aac464856115520f1c5228aa1131e0fa40708cb5127224dc14d8b9916f2000c5ac89a9085e34945378203038a248c15b8d1d14b6319451682730de9066e009810b0bbe13840478aa5089a34fa085c08f154a304400981471556232455483c7148a4014388810b1d7e24c45168a810ce2048466f410b811e2a9480287111822004c0a38aab11920f1c5228aa91546337c001836312721fcc1f48a2d03f6042a0a3c5e9028d05ae0098aa11822066c5544147811e2a941d7875d078e004c3e6816b0bbe051c163867d19f905ae3e683af02ee05ac5bf875d078e004c0a3c1ff028d0ebe047833f1549023e0478aab0ec60ebc553808f07710ebe30d83c7148a29bc1658c1115520ebc55186050cbe023c5558013154217a41f4893f126e242c5ac85611aee06d40d78e590dce276481e8d1b00fa21f230dcc111552004c6d28aa08bd3004c5508c1115521ec472c43af98222aa40098aa1075e3692202c22511d10ebe202808f07ce2aaa047c3c7148a004c5508c111552158446483af14de0b2c00183630a7624e454883e90d2614fc32f85651502023c55143af9822004c4648aa9078e2914550898f0bd22a443b48aad075e1a4c49c893f126e2de44858b591a4a01f430d8aa313521b6468e8620852f0a5c38d461b8bd22a441d7801315423044554853f0c362a02349cc11002623245508aa907d214fc32f8a810c362a8a1d7c5650ed217a454883c7148a0ebc310c97d14b50ebe5568c110026232455086211a3a25743f683ae8c4330440098aa1155214fc54083af1822004c4648aa91542263c49c893f126e2de44858b591a4a1dec3bf807d0d660da464f86d9154517a660880131065178e1cb8e22883712ac57443c7878e0bdc6088aa9003a101600989d687d3304455485610e9d0f1e52d83c7190a137475543c795be296a1e1c5e30ef50ebe2b08013154230445548b2b0a7e197432f83ae87731d7c55543af954638d4540433f80262a846088aa90a7e2b9c54042579b32136a0cdcb431b11064e12b8d6882b3197c65741478ec629ba085cc11155219b432f866b145a2a9474b8a8081c330445548aab17162caa009c0130fae038438b81491556051c2b285f9002616c408587ff1559042e00980e102922aac0a385650ac21f5c3728c1115521eb4368810b1969052638b87190fae1b6c5768b5f0b3e42220a3c01301c21c643eb8c11155205243d68aad0e121c1c2e88019028e016482f41498ac2004c07087170e321acc3eb8c11155232bc08586031ffa180402c9086821703840098c111552062c0c28bc5203227d2070c7d702162a041f48c111552042c54087a7145a03843338aa50cba42ca070c1491556304455480e1148a042c54087a7145a0c6c27d80130dca0cb45e485b1155a1eb465a414982162a0427d87d70d26042c54087d7002633a41c182c5031a0cb40c983de82173044554810b02b22aac0a4810b03360ebc60884510d2a056455587d70f1a088427c873d07a226820cdd0970216056455587d7067e1e341bb8221058e004c15683c3078e093c1dc819b02ee0eda1e3c10b02b22aac3eb83bd067e1e321e1c10b02b22aac3eb80131e2a138419f878d077a093a1d7c01320320614085815915560cfc1bfc9a104410cfe6088aa9029316640a4424f8fae34c4110415998222aa4551866b00261b942f0856102b22ab43d68b2b196a24fc49b890b16b2093c55286f9067e2a9a127cb1902c61eb43358605173a1524289415980261c0437d8aa502b22a9a085c7d700261b946088aa901c22914085865d0ce219945168aa5058e1c041bf90190e7a2ab4555818501ba29bc001895b16320e2c5bf410b98222aa40858aab13720522049c2c70125064e1568fd2829314f4548410b82922a9c3eb80130dca304455480e1148a15840ac8aa50e0219cc0ab8aad030a1eb40854161859236620acc561002630445548159165622b455641598c1a) (ReplayFast.packedGroup 6 0x65c3ff8347061508a6376869d06aa410c11642138ece1d8c0cd876110861f340cb86b90d6e20043ff86b306ba1e1c1c08755059608a437286ed0d3a08b444688c1042620cc0298050845b0d5c1a8810d07e5084e0da869b0d3a1bbc37682cb0d721adc30383550ada07140d683f3056e0d3c08888890ac221bc116881504260662114c2cb0ece065c35c86b70c0e1ffc185839307220e545f487d30ede224441981b50cde08b4114888911ba0f4a116c8fd10de18a427582ea84530b2c086834d04161c9c40f86af122a21bc6dc82ea82eb186465587670ec6066c3b088430fb211040cb86b90d6e181c40087ff0d661c7c41d817504520d741c08b5f0eaa0b2c11687d306160e2c1c983950ba641b445e88c1122a376c39386af069a15722e9c6b90d6e181c3ff85050a0e281c3b786610aa6241c84d8e3d03ba05ec60b88328aa7231448984ed0aa6153420144ed918a221c1e9c3570d4609042b0430b8f3631244ad8505110e0d4c4068350845b37341c8895b18920b644438d810a0e06b441f83508453065c38f87630336210c3e687d90f1a33ac2d082c5045202240439063217a365c32e82890d2220cc4268a370fa508a63e6878d19d60b1438f822901162e0c32e8c850ec6066c42187d31a7221341ed8339106508a63e6878d19d6168438f87630336210c30c8019045a08a216bc03d18b508b611688330cc62134153cc850fa508b60298a19010508a616287cd1df20a2434a87391d6200bc153822d10a505d630c8cab0ece1d843e684410d6605d43c68ceb058a3e943fe85ac82eb186465587670ec211040cb883b0e3e1d8c0cd88430f9a1f6440087ff0d660d745af8a070ede19841e985ad010e05d483181770616383c11487d31b9a0e444ae895b05b20b5a185c71f032e1f644198695109a42f43e983cd06150f4e7d284ed09c20b1c34a83d28b271d8c0cd443382ca0752201c6af0aaa090428285e886ab1bb4377869b0ab20444086806e869f1a741aa84aa85b323144438ddb021a3efa16bc913118a221c35c860708061d0c16c82d702d61abc1a7855c88071adc35c81d5038a181c1a883530d4608fc12081110972059415b8403086620b2220c6190eba32aa206c8c5081a11f42aa440d918a231c4d882d70971025e09380971f350a8e38782a31a7d0ece3e090a085471374748409787661c3c04b844d217e14da12dc60d0dd22d420e6c68705863ef439a825b039a3b9a12dc2a704b50a7683f82a2837b23140e0892b05aa05ac0554127853a291c3aa8441024e1d540de85931492174c3a781450cbe288c2068a4a8ba7164c0de87c3061e0c4c3dd82c700961a445ff8a211c6617ac13f83da8b2706f4342829d148e1d5429d8e35148506f614e8a47192e1d52093c30f147a0a74523875512f615a449c893f126e2de448587650ed229343ae8a3f17ee294437b87b310da37fc5a987e710621acc35d82710bf6071442085d31482049c525860d0cca24ac0b282411a1607a440786e9037a13342c941278f861c0402881268ba71d945268569202a327c5258be5148513be52387550a7614fc4df44418f66255a209c3ab092e3a6400c86e501e226747fa8536853b0a7420985d31421104e3e2829d0756190a14ec7c50eaa11042228413053a288c3418a410cd619945248a4b0e0224f214ec7550882111420987c50ce2199c5208a4b09f601b414e4445a12e1eea220c3ad0ba217ac3e28755031a110452084f30bfe0eec5cd87bb144619c4209444189de366a209c4410826288a220c5cd212e3d642f54413947a1d9452687690b9a14c451f852f01b610c40468a4b1d2211342f5408d83ce023433f42bb8f761f141d682bb0626345218ac7071d310c3619c83e302960402075c0eb15be0c3464241d185963bda07ac41301e906fe6fd8445009613ec22082c303a20a040df87370192060c80c42a9867a0aa47cd419d8e820672117c315045d0006166800081571d0c05541698cfa05a209ec8ad027916ae33a84e68a8b15142d545df8a8a1dc22d6c5450bbd169e2a285ac8b1b15142d3448f8a8a123a245c5450915004e2c680128b231644009411f823e004a091c1230025163e2c780128bb3176400945c98b92004a2e2c5c50025162e2c580128b13162400945878b0e004a2c2c585002517562ea80128ec31d84009476b8ed6004a1bcc4af06f11b2e3318958800300043654161862e05820b4c32f02d1293e0458b1a92db0d944b648d391a635ea522c7d715c90efe1df8f46946f0c9c6724285850a1e8a4d9c9d7136528b63438fdc8adf13fc2b7485380ce214a488c0291221287e1918ee885f71a4417d4a1b8f9e351202ec68100b9193e016864e8d071f0c3414a178f8a417a345c68b1e11283e1978ec694171c043de4a078b422e4a501c451171923ae3b288ea94033f5c40049ff9fa21c624fecdb30fa527ee6b9819a93f335ac38f49f79f2e1dba4facf3b0e3127ce7c987668abf157c3ec49eb97f6066a49ac935032d27965c287d893c33da40cd49db9a521e8a4ebcc1f032d274e626883287ef0fdc77140e781ce20ca4d6d0191359158e2b18012938f2d645b849bf9486327c52049a3857e1cda062cb5501890c26184831f064a07fa002c9b7000a256a41dcc11107501ce60880728bcf30442f349999822274a3facc110fe9)))) (q (q (ReplayFast.packedGroup 6 0x18d40e48ebd040e34fc15182a10e6e043e2308d6e808319cc5d38634804f00bc38c8027008203d63b388010a72267c3b740cd86722d5a05bc7190cee1e8c1758bfd0c6a1c0c1fb8c08804f1acc0178719081a010401380b70772066c359802f0e3210340208027016e1f6438f860d10761e3c3b38801019a1d843d18579063a1d542d78cb906c6254428185011902390440585bb0b720e4c126803311763bba066c761115902de3ec871f0c1a20ec3c78767100213fc2da8d4b18921eac45682c70d0e1d8c85e819b072204543e94027816e066c3c780270ec622b2013c0b7033625f405b819b10661f6438f860d107601043b3840d0fa6009c5b984ff0771009e0178719016e066c38f88330cd21dbc07a87d3081a031c1cb839903ce01043b387d910021ffc06687550ec61e8c2bc8027017e0dac20840278d761af43ee85fb0406099c3fc88690b7201f401382b51a96257422f8851042d0336198819b005e033438c40f586261eec066cf2d06f5031e419871f0fa6079c41d87d9132a319c4ae83130f76317c1b88cc5172a1e841bd82ef0cba19a421880c701ea1dba05bc8330fb21c7c306883b00821d9c20688010ffe033405b87d30722079c3b087a310e615e47668e4115d23e74633836712c608543ee81d708d902de3ec8801081a01043b3871f107620cc0668761016d033630687ff09fe16d42b388bd0e8a31240a688dd072a0e4c137826513621554089847d08f605ec4088032816f20cc41d878f00821d9c206802f0e3220043ec86b30f4621cc43a86bb063e02dc31a85390ede108420b8e8320fa0ed205bc71f0c1a1ffc32e86850ede0acc08785790fc21dfc4b689951d9a25742368c5f140901063c7840d005e1c643ec86b307061e8c43986bd0d7602dc0cd80410e3e20ec066865d0d0e20cc43a8f9d08de1f4a066c78f0e3e21cc3d18801193e18d43b78425019a20cc43a86692066317418981a3063e1f4a0d1c39119ad033638f87ff063a28b43aa8129000607144ad899500fa1192020c19b10e61e8c71587850ce6168c0d18651058e28b466a8755019a000c4ad867319aa2f8c4a38d6f00321cdc02086e515d21f4a0d1cd6903361e3c0d181c910e9068e0cd878f0ce6168c0d18e2b0ce62f8c6b785a31a9221d42d083af2065068e339880501c6021c2ef83470a6102de01787190d6602dc71587850ce635a473985a317c6005c6b783c7034616ac12c8804834735a43398fbd03463ecc034811b06b516ae6a485a104b3021c06c825906b5168680c89a31d410f1e339858f145a33544f740b7870600bc20687d9107602dc1dc429385260f1a05bc71f0c1a21cc3d1871910021acc837895d12b6317c4958d670a0e02dc4198c9f0ede19a46358402816f1c7c837895b16f21c643ff86b3063a1a1c3aa8d250fba0bc40c785a10b462d5431a80c9084a149481f80b68b47107431a45a180ce018c51643838ec60e0c0cd802f0e321acc3c785a10a4a148470a80d3084a28b40ff45a18f561e3474e8b5e8707066c01787190fb20e0c369871e8b1f19dc7a6438399d60e0c2c787830b46257462f85a08b471b9c40085b50f3637341c587d3058a36fa2d0c7830dce183467585a30b421acc64f8a2d058a1dbc4198ef90cd20f4c322858d9af21f4a2aec7630f4513ae16584c18ed2066a220c0570d8d103601787190d661034220819b007a0b2c3aa84c1064e1d9c40085390ede3e6c19e86850b56381c493444192fa1f4c1648755005e1c64198837b081a1d9c4008f2d02d110360178719081a066c01e82cb064e348c3aa440d9e161d54164840392fa1f4a1e9c65d0ce60f4a017c619195600bc2c943d3998a1c7a1aac0ef0fa50d3e2558796869b1f341bb82eb17fa1e343818f38845b200429c817597d21dba017c6191956210c35987d90d6e1ae430c8cab088205d4017822c868f17642ea8018868b181c624422d845a065a175c7cd1ec108b635c8607100208b434d82eb117a23743b085670aa90bae27f8760845b20043ff814d0ec1075e12081d68427181c12081af03af07a440841698a721dba0a6c4ff0ace22f462488dd07260e543ed8554805f0d0430c850b0fb2065c30387ff0e8600f4165875502d220ec3e683811c220c7c0eb878d10861d842b2814d0b1a1034033895b0f360e2c47b802f1c6d05a630c8341007a0b2c3aa850b0f9a0e0470881d70f1a05a43b0814d0b1a019c71b833c82eb110430c8cab0fb21d9c3b1819b02ea084c11682cb05d508b630c876719561f642208175042608b4175ceff0ea908b630c8cab0f9a1acc3ec844102ea084c3c685650ece1d8c0cd87611086065c35c86b70ffe08b41b081ad05d61bb434e835509560fcc4708111111e0d62175c7cd0f1a33ac16285a105d619f45f48ef885d71ffc3b1819b06c2075416d87cd0f1a33ac16285650ec2210c3ec81970c0e0d14175888b110e202c4ad86af08f60fcc3cd43458ec209041a1816518910bae0cd87d905d611ec5888919101623044af8559068a1e6a175c7ff03aa06b40cd87d90c320fcc1ac81130222099c143879f031e05940b58b1120961552116c7cd0d661e3467582c50b4215943b1819b0ec2210c0cb86b90d6e181c40087ff04520bac41981b5068e0b94438886b1016221444f840308f61a8c116434786260f6c1c5830a85d7) (q (ReplayFast.packedGroup 6 0x66c3e9819707221f6401787a30d761af4655803d004e1d9c01085e10d661c7c41d860d1d9a24ac62488a311421d143bb8775120e23344478cf306a205743518241047e144c264864d13e2079c41987a7063a1dbc3aa84590a3a0fd448841a3832e00bc3d18cab004200f40cd80270ece1f4c3ec86b30b8a0704132871f1076068c281873f07221ffc359863b0c6a06a432e86871066079c1e98f9d109a241c4878777110e21fc0eb8cf3060a11cc0ae845c8347065c2e2826510761c7c01e819b0fa61f64137865d0d0e18c441981a306261eec176827f9d0613e476f426f8b8a18dc0c687d7195201a41628dd90e6a0ab485e42658fae19cc648806b02ae06146548a2d181a109a0e0c0210b8a1f5c0c5858b0bf902f61e98832805f008401e819b004e1d9c3e987d9005e1c644c78761038213fc05e41c18722070205ec8bd12ba1d1444786b90d6e1dcc2f087ff017a0d641a8812d022206b40e289670f721d7420d8196817b1dcc2f080bd03831d740cb40bd8d3a02f2017c773004200f40cd80270ece1f4c2f087d90ffe1acc30c875d0ec2065c27f839105620634132826f0926128c250822114360c4c1988755005e1a8405ec8bd189225742df85bd04fd00be1c884ff0ffe02f41ac8113022200bc4ae895b11a221ec6db81c10a3a0bfc1ce833e805f1ffc57482a30f7224540178964817b2224445888711a2202c4ad851d017a0a8a132c6b304ba09c41328ce906a2093c44385b118850ac63ae81970dca20ec3398cba85471ffc5748d5b0f72184c30a82f112c909fe34e823f15d2099c4b287b884df13fc2208573021a088c44488dd06b21a8c2ad422389fe36dc45e86150d421a7c25c904c805f36dc01788bc832b22244ae819483971d9c16181cb09c60bcc4748c54832b0d4c1a88111021a1a7411f81ad0f3616f4133418380d61dba032c5c50a6100be30a82f0804f00bc010802700ca019c74f40278d6600bc0138021030618ec13f8d431249060e648871f0fae1f4c2eb8b9b0c761d5441987bb012f0b240d4818d0a42149c72480b91bb20ba41c5886b15de2c02013c02f084a00843eb80270d66025c0c181970412118c50b8195003218c4384873484131f5c16282bf1c9201a42e8818b0bf906563eb8463142e232400c819507be1ea42f98f54830710940c1871f0fae1dbc3e987d91076082411488330cd23314487890b10fe257c31b826f0546147c79987550f760b24580838b04450a8e3eb818d07be17f41c58c2884df1f5c16287311c922c1460a42298fae2e6a104c78f084a1f5c3188209058e074c51690bd055a344a104c63103521e3c38f8425083a1f5c3e987d9106619a40f38cc5121e21541048735217a0ab4111c18d07bd082615882c5043201a4189907d0f75060e212841d0ce6055c104859b1c92147c5168fbd12f2060a104c157030a1f5c85985fc812f1f64010802f084a1a243d186bb0d7a009c3e987ff0d660d747398e83033600f43aa800312b6082404b873f0c1a184c30a86990d421a7c38f84b9042e0d5c0cb888d15d223043ba855a8413109434487a31d061d54739819b0006256c3eb87d90ad216140cb85251a8635a438f8dcd0b6236d204bc6b3012e065c2e68217041214ba10bc6730d4d082658987070e95025e21286890f463a0c3aa8e730336000c4ad8879007a0d743e987ff012e16c41a587d70fa6324c43081dd06261eec34382c70dc1025e1c886bb0d7a0c2c4db8775045100be01089b91955009e01086b3004e32ac2cc8521083e0882013c29d0043009c0cb875d004e065c01087c30fb200bc20680970e321acc1048685042e0b1c7078b830e12124210bc7190d0a1e8c2b4876709fe1c7c30686b3042e1d543b4830f03361eec3f1863706c621ac68742178e321a142734209804203c63b38169100100860178719004e065c3e186b30542009c0cb8021005e1c643ec8097081a20cc187875d0f461ddc38f88010fa603c43ae87a30ad21ffc35987690336327c3b7866904121ba423d825b09d210dc267890c841319a40f3856b0d761af43068209120e191c137869d11c2223c1ab8351021a071426642098d761af4306892b09da154c08681110dd623ca078c0730f8618342b488010ffe16c42db85b30f521da480886e503361dbc3348b7318d614142838551120e221c40987468043009c0cb8569100200bc38c875d0f4615ac3ec87c3081a025c38f860d0ffe1acc11185b10b6e16cc3b4901103360a843b788330cd200843e981e701e23ab432382670dca1a743f087dd0f5225241b3838b169103c640087a30ad6241c5bc82168043125c18a80191d5e03c410480210a6d088e01381970ad2200401787190eba1e8c2b587c30fb2025c38f87ff0d661da40cd8c9f0ede088c4a7894918be227c150883304de0c3c3e942a1993e1a1c163861f0c6909be306866903ce3ab4323825b0d36156412cc10d022223ca111c7190ed215a4400875d0f4615ac10bc5af018b2b6420e8ad91c2a12cc2a28f4102860724062421595be245c64242078646381c50f414d8ede14e43b3410f8ad2159c27f85b1200a26c42aa8ddb050e04443934097805e1c6401381970d66025c3398d6914161c0431a8d3f029a134c087414d84f21cdc1119090812f00bc38c8027032e1acc16d8097177219cc6b48a0b0e02) (ReplayFast.packedGroup 6 0x20411ec53d13e502065e280d3030e04040a789750e5218cc0b9808116ad05060a089f3047a40444fb423d828227cc00a80c1062e2f1429f833f148d06e62c885248283005406083170f760c4c0a080c1002a0c5c0938a5306260e2c1c88a3f02bb2f140c383750e51052e0258877070a041c00c8e290296401a0a0c12714a61acc16386d514a21eb458c8bdd12b615e45bc8a470efa0d7482e40c1823e186400a87bb06261d541648283126a0b1c36a8bc50dae1b243d1818706961fd406087ab10e62e6c02c81410daa1e8c141893506261eec30c811f0eaa00541648bc50dae1b24163818706961fd406087ab16fe005c0cd800312b61a1c3cd86e5107619545bf8cf1010105062d88e20818304a43ff86b3041e050400b819b00060d8c3e3878b1b7a256c5ed894f02ba08f4120823f0f2e2e444378267056e1a9440c883d117a06e423980ad018105060c382c70d660f641f0835d06ea1c543be8bdb033625242d88dbd16b2050411d8797003236c441d438581d221da141c6d5023e23243dd8313058e1b5c3e18fda8283060464d80e9050605040bc438385820a0c4f4433f80c63e22177c3851385047e35980150f760c4c16386870daa2f1436b86c902521fd4177811f067e2914400433f8f760b1c00a8313062e2914523411f926a1fd43dd8687058e022c00a811f17c601141d7411f8bc221cc18987550f46061c19f834b0baa2f8c38f883b132a18345ee895b1f46159400184770ac6047c0cd434b87160e441ec8e7303350cfe63e8be310750bbe25d86b3062615a409387c30e0e0c5c7ed8bff0e761ffc3d1838b074a1dbc27284f303362004039856b10da36f43c58951048208f411f861b0226044415b80330802071200ac7bb06260cfc4fb8015058e1a1c1778a690f86123418d86d50dae3f6c1d680190706291452e431b8f860b1c7078b830c410bbe19f89f70fa614fc3e982ef14ce1eb43dd80150d0e0b1c51e831314ba206c0c687d720ba024c1c58e7306960e9c52a42ef8f1e1eec163833f13ee1f4c51e83130706297440d818d06ee417215dc37306ea3a7a00ac015067e27dc3e987bb06260b1c82e8f42802b1f4c4fa8a3d0f760d7417782c70cfa2984302839314ba206c0c687d707160aec49a837714ce1eb418d856506f21dfc7208e7312921bcc5fb8a5516b22214451879906a605742a8801486371f5c0c68a3d063616c473a431b8fa61eb41c5879902aa256c1d0831a86ef1f5c5af838506ee2bb483584f91d763ac4820824e8577063415d85d1207213cc1dd9080876b14e44f943af8a7e27da177c33f13ee1f4c3dd83af05de2d7c27c8f42875f1eec16387d3147a0c4c533839314ba206c0c687d70a2a0e2c81c8017126a29543d6834b074f000c4ad8f990f310e4e19f89f7070714fc3e9437b810e022c7d7434b86ba1f4c2b28a1b00b2299c39a87ad1d1905567e985fc81230554048433f8f760c4c17986910106012c163823903420cfa155c0830d220b1c15580450e06017219fca5d00961f4c29d8a5904f6040a18dc00314a90c5634882c7011613c47768044860b060480c42f38f7611141968dfb1052020a177c7cd058e37dc175c6db15da2d7c4e140e785b60c6c07342c38ed229ea15ec3b903350ace14e826b04290ac634382bd0e690a8e00c90191a9909be3398ecb1ad109966e88582844719cc40241e38fae1cf45c185f703c5009e2c3858b00d100860108c85004d085e0c2901883c73c541ef41d794360dfa0e0c7d709f61a14796873d0c2e0882010c021004e075c1d381c083af3f4c01041c1857e2202049c7d7012500be3398156804f00bc01383b8817b1a1c05e41bd8fae1eec34382c71706005c84b41a3831a019e2e285fc804f00bc2ae80270ece13fc01783410fa600843ec87ff0d66059c35e85710346065c0e088330fae019c3ee882503ae078c0c5818502ae1c7c0f381bd120e27645ca866908621dbc27d873d08d60b1478241e38042019c3ec87ff0d7a1f4c013802f06821d9c27f81670ae2068c0cb81c110661f7441281d70d66085c0f18156842f1f643e9834109fe15c40cb883303ae1f5c3ff871f0446079c0de8e73120e01844ec86690ede12941e441d78ffe19cc1e9871f037a241a033c1a3032e075c01087d7038220cc01387670fb21dcc27f802f0fa61acc09482170e3e1834033806909f20634111865d16e60b243aa837100c2279a111c4f90fae1cf439982bf20c600642708ede80cf04a403382c50b4e0634111425989f63252111c7d71606408485e889700321c747d285fe842f04a401087d702ce00bc359867302ae061410b85c700d1085e01081670d6619cc0ab81850fae32448598ca883af00843eb81670fb21ffc35986e5107619cc0ab87350e66054c16284f9095601a409487dc8383059c343802f00421f5c1638bb71ce608a20d1c769005f009c3b387d300421f643ff86b3033600f40178cab0f46068c2b4821709fe1c7c30688bf118207040eb82c708c6232484b41d78ece15a427f87d710662dcc334876f09f60f247aa87070032061459941c18dd21bac34d82591d09068e3ec802f0f461aec35e803d0336009c3b387d30ffe065c1c881a30ae2088c4ae81950eee0d9c57489b717221f7437785bf04cd068e0178cab00421acc0d1867302ae17245d241a38346))) (q (ReplayFast.packedGroup 6 0x1c7c09187a5212e0d7400f89f504623cbc27c84f31ce61dac03bc76f0cc218143aa819b0006241c84d887907160b243ff827705b22224446888f11fa22f44608955187a13fc3b382a500ee1bcc12a42a58a0a0c141a281530b7e006415286b108ee25843618558868b03e413a8ec119250c16088810d0a9a0adc3c086c103890b663aa819b0006241c84d88790ffe21f467081110476095435886f3091609d41f2882301f2037c64942778a0e044c5e64231a12e1e9416386ff0dfa1e242e783a3025e14d476f8ee11a8620d438e8230803f425c3eb818d02120b1c34381d302de3c7452286ff0f123f4c0978535061a007c2154123823e02dc49a81230029087e1cb86f303d6220a0b7c687043d048e400875f0f460be43aa4109858e19f411f80c1980e129c69d8232816f24d418b811f01021eec1898021018208fc40080b7069a1e8c084816f0dca40643828c7d01d20e8c1a3812282df0c4c3dd8081062e030411f811f100219f43b782c70e6e05bc14484af095a14841da416f889a194a084c23f0cfa0b1c0c090190e6e042426a85ad0771042633e8c56816f0c4c3dd8081018208fc08f8021126a0c5c00a819b02123d8418280b682130e44400867d058e1d543d587cd0f460c541b1878b141a2f6c37281090b621cdc84c86530ac612bc69d40b7802a24d408f819b07220c4c3dd8081018208fc400867d0fea0c5c163875505923d8439e8ef916fe0f8c372901911c612b477084af02ee05bc29087730ac627cc05b85b509fe0d1211fc67d058e425c6d58a4520321e245bb40c1926a1fd408f8021062e00543aa82c90e3e20ec30680c1033609dc3b9831500060d8c3d588730f5e256c0c68dcd0b6217f42b287810a9e25444a4880b110a1aa43558931098a08fc2894277823e02043dd87a305b2063413b8377212d0b6608f87a30f9a066c3dd82c701020c4c16c83e307b606040de42d9823e20043d187f50e3e24d441d8021002a1ffc1ae8761072218342da8dcd12b6221c48982d919e604441f441bd8f9a0ef475d83b70f1a3ce475840c1823e157449a87bb058e02043b980c10f5621cc0c69097002e0e847fe8896818324d408f883b0e3e00843fa83170ede1d54040801501821c6411e81bd100108f663e83b88183183433080c1120e256c11e8f10862f1eec08f875501020054189803b00ba0aac02988010f561f0c3e689350f460be4010883b18fa0af418ac00319310be63b6819b141a1daa0a5c6910d16404403481870295095668586470c8a07ac12a42c19fa640dc5a24123824605e210fc5a319aa032410f42b18cfa2e0a02ec05d01120c5213bc7cf13d21e341608ce8823f1eec00a8317023e0d7418982c720ba291c13b853b13e509de3dd811f06ba0c4c163905d069508f617c8796823f047c1a58277047a1b943dd80811b5509de00a83170f761a444fb853f148e047c11e87bb002a0c5c0938a530cfa338c34882c705621b940408313031a3cbc82e870d029e01a413b86b112c217c429085ef0a5d0bce7e98ff885631eec343811f01021eec11e86e5058e1cd43eb834a847b047c11e87bb002a0c5c0938a5314a21eb40408313058e0d2c17984450fae063482e838b0e1a39cc7208b190aca256c0a785210bfa2de41c48fd30efa09dc15682b102ce2584358434b8f760b1c00a8317148e14fc4fb869101060cfe13d8a2103422d540648f02847b1eec00a8317010226e43e68a470a7e27dc0fbc2ab00a505062cc8521084a088208fc9f3002a0c5c6ea89f305e614f44fb4081802a1eec1898081058e08e408f89f7062e050452387d707060bac11e4141823e1eec0408313058e08e41d7411f8f760a041898081058e08e44fa86b30ede1e8c08f833f10020d2c2b487650fea263c1c28767028221b44a788fd03ed0e16040833f10021eec18982c7047205a21a5c33f10021eec1898081058e08e43b783b50f760a0419f88ad126a20043d1875506260b1c3598015070a1b34696818706960e4c5ed8363074b1db40cd43938b6a1daa1c2c7bb05020cfc45689351002047c3d1831301020b1c11c876f0eaa1ffc4fa86b3002a1fd44c781f711f223fc47e8b5912a2135c1e1879483ef2704315865d0cc206a438f8231212607dc0fd844b1d420dee064812e867f047c3dd80150eaa0b24189808113ea1f5c1c182eb13e60bbe163905d00b21f5c1c19097031a08e43b782810d66268471086030dc639cc0bb87230eca0edc1bd85c50e3e13fc302866116450bae0c6870d05c70cfc034411f86261eec04082c704720ffc474811f0fae063482e83830e1a01645b78068850719f45f18fae85030b1c57687cd05dd050616387ab02820bac45641418f561d740398fdb07b61da4770411f81020c4c3dd82c7047223a41ff811f02821eac4568073203e3f6a0a0c3ff01020c4c3dd82c7047223a408f87a310021acc00a81410eca1b346968935030e034c1a585230aca16443bd85b51bcd08e602586911c660a0411c414187fe02043b788e908b2114c08f8c41028215a480f85450a41050608f87a30102263c3fa875513ea1acc3dd8313126a0304483895b13e21c7c33e909317c6251c22580e5003214c409785b101921e540fb8b64823f232c29040c197322de417140818d9205043dd801501820c5c0938a53023e0c4c671805d13ee) (q (ReplayFast.packedGroup 6 0xc9c50d8bc3016905463b18081031a0544531832714362f0c4f24151810203ac0aa80e702a10556040818d0f9e05440cf8a59064e3b4c50d8154833f0a0429e8bf7059629ac0bac327007505460c68a3d14860c9c29e8a1b17862902077c6630cde05d438f4081810209bc07740818ebe1d743b08213032e084c08f8763007a066c40085b5038e0544077838101d61f3436a8c4f0f1a324402081c9010213f20a8c75f0eba084c4c787d90e32065c1098767100203ac419811f0fa61ffc3b087630ace13fc2da803d0336060c45e88a10dde1bb446e856f1bb605442aa855708fa044c0888033090e077c0cf421381de075e08f80f1803a2852077c75d0ebe075c078819701de200408f87d30fb203ac41987630ec21b4c0cd85b50e3e0f9c42686690edd075e3af80f10eaa065c400811f002a1f644c780210e321f4c07588330ffe1d843b1819b07222f6438f81d70cde05d20ebc3910b6a06d416486271b8e23e44818b5915de227c5b18ba30f3622746b082e50dde077c1b0821281df1d743af80f1032e03bc0788755023e1f4c16488010ec61d8407a819b0b6a071a077c75d0ebe03c40cb87190ece1d540758833023e1f4c3ec80ef045a1c7a0e3c1c70fb103c608f80eb04d21d7c3b180f10eba1b4c1f3834d0796075c6be43cb94a6293451e8a23147e2c24525434d945e29745598a71069a2ae2078c2690daa1d8c3af811f01d6285407e84ef1ea63f7c3ae899f1dea03c4517834d96122ac2134c11f01d609a43ae8763069a14fc0de83cb1586236c53943cb8ec62fdc3af875d002a03ac1e58a691476275c67f8a7d151e06d43038be918ee2b2c4278879120e1b2c5808cd1181e0f66374838f11250f2e3d888db14ee289c5de86070cda35da1a6c11f04d21d8c5fb87610ebe1d7400a80eb155e28bc52e8a4715722acc53881b50cda0e443038b0918ee2ac443c895b17d221845d180db0a6614c4225844d0b6216b41a6879b02a602e41e58bc70a0e3bc2134c2690ec10f263d885b90dda32d2134c269067b2fa450a4269867a1d7408f801501d61dcc73483c90d2e3bd429d80fd0f62262c5218a9514561d5c54b82c903fe3f3c0be8fad03ce09a4461893f19da12843f7807f026a16921e4c0eb11ce1ec429d81b2867b047c00a80eb155e28bc52e8a4715260b2469b828189fe06d4336860718c109be1c08efe838f1c7c41d860d038d06f60de8a5284271414283839d060605ac137856083af236c4f040f181e23bd20deca3f0f6207fa078c8db1fbd03ae1e481d701d603c2079c65f12722e642d48943067a084c35b85da81d70b1c3e68281067207dc07980eb01e633c43b087630eba1f3475d85ad037a14bc1f18b130f0e1482079c7cd07b60f845af87870a42149425680f30e72137c29940f18f9a0a040fb81d7142a1f3414081f703ae03c20fbc2fb03ed075e0c682810672075a12ac2550fb10f4e0c283a907c10f2616387cd0cfa251c5f1801918ae05dc7f543c3802e0f7a19ec605059224e449f894317322e7c44388c51226231c6c0890b0426398c4ee85071dfa0e7418184cd04de15841a9836102d50346198818701a2041a154c2a912360cf21dec1530e350c5e34088d28283050418b8af087770e7406fc821056e037c2a0426f8b6609ba04acaeb01290ed637c87bc83672a4c5158de9152e199c15c402d8cce28aa015c6070d7206cc3134029805a00a40158e1312f50ec65cf8f51118d0c8e7cd832301d50ebe70b8a48875b295c29e8a58874f171464243899caa0ec44a9429782c60a5a1c3c5c50a5d0e165148b6714ad04c6165836102620b9a047c2cd011d0dde16581650972216c70181d486ab10c4454434d8a4e10a4292434b880a170a1a2caaf0cd62a0a04dca0301350c5e31786de80b7016c31642d982ca09d216bc18d0e190ae62da8cb4854b1d74568426f8b6e0ada0bdc7ff04ea00cc0bd88af140a19343348438838f1d9c27f869700421ffc45088bd1892202c46e83950d560fa42b9815083071f4c16b819a8247048c38f8183038e19f433d83f8838f060c0e381cb8bde32120e3c18319d21b743e5873d0572254a0c1c1230e3e33a436e85990f96060c62786730b1e32440e3826f07ee35220c1c763007a048c38f85890b321d9c27f8ce90dba15943e5869700421c644c788a311f223341528755070e072c419840b03050a963b384ff007a1a5c4c788a310d622f448a87190fa6066c01087ff05b60a9400a883905b21b9480c830582a60fa216cc6dd19750a9632e867d1b8e20ca12ac71f02471f2c373860d02462d7c5cd8833054a1dbc5e184fb19d2095416286dd18550a963e5860d02462d7c5cd883313721d9c0c686e70cd209543c686030daa1cac2798719209223c41aa875484ab26e43b3818d0b12286c27f832706621f4c6348754824706342ce89a0823f0c9c084cc851ac60fec56f40b78eda1da43ec89d9032d020633a84471a9101262c380271d060b14367811707c5007e2b8900c802b1eec1638015023e1d5416487ff01020c5c3b7801f0ad21d943e1848d0ed21fd4010831b03361d7432e86870cfa1e8c4fa898f0e3e000c1b1890704b601243c085e7129e25244aa838f117a221410985070a0a1d1a024c5690aca15ac0248800803f0c5c3dd82c7002a047c0408313126a02dc3af87a30212) (ReplayFast.packedGroup 6 0xe240cd40bf8eaa0b3c16684510ece1ffc2f080bf080e0bc446a8542817f02043aa82cb03361d0c38f86050ece1e8c05f826f0c4a24043f8851d0ae20ee2137c7550596066c3b68020817f020416487d30f461ffc05c80bf0a320b8416f86291c02240c4a788550f021acc36086bf038a1e9c46b88651066011c1454239858e0ce411c42118fae1e9c359801f17e217143ef41418afe2f7a06fc6f3042102d60408067016a290c54a8a9d152e037c0a08a9f0eca059c6c185cd0ed229644f58c7b1456366c84b826989e640e2127c3ab212d050654b8a430502050206fc081016a2a540338a97153a290c06f8141153e1d940b3876914da0b2c1b1892d0d0628aa0a0c0810cbe2a744c585e10f5a050206fc24f148502d60408067016a15a4093876509fe3bac06f8ac10ae2059c13788bd129e1e041b1826884df049c16582698ed229ca06fc067016a1d94775856909fe049c06f8fd50382059c6c18769002a2fdc4f580eb96460d8c28d81d081bf02d42e6832c816b037c05a80df1586019c07584fb04de19741348e6884fb1db4539426f81022b043d6824f165624e45bc800314e61f5c196818d0b8a3f4c3ac835d00c1037e06f81c104de1eb446c426f80ce03ac06f8fd5038209bc13e874f050300545b380e684fb24e449f89370006242c5ac8aef0a7a27ac5478b79071a26a47ea8b9917a618142a486d9213e25f452b426f8a7a2a1a06fc06701be197c336826e81bf019c07580df09f609f45658605065a00ec0ba85c51fa60ce453484ff057e28ec1648dc716e61acc3728f2e84fb093c03387ad165624e449f893717322de4841890b16b22bbc5e989a9071a067c137860509862e742a48203035a1b64424846d213e07b44638c0b086237ec830897d144909be27d8a330d2209a60258dfb08ea10fc2278bc281bf020427d8ad71592197c30280df0f560cb401d81750b8a3f4c19c8a6709fe0afc51c82c91b8e32345b940df8102181432f89a7049e1d3c49c893f126e420c4858b5915de152413488c709fe140c23985c5190a299c84f80de84d3020416582c914f609564be8a66849f039c11fc32d1bf6020c4149096827f13ec5f586030bea3f4a075ccc10102294c03383af14a21eb40ba8015147a2cac49c87ed01d61dac2b884ff010225ec528837d0c9503ae0408b79173229443d683af1a1229240b387e70a2e1892033c0eb0ece1d5438c8be911d2093c00a87d30592019c19c82ef047d019e38c8be9049e1f4c164876f106606d4033873f0a1e34ac6ce40678e3220cc0da82c917d21dbc12a898f01022fa43b782c9106606d412a866f12f21e8c3eb818d027e15942b88066827f0204304860b0f460b2409f81b504d22bf447c890112062bbc3f88b630a3a2e044a280b906ba066c07f806101b603a47218929003109a635f89110c3909566658d9c849f22441fc4221914623e443589bb0c5504fe0da86c106d2331a075c08101d6049c3b48701027e2a74536800310f2360c2e6901314b214c41c584d0827f03ac09f81270e021da40e0853d13d6360c2e690130006295c298838b10f213420e0c081129904fe3e087010eca19ec27d806d0e761ccc2e8827d182617e2075c0810bc204fc4c58a43152a2a7c54e80eb0f5a2fa453f866b02832cac49c863d00062a643b68a6c827f02040a0813f01d614f45f48155151a2a1454789871452067e3d6866d036a10b449c8b9916f22e7c84189a9071a25cc84281ad0c9e25aa0aac6f90cfa37f465882c081c305840708a248283020409f853d17d22a3454289e5151e059c30387ad02fa28a433e88912126295c07282c9003e0192075c01501d6039a09fc53d17d22902091c375078503ae3eb82c7064a0f4c4d64081810204fc0a080810ebe1d7407587d9032e0954091819e81d704fc04086d503821d8c4f58081027e047c36a81c101d608847c780eb027e020436a81c100821d7c3ae89e502aa14f45478a5716122a1a020c04109fa3242110c081031a04fc36a837e833f020409f86d5044213e43e7878d0ce6271439e8fd307a2093a09fc081209204fa0aaca9f14b22c2454b413f810226e43af813e8293045c1ef413f827e1c644c787610ece1d543ae8149032d05465e183f882931f6427f80eb106602040918593036a170447c8d9d17861dba09fc76101d604fc0a8814920ad054609f875d1585052609f814902a20a9416480eb01ce0a040aa415181d605240738151054905563ae8a9e82a31d8c0aa4149824e294a09fc0810f9e03ac3c78151145614f451484fb031a2f0c0a4906b0b3e33a409f8aed058a3ff43898eb107bd05460a8819f157a2a54134876314e509a60408b091576052405a419f8ec602040a8818d05ee2fdc0cf8a9914ee13fc1c889e5065a26f40a485b10dca3bac624419f85ee2fdc040818d0cda00540758607033e06d4140898b14da2c2454b814912f229fc0e48213109e21e444e886103be036c4e780ff10ce02e45e3887111fe00ac314845b0515084e0da860717322e7c0158629197e0ba420483610a562bfa0e4c8c7114621e443588611c4e0ba20a4c18d0f9e2f0c27d867b137a33a40a4884a833f181c17b80150f1e290c51f83cb09fe0e4449d853d03ba29042248bf282a30204075818d02a22894515832714362f0c7b64151810206340a88a5f152a))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc49c8a730ad62de4557877d06ba070c070c7d7031a018417940a181022b040b380e101022b040b38a31024209f2023c02b008e275c0408ad71476051449c8b9904e62b44090805b8eda29f2023c02b0016011c02d80a10cba19b407b81db145e07be63e86e51ba5076e3eb8151978602fc7248059058a340c80c85951685028631f850b0e9e32bc49c856b1732000c6f1863d0142289c3b68a3482471f5c44d8fd2814332bc2bb874f12722e646f1857516f226a41018869109206b40e2893715de2d6449f87ef118a2e7c0da817d03b60a3439f84b5213e2f1c15b80a10b7a263465a405b8102011c01589db14723d5c142874f00b61d047e086070c16182449c88c3171e07bc04089db0e9e24dc5ac8939110e28e40a8812283df02042048da915190546040835f1241048e0408135134e080c0d6885f112a0bc41b780a1176a0d643cb8295048903866d480f6808f00ac31f800b0a1607bc3a78123127224fc49b8b99173e1fbc5ac8aef0052011c0b3800301c20544360874f12722de426c86bf040621a415a81d51092071435a893715de2d6449f87ef173e06d40ed821919da427c0ef8779056e05942de8494808f02043a7893917322e7c014893715de2d6431f8f5714ce0b2484f804710ea2adc31185b50d6e128425184950e7e18a2023c08114ce1d3c49c8b9f178e33b409a8271126e2d64577909f02c228e449f87ef0c7e011c35b8acf09b61db47b341ef8102276c11080f682470bdc015863f0016142c3a78939127e24dc5cc8b79173e1fbc5ac8029024613640b386c10d7e000c101884910d205440edc1b5051a0ad410c800103e105463b68a2682470204091887512fa29ea091c6b307f202fe3eb867b178613ec4258e48808f02045cf8b990a16169410181d50c0e21a4314828b07fe011c05f8a8d1302023c3118213114502fe33d8d54805700ac05f8a53024605420dfc4fb0cfa012c0df8475083e0b8a0a8c20f149208cc0408a3d149225ec528863f0e9e24e45bc81510ef61df409c81db148e15ec0f7872d0459076e0408a510e9e24e45bc877d0ef62e640ed8a48844336a40b34123805619f410780bf147a294c52482c70442048c119c66b00ba290210bcde5042e33ea091c08112f6294431f874f195e24e437b85750aee2e645bc87d70efa07bc12e826d0e5a387c51f8a4d0df2129c39d806909e6062c09141ef8e9e24dc5778b5912722e640e2836d108a0b441c8889d1b3218440f74221810200ac163867d017e28f45298a4912f6294435981670d7e08cc37c84e51b56291c37b85b5044219ac18b8a4084431d3c5be893712822d6447789b70bda04cc254402b810200ac5118151044221d4116c3b9147d08860408a511492051449c8b790efa19b46578b9903b725ec005850b0bc205643b58dd682a3020452880cf8ed6059a061c3911312095a015c0811492288c0a2893f0fde24e45bc8b990cda02fc51e8a5312f6294400580c3195e1df42b285750aee054412e826d0e5a00ac03f81db0c5a28fc52681dd019e0ffc37c8eb50192148a0a8c9b506d9030e0408a491446051433680bf147a294c528800b02ce1b0435f80c316fa02044bd8a5102a20d9c0dec76d147d05464da84a8818702045118a3d12f6294428587790aee075440e80c3136a1db458640bf94922244511866d01021d3c49c8b7914a202fc52381bd02a2067e43683b882a302044b88a50817f020452880bf195e15940a841598272189c294826d07a903ae15f8018817f02043eb8a510d66059c37c83f900cf13ec33d8732801703ac00a830f017e1d9c033880102d2020405f8067115a065c075801500161d52075c0bf0ece019c40080eb02d103f6028883281d7020405f87a30ece019c40085790eaa03ac2b487650ed20c3c27f8021131e066c3f183631c7d03ae04080bf0eaa019c3b382df0f4620042bc8719032e22b4116871f0c0a002c3e980eb10661a441638a2103520be401087e70442253c287886f05d103ae30288df036a1c82005c2fb12fa002c0cd405d887a08e402e40bf80ce02fc50a40e792fa29c2028c7010f86014205fc0bf002a03ac0738a4281d7019c05f80151baa039e17d80e6817f020403380bf1526290c54a8a9d0f6603ac54f85690eca2fa42b5816702b22a5a075c081153a2a4c3d9898b17d22a5c32f874f127224fc49b8b790006242c5ac8aef135234947ef807d0db2427c4be8a58817f019c791808100ce37545f4853b156e2ac432f8605017e15a43b2876909fe059c7ef83ed01d502fe04086050cbe14ec4c98ab7115a3bd43a7819f127224fc49b8a2f16f2242c5ac8aef05f626a41c6854901fa427436c406780ce0c4c00a80b58fae0634769895280cf02d438c8067017e23a404087670ede1c7c33086050eaa1e8c3eb82df04de20cc84b8b9b07160d741d8887905c202e4173887110d623fc45189c909fe1dac3ec42e19d122cf406d82ff0fa50b7e16582c90806066a05fc0bf016a019c38f8719054b198c15242cd85ce2ecc3c040bf817e13ec05a80670e321c7c30287670eaa0b341ff850d0a36231c451890710d60ba40da883319f60d5401a42cd817e019c05a87190e3e1d9c3aa826f054b20cc140c2390f4d09be30281b515b6209c47c850f114502fe05a80670e3e1c6405f866310661d5416487d30596) (q (ReplayFast.packedGroup 6 0x55c59b406581022b3c56b8ac91472269c7348b0914ce01944838d79026d0196165860517322e7c6738b3715b630c465f82e907d61adc1b080a503aa364417a402b8102006c5648605147229447348fcf050a24e449f893717322e7c4858b590056020434b8ac914723d5c56d84a114a2248404089a7028a368c2d2402b81022b243028ad70a92037c78c8cb50f2e31ac0b18bb50e35006e040801b00562b044ff87ad00ea2b0a015c081003600ac03287651159019601581550056006c3b287ab001601b407b897900ca1eb45298a3b151e05443b287ad13561a5c3d5818d18b2070c53482f3050e02b439f860b017e03262c281a2817f1d940da894510e223fc4c0886f129e21ac44f888506c626ac2f080bf15fa423c3c040bf8eea1b0435f84b91e26155c2ad838f098a0d2a056c1b5128a21c447f898110d62214001884f06c60b2c313862911461b0422d821d0516077c431885705e202b47c140658102006c0158765001629447ab80810f562b5c03689790386019453d82d7017d019604081c30df20b2c0c682d718b20bcc5338087057e019443c8b9f197e0ba41ae80b907be3f24293406583860bcc04386f9113a21840ee80db1d6a019407f81890916032469682530d6100ae01581f10e0208cc040801b03e200ac3b489fb024e085c3d98ab3039228ba10bc081005607c43808693156d084e33e870100f20b1c39d89470f9107c603a802a839325145ae8f20832b0774066402b8102006c3d5800b115a00ac3d68a53032a19f40c68b7f18ae173c141419595a228ec4eb827312062d8c631815194fa0b5c0e180bf9ce60382015c0811f822b3c0158081003622b43d5800b017e0e0c17540bf858e19f46d582b10e0a0bca015c08115ae294400d88ad0f56002c7ab89db0056189c47c890315de2d8c036897903862e1c0c682d705e6299c15f8b03178e29ec05c898510c101b633d81508057020451c89a70a161acc35b86b9017e2a344bc818d05ae070c5c382f314ce0afc58182c914f63d9c0e4821310f2227443081df01b6019407f816501720754174836110de065200dc01b03e2006c015812701022b043b48a73000624e43a7865d0cad00a60408244803700a400d802a805300ac014901501ed00a6014821700561d3c49c8b790ad21d940b3886d0ed23dca014c02b005203dc38087c109f601b403c8e61076500a62f082170056049c005850b0e9e24e45cc8b9f000600a431e87650ed229da10bc02b042e006e00d867d0442090a122c9370b820b0a121c70104671efc028422d80020592110c7012026070c5b58ed91f5d085e040802b024e28e406e82c3028b0d843f940dd8ed202044d38765159e3f0414286b70d72082c40f81271472051449b800b0a1629ec16585c1019f2bfc46140a39fa614ba050c165118d00ae06e80a1157200ac6be403783ba02a4721402b81ba028455c84510146020406e80a1157226ac5618ad7006e00ac005850b1476275c0da814512722e645bc89a91a4a25cc0ea88a7019e33da0fdc0811a7907c65578be91b15037606e80370cfa07be62b8947068d04862e28c5681bb0204005803700560374090887503b504860408a31158216145e180f70242076e1dc8a7281bb028400580370056076c06781ef0a161d3c657893917322de46f189a90efa2fa406e836b13a60f540ea81b50a7e229c67b41db810221d401b802b13b63d5c0ed82850ed63f020edc0810e9e24e45cf8a7b134e1dac56781578d6e055c31141bf8102055e164825481bb10bc4b98a2e8143002c01b80478b0a1f5c0d14037808e00dc33e80a1155e234c6c540a18cfa425c62b8177050500de02380370142028c55c40a1810200ac4758ad113562b5c005850b0bc206fc547866b0e9e18f449c403781421d3c335865d006e011c015800b01ba0b1c4698a8302c231f419c8c5721261b9426e844b19620dec2d640dd8e9e19ac32e808100160b1c3eb805d037e070c0aa80dd12921df4401835d002e0f7c0c2901902ae00642588db104921b8a06ec00b037e224452b82c901ba2de4183881681bb2bbc5ac89a901b9028601b802b008e028449c8b790cfa0b1c0ed8be9068a058443641db858e19f4050893916f22e7c5cc800b0a1600a45f4816110da3dcc31e8b3882c31acc0608166814324e45bc89a9126e2bbc5ac80a10cba19ac06ec4d911220b1c3eb805d0ef61df42b2857506ba085c4c3880314ae07140d68161213e0adc25d85bd002e1e541ef86e50956062c6d58d2d1511028649c8b791352136449b8b9f173200a45ac82c70fae01743bd877d0aea0d740e281c3014216c42de85bf0a620adc2ca828700310286163867d196a1e64372838b1b5632c433c8f7d03f6033202ec67d0d66059c37c8daa806f0204023803700ba1d3a01bc081008e00dc02ec66b00ba2a3201bc081008e2244533802b03b6002c06e8081126e2bbc5ac8161213e24e44898b990592269c05081f11c9209743678fc1159e189c46381af02ca00dc42d8275048611ec35641f18cfa085c81b8d850a41076e02380810d66224453380a101bb2adc02e8d3c81430204163867d0fae1e9c6d5873d151a1b9480c866b01ba1d3c4038a7a808f00ac0058047158602840ed41ef97d203da0edc081158207c432e80f703b607bc55741f1810228c4560874f0242) (ReplayFast.packedGroup 6 0xb5c84b809b14d22fdc1ae838b14fa069c17e80db03d23a2418680b900d20b9c12e887110d623fc44288a3187a048e2828376822f02ac32f80650056015400d800b165624e45cc8bd30ed6197c30287ad165624e45cc8b7901f224dc5ac893f1216152408b84d90db216fc1838798822f032404d8a3e81f31b043be826d0c4d032632f8b2b126e2d6449f890b12721eb405f83671e9502fe5bc87ad0e5a197c302854909861b641f989a481570194015805500362b2c3d680bf015624e205fc01b00161d3c0508fd48157015400d8a4b0056002c001809b14e9028e696859b03160dd40918e2080cb1f5c00580c90016006c02a80650f5a2b2c52989ab02ce3bac01582c70fae027c43c8b671736063416b9097013629a41ae838b14fa03b40d382fd01b607a4744830d017201a40e882cd04ba05942ba857703a9027e0018a7d01371f5c04d403589f633ec625803481372e6c16b8e7280cb01540b3800b00ca197c657874f0aca24e45cc897f1cbd019601582c70fae015400d800b0a16266c5258ac500ca16142e2809b17d624e47ea874e80cb006c5628a4b1336002c01582c700aa142c03289390e9e0a047ea40659dd61f5c2f08b79122618f43f3865d1faa159468187910dca1c4c58b82870a96019204dc1670bc22de4489863d13521f9c3be865d1faa1fec68184990dca2c5a032c16716f2244c00188e5118e26a43f384d9059e15d408b4055810200ac5288ad700aa1eac032809b120e243c5cf887f16ce2e6c84b8a6706ba0e2c16481a705ce036c05c8e888137020400d87ab0ed62b24302865f013e1bcc11b8e3d086207ac04d8a66813f020400580a1151a006c564865f0c0a426c3d58a510146020430289a710f22d9c5cd82d7212e299c1ae8e7307160b240d38a7b05fa036c0f48e8901720b9c4358885013e228a051c08100160284546801b1592197c302909b0f5629444d38b9f110e2d9c5cd82d714ce0d7473982c905ca29ec46381af013f0c0c679409b8a5e3f4c2fa8dc280ff02045cf8b990c0a197c4d3824d04ea247404788c71cc605940d781251649019604080550f56006c528802b00160194483890b12be0324040888715ae3c64564860516ce2e6c16b909714ce0d74739838b059229ec3cd83530aa2231a032c081159e006c56b8f1900aa1eac56486050cbe29444d3802b001604dc71e8431070e027c04d806512ba256c47e807f0b5216fc0518a8d08a618945b38b9b05ae425c35b8a6706ba39cc1c582c9061629ea051c4fb0f4e00d4359871081370a1c05140658cbe38f40ee809b0862027c055887900c9027e040865f04b62a3427d87a7006a1acc1ff8e5f16962772032c0810cbe38f430289a7049a09d44588065151a10d45b38b9b05ae425c533835d1ce60e2c68580f914f6059404f81d080cb11443d3806508721acc47c847d162902ae04089131c7a077404d807f13ba096c35987a71519026e04085bf0f360e2c1cc8c1714cd01fe0408b990b522e7c30289a7049a09d415b88b100ca2a3421a808f118e05945f6819103321adc09a81c480cb11443d3823518d90156040801b14a200ac00580811592197c56b806501020284546876b01021a5c56486050cbe1d3c49b8b59127e242c2a480df15de24e45cf8b9900aa2c943148981094202fc04089a7049a09d448e808f00fd01560408697118a2e6456486050cbe269c0d780bf044a09d404d882b02ca01542048529118e339c055849b0c4902fe040909f16ce299a04dc081036e06bc5cc8ac90c0a269c1268275123a059436288c70136023a050c7d7027e39dc3d3407f9cc61b12032c08115ae1d3c49f890b1e32242409b402b8036002c734802b00ca01fc05087ad159628ec30280bf109e241c0a2807512f22a3c5c38a691366115c60741458dca1bfc635829914d102fe3d6800300b5028603f80650056006c00580a11f9e24e45cc8acb147606d459b86b315b639a45bc8973000629f44d48bd3127e242c3f787d7077213640e28865015a0a2c34a8a8f01d6115414c89b2814300ac03f80650036002c7e7893916f226a47348b9917a624dc5ac893f1216178428587d7017e18142a484c3028a1bfc03a869501d61acc6968caf164a1df409483d5035e0b7405081d4828b2de44d48153030a173c36c85fd09b21612075c7d70dfe1ccc39a84f301d502fe7e78939000622da03fc065037a00ac529801b1cd2292c595893714462bbc0328e7f147a002c14c86ff07f201d63eb80be80cb00ac00d8e690bc2002c2858eeb00ca01d43d68ad114763c840da88f912062ca4577885516c6318c53e897d1596334453484710592079c5808c6b02be0b9410c807f0dd214b208bc1ad02d6215c7f9407582ce3bac7348fcf02fa24e44bb863d146901960b3801b1cd2294c5258a4d1446338c3d68b2b1dba32d43688939126e07940f08b9916f2244c5ac8e5f125e1df458b87970686089a015c0810036002c5288ac91eae2b5c01587ab00ca01d40a240ad827e39242cb86cf058a02b408b90210dfd0516040892080eb020434b8a3900ea21e473f8a6705321bfc1fc80bf827e39dc056c4fb0bba04fa03ac081134e2e645cf8b3715b6368c65f84a106c21692032c08115ae3d5c00d8a511cd2019453d8075120e25f447a40758102019453d8acf14722b244d38b99173e))) (q (ReplayFast.packedGroup 6 0x37c68d827500f60adc40e885f00521df4018843b129e25246f988bd110a3b540958afe80530d8c16586c1003634942be894908222efc442812b1149006e36089e28003020400d802900022924560800b0ed229cc00188791272014c2e68b6b092e036c3f584831d320e2c0d38a5e80a7020455789ff0a7e3f3c542869100c900a60408053005200045608ac300362aec02d8e051dd62af40b3807f1cd20a047dd407f8f5a2cac65a8caf1272151c7b8405b8052006c0008abb0016016c73480a11f75016e040800115822b0c5248b2b1272000c13e4053805200ae023800a80530004557801b1576002c014865d1cd201947dd4029810200045608ac30f5a006c55d8a49132e2cac49c893712822de45ac88ef1a4a01f401482b90b6a15ac4368a1320de1bcc3a9849d012217b2014c08100022b0c5608b2b149224e400181da8003020400d8001005615a401489f915922ac42b5876502ce32bc3f48fd506661c243e1823900a500a604086050cbe00ac093800100161d9401487ab0ed227ec02d8ab7159e025442789070a7e0c3c54689fd1dfa01fc51c8c0f18d60f643c94095810200ac00080290c0a049c3b489fb0596016c55b87ab0cbe002c29f8d93151a28e403fc23903ed016e0408029000200ac093876913f61d9432f800b0f66059c55983ed06c601541ff89c1120623fc5b1895118ea0b9a02ac5210a4e159405c82cc80530204005850b000200ac2b481270cbe1d943a7893900362e645e98055156e2e7c3f6876914f600a4094856d06c204c4086813b0172149c29284b30a8900a6040800b0a1600040158569024e197c3b2874f1272006c5cc8bd300aa1814014876914f61f0c28285070e862b3c55b893f121603740798a67075607e46f69005082501565bc816710da18f4559402b81020004456801b001600ac02a807f012a2ae432f874f1272000c53e8b9917a624dc577893f12161fbc055805b015e28ec0588a69073e1db460b8ad103ba1bac76e40b19a3e07ac3f240af8c0a06d4668405b8102181432f874f1272231c5cc8b7901f2349404f80571176080c42f81d5114e000c49f890b1226142c02d89d115a22734313886d07d6103c0d7825b0f3902ae164897d14d1027e35f857b195d025632f874f127218145cc8b7901f2006c5e9893716b224fc48588c50002002c28584c30a922e7404a8d2513be075402b820b0b76347440e8847115e22ec3cc890502b6027c05580af0a1207b460583ef0a7e10e2057c5050ad612042ac40ab8e86033a04fc00b0002197c3a7801b12722e645e9860516f203e4001893716b224fc48580951a4a277c2dd8d1d118e02ac3cc838b0772027a055c56b135d027e25e8bf6812b197c3a789390006142c31e8b3914e1023e2be85b50a0a15642f684810a7e025203fc0810002291c02a865f003622b43a7893917322f4c5bc802b00fe20c42be896f147d01fe0408a4714a6197c30288ad0e9e24e45cc8b7901f224dc5ac893f1216277c2dd8d1b196a28fc3b68e1880ab02040158001115a006c0058acb00aa24e45958fcf00e30ce432e8fd5058e0cfc50e40558016142c00d800114962de44d4899b156210bc6928055173e07541168003077229d202ac00b003600045258ab100aa19747348fd500cb0b1c17d8339010609ec025804503e6040a02ac99b165624e449b8b79000610bc69289a914ea071448f83b916b216d46ff856b02161252015c081000222b400d800b14a22b2456b802b00aa01c41dc80810cbe1d3c49c893f121624dc5ac80df0c0a152455b906f00ca347412a407181022b2432f874f12722e645cf80550e86398c49f890b126e2d6406f86050a922bbc4438ab714f6346c112807b1056217c03f8a671ece2274430899516e207a4038407f81022b2432f874f126e2d64302893f1216152406f8ab71a36089449c8055041e244c28582f7001a1a5c03285091af202c2032c50500fd00360408ac90a9209d4423824d11762b3c78c906f001a276202ac0811592197c3a789390c0a339c4638a7b0592299c1928e6d03ba3b743b68f188057020400d8ac90cbe0004456874f0c0a24e45cf8b9914a2269c7ab828510ea04f47e384a1037e188a000c08100561f043b2800b0036049c02a865f0ad21e3c000816700ca1a0c2e687690e9a14bc6018431011e241c5d886e50e96407c1c186e2811f181432f8b9916f22e7c0018c771ace231c5e98e5f1cc629ac0d7850707fe30f41788521035a15941b58780811b063419c9097010a430c81c40658eca059c3e080550cbe019448385cd0a5e10c45d886e509061d2c81c901f09e637ac10486950e7501965cc8003166e1da4513400180561f04000818d212e17341348600800302040158765159e002c00d812700aa197c51c8f570002241c2e68b6b0ed214bc06d8a7b086202347e28a670dca3a62000c08114721d9456789a70f820154302865f0ad21e3c2f0850b17322e7c59b85a90d661adc2428a8d130201947e787b5000225944b3896916d61da417881c5011e059406d8a7b022602ec057406581022b3c4d38569126e00a43a182e50c460d84693843280ab106484b80810eca2b145648a331e42240c5b18c630ed229d2015c0650ed6045c52989ab0156181432f80650d2e00ac16387d700aa002c04f887901422a3c5b38b9b031a) (q (ReplayFast.packedGroup 6 0x6e00d8000806708ac000402ba0223da4094800312721d3c500853f151e2a1c014c03114ad009675381ac80371a1c007c9751ebd002e4ca8905052e2762000c00100361d943ec800f0f821c643aa80cf0016009438f87690426066c419802b11310096000801b0eca00844c787d90eaa13ac00785690f1e1c643ff80cf0bc200a44198683049e00943b787d30f6e19844b2896909820d8c0018879120e096c77e8267071e0a6c17e81e902c900a627580cf125a0d8c26040258002006c3b28021001e1c643aa80cf0d061dbc3308025129e1f1c26040258002006c3b287190eaa00844c784eb001623f4052401b804a006c0008197001e000438c800b005600a401a819a80571f5c419806d0cde1dba012c00100361c7c00787190cc20a943b7401b8002065c00d87ab0056009400780010eaa1c6406781c30066066c01a8833036a00dc3e982c90eda1f64139890316c603841724037802e0a6480c8019057e353410282af089638bc12880e2806b026c00540338016003c0e180010eaa1c6406787ff00060d8c43c8029106601b40da89450ede21c443588ff110a387c4c087d900661f4c430889d19e6029c0ef8111073a1172019c2991e2a0a8c00c844b19420afc188820101c500a600080cf0eaa000c43c800f0cfa22443e98861113a036c0ee8531019a3f4c8598c191ef9009600081970eaa1c64067871f004a1f64014883304e623e459489f1198a1632014c001032e009441d87d900421c7c00d802b0f56003c00580330016003c00087190c0a1d54067800306c6241c4ad8037006a00a41ff856513822b843c040378002033c3aa8003120e27c44ad887905961c64302800f0ffe1dbc12d843516ce1f4c1c88d0b1b9a09dc2df83ba80532fac27d8cfb0d2216c47e9832b1b9a0ab401440258002065c00d800f0eaa002c01b87ab00aa066c05180ad0d2a03ac0c285cf074600942fe405590661c6438f8605019e0b2c1b1822f125a1f4c35982990dfe03ac03a8694806f1db4000800b001e006c05082c70e3e065c01587ab0eaa1c64067819b06c600dc3e982d7067227a484b8055027e3aec02c807680ab00040cd80cf0eaa000c43c87d310c2036c1b1800b001e0284163871f0e32063416b83391b6a425c186813f0b9634b403b403796ce003a015c02b001d00963eb8e49058a0dcc0a4401b8002065c00d800b00021d540078719019e008401b81c3004a066c02a8833036a10ec070c35d01c10156005800f00020094019c09b0335009600087550e32033c1b187c7087625240da8025006620ca01bc50b0eaa1ffc2f080cf0fb218f44ad890706521c7a00dc001032e006c00780010eaa1dac38c83a50d2e033c3ff8363006e10ec38f81b502aa20ca01bc6050596000c1b187c7120e256c21d894f1292152406f81b7035e23f445e888501fa14a4091401b801e00043aa8719019e1ffc3b5803702aa20cc1d281b50006179401f884f12b615dc3cc87971722006c2df828f056d00de00080cf0e321dac35f86c10d2e1d5438f8605006e1db43aa80cf0ffe066c2d782cb0bca253c4a481af117a221409140378e321c7c06786bf0d821ffc2bb801b074a1814001890712b6152406f83f3134a0ada007c0010eaa002c007871900aa197407780370e3d01563b2898f1002033c2b4856b0e321d942758021019e1da40cd83630f02253c47e862507fe0152052c7550c4a0ffc05280ce81fb0b2c5f8816506062d82077cbe901de03f2052c76903360d8c02a40658eda1f62019c8910fa5003e0008719001e00cc0778832806700040058719001e019438f8801032e04a4052811703361db44c787d90eaa033c44887d305922fa43b783b90ad621b463e8bf11d36253c37786ed0a0e141443c895b11fa262401981af08b218aa0a2c4ab04ce0e5c3cb411780021d5438c80cf000621e43e3894f10de2cb44a281a910662244062c7d3032a2272052c719019e00846d480ef018a20ca032c65d0c7e00de33086630ede01944194031800621e418a864111390016067800312b61e64002838b005311fc3e9400f825200040cb88010e32002c014871f028a00843ec898f001e00043aa8719019e1ffc0058031129e252447e887b16b209cc70f89c1106606a40d788910fa60b244c488a307d600dc2da8c7d0a0e3f943768032806f142c0a38037019900c6000819f019d003e0948001032e20043aa8719019e1ffc005850b033600c416583630f8e10ec4a781af11fa22f408b89c1014a0fac448800f106e28343e941458eda0004005871900521c7c0cb8755019e066c0018879022e19f444889910fa6077444e40c5858e19f40b040818102031209fc081046104f604085de827702042d341378102321a09ac08113f902ce04080b28263020409e412b81023c62094c0811159049604088f4822f020443a410d81023d9a085c08110e5040e04089a681e7020456740dd8102299a067c0810f4502ee0408a50815f020454e40ab81022b2204ac081156d02460408ad680ff0204546407b81022b0202dc0811471014e0408a7a80530204456819710021d543d1863f005200843ec883b18fa0af430282cb00060d8c18a892d120e256c21d854913b2037c68d81af10b900a60408197115a200428586970eda020430287550f461ffc0cd82cb00060d8c483895b0a92) (ReplayFast.packedGroup 6 0x29d4342800b00da2cac333823f144d01b63d6893900da2de465187a680ef11a40018939165619943338031070900de03b8035000a00043eb803714a602ec5258a3f14821eb4332874f126e2d6468b85250a4209ac3e88b13084a122c04582b31e8900de00287d700ee00d40008083159602444d58a7d01da2a3c00183630cca21e4483853d153e09ac3e8821505ae1494215848b003229a401b81d90172022c1438a3b031e2b44580860d03a2096c1c782d8810701dc01a80050002020c029807f0132026e29e80ae81331f5c292852104d61f4458984250916022c079826b0156085401b80dd1612016a041c0050fae01dc01a80010f5a020c4f580031272256c0c68b2b0bfa19742d8800b0f2a382c29e8de881071f5c000852104d61f4421280190916020a045c6c90dfe1ac41298f5c81071f5c011818d097e00dc0ec86031f7a091c38e865d0d6201b45954077800a000403ac4fb0fae37942fc818b1fa62f1402bc2bf04b101563eb80931ce62e6a01ac005006a00043398120807f19cc19b86c91e3a064a01ac3b9006a0014000803f153e065c29e804b151d00fe002803f019e1d540cd8003120e21e4165871f000201543ec80570b8a1f5c0c68c850bfa1f4c0138b01113a02f4162883303ba0ce47e140578b8a0e4415340558b8a00040cd804b00021b243eb80cf0eaa000c43c82cb0e3e32143e98391160220cc3438e0f067204fa01fc035000a00040258a0900020014025803500aa0004002804b0ed61f5c2e280350f5a015c4bc806d0e9e19744f58c85031a0b2c00183630bfa21e44ad85650b16009c20882c5017203fc06d8e5d007e2f14716873480db24e449f89370006242c5ac8a75144e0a7c53b4057800a000402b8bc50b16062c7104057858e000434380050fae383c85e82ad212d012e3eb85c517d6012c2c58bc480ab0704057404b8fae17145f58259058a009a023c6670cca28a201bc02303b21a1c66a4035808e0012005c6c901d500160058035000203d400240358016012c00080050f0a20040cb85b5019e04a401a81ff006e066c3ec80211ce631f474d86e50dda1bbc4ad8799071638ac3c2867317c641c43de828904f201a402a81a506b6047408d8fb280ab0bdc1de8222806b20043aa80cf11221f4c50680350335012e005804b032e00140948055019e20043b385790ed600845ba894f10f60ee41638755019e0004339819b0bca06a40fe80c480ab07fc15e404b800200147158129009607fc1dc89e080970014000867303dd00d63c28e73145a0b1c3398be30eda251c24780170032202401a817f078e1c5481040358f0a28b4031867320e21db465889ee8017001419e8129001607fc0008035000900de19b89331b5900d671589790f0a19cc4f08be31ce6424c00b80e5077214c42d6817103020d6c07f893301a62c7a005c001000a002c4cf8a148017000400286730f0a28b48498339030e034c0728100800b04a40008005001607fc01a8755032e066c3b38801019e0b7c4be803712b62de43b6802116e900de3e980cf0af220cc38f807d1a3a1db43ec80211076031c3068b75072e2fc44a785010a06317c0bd4035800a3bd4094800b03fe001401b804b1562291c51786670e9e24fc49b87ef12162d645778ab1145e199c04a853d01ce297472885e3213e06c471c8034809704a4002800b03fe14ec01bca43152e29b451586670e9e24fc49b87ef16b22bbc549807d1456199c057853f12fa296434785e3213e06c401ac2670a5a1fda005c00500160004163876710021a1c29c876f0672020c510804b05f60684106808b02961084459400b800a002c77a4033815e000c536400b800a002c19d8341058e000434381290a7600d44ae87ed0e9e280401980e70742011201ac00b000a0cec29d876d1b9602540008b19071600ce1a082c70d0e28540738339008a0aac0ae808b134613dc0a5400b8252002c5588a47012a29c400189390e9e280401882fb14b9002e002800b16f500961f98994801704a47ef800b0a7602ba005c53b00062a5c49c874f0062285417d8a58800b002c09480010eaa00140ff819703361db4010883b0336200411e80ce800b065c094800506821c7c40087ff019e142c4be87d30eda0b243ec80211076183463e803312ba256c43d88bd16f2244c69280991d4e009435586a900ae215c1f88291106e02a4180403398fa1834164807d1a3a26540a28397044a00944a7895110de22f440585090d560a4c130836905c90096692809900490016400819b019e000c4ad871f000a1f6441d8905062a2162002c6870d92168c1c9800480371dac53b400b8002002c55c90111af9002e094801b03fe00040198131012a02ac02d9011006a199c49f893712162d6403e876d01e633140054033800200cc808876d006e2ac45008ab3145e1d3c49f893712162d6414f4037800200cc3b69011006a24dc5ac893f1216157c29f89d3053e2a1a01ac74f0a7e274c3338a86806729d451386670e9e24fc49b890b16b20a7c53b86c9193e2782015c1fb0129006e00d8a47192e4044000401b803600043438095001e108c0fd401b80660004244802b003610947398129067228b40698187006a14940b78acb151e15943598665195d00d619c80d3030e14940b787290aca1644359838b0ef632bc4a489c71401)))) (q (q (ReplayFast.packedGroup 6 0x199c1808b410c9100b61b1856b0f6614ec0168b7c80471f0c34382c70672123418d8bc5030e02140228a14801f047c002878f024e300c3e187690eca15a400090110046003c40080cf0fb200840cd856b06c600d43398be3149e23248028e90806b033c3c08949110a2544405819b0fa61ffc38f860d13ba1f8c2f385070a0a13341ce824113aa0d5a007c02300024044007802a80471f54002400f8002001480887c3001e19cc5f18a4f200a42dc00c400f8002001408f878f024e300c3e187690eca40444f0800310f2241c49c800f0abe274c73d860d008e1d3c3d98135150639447188b410601003e16382a1178a053c4e140058002003c01a8005004600dc02086d70b9e00cc043867317c640dc76f82c100c6109c38b8f150c721954658900e8083173c0198185010e1f5c3398be30582018c2fe8ec91e2a010201bc0230fae19cc5f180191f2a3ecc4a5894707ee35d2011c7d70ce62f8c01b90190032195401188b8806f1f5c33981850b9e17f42988e4907ae05cc6ec400f800a00dc38f8755001e00d4000805705be01544cc806480ab241c018876f12fa01543e9883303ce19a405b405780020014007805900ad00de0078035000a01b401b8001000a003c0188a8f00ae32f201bc00f006a001401b806d87460164031c5cf030a1f5c0748edf0bfa05e427c8143027501662e781850fae1c342fe90b1204100de01b800f000a000402c807f00ae026a02cc00f000a00043d687d7031a12dc15f806116060d745db89a10cba131a02bc2bb00ae392416287d7031a417403083df00323f4c1e2405785761f5c3e885250032005c15f80fa806f0014000800f00631a143eb8075007600a473983cd1c9d00a63eb832d031a01847e9400f8052066c3aa800f006a00140008033030a1f5c067800310f20b2c38f81970b9e00c476f80e9006e17f427c82c7061a04ea018c5cf030a1f5c38f819705321c342fe87d30b36354451688328053003c044800500021f5c0148acb14a600cc547853d153e0b5c2e780e9053212fc011853514d2018c2158b13145a2b7404b8a3a8053003c0028029147e00c45218033198100c605d8a4b030a1f5c000829d1482199459589370b9e0a64577870d0bfa28f42cd8e7f145a288a014c00f000a00d400080290062015c05780330381015e3d68077006706143eb860e806306143eb850b053a00c405585cf0e1a17f42cd8e49058a28b4019835d0b2a14c2019c9790106016a018c7ad000624e4595865d030a1f5c2e785fd0aca17940d483d6805306143eb80290c1e27aa014c0530f5a29d40c287d700020a7402c8b2b0b9e24e42fe8b790aca392402b877e801f00a40cd8001000a00d43aa8033019e000c43c836305961c7c0cb800f0ece15c401b8687006100de41989791aa22e1c3e9400f800a1f5c00080350eaa00cc3b780cf0006256c483836305961c7c0cb80370aca003c32e8687106601b43ec802110761834756825b13e2153c3c084350f36253c1ca88bd0a0e05ea036c59b178a39243eb86ff1b2e13cc2f78019049601b201bc0cf06c60b2c38f85250a4209ac3e880b9084a10ac24582e7011621c4435886f0fb2008441d880b129e183434685c08067033c1b182cb0e3e065c342829d0ece15c4018c00b0fb2008441d81c70c1a153a014c031005201fc04d8001000a00d401b80310052024405d80331c920b142cd8bc50f5602ac007868712f2016c049835d031a2e1c1ef80dd076e3d24318809681271a1c02d850b00a60244041c2cb02062e1c06e8e7f10f22e7c4438d67197e0b9c67981ab02260f046dc400f9c920b142cd8bc5001d00ce055807f0cca1d3c49c80830a7a00ca041c0ab00fe19943a7893715de24fc48580530b3639245e2808306ba024c343897900b639fc5c380dc81270b143eb800b03c6073409240838b362f14055807f0cca1d3c49b8b591272221c5cf82cb197e06a41eb868700b62ed43cb879906a21b9409585b1047601b604e852e805300c401b8565000a0004014897b14a6292c51f8a410f5a1994657874f00da1acc49b8a4d15de1f5c37f853d03a6290c5118e491cfe365c0e58a3c805300c401b8565000a00040148acb14fa03b4547800306c6199443c8b7d0a7a1eac54f818d1c92008c162800f0d0e25e451d8c5908e229a406d8b0101fe0e2c28f8dd90c75003e724800f1f7a168c39e8b8316aa17bc79a4029806200dc014800480b329d43328a6a80531eb42b2800100b20b2c1b185e508222df40d480b90cba0f5c2348b3d0cca00a202cc7ad0aca29d453589eb0cca39245be8057858a0d743eb818d13d241741ef8a27064e0e2c5fb86fa80630014000829d006e159401a80311596294c53e8a9f09fe02441b186850fae002c568860d0b8225243c0832d0d66015c7e94031800a000401a80310176014c14e80af09fe0b2c0558685001604ac079892b120e24e44ad80590e9203cc05589f1086205d46fd812480b31d3c5748667010500c600280370aca00d40188a4b00020a7452184ff147e25ec3d686850aca1f5c0058a4d0c1a01b43338a2301260b1c3d38211027601645fb818b194901b63d68b2b195e2df449f893706ce242c5ac903d0ea100c63d6806d06c62df4001895b0f5a00c419681750b623dea018c7ad0cce00c4041c17500760ce4512406d8002) (q (ReplayFast.packedGroup 6 0x1acc02b805901ee01543a78caf126e15c45ac8aef00a101660008d2d0df219f44a38be3196241c400c80cb0231015e00080530d9a3a0c696800d00060c7c02287d70316429461f83a90e4a2012029c00d0eca010402980558f5a3e2a029c76b00061d94006804100a603dc02b80450d2e1d3c49b8b5915de014402a800911b10146001863f153e29b40288a5880af0004006831f016a0112029c67d058e0554060405185a2030a023ce090001011619e800280832fa4001c0030faa00040068003142a0c3c00e403986ce1e02019c001005b0cbc008400f804629cc07c836c80070004007809100a602ac001831d00b60144057802d0066037458480f30a7a002c03f4033801e014401a802c801f003c0288ef5153e236427a8000802b00040c683310209003e000800f00060c7400a801d0002003c32e8003063a081a00ac047150e19c4519400f8072014459580410006003c01a800880171a14019800a801300043d68b2b126e2d6400a8331007600241d6400f800224e45bc80f100020c743d6831f001e06cc3ac835d0089003e00087ad001e1acc18e8001063e3e6c75582a90dfa0efc1764039965624dc3d6804100ae178401c80510006012c1d383ac801324dc5778b5912720e440048ae880af00040eb80518036000a020c0030082000453a8667063a289a020c7ad00062cac49c8b79001a29b4020875906ba0154000831f1db6011615482ec8083000c0068fdf009627aa00dc0010662348a006c72f000100162c0882e800700340018005015e000429e801d00fd00160028003001a1eb454f80010a7a00745474005800a000c00680ab00a6024403d8045015e0374302865f0bc20b443a78939126e231c27f8038800b000c02885e1000a2aec5618a73132e297c0208939126e2d64577801b00710106000874f003a3f5201cc39105a22d645778041136d001602885e1000600340028acb153e26ac53e8a690c0a197c01c82d10e9e059c49c88c709fe0122002c003001a0014000801d08d101066cc8b910081001602880570bc2197c595893917322f4c26180c9000a01240b340578006003402a4049800217143eb818d066201242fe4055800200744f540518002000c00680f08083262428940398c0a197c3a7893917320e6c65785710009000e001803580020c7c05a40058cbe1d3c49c8b990c0a2de407c8937195e1df472f83670ff6101c0d6851104c9000e006802d001a3cc40068ef5000a39a40948fcf12722e645e98937127e242c0068fdf1e3604a45bc872d16b2010400180c90ed6372a002c00505f63f52002c00d1dea0034798800d1fbe04a43a7893917322f4c78d81290e9e24e45bc872d126e2d6449f890b022a03240018347152614bc0028fa8801b0034012c5d70001006e00a80c914be38ec1c88008801b008c094800d008a00947e78e69127224fc49b89410fda2e645bc88c512162d644778bd3007200d453a8a5514fa289c5388a73079e130c66289ed1a3a37c42b585b50db204cc096801a807339a40948fcf12722e645e9893715de24fc4858b7900a200e45658a6915720ff451d89b30c0a0b4404f883113da31ac58081c50996133201cce6902523f3c49c8b9917a624dc5778b59127e242c01c8abb146239fc52f403996f204a439680551562298401c809f1062346c1688d990b7201ba02acb790e5a000c5178e7f14b901460008e6902523f3c49c8b9917a624dc5ac893f121629d452a8a7d144e29c453989ed1a3a01f436c857d16fa0d7477f4045825202ac029809100f6025406e810d0cbe1d3c49c893716b22bbc3cb8d1b001100960068025002601c401ac1290e9e24dc5ac803515862abc52f839116e100d6094874f12722e645e9893715de2d6449f890b16f200d41b28367008a2b2c5348ab90c0a0b4404f8dff0162231c0ea820302ca248c37a40458252032455885b50071004e00080d51c2a16440098a0e804b008c0948a751306295453e8a7114e6181432f874f013e24e449f893712821fb45cc8b79118a242c5ac88ef01f2152468e86d90afa2df43f38cad026604b43b585b50037023c325400d8252006c055809100f60254302865f0e9e24fc49b890b16b2037c0068024808304a432f874f126e2d6476e879703ba0e2c184400d8122014c3a7893716b2346c49f890b1272244c17b820f001a00043a7893716b202443b58b71071607d200dc01b004b00041548f3e8037000401b8fd502521d3c49c893716b224fc485801b13c200d41ae816c803704a400d800117322f4c5bc832102521944249876b02ce3bac020877d15762b0c55e836706ca1524012404180022de45cc812911da2b145688ab301f2000a00dc001064229cc476801a806f010c000403582521d3c5be8939127e24dc2b5857712162d645588993157202fc557402385b6000200ac3951349003e436877b0ae22a4a002c43f08863c5423f400396f220c468d89de8003000400a83130211000608f8005024e1d942b4878f00021da4601800f0006033c3ec802103361d9c1b18571006a008c002800100f200da001c0050faa003c08f80050002008c001802d815e14ec04a40238f8619cc505901500a23034527900f1639000e0028765024e1da40078f53023e1e3c60185690002008c7ef8f1b005a2974001890710f218340168a2f1ca2) (ReplayFast.packedGroup 5 0x160278003005a1c640cb8801025215ac2da80370eda001201bc003009e065c3ec883b186900b61dc8003005a00dc0cb819b00a61f4c01e80551066000c38f81e70e32198c1c8876700921f64010883b198a2c2c48383131732102c01d876e80ab0044029802b006d014e01a8036805b00b401bc3b9000b000c09488010e3e1c6430281970336047c3e9803d001a1d9c02a8451006e20cc33181e700a625744ad8c5f117a2de463586490a02001437888aa80ab000c0a640058006013c38c842f0009014e027800300a21c643028141043e0e4468d807d0f32099c12688b1000a253c62f88bd093e22d45d740058006013c0288719000a1cb40d6405180061ffa027c003019d00be5e2802e8003272c0004045863a0002021c8fb0001010675c800080673a0c00040239d9e000200ec0230375004e1b8800080230cbc000400986620002001c009002225e400080031e160dc450a818d0fae005403080e9096d0046000800312fa0072004c00100063c2c198837100861e9450a40038002000c00480110026010400e853d008900260008043006600240468a14808b28a418c8a56808335b451540098002047c001831300823aa400e8979009e00243d687d7031a0112008c00100060c4c008404f80b60c6406e4045820a03a425b82bf07c60f841ae8e8307160de44d040418012000c1898013005700040c690970f4a00ac0bb83b71d0613e477d89a0805b17143eb8585070e2fac3e88b130a4100ae000827f0f49004e01a80098002000c08f8009003a119a004c001005a03c2001c003001202bc02081c08013009400180410055000e00080030026002402086730e02282c69f8051142a3ae402781cf06463af480940138012000c009813d00120144001867302420112028c00100a200240018673008e1e1403480d71d2a0202028c0010006002433980470f0a01a406b81b8809b000433983348073034400040138ce6011c19b875b07690026006800900821f5450a400f8aee00e2004c04100260154028804100a603dc3a7893916f22e6400780030026013407b897900ae28542b88b8700122a7a02bc56500ae04842e28b0e80af059c3a7893916f21df41b28367173240a449b8b59026e3b947b580b30c0e2bdc0ac85290792346c0d6896d069d014e00080130082000c197867d058e28540298a4519e9014e00082c7000619f419787a500023a0c07887d7031a13e472786028027004c028813c8027000400985d70251004e0208053129e1fb43a7801301ed014e0008051082a1f9a007c16720521f9c3be813914ee29cc3038529001d014600187650ed61a5c020800d00a6))) (q (q (ReplayFast.packedGroup 4 0x43e981e716e6331416982d5120e243c4678b79122621543c086ab0d52098c23c847d0cb2001c178851d10b620f422d825f003a086a011c76d0017000c0278051003600443b384ff0336065c38f800b0fb2008441d860d18fa200401a803d0fc6060c45e89490b7e245400783e88017000c00280451066006c008819b032e1c7c011803500161f4c01e897903ce0096001804f0fae1d9c2b884ff031a00e401285b10bfa3b7c27c813a8047000c0114025809e01441c887d70012063400a80db01d2324c25b887910f60afc46383e306ba0672011c767100205a43428f2d0086008a00dc3b900061c7c00280451066065c00d810b00961dbc334897903360e9c3e981e70ed61f64662890f10fe324c06d801480370ee40018011000a011441981970e3e066c3b587d9004220ec00d880100960e9c3b787d30cd23e7200dc00300a2013c30687670af22dd45ee89511292202c5ac86ab00fa09041a4846508e62fc2008c01b000b000c01287670e3e1c640028011005a20cc331819700521dbc3b687d90042102c47c8009016a2ca466287d28053004c014402d802608a2008c003002220cc01680250ece13fc0cd80050e3e1c643028197006a1f4c01e839103ce231c49d88790626324c06d803b12f20052008c005002200d40154025804a) (ReplayFast.packedGroup 3 0xc08f80210002002c02e86f90d661db401e819b0fae019c4bc8765032e1f4c003800d002a009407481dd096e1c2c32d8e8f138a094c27c903a8017000c010800d0ece000440085391b521dba003c0050b8a1f5c004818d1dbe17f427c802700660b1482e4005800600343b3880102d22fa4000c0010faa000c0278051000215a4400856b0f861c7c3b287d90c1a00843b4830f033600f4006876709fe007c3f188bd00e6252446e89151bda003c3c08365021e125c3d480190dca0c12000c00300a2013c0cb801b0046008441d8c7d10021c7c3ec860d000a011441980110ece15c427f800b06821864018876f0cd2)) (q (ReplayFast.packedGroup 2 0x1ac6068041000e002409e8013002e017c08e80d9005d0026002800300021db401f40038006013c005811f001a1d9c003857109fe000400480050fae01ac3ea818d11d2003c05c851d11a2253c3c0835d20ba0f743d282bf12f232dc25b400f831a00040358009020e04bc4bc84b7212e0e84015400b809e) (ReplayFast.packedGroup 0 0x50002000c0268673008e00345f180350faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457864 : (runProg 6 (evenMask 217) (s2457864,get4 s2457864 0) p2457864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h76 h96 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457864 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1694,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z303 71),Z3582,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),Z2683⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3782,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R Z1346 u59 59),(R u57 Z2072 57),(R u120 Z2837 120)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3910,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,(R u96 Z1520 96),Z2348,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4014,Z977,Z977⟩,Z1731,Z2554⟩,⟨⟨(R u1 Z373 1),Z3625,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2707⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1403,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1562 96),Z2372,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4051,Z1022,Z1022⟩,Z1775,Z2601⟩,⟨⟨(R Z443 u12 12),Z3686,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u96 Z1200 96),Z4151,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1968 7),Z2771⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u44 (R (R Z2245 u12 12) u43 43) 44),(R u57 Z2927 57)⟩,⟨⟨Z873,Z3952,Z873,Z873⟩,(R u96 Z1618 96),(R Z2404 u43 43),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3534,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1063 6),Z4071,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,Z2650⟩,⟨⟨(R u76 Z501 76),Z3741,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1277,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R u125 Z2318 125),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z902,Z3974,Z902,Z902⟩,(R u96 Z1638 96),Z2435,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4000,Z947,Z947⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,Z2688⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R Z2086 u43 43),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z778 76),Z3916,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1532,Z2358,Z3200⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z4036,Z986,Z986⟩,Z1742,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3641,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,(R u96 Z1408 96),(R (R Z2168 u105 105) u122 122),(R u120 Z2900 120)⟩,⟨⟨Z845,Z3936,Z845,Z845⟩,(R u96 Z1566 96),Z2378,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3505,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,Z4056,Z1032,Z1032⟩,(R u107 Z1783 107),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z451 76),Z3703,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1220 57),Z4156,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1976 7),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z674 70),Z3873,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1439,Z2280,(R u44 Z3069 44)⟩,⟨⟨Z880,Z3958,Z880,Z880⟩,(R u96 Z1622 96),Z2412,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3550,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4076,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2657⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3754,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R Z1293 u58 58),Z2016,Z2818⟩,⟨⟨(R u71 Z720 71),Z3889,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2331,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z913,Z3978,Z913,Z913⟩,(R u1 Z1647 1),Z2443,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4004,Z953,Z953⟩,Z1717,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3598,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1903 u69 69),(R u120 Z2692 120)⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,(R (R Z1374 u89 89) u123 123),Z2122,Z2850⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2362,Z3220⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3472,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1746,Z2583⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4141,Z1163,Z1163⟩,(R u70 Z1947 70),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3840,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 (R u76 Z1413 76) 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2904 120)⟩,⟨⟨Z856,Z3940,Z856,Z856⟩,Z1571,Z2382,Z3270⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3510,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,Z1799,Z2639⟩,⟨⟨(R u76 Z459 76),Z3710,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1229 57),Z4161,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1988 71),Z2784⟩,⟨⟨Z682,Z3877,Z682,Z682⟩,(R Z1450 u61 61),Z2289,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z889,Z3964,Z889,Z889⟩,(R u96 Z1627 96),Z2416,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3568,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1077 6),Z4082,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u108 108),Z2667⟩,⟨⟨(R u107 Z519 107),Z3763,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2043 120),Z2823⟩,⟨⟨(R u71 Z727 71),Z3899,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1508 96),Z2335,(R u125 Z3155 125)⟩,⟨⟨Z924,Z3984,Z924,Z924⟩,(R u1 Z1658 1),Z2464,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z4010,Z973,Z973⟩,Z1724,Z2541⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2701⟩,⟨⟨Z607,Z3808,Z607,Z607⟩,Z1384,(R u44 Z2130 44),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,Z2367,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3483,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,(R Z1768 u43 43),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3668,Z421,Z421⟩,⟨(R u120 Z1193 120),Z4146,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1952,Z2760⟩,⟨⟨(R u6 Z653 6),Z3859,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 (R u76 Z1418 76) 96),(R u44 Z2234 44),(R u120 Z2909 120)⟩,⟨⟨Z868,Z3947,Z868,Z868⟩,(R u96 Z1614 96),Z2390,(R (R Z3290 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3519,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4066,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u44 Z1813 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R Z2300 u61 61),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z896,Z3968,Z896,Z896⟩,(R u96 Z1634 96),(R u107 Z2421 107),Z3317⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3574,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,(R u120 Z2678 120)⟩,⟨⟨(R u76 Z564 76),Z3775,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1327,(R u120 Z2051 120),(R u120 Z2833 120)⟩,⟨⟨Z735,Z3906,Z735,Z735⟩,Z1512,Z2341,Z3178⟩,⟨⟨Z929,Z3988,Z929,Z929⟩,(R u65 Z1673 65),(R Z2482 u108 108),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z939,Z3997,Z939,Z939⟩,Z1696,(R Z2487 u108 108)⟩,⟨⟨(R u71 Z308 71),Z3585,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4105,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,(R u120 Z2684 120)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3783,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R Z1347 u59 59),(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z772 76),Z3911,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u96 Z1522 96),Z2351,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,Z4032,Z978,Z978⟩,Z1733,Z2560⟩,⟨⟨(R u1 Z376 1),Z3627,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),Z2710⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,(R u76 Z1404 76),(R (R Z2165 u105 105) u108 108),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z824 65),Z3933,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1563 96),Z2374,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u107 Z1777 107),Z2607⟩,⟨⟨(R Z447 u12 12),Z3689,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u120 Z1202 120),Z4152,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1971 7),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3864,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R u44 (R (R Z2248 u12 12) u43 43) 44),(R u57 Z2928 57)⟩,⟨⟨Z875,Z3955,Z875,Z875⟩,(R u96 Z1619 96),(R Z2407 u43 43),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3545,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4072,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2651⟩,⟨⟨(R u76 Z503 76),Z3742,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1280,Z2005,Z2804⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R Z2324 u105 105),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z903,Z3975,Z903,Z903⟩,(R u96 Z1639 96),(R u44 Z2436 44),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,Z4001,Z948,Z948⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z313 71),Z3594,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),Z2689⟩,⟨⟨Z586,Z3789,Z586,Z586⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z2844⟩,⟨⟨(R u96 Z781 96),Z3917,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1534,Z2359,Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z987,Z4037,Z987,Z987⟩,Z1743,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3642,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3835,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u76 Z1409 76),(R (R Z2169 u108 108) u122 122),(R u120 Z2901 120)⟩,⟨⟨Z847,Z3937,Z847,Z847⟩,(R u96 Z1567 96),Z2379,Z3264⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3506,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1034,Z4057,Z1034,Z1034⟩,(R u107 Z1786 107),(R Z2619 u59 59)⟩,⟨⟨Z453,Z3706,Z453,Z453⟩,⟨(R u57 Z1223 57),Z4157,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,Z2281,Z3070⟩,⟨⟨Z882,Z3961,Z882,Z882⟩,(R u96 Z1623 96),(R u107 Z2413 107),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3563,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1846 u108 108),Z2661⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3756,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,(R Z1294 u58 58),(R Z2034 u56 56),Z2819⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2332,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z916,Z3981,Z916,Z916⟩,(R u1 Z1649 1),(R u44 Z2446 44),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z4005,Z960,Z960⟩,Z1720,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3602,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4115,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2693⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,Z1375,Z2124,Z2858⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2363,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3477,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,Z1747,Z2586⟩,⟨⟨(R u65 Z399 65),Z3656,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1164,Z4142,Z1164,Z1164⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u6 Z647 6),Z3841,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1414 96),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2906 120)⟩,⟨⟨Z858,Z3942,Z858,Z858⟩,Z1578,Z2384,Z3276⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3512,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z4062,Z1043,Z1043⟩,(R u44 Z1801 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z460 76),Z3713,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1231 57),Z4165,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1991 71),Z2786⟩,⟨⟨Z686,Z3878,Z686,Z686⟩,(R Z1451 u61 61),Z2294,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z892,Z3965,Z892,Z892⟩,(R u96 Z1628 96),Z2418,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3569,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1079,Z4083,Z1079,Z1079⟩,(R Z1850 u108 108),(R u120 Z2674 120)⟩,⟨⟨(R u76 Z554 76),Z3771,(R u76 Z554 76),(R u76 Z554 76)⟩,(R (R Z1320 u89 89) u122 122),(R u120 Z2045 120),Z2824⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1509 96),Z2336,Z3158⟩,⟨⟨Z925,Z3985,Z925,Z925⟩,(R u1 Z1659 1),Z2470,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z4011,Z974,Z974⟩,Z1725,Z2542⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2703⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,Z1390,(R u44 Z2132 44),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z808 1),Z3927,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1555 u32 32),Z2368,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3486,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,(R Z1770 u43 43),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z427,Z3670,Z427,Z427⟩,⟨(R u96 Z1194 96),Z4147,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1958,Z2761⟩,⟨⟨Z656,Z3860,Z656,Z656⟩,(R u96 Z1419 96),(R u44 Z2235 44),(R u120 Z2910 120)⟩,⟨⟨Z870,Z3948,Z870,Z870⟩,(R u96 Z1615 96),Z2392,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3521,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4068,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u44 Z1814 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,Z1269,(R u71 Z1999 71),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),(R Z2301 u61 61),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z897,Z3969,Z897,Z897⟩,(R u96 Z1635 96),(R u107 Z2425 107),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3575,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,(R u120 Z2679 120)⟩,⟨⟨(R u76 Z565 76),Z3776,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1333,(R u120 Z2054 120),(R u120 Z2834 120)⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,Z1513,Z2343,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z931,Z3991,Z931,Z931⟩,(R u65 Z1679 65),(R Z2483 u108 108),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z3998,Z942,Z942⟩,Z1699,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,Z1880,(R u120 Z2685 120)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3784,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R Z1348 u59 59),(R u57 Z2081 57),(R u120 Z2839 120)⟩,⟨⟨(R u96 Z775 96),Z3912,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1523 96),Z2356,(R u125 Z3193 125)⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z979,Z4033,Z979,Z979⟩,Z1736,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,Z2713⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1406 96),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1564 96),Z2376,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z4054,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,(R Z2615 u59 59)⟩,⟨⟨(R u76 Z448 76),Z3697,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4153,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u7 Z1973 7),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z876,Z3956,Z876,Z876⟩,(R u96 Z1620 96),(R u107 Z2409 107),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4074,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1835,Z2655⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3746,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R Z1291 u58 58),Z2011,Z2806⟩,⟨⟨(R u71 Z714 71),Z3887,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2329,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z905,Z3976,Z905,Z905⟩,Z1640,(R u44 Z2440 44),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,Z4002,Z950,Z950⟩,Z1710,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3595,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),(R u120 Z2690 120)⟩,⟨⟨Z590,Z3791,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2119 44),Z2845⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3918,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,Z1545,Z2360,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3454,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z4039,Z992,Z992⟩,Z1744,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3644,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3837,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u76 Z1411 76),(R u107 Z2214 107),(R u120 Z2902 120)⟩,⟨⟨Z849,Z3938,Z849,Z849⟩,(R u96 Z1569 96),Z2380,Z3265⟩⟩,⟨⟨⟨Z190,Z3508,Z190,Z190⟩,⟨Z1035,Z4058,Z1035,Z1035⟩,(R u107 Z1789 107),(R Z2620 u59 59)⟩,⟨⟨Z454,Z3707,Z454,Z454⟩,⟨(R u57 Z1225 57),Z4159,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1442,Z2283,(R u44 Z3071 44)⟩,⟨⟨Z884,Z3962,Z884,Z884⟩,(R u96 Z1624 96),(R u107 Z2414 107),(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3564,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1847 u108 108),Z2662⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2040 120),Z2820⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1502 u32 32),Z2333,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z919,Z3982,Z919,Z919⟩,(R u1 Z1653 1),Z2459,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z4006,Z966,Z966⟩,Z1721,(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3603,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),Z2697⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2126,(R u120 Z2887 120)⟩,⟨⟨(R u1 Z802 1),Z3924,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2365,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,Z1749,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4144,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1415 76),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2907 120)⟩,⟨⟨Z860,Z3945,Z860,Z860⟩,Z1579,Z2385,(R (R Z3288 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,Z1803,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z463 76),Z3725,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1232 57),Z4166,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1993 71),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R Z2297 u61 61),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z894,Z3966,Z894,Z894⟩,(R u96 Z1629 96),(R u107 Z2419 107),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3570,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u108 108),Z2676⟩,⟨⟨(R u76 Z555 76),Z3773,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1321 u122 122),Z2048,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1510 96),Z2337,Z3172⟩,⟨⟨Z926,Z3986,Z926,Z926⟩,Z1661,Z2471,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4012,Z975,Z975⟩,Z1727,Z2547⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),Z2704⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,(R (R Z1400 u12 12) u32 32),(R Z2142 u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1558 u32 32),Z2369,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4048,Z1013,Z1013⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z431,Z3675,Z431,Z431⟩,⟨(R u120 Z1196 120),Z4148,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1962 7),Z2762⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u76 Z1420 76) 96),(R u44 Z2237 44),(R u120 Z2911 120)⟩,⟨⟨Z871,Z3949,Z871,Z871⟩,(R u96 Z1616 96),Z2396,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3522,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,(R u44 Z1819 44),Z2647⟩,⟨⟨Z486,Z3737,Z486,Z486⟩,Z1274,(R u71 Z2002 71),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R Z2302 u61 61),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z898,Z3970,Z898,Z898⟩,(R u96 Z1636 96),(R u107 Z2427 107),Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3577,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,(R u120 Z2680 120)⟩,⟨⟨(R u76 Z574 76),Z3778,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1344 u59 59),Z2059,(R u120 Z2835 120)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3908,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R u96 Z1518 96),Z2345,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z933,Z3992,Z933,Z933⟩,(R (R Z1687 u105 105) u113 113),(R Z2484 u108 108),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z3999,Z945,Z945⟩,Z1701,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,Z1883,(R u120 Z2686 120)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3786,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1365,(R u57 Z2083 57),(R u120 Z2840 120)⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3915,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,Z1525,Z2357,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1741,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),Z2719⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u76 Z1407 76) 96),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2899 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3935,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1565 96),Z2377,Z3257⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z1031,Z4055,Z1031,Z1031⟩,(R u107 Z1780 107),(R Z2616 u59 59)⟩,⟨⟨(R u76 Z450 76),Z3701,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4155,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u7 Z1974 7),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2278,Z3052⟩,⟨⟨Z878,Z3957,Z878,Z878⟩,(R u96 Z1621 96),Z2410,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3547,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1837,Z2656⟩,⟨⟨(R u76 Z506 76),Z3749,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1292 u58 58),Z2013,Z2817⟩,⟨⟨(R u71 Z717 71),Z3888,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2330,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z907,Z3977,Z907,Z907⟩,(R u1 Z1644 1),(R u44 Z2441 44),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1715,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3596,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1902 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z592,Z3792,Z592,Z592⟩,(R Z1373 u123 123),(R u44 Z2121 44),Z2849⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1546,Z2361,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3470,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1745,Z2579⟩,⟨⟨Z391,Z3645,Z391,Z391⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3839,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1412 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2903 120)⟩,⟨⟨Z854,Z3939,Z854,Z854⟩,(R u96 Z1570 96),Z2381,Z3267⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4060,Z1037,Z1037⟩,Z1795,Z2627⟩,⟨⟨Z457,Z3708,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1979,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z679 70),Z3876,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1445,Z2287,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z886,Z3963,Z886,Z886⟩,(R u96 Z1625 96),(R u107 Z2415 107),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3566,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4081,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1848,Z2663⟩,⟨⟨(R u107 Z516 107),Z3762,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1318 u89 89) u122 122),Z2042,Z2821⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1505 u32 32),Z2334,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z921,Z3983,Z921,Z921⟩,(R u1 Z1655 1),Z2463,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4009,Z972,Z972⟩,Z1722,Z2511⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3606,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2700⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R u44 Z2128 44),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,Z2366,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3481,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1752,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3663,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u96 Z1191 96),Z4145,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u6 Z651 6),Z3858,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1417 76),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2908 120)⟩,⟨⟨Z863,Z3946,Z863,Z863⟩,Z1586,Z2386,(R (R Z3289 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3517,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4065,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u44 Z1808 44),(R Z2643 u113 113)⟩,⟨⟨Z466,Z3732,Z466,Z466⟩,⟨(R u57 Z1234 57),Z4167,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z895,Z3967,Z895,Z895⟩,(R u96 Z1633 96),(R u107 Z2420 107),(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3572,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2677⟩,⟨⟨(R u76 Z558 76),Z3774,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1322,(R u120 Z2049 120),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z732 71),Z3905,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1511 96),Z2339,Z3173⟩,⟨⟨Z928,Z3987,Z928,Z928⟩,(R u65 Z1670 65),Z2476,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4013,Z976,Z976⟩,Z1730,Z2548⟩,⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),Z2706⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,(R u96 Z1402 96),Z2161,(R u120 Z2895 120)⟩,⟨⟨Z814,Z3929,Z814,Z814⟩,(R u96 Z1561 96),Z2371,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,(R u107 Z1774 107),Z2594⟩,⟨⟨Z440,Z3677,Z440,Z440⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4150,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u76 Z1421 76),(R u44 Z2240 44),(R u57 Z2926 57)⟩,⟨⟨Z872,Z3951,Z872,Z872⟩,(R u96 Z1617 96),Z2398,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3524,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4070,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1822,Z2649⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3739,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,Z1275,(R u71 Z2003 71),Z2796⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R u125 Z2305 125),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z900,Z3973,Z900,Z900⟩,(R u96 Z1637 96),Z2432,Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3579,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2682⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3780,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R Z1345 u59 59),(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨(R u96 Z768 96),Z3909,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1519 96),Z2346,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z935,Z3993,Z935,Z935⟩,Z1693,Z2485,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457864 ok2457864)
