import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2436973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 129207851638955) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3309867) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026797) (lf 116560312827956) (lf 35738222026797) (lf 35738222026797)) (lf 999917878962176198)) (node (node (lf 1433745) (lf 140203773485231) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 3277151) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728417) (lf 139652204838996) (lf 141300197728417) (lf 141300197728417)) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 729145) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 12885991488) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 9371954918371161129118)) (node (node (lf 981886983952621714) (lf 3227907) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857885867424645268) (lf 12080783412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 132506252353743) (lf 125909316706469))) (node (node (node (lf 1089541) (lf 68726792429613) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 3391803) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557187741) (lf 123157516910646) (lf 106115557187741) (lf 106115557187741)) (lf 6510288981)) (node (node (lf 1450129) (lf 141303419363505) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (lf 139103053766861)) (node (node (lf 7896026205551422750854) (lf 14020088513050138345532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 15704563818) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497035) (lf 141302345490653)) (node (node (lf 10805813397) (lf 3244301) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 15033573472) (lf 31339772813337) (lf 31339772813337)) (lf 102157552558725185994768402) (lf 61029808365607))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3342661) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 131953878499386) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 123159866671256)) (node (node (lf 14161207443) (lf 1007715) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (node (lf 125907840311491) (lf 138554169589866) (lf 125907840311491) (lf 125907840311491)) (lf 69825498701915)) (node (node (lf 119309428007063) (lf 2089087) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388643) (lf 12214919222) (lf 12282388643) (lf 12282388643)) (lf 15906611405) (lf 6913040483)) (node (node (lf 6375596055) (lf 3162391) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 102264782405656) (lf 106115288719541) (lf 106115288719541)) (lf 12544200349672429731908) (lf 7584145449))) (node (node (node (lf 1679505) (lf 69826438291535) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 3375445) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705567) (lf 14630469704) (lf 69823216705567) (lf 69823216705567)) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 16980549813) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 57349) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 123710025195679)) (node (node (lf 10404224882845128286226) (lf 141304358904033) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 15301927012) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 15504007331)) (node (node (lf 123705863954589) (lf 3244321) (lf 123705863954589) (lf 123705863954589)) (node (lf 94905178124558541550665770) (lf 105564391079976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003002017000365523092) (lf 61030211084331)))) (node (node (node (node (lf 548899) (lf 1062978719843958954) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3375413) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 125356405981236) (lf 33539064504349) (lf 33539064504349)) (lf 999917328870719638)) (node (node (lf 1695879) (lf 9372026984762365821102) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 3408225) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1153027620096901280) (lf 126458199326806) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 8389615707) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 14228168788) (lf 62126769446957) (lf 62126769446957)) (lf 129206375243971) (lf 53332690051161)) (node (node (lf 4093878299) (lf 3326211) (lf 4093878299) (lf 4093878299)) (node (lf 93696104730989123407855638) (lf 12483436602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080987069898670224) (lf 134705543946405))) (node (node (node (lf 565253) (lf 132507057873101) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3162431) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 131953610063926) (lf 139100906021045) (lf 139100906021045)) (lf 6510288969)) (node (node (lf 1812111379) (lf 132507057660081) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 3309935) (lf 102816082649251) (lf 102816082649251)) (node (lf 15235375299) (lf 138553498501216) (lf 15235375299) (lf 15235375299)) (lf 123709890928797)) (node (node (lf 31338296188951) (lf 141304224719037) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691421747) (lf 16912523388) (lf 3691421747) (lf 3691421747)) (lf 7315497029) (lf 141302345474265)) (node (node (lf 14832345237) (lf 3162383) (lf 14832345237) (lf 14832345237)) (node (lf 3825655849) (lf 15436226662) (lf 3825655849) (lf 3825655849)) (lf 14295916691) (lf 131407143297191))) (node (node (node (lf 79791760533807327459983364) (lf 8855504637150434525356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 3375433) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 116561118134336) (lf 35738356244535) (lf 35738356244535)) (lf 51133398278219)) (node (node (lf 1220629) (lf 811059) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 3416479) (lf 7315234853) (lf 7315234853)) (node (lf 1026932878448541828) (lf 139654889193596) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 53332690001951)) (node (node (lf 119307280490633) (lf 14093884496544365527102) (lf 119307280490633) (lf 119307280490633)) (node (lf 6863008549520194945170) (lf 12886007872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436465223) (lf 7181492323)) (node (node (lf 10671579287) (lf 3293463) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (lf 121510330785989) (lf 925797))) (node (node (node (lf 1417373) (lf 140203907735787) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 3539285) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 15704342600) (lf 1581121) (lf 1581121)) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 1135041811574325428) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 139269) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 141304224686273) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 15704580202) (lf 103915996995733) (lf 103915996995733)) (lf 16040714439) (lf 1876069)) (node (node (lf 106113677893785) (lf 3178789) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124557991190806554) (lf 119858042454056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 103367511432038939215151174) (lf 61030076801067)))) (node (node (node (node (lf 1597573) (lf 68727060930667) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3506485) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977645) (lf 138550545711156) (lf 35738221977645) (lf 35738221977645)) (lf 5973401685)) (node (node (lf 927837191354318982) (lf 7584211025) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 3539297) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 139652339056726) (lf 1597507) (lf 1597507)) (lf 105180088500219139439820828)) (node (node (lf 118209782161559) (lf 8523833403) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 14630821978) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 53332555800609)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (node (lf 101717107957927) (lf 1187912) (lf 101717107957927) (lf 101717107957927)) (lf 6107603027) (lf 1099004218327990436))) (node (node (node (lf 1613957) (lf 130307900350637) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3375425) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138589) (lf 12482838586) (lf 106115557138589) (lf 106115557138589)) (lf 123709622509781)) (node (node (lf 5570224147) (lf 1085498367919390896) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 3482023) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 55531042021443) (lf 131956697071716) (lf 55531042021443) (lf 55531042021443)) (lf 139103053717661)) (node (node (lf 84628054252200188107210772) (lf 139104664527069) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959873587) (lf 1187975) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 141302345441441)) (node (node (lf 2214846491) (lf 3293455) (lf 2214846491) (lf 2214846491)) (node (lf 4362543157) (lf 16107315312) (lf 4362543157) (lf 4362543157)) (lf 14698569923) (lf 127008761233574))) (node (node (node (lf 368657) (lf 1957999) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 3342667) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 125357211287616) (lf 35738356211759) (lf 35738356211759)) (lf 104576584825608357357961242)) (node (node (lf 29139004497941) (lf 2007251) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 3539325) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 140754603065566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 14228185172) (lf 33538661834773) (lf 33538661834773)) (lf 6375989319) (lf 7181459491)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 126454038577176) (lf 101716973658265) (lf 101716973658265)) (lf 134705007239381) (lf 827433))) (node (node (node (lf 253969) (lf 132507192058063) (lf 253969) (lf 253969)) (node (lf 3288670247) (lf 3473751) (lf 3288670247) (lf 3288670247)) (node (lf 35738221944865) (lf 117661971955796) (lf 35738221944865) (lf 35738221944865)) (lf 53332555817045)) (node (node (lf 7822122132367603810436) (lf 974903) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 11274616837) (lf 7449468971) (lf 7449468971)) (lf 4899512329) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 1157564759124345024) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859493557) (lf 16912539772) (lf 134702859493557) (lf 134702859493557)) (lf 53331750412365) (lf 59930162520133)) (node (node (lf 7084274890716363292816) (lf 3162407) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 102816351084699) (lf 128654135607336) (lf 102816351084699) (lf 102816351084699)) (lf 122610110882003) (lf 109412288167125515646877738)))) (node (node (node (node (lf 1335443) (lf 68726792478765) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 3424567) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810909) (lf 12214403126) (lf 68723570810909) (lf 68723570810909)) (lf 53332287348761)) (node (node (lf 401425) (lf 141303419363565) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 3457383) (lf 58827831861283) (lf 58827831861283)) (node (lf 13356277955) (lf 128657491050586) (lf 13356277955) (lf 13356277955)) (lf 123709890977949)) (node (node (lf 118209782210711) (lf 2072701) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 15301910628) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398221003) (lf 12986944728738332016672)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 14362484822) (lf 101167352037526) (lf 101167352037526)) (lf 5839151171) (lf 6913024071))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3547567) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 123157785346106) (lf 139100905971885) (lf 139100905971885)) (lf 123159866687700)) (node (node (lf 12013707411) (lf 1007735) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 3506547) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 97926681079912863791333380) (lf 131956831289446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298167940976408625308)) (node (node (lf 101715094462613) (lf 1153060609204125884) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 11275395112) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 17046839422) (lf 35737953443865) (lf 35737953443865)) (lf 51133264076883) (lf 6913040457))) (node (node (node (lf 630829) (lf 69826572574767) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 3211601) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 138551351017536) (lf 34638576148527) (lf 34638576148527)) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 1728691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 3441023) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 1269787) (lf 17114710238) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 14630838362) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 15369789635)) (node (node (lf 53330676293657) (lf 3244315) (lf 53330676293657) (lf 53330676293657)) (node (lf 833265998702641304) (lf 139648178307096) (lf 833265998702641304) (lf 833265998702641304)) (lf 9003002018649834406084) (lf 7583899689))) (node (node (node (lf 385055) (lf 140203773485287) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3391835) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208974138999439392) (lf 126458065109076) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 51133398294605)) (node (node (lf 30238650343447) (lf 7986798679) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 12214902838) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 10201735192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 62128917192781) (lf 6778560549)) (node (node (lf 1335331) (lf 3162411) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 100067638165556) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311441649815) (lf 130307900334251))))) (node (node (node (node (node (lf 286727) (lf 1071986469458690250) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3178801) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026781) (lf 117659824472116) (lf 35738222026781) (lf 35738222026781)) (lf 999917878962176150)) (node (node (lf 1695889) (lf 140203773452495) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 3318163) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 119861129461846) (lf 141300197695665) (lf 141300197695665)) (lf 53332555767885)) (node (node (lf 84023517438318590189256710) (lf 7919566904) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 589829) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3260675) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 12214255633) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 134706081079493))) (node (node (node (lf 73733) (lf 110016382146554406048989228) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 3440955) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 125356540198966) (lf 139101174472891) (lf 139101174472891)) (lf 53332287332377)) (node (node (lf 1712273) (lf 132507191877809) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 3309933) (lf 102815948431523) (lf 102815948431523)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (lf 139103053766813)) (node (node (lf 1253401) (lf 1711436585126035516) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 16107044869) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 141302345490649)) (node (node (lf 12684894365) (lf 3260685) (lf 12684894365) (lf 12684894365)) (node (lf 3825655861) (lf 15301640209) (lf 3825655861) (lf 3825655861)) (lf 14430150867) (lf 108203214782563297027211302))) (node (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 3162439) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401632412) (lf 138550948364346) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1794139)) (node (node (lf 12013756563) (lf 1007699) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (node (lf 125908377182403) (lf 139653681234026) (lf 125908377182403) (lf 125908377182403)) (lf 53332690034719)) (node (node (lf 88520954912905) (lf 14093884496544902529118) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 12482723847) (lf 12282388627) (lf 12282388627)) (lf 8707854109071898132676) (lf 7181475939)) (node (node (lf 10805829787) (lf 3211543) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974313) (lf 105563317338136) (lf 101717107974313) (lf 101717107974313)) (lf 12544200349672429731860) (lf 843849))) (node (node (node (lf 1286277) (lf 69826438291503) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 3391829) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672815) (lf 15033172040) (lf 69823216672815) (lf 69823216672815)) (lf 120410684874907)) (node (node (lf 117108525670547) (lf 16443547861) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 1105925) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 123710025162959)) (node (node (lf 10404368998033204142098) (lf 141304358904001) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 15435874311) (lf 103916265447603) (lf 103916265447603)) (lf 14966972619) (lf 15772442819)) (node (node (lf 106113677910169) (lf 3277089) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 11274879016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003002018649834291348) (lf 59930565173323)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071985919098699946) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3391797) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 126455917625396) (lf 68723570860085) (lf 68723570860085)) (lf 1777753)) (node (node (lf 1433759) (lf 9372026984762097385646) (lf 1433759) (lf 1433759)) (node (lf 828755251310133384) (lf 3440993) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1153027620096835744) (lf 128657222615126) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 8389615675) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 14362001413) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 53332690018385)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 93696104703966975552176150) (lf 12885426193) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1080987069898653840) (lf 1099008066820260036))) (node (node (node (lf 1122437) (lf 132507057873069) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3277119) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 138550679928886) (lf 139100906021037) (lf 139100906021037)) (lf 6510288921)) (node (node (lf 3422724115) (lf 141303419117745) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 3342703) (lf 129204361715875) (lf 129204361715875)) (node (lf 8338874188302428700867) (lf 139653010145376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 139103322218701)) (node (node (lf 48930482233367) (lf 141304224653533) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 17046741118) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 123709890961569)) (node (node (lf 14832607389) (lf 3211535) (lf 14832607389) (lf 14832607389)) (node (lf 3825655833) (lf 15704342545) (lf 3825655833) (lf 3825655833)) (lf 14698602707) (lf 130857387704518))) (node (node (node (lf 684626317392527492) (lf 9298240007368015970476) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 3424585) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 117660629778496) (lf 35738356244527) (lf 35738356244527)) (lf 51133398278171)) (node (node (lf 29138736029715) (lf 679987) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 3441021) (lf 7315365933) (lf 7315365933)) (lf 1026937276964839556) (lf 69825498701903)) (node (node (lf 119309428007061) (lf 14093884494345342271550) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 589831) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 6913024067)) (node (node (lf 14966579355) (lf 3375385) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 119856968712216) (lf 101717107875993) (lf 101717107875993)) (lf 121510330785941) (lf 7584129097))) (node (node (node (lf 1679517) (lf 132507192090831) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 3359063) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356260921) (lf 16107044936) (lf 35738356260921) (lf 35738356260921)) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 1040503) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 1089553) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 141304224555201) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 16107044871) (lf 99517816152213) (lf 99517816152213)) (lf 16040845519) (lf 7315693667)) (node (node (lf 123705863938201) (lf 3195173) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648939) (lf 123156577386536) (lf 103916399648939) (lf 103916399648939)) (lf 103367511432038939215151126) (lf 58830516477995)))) (node (node (node (node (lf 1204359) (lf 68726792478821) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3522869) (lf 12013854883) (lf 12013854883)) (node (lf 35738221977629) (lf 139650057355316) (lf 35738221977629) (lf 35738221977629)) (lf 48934106603545)) (node (node (lf 1187857) (lf 7584194609) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 3309923) (lf 58827831877675) (lf 58827831877675)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (lf 123709890978005)) (node (node (lf 100615985488019) (lf 8255266907) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 15033171973) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 12986944728738600517712)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 101167352135846) (lf 14227767313) (lf 101167352135846) (lf 101167352135846)) (lf 5704933443) (lf 9003074083391570215076))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3408193) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 116560715481146) (lf 139101174472885) (lf 139101174472885)) (lf 119311441764505)) (node (node (lf 5570256915) (lf 9445818464107209818288) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 3359091) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 46734412161093) (lf 138553766936676) (lf 46734412161093) (lf 46734412161093)) (lf 8265136760400524181660)) (node (node (lf 84628054252196339615170568) (lf 139104127525053) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840803) (lf 10200743943) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 9445746397716005191888)) (node (node (lf 2214846487) (lf 3326223) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 16912449553) (lf 31339638497305) (lf 31339638497305)) (lf 14698569875) (lf 130857387475110))) (node (node (node (lf 630801) (lf 69826572574827) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 3457357) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (lf 104576584816600607743361050)) (node (node (lf 46732801155093) (lf 2007219) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 3359103) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 17181958382) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 14362001415) (lf 33538930286629) (lf 33538930286629)) (lf 7449731143) (lf 106993846205060452603936802)) (node (node (lf 53330676293663) (lf 3522841) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 128653061865496) (lf 106115288604825) (lf 106115288604825)) (lf 121510599237781) (lf 6778593321))) (node (node (node (lf 385041) (lf 132507192058031) (lf 385041) (lf 385041)) (node (lf 3288670245) (lf 3490135) (lf 3288670245) (lf 3288670245)) (node (lf 11806208975238779568176) (lf 119860995244116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 53332555817037)) (node (node (lf 7822230220957683957892) (lf 8523800679) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 11275378728) (lf 4228243495) (lf 4228243495)) (lf 5973286921) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 1157564759124213952) (lf 120407194820755) (lf 120407194820755)) (node (lf 134702591025317) (lf 17046683655) (lf 134702591025317) (lf 134702591025317)) (lf 53331750412361) (lf 59930162520101)) (node (node (lf 8264866511433774596240) (lf 3227943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103366643826858) (lf 131952670539816) (lf 103366643826858) (lf 103366643826858)) (lf 119311441748119) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1597587) (lf 68727060930661) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 3506487) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 95507501207548606221221916) (lf 116560447045686) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5973401673)) (node (node (lf 663569) (lf 132507192107217) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 3359083) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (lf 121510733455565)) (node (node (lf 6715326495144419672198) (lf 1711436586065690716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 15435874309) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 12986944727638820388896)) (node (node (lf 10537361557) (lf 3293449) (lf 10537361557) (lf 10537361557)) (node (lf 100617260679318) (lf 14630469649) (lf 100617260679318) (lf 100617260679318)) (lf 5839151123) (lf 6913024039))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3178821) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 125356808634426) (lf 139100905971869) (lf 139100905971869)) (lf 1008925627905638552)) (node (node (lf 14161191059) (lf 974947) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 3539315) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 138553901154406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1826911)) (node (node (lf 119307280507029) (lf 1153060608667254972) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 12080021511) (lf 12148170915) (lf 12148170915)) (lf 15906513101) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 3277077) (lf 4228112411) (lf 4228112411)) (node (lf 4362543145) (lf 92369177608216) (lf 4362543145) (lf 4362543145)) (lf 48933972369429) (lf 6913040425))) (node (node (node (lf 9887797121271134814212) (lf 69826438324327) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 3342673) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148511) (lf 139650862661696) (lf 34638576148511) (lf 34638576148511)) (lf 121510733439131)) (node (node (lf 86321931657363) (lf 134155586912434) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 3473791) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 123710025195735)) (node (node (lf 50031738724379) (lf 141304359002353) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 15033171975) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 15369789603)) (node (node (lf 87045020344130017658339344) (lf 3277083) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864792845495894168) (lf 98967321215016) (lf 864792845495894168) (lf 864792845495894168)) (lf 8117540287063797563540) (lf 598057))) (node (node (node (lf 647199) (lf 131407411994831) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 3440987) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115557171361) (lf 128657088397396) (lf 106115557171361) (lf 106115557171361)) (lf 68725718605909)) (node (node (lf 47832447000599) (lf 7986798647) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 12482723845) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 9371954918371161194702)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857885867424759956) (lf 11274616849) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62128917192777) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3195179) (lf 2617548835) (lf 2617548835)) (node (lf 102816283967642) (lf 102266661453876) (lf 102816283967642) (lf 102816283967642)) (lf 122609976631447) (lf 130307900137643))))) (node (node (node (node (node (lf 286739) (lf 1071986469458690218) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3260721) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311931) (lf 119858847760436) (lf 68723839311931) (lf 68723839311931)) (lf 972895731106496662)) (node (node (lf 1302663) (lf 140203773452463) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 3342687) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 869298094524989600) (lf 123159664394326) (lf 869298094524989600) (lf 869298094524989600)) (lf 68725987057749)) (node (node (lf 84023517546408279781031942) (lf 8523849851) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1071953480082866342) (lf 1089608) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 129206509478091) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 12215001142) (lf 34638307680279) (lf 34638307680279)) (lf 1008921229322190992) (lf 134706081079461))) (node (node (node (lf 172037) (lf 132507057873125) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 3522875) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 126456051843126) (lf 103916399665325) (lf 103916399665325)) (lf 5973385289)) (node (node (lf 1204243) (lf 141303419347153) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 3342701) (lf 129204227498147) (lf 129204227498147)) (node (lf 15235342531) (lf 128657893703776) (lf 15235342531) (lf 15235342531)) (lf 123709890928845)) (node (node (lf 18143619768341) (lf 141304224719085) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 16107217008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241787981) (lf 141302345490641)) (node (node (lf 14832378013) (lf 3293453) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558569) (lf 15302008932) (lf 35737953558569) (lf 35737953558569)) (lf 14698586323) (lf 131407143526599))) (node (node (node (lf 40134926082057) (lf 9298240007368016167116) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3211591) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 139650460008506) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52233044189267)) (node (node (lf 14161240211) (lf 1007667) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 3375485) (lf 7315267629) (lf 7315267629)) (node (lf 125908377247941) (lf 138554572243056) (lf 125908377247941) (lf 125908377247941)) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 14093884496544902529086) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 12483354682) (lf 12550824099) (lf 12550824099)) (lf 1695823) (lf 6778806339)) (node (node (lf 10805829783) (lf 3227927) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 10201137176) (lf 101717107974297) (lf 101717107974297)) (lf 12544182333624451366932) (lf 843817))) (node (node (node (lf 1417349) (lf 110620845065368920025317422) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 3424597) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672799) (lf 15301640264) (lf 69823216672799) (lf 69823216672799)) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 16443547829) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 1089543) (lf 3288719403) (lf 3288719403)) (lf 1035945575865442438) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 141304358772929) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 15436144742) (lf 101716973740197) (lf 101716973740197)) (lf 16040714443) (lf 15772442787)) (node (node (lf 123705863954585) (lf 3293473) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550600218) (lf 116559507521576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1761367) (lf 59930565173291)))) (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3424565) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 128654940913716) (lf 68723570860077) (lf 68723570860077)) (lf 53332287348821)) (node (node (lf 1695903) (lf 9372022478413690945710) (lf 1695903) (lf 1695903)) (node (lf 828759099802173576) (lf 3490145) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1153027619828400288) (lf 131955757547606) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 8523833451) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 14362386518) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 53332690018337)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407757334) (lf 12886089792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1728595) (lf 1099008066820260004))) (node (node (node (lf 1220741) (lf 139104127639781) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3309887) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 139650191573046) (lf 139100906021021) (lf 139100906021021)) (lf 5973286937)) (node (node (lf 5570207763) (lf 1153054011731837136) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 3441009) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (lf 139103322218653)) (node (node (lf 31338296188949) (lf 141304224653501) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187619) (lf 139271) (lf 3557187619) (lf 3557187619)) (lf 100344827939109294114947140) (lf 141302345474257)) (node (node (lf 8117414157133615939732) (lf 3244303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953542185) (lf 15704662122) (lf 35737953542185) (lf 35737953542185)) (lf 14430134467) (lf 130857387704486))) (node (node (node (lf 756683911430455428) (lf 9298226494919463764140) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 3162443) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 119859653066816) (lf 35738356244511) (lf 35738356244511)) (lf 52232909905947)) (node (node (lf 29139004465171) (lf 13651140118577370775602) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 3473789) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 115457101795695841518534718) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286643) (lf 1105992) (lf 33538930286643) (lf 33538930286643)) (lf 7449747535) (lf 6913024035)) (node (node (lf 14966579351) (lf 3408153) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 123155503644696) (lf 106115288703145) (lf 106115288703145)) (lf 117112149942421) (lf 7584129065))) (node (node (node (lf 1679533) (lf 132507192090799) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3408215) (lf 1384489) (lf 1384489)) (node (lf 35738356228129) (lf 16912449608) (lf 35738356228129) (lf 35738356228129)) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 974951) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 1187973) (lf 3154468903) (lf 3154468903)) (lf 5436416071) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 141303419248833) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 16107233392) (lf 103916265447589) (lf 103916265447589)) (lf 8781650092566125297862) (lf 6778806341)) (node (node (lf 123708011454621) (lf 3227941) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399648923) (lf 125355600674856) (lf 103916399648923) (lf 103916399648923)) (lf 103367511405016791359471638) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1335431) (lf 59930565189709) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 3359031) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311925) (lf 102266795671606) (lf 68723839311925) (lf 68723839311925)) (lf 53332287348809)) (node (node (lf 139273) (lf 7583965233) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 3342691) (lf 58827026554915) (lf 58827026554915)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (lf 123709890977997)) (node (node (lf 118208171532435) (lf 8255266875) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 15033475168) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 12986944728738600517664)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 101167352135830) (lf 14228267092) (lf 101167352135830) (lf 101167352135830)) (lf 5704933395) (lf 1099008066820014244))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3440961) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 117660227125306) (lf 139101174472877) (lf 139101174472877)) (lf 123709622509721)) (node (node (lf 10134659219) (lf 1153054011731607728) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 3391859) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 55531042054213) (lf 139653278580836) (lf 55531042054213) (lf 55531042054213)) (lf 9298167940976811278492)) (node (node (lf 84628054252200188107210760) (lf 1153060609204256988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959840787) (lf 10201653272) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3178773) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 16912621692) (lf 3825639465) (lf 3825639465)) (lf 8043744303020015894674) (lf 1071983720075411622))) (node (node (node (lf 368669) (lf 69826572574823) (lf 368669) (lf 368669)) (node (lf 100616656707747) (lf 3490127) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956079) (lf 128655746220096) (lf 69823350956079) (lf 69823350956079)) (lf 122610379350227)) (node (node (lf 46732801187861) (lf 1859795) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 7969822190145161576584) (lf 17181958366) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286613) (lf 14362402902) (lf 33538930286613) (lf 33538930286613)) (lf 7449862223) (lf 15504023779)) (node (node (lf 35736342732825) (lf 3162395) (lf 35736342732825) (lf 35736342732825)) (node (lf 864792845495992488) (lf 131951596797976) (lf 864792845495992488) (lf 864792845495992488)) (lf 121510330671253) (lf 925769))) (node (node (node (lf 647185) (lf 140203907735759) (lf 647185) (lf 647185)) (node (lf 3288670217) (lf 3178841) (lf 3288670217) (lf 3288670217)) (node (lf 11806208975238779568160) (lf 123159530176596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68725987057755)) (node (node (lf 1237015) (lf 8523800663) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 12080685108) (lf 7449468967) (lf 7449468967)) (lf 99135164195684672269221896) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 1157564758318907584) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 17046757502) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 7315693637)) (node (node (lf 8265006124671624773776) (lf 3326247) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103366643826842) (lf 138549740404776) (lf 103366643826842) (lf 103366643826842)) (lf 122610110881991) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 68727060930605) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 117659958689846) (lf 106115557187765) (lf 106115557187765)) (lf 5973401625)) (node (node (lf 1187977) (lf 132507192107185) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 3391851) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14161584323) (lf 138553095848026) (lf 14161584323) (lf 14161584323)) (lf 139103053766869)) (node (node (lf 7895918115861830975622) (lf 1711436586065690684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 15436128358) (lf 132504104607917) (lf 132504104607917)) (lf 5436448843) (lf 123710025212121)) (node (node (lf 12684861595) (lf 3178765) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 14630920282) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 7449927751))) (node (node (node (lf 1237127) (lf 139104396091597) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3195205) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084401006900703232156) (lf 126456320278586) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311374647448)) (node (node (lf 10403111059) (lf 974931) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 3252619) (lf 3288703019) (lf 3288703019)) (node (lf 97926681115943859833552900) (lf 139653412798566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 53332690034775)) (node (node (lf 101715631349911) (lf 1139544861982818492) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170899) (lf 12080701492) (lf 12148170899) (lf 12148170899)) (lf 14832738501) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 3293461) (lf 6375596059) (lf 6375596059)) (node (lf 4362543129) (lf 98966247473176) (lf 4362543129) (lf 4362543129)) (lf 51132995624981) (lf 925799))) (node (node (node (lf 1286289) (lf 69826438324303) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 3227987) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 14227767368) (lf 69823216705591) (lf 69823216705591)) (lf 121510733373595)) (node (node (lf 99516071190675) (lf 16980549861) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 3506559) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 123710025195727)) (node (node (lf 50031738740763) (lf 141304359002337) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 15033491552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 15772475619)) (node (node (lf 87046200935750735069642768) (lf 3178785) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864792845361676440) (lf 100066832859176) (lf 864792845361676440) (lf 864792845361676440)) (lf 9003002018649834406036) (lf 1925227))) (node (node (node (lf 9961593105864873607174) (lf 131407411994799) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 3490139) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 131955623329876) (lf 141300197728441) (lf 141300197728441)) (lf 51133398294557)) (node (node (lf 47832446984211) (lf 7986667575) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 12483338298) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 8265145767599913156766)) (node (node (lf 981886983952629915) (lf 3195139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002839869819446395028) (lf 11275477032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 101553901283135817486237712) (lf 130307497681093)) (node (node (lf 2885984291) (lf 3244331) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 105565196386356) (lf 1548349) (lf 1548349)) (lf 118211661586583) (lf 131407411962027))))) (node (node (node (node (node (lf 548883) (lf 1071986469458493610) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3309873) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 123157382692916) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962077846)) (node (node (lf 1433735) (lf 8855513644349823500462) (lf 1433735) (lf 1433735)) (node (lf 828759099802173604) (lf 3375457) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1153027620096901296) (lf 125358687682646) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 53332555767837)) (node (node (lf 87421443301523) (lf 8389615723) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 14227767301) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 1843297)) (node (node (lf 1946378261) (lf 3293443) (lf 1946378261) (lf 1946378261)) (node (lf 93696104730989123407855654) (lf 12482723857) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1080978823360118928) (lf 130307497435301))) (node (node (node (lf 303109) (lf 139104396091627) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3277117) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665309) (lf 128655075131446) (lf 103916399665309) (lf 103916399665309)) (lf 5973385241)) (node (node (lf 1543675923) (lf 141303419347121) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 3285391) (lf 129205167038635) (lf 129205167038635)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (lf 139103322218709)) (node (node (lf 48929945346069) (lf 141304224719069) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 16912449541) (lf 1466419) (lf 1466419)) (lf 6241755205) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (node (lf 4362543159) (lf 15435874321) (lf 4362543159) (lf 4362543159)) (lf 14295916739) (lf 131407143526567))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368016167084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 3342663) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808193998979228) (lf 12885491776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189211)) (node (node (lf 7748434236364146507923) (lf 811091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 3391869) (lf 4094009381) (lf 4094009381)) (node (lf 954875284410613892) (lf 139654083887216) (lf 954875284410613892) (lf 954875284410613892)) (lf 69825498701911)) (node (node (lf 119307817394325) (lf 14093884496544902398014) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 12885426183) (lf 12550824083) (lf 12550824083)) (lf 5436465227) (lf 6778806307)) (node (node (lf 14966595743) (lf 3277079) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719529) (lf 116558433779736) (lf 106115288719529) (lf 106115288719529)) (lf 12544200349672429617172) (lf 6912811049))) (node (node (node (lf 1679493) (lf 132507192090855) (lf 1679493) (lf 1679493)) (node (lf 6715398561535624495238) (lf 3490133) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 96111964126363120197550110) (lf 15435874376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 16443416757) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 1106053) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 141304224686305) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995749) (lf 15704342535) (lf 103915996995749) (lf 103915996995749)) (lf 14966972615) (lf 8634112179769926238370)) (node (node (lf 123708011454623) (lf 3506467) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178115550791936065562) (lf 117659019165736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52232775720983) (lf 61030076801099)))) (node (node (node (node (lf 1335429) (lf 62129722712165) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3473717) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860061) (lf 131953475846196) (lf 68723570860061) (lf 68723570860061)) (lf 48934106603593)) (node (node (lf 1695919) (lf 1974385) (lf 1695919) (lf 1695919)) (node (lf 828759099802157192) (lf 3514795) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445602263833815416992) (lf 138552827412566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 8523833435) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 14630469637) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 53332555800657)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730988573316399126) (lf 589841) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5839167571) (lf 1062975421309026468))) (node (node (node (lf 1351813) (lf 130307900350669) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 3350935) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138605) (lf 105565599039546) (lf 106115557138605) (lf 106115557138605)) (lf 103971162662587912732344344)) (node (node (lf 1812127763) (lf 1153054011731837104) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3457393) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734143692867) (lf 128658162139236) (lf 46734143692867) (lf 46734143692867)) (lf 139103053717709)) (node (node (lf 48930482233365) (lf 141304224522429) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187603) (lf 1187847) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 123709890896033)) (node (node (lf 1302559) (lf 3260687) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 16107044881) (lf 35737953542169) (lf 35737953542169)) (lf 14430134419) (lf 1071983720075411622))) (node (node (node (lf 237585) (lf 9298240007367613317292) (lf 237585) (lf 237585)) (node (lf 88859811120685952419553286) (lf 3260747) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823350956091) (lf 123158187999296) (lf 69823350956091) (lf 69823350956091)) (lf 104576584825608357357961290)) (node (node (lf 46732801122323) (lf 2007267) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 3506557) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 141304358887647) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579221) (lf 14227767303) (lf 31339638579221) (lf 31339638579221)) (lf 7449731147) (lf 7181459523)) (node (node (lf 999887088878043286) (lf 3424537) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115288703129) (lf 125354526933016) (lf 106115288703129) (lf 106115288703129)) (lf 121510599237829) (lf 827465))) (node (node (node (lf 918828892453732484) (lf 140203907735783) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 3424599) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010401) (lf 17046683720) (lf 35738222010401) (lf 35738222010401)) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 974935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 10201636888) (lf 4228243499) (lf 4228243499)) (lf 5436416069) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 1157564759124345056) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 16912449543) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 6778806309)) (node (node (lf 123708011454617) (lf 3309861) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 126455112319016) (lf 103916399583387) (lf 103916399583387)) (lf 103367511432038939215052822) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1597575) (lf 68726792478797) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3408183) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810925) (lf 105565330604086) (lf 68723570810925) (lf 68723570810925)) (lf 6510288983)) (node (node (lf 270353) (lf 13577312605488510795824) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 3424613) (lf 58827831894059) (lf 58827831894059)) (node (lf 6644359235) (lf 126458467762266) (lf 6644359235) (lf 6644359235)) (lf 139103322218715)) (node (node (lf 118209782145171) (lf 8255135803) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 15301640197) (lf 132504104607919) (lf 132504104607919)) (lf 1053955576194228418) (lf 12986944728738600452128)) (node (node (lf 6241624093) (lf 3383707) (lf 6241624093) (lf 6241624093)) (node (lf 828762948696850582) (lf 14362001425) (lf 828762948696850582) (lf 828762948696850582)) (lf 6107619411) (lf 1892455))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3522881) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 119859250413626) (lf 139101174472861) (lf 139101174472861)) (lf 123709622493337)) (node (node (lf 10403094675) (lf 1153054011597390000) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 3424627) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 55531042086981) (lf 128658296356966) (lf 55531042086981) (lf 55531042086981)) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107194376) (lf 1153060609204256956) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282405043) (lf 11274616839) (lf 12282405043) (lf 12282405043)) (lf 14027432133) (lf 9445746397716005191840)) (node (node (lf 6375612447) (lf 3195157) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 17046683665) (lf 3825639449) (lf 3825639449)) (lf 1744981) (lf 843877))) (node (node (node (lf 630813) (lf 69826572574799) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 3178833) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956063) (lf 131954281152576) (lf 69823350956063) (lf 69823350956063)) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 1859763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 3408255) (lf 12685025453) (lf 12685025453)) (lf 98531217821732469624815622) (lf 69825364418591)) (node (node (lf 7969822190145161560200) (lf 140754603065566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 14630469639) (lf 31339638464533) (lf 31339638464533)) (lf 100949364644900102929465414) (lf 15772459235)) (node (node (lf 53330676293661) (lf 3195163) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845495992472) (lf 138548666662936) (lf 864792845495992472) (lf 864792845495992472)) (lf 134705007206549) (lf 925737))) (node (node (node (lf 253959) (lf 140203907735727) (lf 253959) (lf 253959)) (node (lf 89462576903014139050622984) (lf 3359067) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11806208975238511067168) (lf 125358553464916) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 53332555816989)) (node (node (lf 30238247673875) (lf 8523800631) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 12214255621) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 1157563658807279808) (lf 120409073868947) (lf 120409073868947)) (node (lf 6936804533563976614036) (lf 10200743953) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53331750395977) (lf 7315693605)) (node (node (lf 8265006124671490523280) (lf 3457321) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103366643761306) (lf 139649252048936) (lf 103366643761306) (lf 103366643761306)) (lf 122610110881943) (lf 131407546245291)))) (node (node (node (node (lf 873787397950718084) (lf 68726792429645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3359035) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 119858981978166) (lf 106115557187757) (lf 106115557187757)) (lf 53332287332425)) (node (node (lf 1319057) (lf 141303419363537) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 3441003) (lf 102816082665643) (lf 102816082665643)) (node (lf 15235326147) (lf 139652607492186) (lf 15235326147) (lf 15235326147)) (lf 121510733455517)) (node (node (lf 7896026205551489900678) (lf 1711436586065559612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 15704342533) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 123710025212113)) (node (node (lf 14832345243) (lf 3195149) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 15033171985) (lf 35737953558581) (lf 35737953558581)) (lf 6107586579) (lf 7449927719))) (node (node (node (lf 1368199) (lf 139104396091565) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 3227973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 128655343566906) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123159866687640)) (node (node (lf 12013723795) (lf 974899) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 3449251) (lf 3020251173) (lf 3020251173)) (node (lf 117111747289283) (lf 131957099724906) (lf 117111747289283) (lf 117111747289283)) (lf 53332690034767)) (node (node (lf 119307280507017) (lf 9445872510601273245884) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550856883) (lf 12214255623) (lf 12550856883) (lf 12550856883)) (lf 15906480325) (lf 1859683)) (node (node (lf 4228112407) (lf 3326229) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 100065759117336) (lf 3825541145) (lf 3825541145)) (lf 51133264076821) (lf 7584145481))) (node (node (node (lf 1417361) (lf 69826438324271) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 3277139) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 14362001480) (lf 69823216705583) (lf 69823216705583)) (lf 122610245066955)) (node (node (lf 117108257235091) (lf 16980549845) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 3539327) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 140202833862875)) (node (node (lf 50031738707987) (lf 141304359002305) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 15301640199) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 15504007363)) (node (node (lf 106113677910173) (lf 3211553) (lf 106113677910173) (lf 106113677910173)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (lf 9002984002601856041108) (lf 61030211084387))) (node (node (node (lf 1302673) (lf 140203773485263) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 3277149) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197728433) (lf 138552693194836) (lf 141300197728433) (lf 141300197728433)) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 974905) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 12885426181) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 9371954918371161194654)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002857884217955877012) (lf 12080021521) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 132505178595533) (lf 130307497681061)) (node (node (lf 6644080675) (lf 3260715) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026805) (lf 12080185396) (lf 35738222026805) (lf 35738222026805)) (lf 122609976533143) (lf 131407411765419))))))
set_option maxRecDepth 524288 in
private def p2436973 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c654890d195633f467d4d0b8a6a19aa67ec3f1194a24346558cfd16ba2e844898c931aa621dc6858ca699fb0fc4652890d195633f444188751a89358e29a89349a5723641f6866699fb0fc4652890d1956241c654895512be313c6958429180e0ec44ad8ca719fa244c64988b91ac6199c2d285ab19e1358e1f88ca5121a32ac4898c9317422d740ba80911a1722146854d2b87e232944898c9317422d7469583f307ea0c040ba80909a5733f41f88ca5120e32a44898c9311a6236449e8d2b0ccd33f61f88ca5121a32ac4838ca91226324c5d08b5d162a1a84351806f0856358c67e89549ac7354c32c829f07ed33f61f88ca5120e32a44868cfd1955357e46e8d5b8eb6236a6a8c8751a9f256c4a84a9995622a626a4c0c90b85351e10e879287e30fc46a38caa9a7f1be44ac4d378b52236a1f8c3f11a6e0abc5ae8b15121e34fc6498513003e05dc1a383f49a8f34dc1f88d4719521ffc67dccfb12a5351e1f88d37055e0a9c5d08b5d162a242464985130a16352400f806f1a8e05dc1a38d4d83560fd26a3c3f11a6e0ab41578ba116ba2c5448289091956324c2898d53003e34ee0bb86669a4f03ec1c44d158bd6170c682cd5114d50fc658a8b5d1a6e0abc1f88d491926242465488d51a4e2c545ae8d37055e0fc46a48d4687e334dc15682a717422d7458a8d4d07e232ac482890f1952324c0ba817702de02446998d2500de200c350856b0cc90fc66a68d37055a0a9c5d08b5d162a0fc46548909192605d40bb816f1aa634ec699806f0cca1fde2a0880287e334dc6a683f11a0a34543fb8d4f127a35644138d449a9f353c4a947f79a2a34dc68287f719fa24ea68acd371a9a0fc45d08b5d1ab61ff469d81cb1a2a236a6adcba1162a067c6928d57194e200c3ae8d0a9a9b341469b8d4d0cda324c4878909195632a46ad8d5f1ac6249c4a84d639abe34dc6828d4d0cda324c4878cab121232a46ad8d63125625426b1cd5f1a0a35343368c93121e32ac4848ca9100624dc3ae895b1a8935863de8ca69abf35343368d479926243c6a38caa9abb182c3008ccc9ab70fd4469893d0fee25626a7c8cf124a200a6a6cd37054e0abc1568d4d192624246548d05121e32ac6a78d5b1a4f349c4014d5b8fee253c1fa88d3126d353e46b83f49a9b2e845ae8b150cd6354c655890519523534351806e9a0b34dc15682af17422d7458a83ef1a9e32ac6828ca91212324c6a4866d1aa71bd437980909a0b353c6558d3707d62e8458a8d4b1aa6355c6538d051aae329c6858d598eba236a6abc95b1aab21a44a94d5391aa351c4014d51932e29826a7cd3707de0abc1538ba116ba2c54482890f1952324c216806f1a9b1a843358d498b6616c400f4d3d8d4201ba69bcd371a7a235c1fd4d3d9a6e0fdc5ae8ba11a7a32ac6a68d3b101634dc58a8d491a820fea6a6cd3d195634dc5d08b5d162a0fdc1fd88d9068a0d1c00f8d491012352c654890919261bd43364d4b885a34926a4cba1162a144c2848c93121232a4216842b00dd34f669b8ba116ba2c54482890f1952324c69e85131a7e0fe46a0c345068e007a69fc905195210b46a04d3d9012349421686a307f223643354d3797422d7458a8d3d033a34dc0ba81771a66350c69d8cab120a35046548d251a7d350e402880b05be14d40374d379a7a06745d08b151926350c4848d369a7b34f41a383f29a7b2d7458a8d331a9234f400f834507e535266a4817b033e324c4848ca907e6234c49e8d27904e20b46934d4999262424654890f19562c545ae8d331742059c6928d489a7b2e845ae8b1502ea05bc69a85131a4a202c65489051a79350e64989091952243c6558d3f17422d7458a819d085601bc28485330a0a350c0b8801f0eca35264028d4790d221e46a2cd0b194d350e64989091952243c6558ba116ba02444408805119e1d5c49a8ca112b634b26a0cba1162a24144878ca9192610ac285806e9a7f2e845ae8b151012201c3b18765003e05dc0b88c93121e34f66558d3b910221fc0484d39935625fe02d897f133d34de6928ca892f325e40054d358ec6144c4044d338ec61d9400f4d318016016c4bc8ac1133934be56a8a149a572434655816f02ea2e845ae8b151a56024437986650a0634ba694cd29135134be0378843107e349a695c90d195605bc69783f311a634aa697cba1162a0a7c0378841107a349a696c7c9194d34ae67d8938949b2934694cac114ad349e67b8ca69a4b20d4419806e9a47237c49e4d21867210741fa4d1f91ae33fa68ec8f708ba251268dc4151239346665087cf18c5345e28684aa9a2b249c4aa4d13935601f2688c98f1595343e24f849b1005343647889030f7a0e9c62b4d0b8f7a328a684c5ad0b5e007a683c2570f61341646e8cf69a0718946314d018222181267fc25d0f6133f64ae8cfb92b633e667a8ca699ef1f246504cf58faa318a679c0eb0bbd33c6666890299df314c3de8c5699db0e9c4814ceb8f7a3092674c23b0f21339e60587bd181d33961d88c1699c7305c670c3bb17b9337e63c8cdd8f7a31f266dccd9190a18a462f4cd98c2e186c6314cd79832186c60e4cd599a6305c1d88bf899a70e8c1d38bfc99a3334465687bd196133463db87c91971333e6438617194133366668c710c2e31d2666c6210c223212665c02d016e066c0bc807f00dd) (ReplayFast.packedGroup 6 0x17457680bb01e53bde53585ea9deb23bc3098e9c9de7007400c865500c2017435986e50b693bc625a85c09ddf21444584eed8b1e1702775c85312853ba62c785c29d5f028404e839d07563aba773c2630f693b9613187b09dc7145c3364ee192b624da76fc95b12693b763b388da946f2b7c23a8995932a28da76dc6c712853b6619883889d931f247644ed78b3225e276ac44907113b4e19b8b849da3027c04e807f166203ac1be814d067a0cdc0904ecf920e204c48e4ecd80ba2bb41bc8381067a03c250aca1515aa272a764cec917613b2e48a833111993b064788e42871b0e741c6838b08a60ca4760497d958625f269ccd3900f93b2605180a100c2017c4378d81109a22c2163c2c7058611e23f9c329071113f63f987ef0a4213f2763c90d10b6114c6b44ec58142027c1d8848d17193b0e068835a9d832e041e68b8c9d7f1edc5d44ebd87620cac1ff83589b03028c050895b1b0126764ce805a9d33028c05087c91d313aee5c28eb9874636ca75bcdff17713ad64718ea08f0b3a843c28b909d672e141d18d909d630e746c847858c1623945c080a1013a1f543ed87c317622df45d48785177223ac481839d07463abe146825d17091e1646780a30142027443788b10f5a1e1412e828f170a0e746d94ead8b1e3aae06985c29d531f3c5d24ea791d63a963ea8bb912c22ec2751c3b112053a865d28e9f8f9e2e4274ec3bd120525ee1ce890292f325ec4bc4e9b89a217a274cc8b717613a5e20a891e9d2b034c1ad4dd38faa2e42554c5ab1ba5110603e886513622a0c554443f888201a421f4e938b4a199a6e4c8df12d23a446d3883d1b913a4646f8939126e1ac47074e8f920a247c562899715a63472708c5831c213a3605f811a9d170f1c744c25d0519369e21b8da69d0f14ec29b878a9d0b16ac2d186b69d0721cc740c2610f5939fe1e383929cf739ec73ec6ab108224d273dcdcf126a24dc3568da69cf3263c28a4e4d89be393273bc53d098d39d62d684dd1cea1eac304887310e204640484e75803a13743d587b110e6099a739ce670fb31f645f187cd18c91f663ec87cb17d939c643988b49cdf21bc5d44e678f7632c2731ce631082210c73347d3805e00c458287c70fa639b658e8b191cd71d543c84e699cc620fc41e8e679a7a01bc732c4371271398e49a8937086a34f23ddcc6b0fa62fca3dcc7b918ce1f4c5f747b98f721eec5f14e618b5619b43328609017a1a8c0bc4d3d8d4634f272fc43306f537163198dc49cbb1b8c3994d6d90e635b272dc61b1b2137ce0d285411be5396618f84869caf0ec46c84e558c2e240a729c3151169394618c828e9c9f09541cb4e4d90e21eaa725c80d0f15392643787ac9c8f11747024e4585b601ba721c60b120539063ae87aa9c7f246c71ecd97158938ee47b8453128d38e66c385e89c6f2afc5374e359a0a17a2719cad514d538c611d878c9c4f10ec21c8e269c5f1d5c46d4e2d876e240a715c8e504761d5c412878c9bef270456089dc8a97152c6fb4e29879a377a6d8c3cd1b61389e41e806e9c4b0c4c24245c7805200942e34e23867210741bc4e21879a0c7c2424a85875636ca4d9ca85131701f44c589b29c3f102c1f14df58b5637d2531ca6315922a2270ec49909c5171e34285c690c323cc43089429c3705dc1fd4e19907201ba70bc4331271385641288b09c27344448f4e11907222da707c83d1be538361de8d909a2334445064e0b9a222992704c25d0f59381e19f83f49c0b1b1c47a89469c0715a445a4e01910625426ffc8eb120537f66cb8a8694cf299c48f8993159d37ee368885d129937e636587191bef15344a14a0b9592282a6fac6db0c0537ce41f806e93a32a3c4e84df1942a2b545184def9406275656089d49bdb251c2aa89449bd70ce41fa4de980fa058c4d589d79586275a6f3c33f08460fd26f2c33f072a11f41fa4de38bd2154c4a14de188660f042444ddf863e12326eec42907e9376e19f83949baf00a40128dd69bb313140374dd78b1e17124fbc405123d26464c889f69bab23345048ad51565374e37685110cd9374625f85d89b9f210c0374dcd90de254a6e5c4dd0c11372635789349b8f2b245634d83805200946c14dc58b4618126e1c6c1128d370635d86029b7f0cdc1e083949b7b168c31886e50c0536ee4b1848c9b7323b44814db78de218226dac23b11ca0de26d9c8f1120536c618f848e9b5f21443d64dab8b4a36aa6d6c5130cd936ae3498666942726545094da9863e0a326d3c43500dd369619b83c3072d368e4c98a669b430d746cfca67151e28426cecac914c5366e1e68d9984760a1a6cbcad515a5365637786089b2719d448f4d9191de240a571cae30042363e1a18341003d27ce55e89f29b1b0f8450fc997143d362e4af89349b1320b449b4d8794de2afc56c4d85878235fa6c1c5910b89360643788b49aff10cc2474d7d91c2257c219893693ff2a9c4ff4d7b8656102c1ac4d798a7a01ba6bbc0e50bb9358e217806e931f14cc6b1412586522b4c56c8997131e28245188a1906b611d409283889aeb1e443c6853f107601ba6b9c7910f1a14fc2634d71910a15a40484d6f855e202a6b6c871012135ae433880a9ad323ac4a24d678e86204c3f64d65958a2a6e56a8a9a9aa71d8400f4cfd8a6a0b4c0374cfb85520fea1f8c3f1194a)) (q (ReplayFast.packedGroup 6 0x3cc4515cf1d1205265e04f809d073a0e8c1d58b8116f218cc4c6c0eb02ad024e38e8bb91e522ed44828f310176168c35d866f0142027c6e98bb11d6a3cec1ce8f21171a3cfc3908f0f1742024c48f898587fa1212049cb8d07062ed44828b2f0146028404f80931662018402f805d15da2b145638997131a2b4c5448943128e1c4c38a885105ee152c0da88b1090a01f44d789851456119c1ef8445066e36fc46d8393022e0854699801f0eb2213279fc0a1013e123279ece3d123d3cee6e98bb10e3a3ca45da8bb9120a3cc435d866f014602844818f0f1e7322dc45a880d10a2246c79bce3d12853c3e305871d1e521c844b98ba11e1e3cd63158b789d6b3ad405d4f338f7a2ea2798c71d1e5f23ac5dc4f2d8e2a247c795cdc715113ca605d808300fe1a7435387008e3b1c74793cdd317613c962bd86290e253c8e072837e9e43027c04e839d074e0ef45c28b79022218cc0aa471d80ba018437286ef0d6a028c050895b0e3a22da78fc1111b893c763148b909da718a44814ebf8c563a7238ec05d00c21b9437786b5106e2e946c08ebe8cab0f5407583da8177018402e80bb0caa1b9437786b28cab195405d8b9500c201745dc871d17421acc6e98bb11da623ac41380a30142027478b8867116e2ea44b48b8d0c42240c3db87c5073a0ec45d28f1b96fa2e0478cc23b051d3b4e5dc88eb0b563b4a78bc0a3014222d449588b09da718844818ea101460284041808111ba20dc45b88b112d222345c6875507620e9c46d8ed317013bae4868eea9e2b034c1ae4f0b8c3e15ec3894f09870e2b6471acabf1431378656e8da30b811c765ca8bb9017638d45c0871d1e162e346f08b8507463c22789c827111937864758ec51e1e3782788c62712053c3e04f809d1e1b04441e481549d8b027c04e839d076e3b12785c8eb172a0ec47794ef78eba200a71ac0bb172a1c8438e8655177238d45c28ef71e1323ac7794ef78142027c1ce83a71afe2e32779c9031d9318945c84e3591d6027c04e8d85171a38d474c8ec596f204440aa4e998c4e3a7271ac39d078a3786481862716f13616050809f1b09356619b88eb013e37845c68947089e37745c446558176018402e86b90db61ada05dcb95010601fc5cc80bb0caa1c0a05dc06100ba02ec35c86df0d6d02ee05d88dd124e24c431dce99174902ee03f8e35172a2e645d0860d1de62cc405d863b1ab20cdc19e81211b220cdc5c280a1013e02741ce83a7029a2e341b4895f091d35663068b811cae36445c6839d12be3b12682ca73151e286a05dc0bb11b601fc0418e350dfa19645ca8b991742183477980a1013e2cc45768ef712be356468287590eb6007c31d8ec9091e10cc5c08ec51b213b260a58141018d341633786bb172a2e6471a8ba10c1a2ea45d28d051721356646d8d590eaa3b22781ca6d15922ad2764cec91749341647c858f09a212d42f48d050b813bde5c68b9517322e8430680a1013a395c6c88b81073a0eec1d38b7d170a0a3c146823b04ba3c0a6a9cb3115da1d7c6a94e35972a2e6432ac71d0caa3bdc71a8b8c9e0b027c04e839d077a05545bc4f039e062ea277bcb950caa3bdc5bc8b990c2223bc050809d12060e741db83bf17022df4757828f175208ec781c7b717493bce7798b951732184432a8e35171a364477cc0a1013e0e742464ef7813e02740aa83d31df538d630888ef013e027471a4ef3972a2e6430888ef0caa027c04e808300fe018402e87210e061ae44af8b8d1c6b3a745bc897b02a9264e71a8ee88cab03d45ca8b990d7619bc04f809d13262e0447786110caa03240698a6b96f225ec0ab4993932603d45cc858f013e027403f8b3111de18442f58a6b132e29842e08ef3023e3c0c0ab4ef39a2a0cf47798b91096a2e94472837d04763bfa779c3c31df5345604f809d00fe2cc408e8121078a055a4c9c0f51732032430886558b1e23bc68a40bb972a2e642c786bb0cde027c04e808300fe2cc4030805d0caa1adc38286b31de6257438e8f011dee264c07a80c102423be45c8860f01760f140ab88ef0192345205dc09f013a02ec0ab83cb1dff1f6c5be4993972a18445ca8eff013e02744c98b79029e02ec781c3d11df72df43ed8b9093272e5446888d91dfe24dc2c786bb0142027c77d8ee90192034c5c0837f12a6122c1fa8b8d171223bc1ce8f051e062e1453980fb08920cc44c98a1b07113c1602f8aed07862df412087d7106e2ec277dcb9511b23bfc35d8a61132e29ac2c780a1013e254c24583f5171a2e244778f0317020ffc77d4eff8142027c04e848f02aa2e3477a8b789def1954030805d0d661c7435b807f01061c144ae8ef311b223544688b951732163c35d866f12663bdc5bc86131df23c1477f8a6b132e29842e084ad1d323c1e3c58ba49e0b0e743098d909e07020459885eb01f62e141cd83c316fa09a443787d717613bee309858f01a63ba46cf8efa9e0301fc02e80c502f53bfe1ca8b851dfb23bc07d85ea9df7020402f839d06b622fc19585e917120fec1598879175213445c84ef980fe2cc4060811c9def23544688b95013e027403f8b3100be2bb477b80bb029e055c0608121003e0f2c24e823f0f263a8277bcb99013e027403f8b3111de184477b814f02ae03041e281209def163c04f809d01923ba41b78a6102aa265c07a8ef68177) (ReplayFast.packedGroup 6 0x3cbe4868944900320041fd4f13818605e26c7caed1662363a77fc07f00ba0cfc1a181789d8b1d545464d418036137408d8608951b0cdc47288da94df0f4c2424a6b92b621bc4a84a198146028404080831e2e3c4c45b40bb81763a821c6c2570f5902ee54680930146027c02e806114d61ad439d8a6f151a29ac02e80610d6a1adc5ce8bb5121202ec79780930cde3cec2d18bb50c062e4450c838d170128662d186011722180c07a84dd0146027c39d88e31a822b2c55f8a191d8a374c4818bb10c5a25b45bc8b8d02222e1422987f29d8b265c7628b849a832bb45988e97165e2e345c4896d1a822ec47178f0117590e3607a8755176a238c77f80a1013a08ec3c6828f051220341e1824512362e145658e3507193cbe79780930146027c7a1873a81772e64477809301462a3404f805d00c229ac35a873b017629be7a18bb881772a34535806100ba2e7404980a3013e1ad439d8b990b2e1b3c5c8861b1e4e25b45c680bb15b22afc53785eb120603d478240bb94d62e745da89091732165c3678b911286214405d8abf14de3d5a05dca6b176a2e74484866f1596247c1fe80ba9eaf186c2f487c3099a2ea4563c7550f5502ee04980a3151a027c02e806114d61ad439d80bb171a25b479340bb97322e74367809301462a3404f805d00c229ac35a873b0d6e2ed4484866f1eae2b5c5648ac71d2e2e0405d8f0f12053d5e2348941173a2ed4484808100fe017c02e808300c2251c4a18e3b089e21445c28b89067e0fcc1fa817b0032006c15985150eae200c412897094d729ac6e98f1717613d5610687929e9f13342f44aaf95622aba535ca6b1e4d2b4e19e88da94d729ac4338f3a94d720dc42888dd151a2e7405180a1013e027402e80610cde2eb44898f4f0eaa21bc3c588b7177225a44b38b8d17421acc47586c10baa250c5c88ad30c522b54543871503b229aa7a7c837014602840408083111a256c45b4d598b461802546c05d00c22a346ac8b990c621adc394860b172218d45bc8d811b093d263aa8ce89b0b361475b4f3f889e251277ccd05071116d600c801d0b6926b64d6807c9ab32e746ac86cf1df22ee26acc60b1b223be45dc8a8d0e52182c5ce866f1e7e1a9c5ca8b91073a243c2cb80a1013e3d2455f8a7b15b219440ac848d171a0ec41d38b811ab22e127a4c8ef14ca29bc2e084eb0bd136161de83ab076e2e345c28d8517013cfe1ce8a8d0e52017403086b70c6e3cfc5bc83bd17193be6546872900ba01847a78f490d6e18dc5bc83bd1df22e327a7c60b1b212a365ce805d00c22e8435986b5151a2e447a78f539b022ee27a7c63317322e447a6890f0cde182c2cb86bd1ea623bc7a789429ea723bc56c8ad3157e2b545378a870bd23d4627687129e4b20dc7704a8d951a3d245dc4a8d96f22e84305866f0d8223ac5c88e2d17023c945468a8f15ba3d42792c09f1e4a1c545d881d9171a25a42198db11dfd3d4647586c1121e250c4288f171e993d3e4288f169e9b1f545d84f4b866e236a7a4cd8117213abe1df8eaf16f936063e187d5175236045d84f478f862ea27a0c95f12a93cce5478a8c9e3b3d045d44f01920e204448d4d53803605dc77147fd9aa6024c030805d0ffa256c4b1896117421ad435c85a51e023c1e43489589e033c041f9833f06722e146698f1c9e03020402f82b30432085c46d4d339aca1fba3fecd530126020403f805f00ba256478383f307ea34cc0bd8f0100321ff446d4d338cb605dc69988da9e0f024c4ac8bb11aa60cfc1a28339068e2e145c088f107463c1c79986931de62e52799c08100fe017c02e8f329e0f0d1c1a2809312b22ec46a9808100fe017c02e8ba11e0e3d1c799c17b07ee3ccc1594f4786722e0419f8b85074623c434e8b951e8b18844814f079762018402e86b91e0e3cce43c8f329e0f2cc45768d4111ae2ec4030805f10961f245d28ed189861e2a6a9c0931662018402f805d15da24bc6a988d711b2350419c83ed088e258c4b28bb10d6a19b4289849b10961f247834d53925e024c041806100be0174768844712c6259435c86b50b4a354a768ced11e8725847934f418eaa2e9279ac75719a1354e4ac88db1a66006c0bb866d07f61ffc28b4d33810602045988aed1aa634cc4434ed19da22e145d0841d171a0e9c78ecf1d1b653b4602e8061125e1ae435a85a517421074049895911b625dc4378ba911da3b441ce83c51e6a240a768cba9014202740408b310726085413487b7051e08ec5d247fd8ffa0aca758c0f50bdd345638e8b7c965f242c205891e8e3b3a2c5d4409381263c9a05dc3a7077a3c145c28b79021203ac68a40938e3a024c5cc8f410e42258c5d08b8d0c2e02ec5c289f7874e36ca2ebc90b13ed02ee597871d1e82258c5c687211742024c5cc88ef1d7e2de403f80830dfa02ec2d28617129e027c04e8eb11da217442eb81569da32e345cc88ef1d7e2de45cc861701460284598806100be2bb46c88e5711620eec5c08b7d066e3b441ca88db04760424699884c9e831c74794cf2910de3cee5d48f398f862e42798cd91077a2de2794c0a3014222d2787c61b17213ad630e8d90965f024c05d808300fe1a7435386fc8e3b024c05d808300fe1c0c34987048127024c798871d1e522ed45dc86bb0cde3c9c48280a301423ce2049c721174202ec0498b85132e))) (q (q (ReplayFast.packedGroup 6 0x139a270c04109c1139602084e489c70104271404d807601322c5c0a30b15161605185848b0f028c2c340ef805a03ba078c02d01e103ce01680f286470284191432181420c820f8c09f03e107de04f81f6809700ec02541f3813e07ca08dc03d0235047601e811c823f00f408f4267807e099a090c03d0241131e01884c6864b028419241f5813e07d2135c03f04d509a601f8268899300c426444cb8062132a121c02f048509060178240847f00bc11f4fbb813e3eea7e5c02d1f953dae2988f6aa07f08bc11b82b2a07b187477e503b867e3ec281cc1d9075e11d281bc1ab0d7240d60368446a047408c48150338f7a31e2818c7b718ed40be8048c7ca05b137c3da502b83de1cf2814c7390e6607bc31e5027904e24da812c1e9091d408e3148c5ca04315ac2ae88b4a03f22bc2af88b6a03b31dc80bc7cf18b9405663e87c918ed3f6e288875d1f6f21ec4014d6d8f6e31e2684cc5d1a120c7c3ea8c7c9a1331747db8c1b11e21f3c63b8fdb1a120f4c4d58bc69a13405c62e87c318f21f5463e8fb718361f3c63b8fdb172a2d446b688f1202a2c2424681e7038e07140f18cf1009619041478d090c0537f66fe871895432ac4550501b99b6240a80cc239051d405e7db8c1b172a2c2480a8c5d0f8631e44a98c8111ee1f543e78c7d18ee0c7c45787551fb622d44238421091607b46788e4d1f0540567db8c1b11e231743ea87cf18fa31dc4b68c750c52240c7edc39d07463f6a809c359141b2afc50650118c5638b254ecac91539403e13c87aca01b066424450098faa31727f6cc5d135718b4481499f920a3fc442e807d13562b0c4cf90091fd9402e1d18902a013206440b805aa00f18ac4815005905e200c298878aa007070c1fa500183960fd27ffc59718e13ff62c187389be724dc6f989389ff720a4415806e9ff30a9c1f94ff791c224da4d4c9a900f93fd616982b29fe71b944aa4ff18d163fbe20c891e9fdb247448d8419082e1a2402d42f585ee0bd41c34feb88ca3fa636689469fcf034420c835a9fcb06541ad49a580b62a0c4d24fe38b2e17a27f0c907102224727efc67518e53f76457853b11693f6e7e08c009fb3371c5364fd7920a24727eac8dd1cc525f64be800a9fa719bc3324a3f957a28fa7e8c2e905ce0e1a7e7c2ad07e539ee46e8e7a947b29645618a3c9f9b108c49b4fcb816e066c0794fc98416090a7e3c21304220fca3cac9090cea246a3c7c78f119e1e527e2c85b128534a62be8d2900f93f0e15783f29f8308ec4728e229f7f1bbc4ac4fbd8b56236a7ddc1c3033207ca7dcc59718e53ede1e3833f072609747dacc791f671f0c62e4e1987f60fcc0ce8d42908f20ec70c4845908a01b44234a439582290a7d8c25d07253ebe198845d07c53eb668e89451f57113c60b4fa99f5223dc47e8c909f53307447a8c2c9f4f23bc4788c1c9f4b098c1cd4fa380d601a44244fa18b4a1a7449c8e931f3f199416f819d131e01ba7cecacb15161a2c48f818f0e293e6e23286d7128d3b963b08ee49f3313842ad856911613e5e18082b29f2b1ac4357806e9f271aac356806e8d8b1b1438c85490bd13e4623e83929f1f01ac036843c9f1b18347764f8b86fa0de40d380f09f1304341ca4f87987e101462a4d739ae63e1601887909a1300bc1188d089f0714ec2c24f8186623dfe2248386956b2ad44664f7d84621e327bdc87712a53de618a887711693dde01680310bbd3bc630f85911de13dd649a88b703563dce16b843c9ee30cac1948c149edf1be44aa4f6d8cce19a425385169e071d043a18cb69d9723f47658f031df926a656089a89ed7126c28b4f69805a069c7074f67919a3c0c2f44e279632389c6044f65805a00c42f04f6380fa04044d78aa7138d3d8619583589ebf241c409891a9db7241476d4f5d920a246a78bc91b1c2b382c2e04a65957e29926e9c87912a1363e19f88da952f2afc54b49cf957e273a525c4751be20e22515c3291d2e0e7c6bf4997957e292a3c2cb990142027402e80610f0a265c5158d8f0d723c8479c8b8d17523a2c77d4d8f9eae2ee447580bb0126028c050809f013a1a4c5ca8d8f0e7618d45c88b790f861f6c74c8ba916fa3a2c5c64d8f81761a4c5ca8f57177223ac6e98bb10b56024c394896d0c062e340888f5c9457265c5158f571d6d28ae05d85ab0126182c301811116f218ac3138ba10d262e524cbca2b1b1e2e1404980a3013e0174030899707561ae45bc86350e7528ae7ab8bb911d602ec5158e149dff028c050880d116d38566c78b850126028c04f805d00c21ae4760873a9b1f2e146c78e15172a2e443128db29c2b3d5c5dc88eb017628ae3498a2b1741363e6e98bb100ba01844cb83a70d7225b45c64d859c2a2e926bfcacb1c6a0e2250ec9971b651e1605d869717421a745ca86211eae2ee46e98bb10142027c3c28b851bfe0e741d383a3171a2e044b48d7e943328e450e478581762e646e98bb10b56024c6c286090c06286426e8d8f1dfe1e1446d4eff8f4a3c5a50ccf571ba62ec450c80bb0b56024c5988083124e138c25284a111b63bfc3364f5d9d322de26c2c0bb0d3a2e545cc8f57177223ac6e98bb102222de46c289691d322e326c2c0bb0d2e2e8434e8b950c4236127adc01b017a3b8a7abcdd317623ce47ab8ba89eb32de40888b849eaf024c7a1c86f12b1) (ReplayFast.packedGroup 6 0x327a521c935127210dc6924a3b897228ec52189790e9a12f2862c45f1ec5430e4e289aca1830d0413450bfa0b242f65398ad69bef06cc0ad815f03b637dc08050a992aa42a285dcc050d7a300a85ccc7518e61af463850b793be076a854d07f11d64274666897b199a42a285ac9dd03b542a685090a921672f7c858c7d1187542a647590a91bfe42b45f58bf517da2f945ed8be717d20cac2cb8671215e42c456c50af8ce22bcc5be88eb128621443e48bf3215e2a2c858ca6513ce1db42e050af8e261c542b781d1115a122421b8e0ea15b0ed43e88c08a157165c2f550a99bfe429e85383bb07622f6a853cbe1076a2ff2852d0a507520ed45fc50a597b60e8c5ee50a3876a240a850c911121e30da84fc9111f55427684e909f19261b3c642509f8d821b1c641509d9956324435e8c9ea0b70cc41c34fab9f56416a84dc5df0932181284cc6f70df2005a84bd06b094a181284ac449080a11ca849c2af1c3142464818ccf0fa22fac847c61717cd15d62bc85751a71423655d89f71571422e47380ed08620dea844d08917ba0efc5df508987560ea45dd5087984e204c611508597d618a45f15083839605ea840cc1920b230c283fccb50fa22fda83ec1c703e541ee2628792a0f30c04181821aa0ef09843da5075855e3fec40250739ff6200a838c80b15ce0ac2837c90b120e30fa836c5670ac612aa835c041007a1812834cbd517a21efc5e2411f839a047a2c4c55d0b11419e48489071931419665286751931418e227845d182d3eae4a390591f55418666188131969417e82c8c291dd6309a82ec1cb02f1416e6178e3b182934de69b8cbf102632c27c2c02f1f09416647b845d128d415e61e8c25066211741f05055805e00b41be50538eca1bfe19d88da8df71bfc04686faa0a3242c4828c44a09f169c3b188daa09b073408e504ba09618a43168bcca097318c3158bc4a09307340904fc98ebe1eaa73dc33b11b6083c1bc4e7586f60e0419d82409a8302740264d379022206c6574b75994218ac5e74b71994219d464a4b5196a2321430e8bcc96db2d9435a85d896d300c42618b4496cb177c0d485d896c30cf469b4b3581261a6c59a4b5d822e0e525acc909121630da5aac2cd10092d4630b862b17912d3655a8617157d2d2601680310bb52d161a4803d007e0e625a0c02f005a0e0259ec041007e1ed259cc80315ce213a56ac20b15a9089e1138d7a966b195c34f8ae700dd2cc61be837b05b60902576cc1906820d0c5534ae790060b4c4054ad5859e08fa564c75f1ce92b0e4b58e7a958316b46a0401f964a007a55fcb0d157d2af65848abc95772c0455d4ab995f22ae255bcb29156d2ad658a8ab495672cac5594ab196422ac2553cb05154d2a5657a8a9495272bbc5494a8f963a2a3a541cb19150529f65798a7c94f32bf453c4a77962229da048caed012128be5768a2e807700ac01d4095805e3f22026c02b0099012e015804a804702540114047812a011a011c0330045011e019804681232b9c0484017802e024200ac0150121004e0098090803f2db400f4abf96aa007a55ecb51003d2aee5a4801e95732d0400f4ab796e2007a55acb5d003d2ace5ba801e95632da400f4aa7969a007a54acb3d003d2a4e59a801e951f2d9400f4a8396c2007a53ecb39003d29e65a2801e94ef2d6400f4a2f9662007a043c087003d0216042801e8083010400f403f807e007a01dc03b003d0226044801e807b00f400f405b945e016a005ca2f001527d651789f4937f28bc4df407d950601f24c3ca83130d279654189e493932a0c4e4499b9506266a4deca831379268e55389a293132a9c4c44983954e260a527caa7149d28165538a04934f2af44d34981957a26024f6cabd13d9271655e89c493732af44dc4999957a26624fdcac313f527ae56189ea936f2b0c4db4a29958228a24fccac113f127c656089f093832b044e049e7957e279a539cac91569297e5648a7894432b2451049b195aa26c251ccad514ed289651c8a2493a728e44e94557951e155a52eca8f14f929565478a728a5b2ac429648cd95762332529cab91199279e55b88cc93632acc4664753952a1d4a4d7ca930ea5168652f85a0934f29742d0455794aa155a296ca530a59081e4f3820680fb26c403e49a3935e01f202dc9a700b526864d0805a9313268c02d400b9312002a4c3c9870015260e4c1800a9303260400550478f7a41163e18c6a9adf1d946b7412587420492802c75f0f1539d600b8e749bf323ac6fc4df3813e37ca7ccc0411f313d6e2d98f5a9a83005c6a04d538b66354a734c9691cd13fae47b8fea9f3723dc7cd4fa58eae401276dc8f51db5389e41b8e269c8f24447234e1791c2385a7c4c3411f493a0e1e48f889bbb0ce46ee4e578ec23a0a6b8c6171cad35ae0208d70820700d40814d1d8eba35aa186c0990619076e04b81da83bb025c0ee40d9804a036226bc9111a3908ae013822a820b00d40824101806a0402126c0370499093e01b824e84a300dc12844d58072135a25ec03909a912e601484b8897700a425e4049805212ea011c0230091011e01180468afb026c2be40d7804a035a821c9051a3541064828d689acf241c6b34fc9859e3f227e0c3cd1f813e0e0518f829e9323947a44e1d8082387273bc0311ced3a3601e8e8c8b13028c2c444e78082)) (q (ReplayFast.packedGroup 6 0x444a8adc017002600fa8acc35b030e0f8a8abc9d713f60a741f391558152058a8a9c75710621e4a8a5c84721bb1d543c64fa187be3e845958bb917ee32042d2869d11be24e449a8f9f05be1f4465a8fd5105a452c21e4fa19f42440c5f24fa1a1ba0ed486e88df0d3a24e449a82df0b4a3d941ef915321b21aec7d08e930cca01840418ccb0fa217845d2882d1ed5436686e88df0d3a24d42d28f6507be45543e890d91faa20b441b8bad1dd62ec286cc5a511be1a747b28ba521b239a46578eeb1961455646f869d127224d416f85a5087a069c72185dca2a7237c34e893907fa16941959151a29e2b6286ec8df0d3a24e41fe89350b4a3d9419583df16fa3e7c86e8ad9229e429c51dc4371b4e263c29f866b1476178286ec8df0d3a16947b28b7d1f3e1aec4a3844f17c2436473490dd17e1453e506835b1206032430585dca1eb2b7c4ca8ad714422b64506832b089e0ffc87a4de985e237a27cfc939126a3e7c333514d9a4a24da8a5c19d034e19ac2f091498ac63daa51dc0b720b91e668568a3b0f32451e63a8beb228b0ed48a1cd031205450643387aaa27b289456f50af895a17123ccca3b0f322fdc89f8c809b1323746c4479994761e6486390aea1a70cac86950afa15e0ed47a2913ca27f0ed47a2513da15e440e3ed8c5ca1f7181430184dd09b21c0404582689b43034c6d08eaaa15f0cac5fa8be517d2164433886c1227a250c42890af17da43ec5f890f11dd62fbc5f987551c9a440c46e90fea15f1b044a3844f17c218842c8897b215d44f63108ad915ba299479985c10e2613bc5f1513b82220542755c6231d5544e63e88ca0a26f167c4c0513391be436251dca3b226644d65f687cf17c544ce51d912ea2632e9c5b18d38a25f1f44896c7db18c928ee51d9116a2571e3488c8c4ea253168c31991258222180a51dca3b224a1b045f48c05076a449e7698c60a24b304c5fb83b522473b4c63751218e9e447e2ce8a72947728ec88ecbf70fb631ba88dc6330bb1446610e8ebc947728ec88bcbeb222b1f6c6314a3b8f3228ec889cbf522231f6c6364a3b947642b2887c62917fd28ee51d910d8f8a442e3e18be28aef15dc3894a3ba18e28ec22783ff128e2b6456f8a0d132a0ec475e890308e609cc842510987fe2fbc1d891079d7a09cc2394a3b9476435c31490851722311c3eb910718d5435e3148c66947728ec3aa90d6a20f238c3aa8f85106e39343c590ff098a22dc6d3831d1f2a24fa86bcd410b46240c716839d214a0ed45f18bbb0faa18cc0888bf30c06055472690d6a20b1e443c582dd047d440e41b88aca1ff3a1c2c250fd861611ca86bc1c70e0143560888394a1a7101c866c22506b139e6471882d1cf23e5449a4e799086238c3ab893705b60b443c988051012130c2b28e78a1230094013835c8f3342443cc90cd18fe32a46088c8f21ae2fd2868c60d0b1e2b6456e8a651c6e43544f350cd999a43345fb90a31825433666690d1199a427486390fd219a30045ed8c07180a30342c7867121a62b6456b8add1c6e297c79985eb1b22194438a83bf07520eec6fb50d391ba251c82c89431dd6113c5fc885110b6303c5fe8c0b106e22bc3aa9102a19b427466690fd219a434c5f583b519e1434e1958769218e165c86990ff21e24412869c59715b22b745328e3713ce3ccc2f480391b220ed45f28af121a544165f883b51b2143fe2cb88dd218e251c82c8943089e214487f8eeb14761d548828671220e20dc456878b0ade12b43898a630b81441e8518bf2a20b1d5446e8c1b189231f441b88af22071eb43c6831d04c608fa880cf330e2543fe8518bf0a1a719c486950fb91ba1d5c4168803126a24dc4c790faa1fb23743ab882d126a24dc3c5853d21f706ac35950f98ce2170a87bc99515bd43d61ad83e3207211d40c280a90362058c06c89b913b143ce22e8388a1e31d2442d8a7321cb2b5c4a150cf8ad21382865cefd18511e6684887991952304464790cb17e91e663cc90ad99b22f6a772d0a7120533663ed8bfe8f331e646558bf7219632423ccc79917ce0ed480d4799a13a431c867873f118e33645f58617215a2b6471b85e91ae236442668be1214a1e645f78ee50f564394877cbf321db1f545f150ad95e62df439f88e3128e250c227885117c243645f887491dd62fbc5f98837215943ae2d384c309554396471883710e21e343c5823f098a0c742c288b6a1c70ed4870c6171b21433e19590c719b22fac5f486170b2e3d9c53984cd15ae250c3ce8851158e2fba865c617214533661da8cd9120542b63c588ad0f561314854c55b0b09424686586fb07be42a48488c1121c22fd2848d0ad219e427486390e321ca42448708be8a1d3118422f8d38a12342448708bf6a1230cac2cb8a7315ae294c52a9059128621448708bdd0c2e1edc8488f670bd62fbc1ce84cd01ea1eac873c8d7072943963a188df21c22df45798bf121b2429c84850e397d643861da9090a1bf057c69850dd9dd62fca86dc09b012e1c6286cca430d621abc6928da7126d435e30690a2973b2e7400b8013002a29da86acf330bd2434e24b8712a1a32f9c8518c02a19f1f445ed50cda1462fa251dd0a317dd13a625c800b1481125e24b85490b86170406784e90a4628ea856d0ad17cd432e8568beca1930cac53950ada15a4242863c911122e) (ReplayFast.packedGroup 6 0x3d841ad83e307c225fc4ce8989043e02a413b8a5913f226ec03c807b037206c406c829d102218ac38c8135008a15f24dbcb2f135f1c2448149a79fe22b2c5628a0d143e45624cdc32b1b191b161da90228b43378c1ef879920a216843624991959e1c2e79987148aef1a242bb46c58e1e0e741db908517ca11745ee8bbb0ea616942278be1166e2bcc5bd845f08c224641ef855715962b145678e371b2e3ccc4a1854d0cde1a24345885717ce02c60588df90aa6076c2f785e913ba166c4e081008163113c22f845d08c2268c4c589e314b6076c38c88910afa13b42f785e9016243122abcbe517ba2eec3a985a5166e2bcc5788b7b0656102c5978ff1123a19bc344855712862b6456e8a0d1c6e3ccc42b8be70d8a26dc4bf82c90e151b164e189df1a26076c36248578c6615c22abc80d1fe22f745dd8753166e2bcc5788b7d16f621444cf8bf10aae2f9c42b897f10422fb44718757100a2b543c64857938645e46898e370aa61fae2f785e9016204023a9c6bb0d8e44a45f3470fa10a240a385c35f01b2029c2cd85ea8d8b1c6436285490b3604042f745a18f320f7c8288de3076a00222b9c5730e3115c608883951b8a0e6446983410686176424c803e8aaf44a408886f10dda0e541cc88d70682201417f915a8a5b1f9414e400984a2102c1958009159628341ad8f61043e087411390d321222b3c7998ac51b2e287c22f845d08c2190c481862900921f143eb805703061a2c066818d030e0f9c5a584f38c5213cc38b854b1a5113ce315860b0d761b2c03e89ad1402260414e874f13ce1634279852d19b644a4825452d970a2be46118c29184a238c8a544f3983633c48928bc689ab04440a940498c522d2c2058acb141a3d8410f822706560d6c8699091159e3ccc5628d97143e2b3422f846100921a24384827712fe26744a183e71a2627e442e829c809318ac227845f08c201244bf89df1a26076c365854b0e2d0126315844f08be1184195840b0092250c26a857110ba1c5c8ab90b689ab268c68989bb22ae036405680a913ce1fa41f340498c5218ac22f84610656102c365870b1346262c68989bb1482455c06c8817000e02b4054804913ce0f9c3f5852c8013117c230832b08162cbc7f8891d0d1209440048a0d21223d84869835b044e087c4bf89a5131229144dd89030e121c3c31580d9000e02b44f380011a26185c31487c509aa26bc4cf87e31286155c56e4251920608963148b8e8013401c72a80092096240a101cf6121a6087c6984009a0362cbc337844f08ba0f7c2d5820300122d1c5a78b3f0fa20f24319811116be0e54471834106862da42ec4203960e2bfc57b87d10c660f240888b17072a238c571802389861762004cad914462cbc344840b123a3fc422f84610c860cac00489030e12250c4cf802307ce0b044bf89a51a2628045518857053a208c1028dd5044d008e4a1845f08ba1184195840b04ee283c5048991136213cc1128821058a080c0b18005000e168443089af0ea6266c4fa82510045168603e89ad135e26643d08022840727644ed899913e6268c430802304060942279c97f134a344c55188570ed6208a13bc32b21a60d6c4c480a913b6058a004c90315b2288c5978689081624747f8845f08c20cac3848943133e09dc1f382c1134a2624500829d000a00242d0427788be117423080b302c627644ed899913e6269c4d189890012218411290d3058a09445078991004709dc2798022a2f32b6454589df1a26152c0ed87189bc7378c8bc8caaa30b06d438a4de38f320f7c8288de3230a445a6c6d0d30582363450451858656102c3428b2f158a287c6cb83e307c225144a3916985e21b2c3668685165e2b2c5068a650c860cac205913f16f62cdc4d48d130c4227a44eb859502c644d402a80d50ed20d7c7d0c1fd045516562ca80cf0b85378e1ef879920a23e8236ac6d51bc5451636a8e3910c13e86227845f08ba118448c83df1f422fac5bd8b3717ba2f843428621165e2b145678d971e66240c716839d177615347eac6bb0d8e2f9c2d58111072a18241a0834314fa2f8c26e87c317dd3e8689f91448a9b1c544a1871303a21534244848d13520b5c4ee84450306076a713c6cb22d11e663cc8fa117b62e046088fd518021a7446f8939126a1f443eb8e27181d28ee46f869d126a24e42d28a3b1f3d45f63a18c0ca2e330344298c0ea2a324e449b88431a793f566088c0717b618843e88b8115ea30247ea8ee4a2731d1c3a2897ca1b31b1c8af4fa18f320cac7d08cab19522c545d08beb122244e463a85a50d3a237c49c8f9f07fa1aec1da915121b1450e42d8ca4a2732fac89c8c4f075a450a89ccba1162a3f5489c4fa19f4245c48be5183895a1e428c0c7570f1945fe10882b0a2fb44fc5fa50c588c243128bdca1715ae0e244a380f51b8145c67d091710f3145e689f8bf6a2ef163c648517598b61124616517386820d0c55951719e8a44fc5be8af3214e3f5489a516f8b5645b413186090dda456a8b6c26309be456a8b5c1590ccd1c3623a870d1205430e1c482f52186040a8b4c54b0e25459e42a8c52a2cb32c44298caea2c71d0c64545938b261d3c4f351618eca0a94402515f8b1e17aa8aec32b081203541ad4fa18f323e84488891517ee33246408cc30d3a237c49a882d0fa232d27d0c7991f42)))) (q (q (q (ReplayFast.packedGroup 6 0x102c0228b2f15962b145678a0d143e3ccc48080499222251c22f84610656389c389871509e62a8c4d4835f13d6277452b81db00aa015c0c2857d07ce1f3c7d040459222251c22f8461128616942db8bbb166e2bcc5bd866f0d121a2c42b8be70c2e155c5658acf1c6e3ccc0584009920642147a286c50df6011456b8dc7165e19d400440458e1e3d14362821f0df624644b9846900921b04004d1270b6e2444004807b0b6e24440048044809316dc20587d112220cac1ef9059128e00240248675165e2b2c50680cd06b51bee10f8b2915b2283437d8ca917d61f443e287d71942328c65388dd0eaa20dc4b4912a8df7087c37d8b109dcb16cc1a188da9bf31d5441b878c95c7113c1ff90388df71bec5fa90a30c5231b237dcb29216a40442db821f0df62fa48768adf132a2b5c5108ad9141a24441958bf312d22f84853844f07fe3af41f183e108e60d6c161815b02be0b9418680d913eb26f450346fb96522b648088adf132a283410f90a30c16185c31487d10f8a1f5c37d89f515c6309465c845d12d244246294ae38fae1f445068df918d527d646f85a31eee2b6485b8adf132a283410f83df13ea0f244ba8df918a6113c88446fb8fae0ed437d8ee515c60ffc8834df991be31943aa88370f1a087475e8df8a16f2eec82590a2a16b444c594821f07be404485b8bbb21c62f9c85a90a50e1d42d634e85a511be18cc2ee80df01d217647b291290dda04443028499216a0102871cd71224542de32185b712220ed485190f50c521f5c6fc4b299652445a694c34119971d9446d4b698c1638b2594c91119964164694821f216e2fd44b9896f185640445eb83c9165244a48718c8e96532f5c488905918562fd459483df221e2f5c488905918562ed4594894310a20f7c2d290e3191e044442b8b69072a1a7c32b8cbb11ae41cc42d8cc0a27f072c06350b79222332c4a3844f043e42dc891cbe112d243ba887d0fb0df5440e0e5866aa16f1f5c85b50fb8c6627d285bc21f199642da879c7c518a5434e0ed90c59346278a85bc911128e113c85186291bf142d682e83410cd6236c3b28f6aa1031c642928714a04709943da501b89ee200a7f2c25f07253f7e6458e4119113f560cd80b701dd3b9662589691919332e8088cca9d87238c6594e55982e25a46144df9988e25a46354ccb9a5237e43148c6d0c52182c36386c1043e421435d8911076a1f5c5718c6111be0cac1ef85a50d3a39547b28e930cca17642ee8a0902b214c40cd8a1f07c6332c1fe805f1a46383c6354ae3889e2b8a72ac8df0b4a1a747b285d90bba3a4c33280c9033602dc0bc849b0a620d6c046807f07fa145c6928d229bf339546944ae388ba2b8c6fc8969189644a483144098656102272ad0a30d9a240a6fccae3185244a46464d299a52451a6f4c6272145378e46e882d127910262048fe499e311746788bdc9bab14ac4bf4d8d865610247614d29843e2c465888bf517ca18845f187d517e625a47724cf1889e2f841e48fd496d316ac088839507323e241a18265168a45bc26e8db6962344fc8814ae397ae2f0c4b48bd4881b103448e82c107c12a8e230845f1a2529fe19890f2843f087c85643e587c20f9419a816294b3443c6034a458a5e1612507c40503b211d24d3cb810026005c00a8a948f33278c0d981da843f087c2a6cbf7076a269a128c6171921087e12883df0f32414448c821f141e2fac5bd8b3717d219d44e08b2f08c2117422f844f15962b145678bdd17c229946cb8f33148a2f945f08beb17d21b0459b8af316f60e741db8bbb0a9a182c30b89f517cd2916360839d0b223aac310854c941f0ed410f49f99b8e2cba4fac5a302220e641ca8341068643ec5a249b78d0a3f7a10fc70f222a09441ef879920a2087c4e091268ae318a463044f3a1b6389c38a89a9031a42d210fc44f08ba26dc195840b07be012433a86c1165e2b2c5628a0d1b2e0d6c11380cd8192240c30b8629019a168c66d40cd8c16319447185df0986412c62f9081188e2bb41e490d48093117c22e84610b6e0cac2058b0f16ae2e6c3e8857115962b145678a0d143e365c7998f6121a60d6c481821d043e01243e287d700ae060c345818d019a061c27983e68ae3113c626845d183e2c44597866f1206182c30b862b19062f2c2d183c90ae1277e46a878c938319d43608b2f1c7a251a4dbcf45204509461288bf7076a26da057c1b9015e058a4dbc251134f448c65546918c5231ba128c251222d16865068a2284ef1a444c48a7e84a3378c321832b0f32102c1ef90510b4209445f28b7b15e209dc366894715b22b5c5068dc714422cbc7f8891d07c60f8434482c10ea726844dc89ed076e1d4a4cdc01514f91d4e160899b01b20d7c0fe875293370014054835f0ea71ddc11546cda14a0edc3a98bba84ef2bc45bd832b081601ec13b894715b22b5c5068dc714423d841ad8b2f07c60f8415f81fd01521a244d089a5131227b450089db0456058c7678079053909de03d8b3716f60cac20586cd0d9626dc5658ac5141a287c6cb835b07c60f844a280a91bd109461ef9051076a011403dc32b0816269a022c6430656102c0228acb158a283450f8d9706b60f8c4a380a90d9a058c4ec89b920220362022c6430656102c597891d0d12266c12889b7128e2b6456b8add139e28345108f332122) (ReplayFast.packedGroup 6 0x2c345a68a77029a165c7658a928e8f235c3d587b110e6099a3a2c7450e8e25e226ac02d00561352693c8fd1a4d477e413880294c7298c38a51dd95720cdc57a51db93622b128ecc87b20e1475e2b1866aa3ab071c0fa4e9b91f23a6a8e9c3bf1b21449e3189126a3a320c4417806ea39f01ac034884ca39b10e421d806e9af324dc49a8439087635e2722c937126a1e340d58e44a39310ac21691c8a3970e2450cca19119947267ca806f0a7e24d28e3c3f505a20fea718c8e51c6135fe22983291afe410a464c8c906b147160e381f0a3870f145a851c1974200540098ab4a37f2344333866d035614cc03751418eba45028dcc417104224728dbc747065a29ca6cfc40b0cf60d6c6cf85c29c470f3c711519d8dee452e4418958a28f25947f9512f8392046a267c599099e17b2065c0cb065e0d6a6ecc5dd0bbe06ac6ec4d63a116358a838c8d720e101368ce804c93bf005400b803c809b44bc8a391790a9a0f7c026891913be10fc4b6845d1a821f6c60c914b1789453e0f78156a2970f240f7848d02ae0b5c0d38444a28f46948a348618da221828a3c3b3024645e42a683df009a24644ef843f12da448c20589110656428c316861d160a317462f88e30b46451c5658a0d229e35ec8d786a9043a452a8a3c5a311c6102c48c83df165e2474337880d0bba17640d380ef088a02d416d86030c0a43743718e1c93bf277c227845d22f215343ed8c4712da451a4efd1a5233a277a8acc8670f59277e22789df15db1f6c62349dfa2f215344ef912f12da117447191b915d9277e89791790a9a25b422e89df0fb6451e60c914717893fb601680310bc52bb68ac8c1a93bf1f4c1d98fed009a277c5098ad11222102c48e880d14120ecc22e832b237e26c439f91b71206187462f878b0b46130c57651bf809a284c5688b2f0cde16342ec84c30b1a0134488840b14262b4448e880d08ba46fc3c091b715d939762c08e5c95db2bb446d51bfa1ba46bc8dbc62d214546be3e28c6693bf15348bc83b3009a102c488832b1af60d6c10e80c9237246dc8d789df0bba19bc5978acb13ce46ee39f878ca35f25b489188470d5246ba8dcc3b31fd946de2c6896d2246177435486a5108e46dc03750f38eae2232026d19d009937a6262878a927f1b444a1404da2f2153449f844f08ba0f7c6f491a521e62ed46158c5917ae25b40f783c9091a0b5c22281a7009a055a879d1a50fa2113c22e91b911ba43ca8dcc9672246314458c8bcf086a46e40f78f932367160c39e50f392ce448c8d2844f08ba0f7c41b91b30d5606ac8dc843d05b6437487951b99b4e00ac0168af915de07bc1e48156a367259c41b89349bd3113c22e91b91bd246ca8d7c96d235e211a8dcc44f0fa2259c89191bb11ba314458c91bf126246e28dfc967224624ec70791af83da46ba8dec31d091546ee851862518ca259c41b8936a36b16443285107816a03ba49fc44f22f215343e891b518fe2e545848c4918ee20dc46e910712ce24fc8dccf93236f0c74245872f116d46d63e8844f22f21534761911112ce1a9c8ab9123126a372441b8c50a36730ac62c8bd712da451a8d8c31d116546be24588a90e7946b64b389389d87237c76151ab86b616fc48151a98c22457a8d3c1fd057e0a728d2c6271c59468e0ff822aa3431d2c4f3519f91c646328cec60b214544ee0f7913aa3372b1451c864ea3332894568519782be056c06c513b879244ea8cacda314a5464e0f787369d2b0ebc74a51918b1e2f928c7c2df0879462e8c58d12a31b169434985dc936726cc36c518ba27226c28c4c4a10ac213828c3c6ad127145e688190eea2df1b9c371915aa2d3027c05187850e71373e4208dcea2b32f1c8a3c1ef07921222891d1472245455e016803116121a9c2f15147813e028c049873ca257237c35391278b461772786c1ef0c6a3c32891c09f01461cea889c039006a17b2887c74914e5442602d8a5aa20f10dc56146798cf21702881c7d70fb631aa87dc61b0fd53f96406893c881f1a2c207891e947f0d047f244bb897628fc4d050ad903a24722a6c54d215943d6164891c87730ee40ec8476a1db1764871c49b0a621322862cfd50bc13cae7958716a16f264459750b58b2217022a6c0090a99423e26786faa073075c0ca87148207029c0814fa18c6617727a7c8df0b4a1a742ee452da18a0772102c2050a593446506835a99e3163c7a74b299b8e285a588cd11165d1d4e688835a8e1f168c2d2909c8df716642f446cd9b8e45ea362d129172d1a265978f2b0e2515d604d85748aaf163c2f444f386860d0455d421f900624ac33240cd94722a1a058c44f128d01ee2b085168093440c3324045904a1e2a004d117043e1bec48c896f111e25cc234840b12220cac00483b5076e2dec59b8bbb008a2f943428621165e2b2c5628acf141a287c6cb8f3300921b045f48cf1128a0f8c8b483e0808b00241db83b517762cdc5798b7b214a0e7410f86fb123225bc447897308d2102c1ef86cd008a2fa433a8b2f15962b1456790fb141a287c6cb8f3317ce185c02440458b6e0ed45788b7b07460edc852839d08162444195804515b22b5c5068dc714422cbc7f8891d0d1201ec20683e30ea60f8203dcb2f0cde16942db8bbb15e62444230845f10ae423c2ab4045876a1b341db8b3716f60e8c852839d111e)) (q (ReplayFast.packedGroup 6 0x480c90092170eea289e4b292188eeb2bd4008800f001a23c458a8a27161a2d3490989550dea072c53b8d2115fa0cc448b922111c2239c4728ab7161226dc58c8ab1136229845628eed0eea246a910c8f120aa240a909caf50022003c00689632442007c906c8e52419289e008800f001a484a20dc989144e106a910c0af005a00bc1be847d06fd485e008800f001a480c90b8abf24271be4909521795f2485c9014e6d806200bc3e487bd1cd9487e7358b1ca43b1bd4332521b8f222c6290cc6eb12a9485e2f28011001e00341d188f1243225543759216a43317941d188f10022003c0068965242f2d344814d9f81a6367a90ac8f120aa3d12900d20324020044007800d242725544b1801f0022003c006920b8faa2a9a900c011001e003437a86f92401480e9058877110a480a908d205151d483e3138a92a3e70044007800d0b22163c8f9520d8f922c62905c09110ea220c901c011001e003400f8a8f0022003c0069202a413108c1f95207815e00b4017843306fd4156057839d0746415457a5205803e480e3df8aa6a40329dc2cb8b0ca3ff0bf41914fe9922211847f451fd8b22170a8fdc95d12a1149629185251dd947d60cb81931dd12ac6008800f001a1d0c3a08ab110f22c721f5c3eb056147ce55f86ef14ed47be12d91dd86260c124d1c8850121135612c8398815f0044007800d015e007c46988d70f921352057c011001e003405791ef13462adc4b38969162a2c048fa91dd1205478e114841106b1268e05789a3162a25b458091dd23de478a8eec011001e00341d883a723b9268e48c91f323de02bc383897323ea240c1ce89a288c7118c17a8d68a3eb0044007800d11b2234c018802d0c1618848fd51f38022003c00680af12c62c048fa8af9074e258458a91ef11b2234c8f951fb8bbe2af28fcc2ad100947de008800f001a19bc3428f65157947d6057896316020034007801112c22c548f788d911a60cdc54a83b123e73d148f8cabd1c863dda8f7c011001e003446b88eb11e223b44778b2b15722c7455f91ed90de25648ce86f901223e1613287ac815f3e1405788eb12a62caa8f5c453070d02be057839d23c53e16057839d1f0a2cac47591e3a3c6240a8f3c7cf154d3cfe4888f3e9f0b0044006800f10de2a3c46988d71f0a1edc58c51e391b2234c018802d0c163b2e2ef8b4196822c223b8cdc71236367453987710b8113567c28b18815f003c008800d015e2a5426a8abd1d962cac8f391e2a3d3241474b51e791d6234c46c8f770c163a8a765c02d001a0044007802b12a62554765886f10ee21d458a8a8f012223b40e381cd029a2a4c75f91e393462aea26ac9a309a9478635c8664a2ab00ac01786d89347234c46b802b005e3e1458c87d113451356008800f001a02bc54a8b01076213541ff8a79067e2be447891399496240a84fc1cb07ed3b2e4a9895510ee21d4375809089ab003c0068011015e2a5458084d516563b2c54991a511da373458e4ecb801e003400880af152a2c0426a8b2b16820ec4031802d00563b2c6c88abf0c6a427c0a691d512a9427e2fb810f23c62542765c063005a00ac0ab8153038a07d47f98d9116192d06008800f001a292e3128aa689ab0044007800d076223ac8d28aef14962ae4540860b0c22135455f4a8191d63a8a525c8eb064e114c721802d0056292a057c32711a60194031802d00560ce419b8b4115f20ff44788ecb23c22cac0578b010886427c1d38a81161227dc305862715de292e0ab815303a203d45254a8191b2234c018802d0022003c00685e10d3a1a9c53b86c1162902be008800f001a0cdc57c88f111a62364015802f015e2af47bb860b12060ea44d1caf30db30c7c14740af8022003c006833715f223c48f08b2b1d960ce457e891111a62d042198ab707fa02bc8f38ad71bda41646b4832715d62b9403180670b6e44e433786b70d72247c321870715962b145328a1f1f5e0f840de82f11a26268c4eb8a810db21844774818722a944e6008800f001a0cdc57c88f123c22cac765833915fa24444698b4108662adc1fe80af23ce2b5c6f690591ad20c9c46c88d715d62b940188021005e47a448f8ac5143e3ebc1f08159037a0bc43338d1314ee057c2c889b122721fa458c8ab1104a1e4a8f4cecb23c22cac008800f001a0ce457e891111a62d042198ab7066e2be41fe80af23ce2b5c6b4885111b2235c032806300ce1a1433d8b1514ee199c3328179011a022c0f385170562123439c88a91009479e008800f001a244446c88d31b8e288448f8faf0cde05647b28667161219ec53b40af86722bf44888011001e003419b8af911e2234c5a083fd064e236457580210d76427c2198ab720b22b6456b8e371b8e2884206891f123a3ebc337818b0a563d944ce8b0913aa1a1433d8b1514ee02bc36d91a91619427e008800f001a2be44788afd005600bc58083a7213e2b6456f8e35132a416c2398245060e0a141388a7ca3c347844aa86f70df23dec04851e589c618228f0c9551d960cdc57c800d209247844a991e390ee21d404851e18d762c34008800f001a23c4193802d00561bac37a81c7169a29dc0a6859715263bf407d83ab1df13b2e19b8af906722bf4008800f001a00b4015845d1656254c4aa886f10ee21d443486bb151e024459086eb0df21bd40e381cd0e92) (ReplayFast.packedGroup 6 0x37d407a8389142e38d46e38a0b146a0d6c2398aeb12463fcc008800f001a2584449801e95d706e45808af9200e27da572caf9065206e4580839f001a003c0088f65156e10543668aef1fda2afc31a802116562b9407a83891456285c3378a0b1df246ac5844ae5882a18d4016802b0022003c006814f1b7a37d40e88b0914ee11d433d8a331b8e3a5a010c1b91602003400780111eca2adc20a86cd15de3fb455f863515f20ca41cf8aeb15ca00b401588f708a62414010838901ea053c0e88475146a28c45068d9706b625146f689ab014e430a010c905082a2bac5728021142e38d46e38a0b146a2b6482191e906b247c423a8947128a37b4164852b03220bac0db8d389ecb06e45808af9240e2cac47b86cd15de3d940068011001e0e7c89c521585fe2012909c9f30499481e0068011001e3fb455f91858dca4612901c7bd151d480615683faa3e3105423951578602024443f82b2a29f214c7974fed9fda2c243088af903722c041cf8d909fdb2be447e86cd15de0ca40dc8b01073e0044007800d0b6e18dc7b28ab7082a3be4337869314ee24242cb8fed1eee238c58c8e97159628344f3876f06b13fb677c866f03722c0457c88fd06520e7c46888d5082a00c40178e97159628344f383590ede486a77cc031005a3fb2366caf90022003c00688f1229e2c54366866f234a2af477c8b0d0c3a2be44788e2c9df300c401686310b46176a5b4c9471bda26ca366c1b916022be447886cd1d322c22366d14f162a0044007800d15f223c4018802d0d9a29dc2d2869316d2176a366d14f162a0d2c3668ef903722c0457c845316560034008800f089229e409180af00ca018c016860b0c3a2afc6de912b225e111c1fa4ef983722c044fb8af88d9b453c58a8af911e20ca40dc8b01073e1b348ab8b2b23e21b94586861d01f6165c77c51578b6e453c58a8011001e003457c88f103722c041cf890f1c76049420a8903156e182c46f91568d9b453c58a8af90022003c00688f1065206e4580839f005a1aec8f88b2b121e1b3c55f86310b4644ac55b86cd23d147c68a78b1515f20044007800d11e206e45809185156e242451580f501f636f455f518592ba25528a7caf911e24042769c41501a61a14311835b142228346d18acb0b86230c74b47758ea624720dcc1b9015e00b4008800f001a00bc3ba8af5083a0dfc1bb88e5079a2c643e88a7c8eeb0044007800d0eea29f43ed8aa6969321744d44b05806200bc3e2921e935723dc23283890382251a3bacaf907461dd459588f7160a26ac7698b1493571dd45958af9074623dc7218b05074623dc008800f001a2d244d58a92a15b105c85640f991ee119407c838896930f4c5a450558c4a240a3bcca53119a368c50985c50ef20d7272cc5a50bc12c96360890f0ca205641fa4afd92d239620dccaf90eea0044007800d15fa06e455b8b2511ba453a592cb2515de2cac008800f001a2adc82a8a95074646148f88b1503de00b401591f7157e18d40ab83d30fa629f28fbc6111b2147c647b8f44a30b003c006801120aa2a541d18b2b08ba0cc447b802d00562af446f8f6500120f4c8c2838901ea390c0a951859656244447b8e3515b2240c82c860b0e1e3dda7b2c00d0022003c55e88df0c6e455a592c011001e003455b8b2b08ba0cc447b83ab23e2461455e8b25162a455c35386311eca2c342c685a501f629dc1c486cf1436295481e5185801a003c0088ab720aa0044007800d152a461459551f1801e00340089055152a237c58491858c4e23dc716505591c2481a592cb2b11ee0044007800d11be481c8088a9485eb168c7bb41b995fa2c9457c877503722bd459582f520aa23948a7cb190f9e2c1217ac8f7120602bc018802d0022003c006802f229e0df417a83cd11aa29f43c887d11631453e305802d0056239c4728b091632189c3e88aef15e607bc1e9815685eb182c057802d0022003c006802f06fa3ddc1e7920f161106e6595891108ba0cc447b8aeb15ca008420583a31b6606e41ad8a09141a365c6978a1f1596410482c8ded07120bd41f1840d165e24740e089a90a56062c4ce41b98816244422e833111ee2bac5729007165e3a3c5658ac51c6a365c50f838920b237b41f180a7024e06e42f390c2a00f182c018802d0022003c006866f0b7e2af47f6cfed11a2176a5a4c02d0056453a592c77516562bf44888af908ba23dc008800f001a2c545928a95138229dc5a49007165e2b146cb8e05157e16ac82a91f0a00f0044007800d0d0a47dc2d28abc96930034008800f08ba2c5447b8911138229dc205891911a2401c597866f0d0a2af45a4860b2015401e4688b151222117419888f700c600440078067001a2b146e38d97143e381482c83e3157e1aec0ac86670d7217441d1917a964b1dd45958af911ee02bc016802f200e239c584862124062c948c28377073a3d128c2c8e516320dc43e8915515e5401e47b80af005a0044007800d005e0df41ce83cf200e2a4a3bac00d001e00443ba8af9230a254c4b289632402007a906c3a31e89480e4788011001e0034906900b152948064788b15001a003c008920d152a0e8c3e48b1911c63d145845185801a003c00891850eea254a77ccef91df9367e2c88d9ea3e30044007800d11e248548f8518592c639b6736801e95631b248c2477595f2))) (q (q (ReplayFast.packedGroup 6 0x35d2037c00d00dd350e0068d429a4b00346924d4b801a352a736c1ab033e0fda1b4c00d06d200fc02088d70f6239b274ec7b7150533b629f84c886d30da441b8ab49683243c367894286d30da455acdb9003d2a4e298851487d70b441f5474785ae0c921b4c00d11a6021401e8041011228bc6e490d9157633b449e8edf156623ac5a083690e8e1c0c6e28e9d15251d1e46c86671a5606740bc4369801a28bc6e48abb156a2364042803f007a010401d80890e02182455f8d71152a0cdc1b4836706c60a2c3a38e6d9cda2a0a676cced001a02243578a2f1f2a4734215892f21b2372446985851ee933b60068ced152a43645178dc91576234c7708ab311d62d047514ced801a1a7451790d9156a372455d88d911a6021401e804101120cdc7f68ab915661c0447b8609157e185c6764369801a234c46b883706d23e54358823d1ae90da600688d911a624f48e68369098a178286cc8d3219b1a9c803c96712693fb60068ee11dbe10e47ca4b41801a2d027bbc7d70f9229f411d8a829ecb0b3c1584db991ae003401f80410f7a36e2765c1a109153b060d281f29cdb1edc5474db98f622a3a5a6cb4d003d34c64168a83104e1f2400f4b4d8f922a0a5a0c60b169a23648354b2b8d8e1c4a590c95d12691ebe3ae88670f5d15462f685510bd52c761e3903a86bb088c196835c96330f1c1cc4b11962235ea58ac75d10fa47e2586c87912a52c264ad89528043072408e401191361ce2007c8df11b50036008800f001a00848f38b18882310441148360960b04641cd4b0184d20c0c90a4af98b2e1b3c2f54af38b0222b2525c90f0d9e251a057c95b12a902462cb86bd0bd500be47a90d8805b163c2f6402180420044007800d005a239454a802f003e02bc04883b515e6097490140918022003c006802d11c62c24525809112052b963a5874d130128ae33289a38ad6200a449c87f0de62562057c02d11c62c2401080af07260e74449800d001e00440168021015e0e4c1ce839b0122238c5848111145506de0da81b7128d224e8fb8b0c81230044007800d005a233c01080af11da23bc4758b1d157e2cac048839b0232268c3da85ff12b102460068011001e00b44778abf11da2c744758b2b233a2344010826501221be408c89590f521822017c8930022003c006802d11ca2a541d883b5157600bc579489395ca0044007800d112636e45474af587922bbe0888dda95d7044431a8df495cb00b44718b40912700b44718b090022003c00688e5152a224c58083b123ee2afc5728b2b11d644e2572c021119e47b2449c89311d62cac53bc9631b99224e007800d002200b44728a95005e29f41da88929457483c4814893801a003c008802d11c6224a179c0d3026100b6008800f001a00b45828a7c8063258c4a9402d8022003c006802d157639b4017c021078e4552016c00f001a00441798a9514562a3c47683b11206182c018802d005e1e4446a8eca85e70084057802d005e0f0c1be42e785e60b9a100c20103f60d62173c2e708e528ae018802f1cd506e60538d30804306e45808af915ca2be447880208fa710a41bf42f5920e443a010c02103722c041d38af8804302bc016802f00422bd4515837d03722c04008800f001a240c3e98af307a22a4c30e82f494570044007800d11ce224e4818a4b16110bd674c8abf05ea2af2366c67b1212247a2f8c5910cf6170a033c411219900ae2088359058611ca010c021162a00ac58681b91ae22c02032c685165d018e4348976805701943668aef021e06e4010802b16122c545758b008057018c016802b0c66168c0a791d50c05019601086cd15de06e45808af900c600c4016802b0022003c00681f500ca2cac47b845300ce2af431985a31126176c0a78ab70cde03d44828a2a80cf06e45808af900ca2cac0108b1511ee3d92032ca770d9a2bbc0dc802100c607d403285f10dde019c5908b0880cf018c018802d00ce18cc46f86b50bb52c860dc8b0100422c54575caf911e23d9253bc1b915f22c041cf8ec1015e1b3457781b90042018c0fa80650be2236c57c8031005a00ac0a785df01ea17fc58488f1001a004400780650dde29dc0108b150ce247cc39f86f70122018c8418af903722c040578aeb164229e490083fb0ece0c0417f87b296430ca41cf8449122e472a575c00d0022003c03286ef14ee2be419481b916023ddc3ab8acb1642244c74b8aeb156d17c6016802b0be217ec0a74f778022003c006873f0eaa1d5c5478b2111f6244c4f34aeb95d62be2449c63311253d961cf8f449df327b4115406595f20194575c8f100422be40dc8b01073e2c54008800f001a240c3058621157a224e2d188df1eed01960dc802100c607d457c8b0106960194008800f001a2adc2238aeb11262b9630589f6912706e4580841500422c543668aef15f20ca41cf802d00560044007800d029e03d44788389142e38d46e38a0b146a0d6423a8f4513ee2af438885a31eee248c4718777163100860328063069606e47b2844700422cac0068011001e3fb455f86e50d9a2bbc5728aeb15f223c444949a39106268a575c1b916022be405780650022003c006844914f20fcc8ab895895cb18d4016802b03ca043c0a74893801a00440078fed157e008459581b916023d9455b84150d9a2bbc31a8af906520e7c572890914ee) (ReplayFast.packedGroup 6 0x1e1479480bb17022e54051809f010201fc04188eb12e22e643188f210e6a1aec4a18ad9141a240c3ed862d0f861f3c5be8b7917522e9491f88e3170a449c06480eb134e1054194835a92e33ca45c08b95145e186c31b8f308f0b18ec5da8d85175a241c4288f2908d23b2405d8b81172a3c7405180a1013e38b439a8a2f17321e147908bb912e2216c4758ba912061f6c3168b7d16f222c43d5880d0bfe3ce2716cf29170238b45ca4d8590a23d3405180a10f9e3612794cec9171a25b47a64f1b803205e2764cb81172a448c305863117322e444778ec91dea2e32764cb81172a448c716c631173218dc5bc860b1c1902ee5c08b950d2602ea5c0cec917022e347168bb917223c464758ef49e0b251c0df85ea9deb028404e808100fe020c48187c30f9e1f6c1ce8ba9174a2df4745828f170a08ec1d189a68d1f1a3c48f4b8197222e047a3468d8d1a12cc2e04b8197023bd45cc86111b2227dc1dd8b85247e2df277ace2d177223ac5c086351e0a3bca766c39521820e6275bc24522d938b675b8e2d12ca2e344b08bb117021ef43eb8ba916fa27dc91f8b849d6f182c30887858146027c5cc87850dca1cd2716cb911e523d325c0c5b71c5a448c5c085e50c793a9e1e38fb09a2b028404e87bd0fae345236ace331b2e1b5269dc5b31a753a8611a837e9c5b2e044778b790c26028404e8ea112da2ec43e48ba51b22474c716839d1e353a865bc8b811dea2e32725c91b095a392a5c0cea117222de42db8b811d9a3adc7538f109d6f189c75b4b819eb21e145cc863b176a028c050809f010201fc04183fd17021ce48b486bb0db62ee45c88b9d11d624143668ac51b2e1f544a18eef17612e067ac8b790c4e2e642db8b810c763c7402f805d120623ac5dc896112ca2ec422387d724c13d665bc8627173216dc9338b810c763c7402f8061120623c447688eb170a2ea45dc89611762212c3eb88791eb12e065bc839d076e0efc1d58b8116fa2e14472823b066e2d7477052678c4e028404e9169177223ac481839d076e0efc78d4f199e322df275bd1691d6d3c9e485840512393b365bc839d076e0efc5c08b7d11ca08ec766463b8c76259c7934ea98a26199231dc63b17221f545d888371d514996158880a86c70db41b187911ae6497e24e88da8c77497c31d926391ba24d2930ce3116f9497e34b80ba9eb338245be4f05874e3c141de8f58a4bb04440a6525b86fa02d477050f98b2243e292cc4a509c5495e4b48e16a4ab0b14239525392ba24e2928cf211719493e0bb83f8a49b235c925c3c707293c765c887c30f9e3c72884d1090af904b609687149e2f204478b524982ee19aa923c26b0511491624f84c8a487127c676516997321b948b44f0f8b2e42f45254a2f9e1e28ba91fc0a1013a09741e5828c9e73027c04e808100fe020c0aa814f07a20f2c06489a7170a0ca4757c4150ee928be5c88f3917521794050809f013a01fc5178b9523ee1f6c1ce8eaf16fa2de4146815702aa097491f524182ae055491fc0b5024128be5c88f39175223bc2f280a1013e027403f89030fb60e747578a2f16fa0a345bc801b04ba04840aa4a2f8142027c04e808100fe020c1ce8eaf16f205540ab80b5024203ac5178263134e0a341da8b7ca47b239c07585dca477095c1445239905e13044018569095548de91b819b1a4148de1e0837b11ca01a41e0837707260fcc1fa82110332090491ac279090948ce18f88aea46310dc692522f88520ce41f9522d91e63cba915c1a91cee48a600d80f0a44f0abc404521f86fa0de40d3921ea44b0ce41bc9223884a109c037522191ca0cec3ad837d06f21e343c881a70a7e487e16f806ea43723943ab878d104a486665c92178faa319a90ac345068e2ae2907c42102de06b2756c6131d59420e46b83f307f6067484152078b661bc40b98666a4071bbc28a51f98b6616c455c51378a8206ac037459d8b3a44da8f9c19902f5479e8f386ad1f16383c8f6c42b126d479e49c8935085a383a8ebc25b0f5928a6205841708ce28a44ce51d592be47464428952a39b2e1400a8013002e2ae28e5c7590eb62ae24d7c969063e22da386c70d135e247a386cad1132a1c32838c9451bda06dc1758d129eff31646218f7f18550e0619e875d06762cf419c907109421eaa1bbc38111a60dda8e4c0eb11ce0dea8dfc05b154a208a8d5c773119145be2d291d71d25293e27f8a4f13b54136060904ca2db0ca41cf8386a2b715e43418b2a9af3075c34387148df723641c9449389261bea006c00d1af1455e00691c89ac700346b15155801a46fa8a8c00d23994536006916e93bf00344ef4dcf801a373a89cc00d23a144ce006914ca1b300348994e45801a39126ecc00d1bb13e7e0068f9ea12f00348a84857801a215a849c00d22d941d6006915a9477003451d4a43801a290a73cc00d1cf141ce0069074a0d700348494087801a021a7fdc00d20e52cd60068b34810b0034042403d801a00f25a2c00d168902260068088807f003401f4fed801a41aa020c00d00812cf60068b3c9f2b003484b4df3801a37ca7c9c00d1f29211e00688469f1700347c94e19801a38627bac00d1ff53b860068f8a9d2300347484e0f801a383a6e4c00d1b91398e0068e62958700345614da7801a369a734c00d1cd134f60068d3c99fb003467e4d75801a)) (q (ReplayFast.packedGroup 6 0x246a895c8d1224319b4332819f02f143ee03486b8a1e302f40bc50eb80ba004c4ef49b7936e31d433d8c92a1a7043c3014a638c4607645318eaaa13709641c9507780ba234c46782ad1c3141d60d38446a0bf1bdc82cc87f12a141564408952956f017400a801700262ada805c30301753ebe08c86028177017405d4fad80ba1be484c80150026473401f803d0735125e463849694531054514404d86960132004c34b00113d5e4798f569e9b1d8c7a64f9591d641526bfc8f71afd37a64718de896bb0d0c5ae4a29883228a2026c26d00990d8e47283629ecb23bc87d4f17920e3c5a206c90b0819270648589c0801325040044f57921a43c27a9c91120bd3d3628092388dab23d436a4f3b91ce24e26cfc32b1b3d35fe1cf8d7e9e3b025c8694f198b4e426a788cb1b22613bfe4888fac970b23d45c24efb91d6250a058c91101613b4e47b91ea875f23c490643ad875e3b4a033c3ad00cd103e485840e9bd320e46f44ef58c3a474a42bc5a310ad3bce48991209d9323547ca4ebb9216402a759c85b24593a9643991d69d4718447744a4b91ea292a57cc8f515f1218648788609d3f23bc8d44e6f8ec241da6ddc91120b12d864738b609b6724447d74d818eca489a68ac3c709a92ee6318912a976b0cfc1f94205858208125d8c75921d52eb617f917e92e315844b84ba98efa490a1f5c21707d52e961058f64974302f48974b9580ba00540098017151d2e4602e80150026005c55d4021817a00825c6c05d0026005c00a8b3c96fb0f2c4778be68177005483a40a3847e1e4a050c4231271024e1e0839280bb01745c8408388ba416a040c6851f1901fe4728019046a3b8202ec07f1e9a024c02e80bb014602840408973116d02067a68093014602843e18e6f116101fe7a98e9f174a3d3447580bb174201745c6862901263c74040807f01061f6c5be8e311d46269a030c34511b501765ca80bb174218a45d48bad176a01744068bb900c22ec2687c5a311b52ee65d68bb500ba2ea44b18efe975b36045d4cbb911d602ec5d086291de92e6636086750e2501864088bad1dea3c74041806111da23bc5d48b9910f225644018d0f24052e5674f8ba501762e8405180a1172a23745da805d0c5220343ea87c317622ea445b88b110de2ee47888972972b3c7474f8ba50f16024c7a64b858d8e3baa5bcc33f072528be19b8111078a0e5a38ec11107923b3204fc01901dd024e74f8ba5101a20dc02e8bb480bf006c0bc405d9d3e2e9405d8ba101262e54342805d11ca1c7404f8acb00be246a04fc0bb17423a7c5d286210106020403f88e5134e1a1453289031b6622f44768b851d562ea45bc923f1df502764758f4480bb01745cc88ef01762e840498b950c1a3a94759405d9d6628bc02e8093172a02ec5d086850c4236ec5658a651a2a027406485c3117a3a9204ec39d1d3e2e9404f809d06fa08ec5be83bf07522de492e8b849b77017405d8ba11e3a020403f80830f2a3ef45ce4d1581762e8431080a1013e3d146d988eb170a2ee41e08d151b762ec2759ca2f01262e5405d8ba10d0a3a7c5d28eb31d762b2c53286211e8a22f447685c1175212b47a48efa9d773acc05d8ba101262e54342891b11723bca759ca2f073a2e3474f8ba5014202741dd8f18945f1c745174b8981ea00ba38ec71d0106020403f89a701262e5405d8ba10c420ec4764471d8106020403f89a7014202741da83a3076223b45be8b850e3a2e32517c093172a02ec5d086210106020403f89a70d0a3a7c5d28f1d145e246c5658a651b66240c8fb8b85117a23b45cc8eab0b822ea45bc84ad247e04447c49104945f02ec5d08093172a017e45c8f4480bb024c5ca80bb1742020403f80830c4228bc4d3805d17120cfc75d405d8106020403f8a2f134e024c5ca80bb17421884193868512323a7c5d28f1d00be01741ef890b0816402c2228acb14ca2834759890306b222f410e91830b813ace041808100fe269c050809f073a0ec42428b8c945f024c5ca80bb1742188474f8ba50142027419b8b8511e2240c1ce83a91e312876485840b0ee925ee07587fd87a20df2049cf3b1df63a7c5d288e301763c745c8897b2476287400d84c30b4e3d247ab8b991d66024c46d8a2f0bbe18fc91f834924a21ff44a84a2f8ba628ba759cb9901762e845c886290106020403f8e9f174a3d244d388e30bb218fc91f8eb29eaf3a7c5d288e300ba3d5c2ec85e10c6603ba50ec97b17223c740418a1d09c249443d54a1d9df625ec930825d170a2e4405d8ba10c522872930cb911e3a1eb4928c86f1e9948ee74f8ba501420274118923aa2d31384683500b881624724bdc0bb17422ee45c88efb1d3e2e94050809d010201fc04191691732185447a8a2f0c7e48fc5c2897b051e08ec80589a6a2d32ee45c880bb174218a447589031dea4942891c45322d9430610982669b5f09146d74fd9841609027acc8e1085224f27a3c2af100936562d58d949e7309541c940f3803203ca76cc4491db10ba623a847905d20c32798c86900613ca64af8e169e430ca41c54ec9971a3a9677a8b909c5b006c0774d859e7a25125c0c6851eb91b2e47a86c70b1e1a142f48fd91eb915ce365857285e707641de82f2805f183401749718942138a3c2c827126902ee05d8b908c77238c3c940bb9d923a9431d8bb5120a) (ReplayFast.packedGroup 6 0x4349b3936913be4d94044826326e31d843d6536f8c6e4a8c2ee536d91ca08d41be5365a6c604349a88337078a4d5c9b489df09b64d929b5c4db1f914da61328392a6cb4d5c9a59363021a4d949b3c883110a43aa9b2cfc926ad397e4708e5ea6c70f1419b8394a6c3350431c8152a6bf42642d68608a6bb2fbc9adc8ed26b31f6c633535791da23bc6449355878a0cdc86a53538fb62fba9a8c3c5066e4d3e0848394a69b35040a9814d0e6218e29a5c8eb11de3244517934991d623b465e825d22394a2626d88831f910bb63709288849b07ec17682bf04994d1e19e833b15654d162c788f51ecd2d2642f8b48a6870f246ed533d9ef6254c43a90ea92672384499933ca683039c1bd533f91c210a47ac933d86f6039c7074dd584ba0e5a4f8c62518c9194e33d86528f4310c4217806e85cf199c332816f0a1601ba137c41505ce11cc1ac802b04de093612689f1045506e6482845311ee1e843a581b8858b10544828a3515962b648f8847520863a5c1629071032237527fcc42b1ff1494e35388df24a54cee47688f118494ce61e18337243d4cde99b8bc3074e2efa99bc3bd0756305a99acbd3077a31528e2c73d238a1cca999c915122630da998c6fb04aa00fa997ce9111be4c7c995532d87fa0ffc7038c3ca65724dc49a86af22a106e620a839f0652251456c8ad715be283471a8dc7132a0e1c1c48e971a3600ac1ad8201032a14ac0dc532984ba2c6473f810d11ae347c6b58e08a64f0b4415a532583ca04340e743b986160ee2991c22f06f14c8649c8935263f20f48a845cd8b9a0dfa98ecc8d26371ef464453198f7a323298bc2ab00294c563e48c8ca6271f445f353118f9e317a987c7d717cd4c365f3930b8fae323283dc4e10f69172e2e58439087641ea2e5c8d911a20dfc98585cb1b9e24f2985c8d911a203b41bf53098842107c037530791a223543c984c50b924c1649e9303885a10ac0375301927224d42168dcea5ff1f5462f52fd89f234e283dc8d111aa01bc6e7907aa5f710ac7c9465586f219541bf51e792ce479a97cc5a30b4e235497c8c8925f6433a699c7431d9e204c69952fb8b464be464485a90b4e2afc12b8be70fb6317a867c7ad219e1ec297cc5a325ef1f0c62f52f591aa220c4ac85670f694bce374914aa5e32f9c1dd8c4a888323ac6b48ded088149561659254a5df01bc21592ed85460fca975c95312aa0c042b580129b27190c5ac8d928f731ee45f687c5195948c665987d117e9017602e9230a26f017489b521f80ba487a912c05d2449479e02e91e6a4430174910400d80ba00328abc05d22ad455602e9154a2a301748a8514d80ba45324efc05d13bd373e02e8dcea273017489c513380ba44ca86cc05d21b1391602e8e449bb301746ec4f9f80ba3e7a84bc05d212d424e02e90929477017451d4a4380ba290a73cc05d1cf141ce02e9072a0d701748354ffb80ba3fea00ac05d0029004e02e8012802f017400b509980ba42627c9c05d1f25211e02e88469f1701747c54e1980ba38627bac05d1ee93da602e8f68959301745644e9180ba3a42707c05d1c1d372602e8dc89cc701747314ac380ba2b0a6d3c05d1b4d39a602e8e689a7b017469e4d6b80ba35aa67ec05d19f935d602e8d7480970174025406f80ba01ba6a1c05d1a85349602e8d249a9701746a552e98596106a973c62518bd4b9602e80bb0026005c00a80410f654b8e4138806a5c3017434f869b00dd4b7e2cb86bd1d354b762d186330bbd4b6e1e28d6381d6358a96cc2db04854b5e02e804b05094b562d1833f1b7a1b94318811702322564300856921d64aac18083fb25a706740bd52d187964352967c9611fe54b364a992cba0160e6a964c05d1f26212a963c8d5119e4b1629f85410bc14b0e02e823b11ca38c43c8853f243d4b06663845318ad047e2ff811ea44701749114d6380ba47241be8d63257f0b6c95ec1ab0885442616f82dd06ed39d607383cf1ce940e6389903922114aee3428f5ea5731d7c3b08a7c80232264008499b80ba005c4cd52178f7a485a95bc5650b5619b46ca8665256b067c87852b3984a4ac63de8c28a55f4ab430185a30b5e03c2956c0b502354aae1f9830112b14aa646b87b11f924a9e1818266a54b13242f052a380ba1a94354806ea5431a6c335529f88a6252a94ed29b1992242464f529b920a243c64e5299998a2414663529798761f2c61852959012200c18082b0a5271ef461e4a7980ba0054009801714f14a463de8c96a27f235c46a81cd227d4a3e2b084a10a294a3646886990ccd4a2e00e850f05654a2602e850b00de1a640b48666a50f045c1cd5285846241e2941c01b02394a064428958a1e3072487848a58e6e229439a527f834207c293ec67b1eb949ee5de862d17fd49e642d8c0ca4ef0eac5fc527592da48ca4f8c9f113d149ce0f7873aa4e3303c937c7d517fd49b6605926b8f862ffa934c87512a1499e18e848ea4c31edc605525d8f9e3022928cc0924871f3c5ff523f80ba22bc456831d0b063e2c6d3893a822b0454042523b8ab2291291ccad709ad041e08380849e6f24147ae88f71e6d48b64828f5d1c7a38ea913c8d3039a0e52906c2570515480e16d83f2a3d73c9c8e9ce3d016146a66cb8a39128e250c32782f70a9e11028c1cbfb06622fe28bfc5330a2d44c62c7912fa3b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f44778c91022e4dd40888119020a40b49c384df09ba43ac8b9839307ba3a943ea8cc6a70f23ac4778c9111da32f49a4811726ea1ec29a4d11511d623b465e88ef1922181426e917326920e6a9c2c41508e94d2e1e58d41029d44564758c6f222a23ac4768cbd11de32449a584dd22e617e412e839aa69723ac63788eb26964d8e3e78cb4a69723ac4768cbd19fe4472969d00b0f6133fe3aa8cfea05b23ac4768cbd205a0974475911ca05b4d8c9c288eb11da32f481688d70f6140b69c288eb11da32f44778c91160a4e1c9c492d310e64d2c816839aa71323ac4768cbd270a21c43d953878ec21ed4438887300294e1647588ed197a23bc64884dd22e631bc7539114a6fb4d74663537389ba347a9b1c8eb198e23ac9aec7d518dd4d6e26e87b4a6970d0c985c265250d4bce1e38dd4a5a7004c00b8ab2a22b1f6c5fb5111822e16bc304503fa1d60e5a816d3750f693f962d785ad15650416475810511da32f42fb911c8d7f21f443d90ea826322d445682d90641041619b88ed02621afc08c86f91b7e0e6c0828c53155a2562082c33702621afc08c839507860e6c37c88ed020a256455686738ce62fba55fc9ed13412ab637c811901163e243d4935f0c1216bc042410582621afc37c833702320e541e188ed020a3d0c5f7410582621afc37c810512c2255c437935a820b2ab40829114955b04c435f86f9066e04641ca83c30736022c4ac895510de226413482151f8e08241b8878d0f7104169a581050fb62f12082c13101161afc19b811907360e541e18aad020a283a556c5ab1f7e21bc1348215151a1ee2507c7db18c1041609886bf0df202bc19b8119072a0e7488888ed11e223bc7a181048d7f23b44778c890bee2f9c35f8c8f0fae323447fc86f16111afe09888ef11da32242fb86bf189636fc0e688ff139f21bc4b1895691ff23bc986470b8a264a5235fc8ef026223b464485f717ce4d2c5e488b90d7e256435d81cb0dd61bd45a88c851906076433a87151512371c2eb891f186a0ff46f546bf91de23b4644886f261517de19b83c31f6115d626e84df00260102280c2630ec20054441902c8897068c0f84403a6be18242d78a8e84eb005c0098015157d04de19b83c31ba904d63eb801e82630cdc098839507860e6c09a813704ca4bcc05d413791da4d7209ac33702620e541e1839d073636fc9a588ed11de04d435d813717a232246298bef19461bdc37780bb2016325c17f81d90c5623b447888ef12a609d465d81050aea0fca13ac95b0ce504de13280bb11061bdc5f38953026e256c985413792ee1f4409b8755190d04d619b8131072a0f0c1cd8dbf026a09948a580ba826f1f6c7268c5e826b23b42018500820b19d431581d9174e2d8c61e8405141e364c226844b15962b3c56889cf1e66265438a84790d7e09d44d68135026e271405381048a0325544ac897710ea402a201cbef015e19ca098d34b11da4d8c08b937317a24df4651862b0262100c62981d90a020f0c5f785f712b24e04339c7d7197117de35d85f70bf61bbc64b85751bd605640bd819b033e19cc33a8671197631e447085dc8ce722f445c8715019a19422bac8b907fa10a465d856d8cea3cb2280c117066e0e4c28086f70dde43ac17f83fb25a62ed2280c337072625544ac938120160c0c4bb937b11c248bc2148379041640fc1344403822e0cdc1e08d21083a0e4c7dd83f31f8e121417f82cd007a277c159909926f504c647f8130880314042b6853709550c2e4b1938482634df49b99363022e4d2c19b88ed0262314c1e083930616258c9c089570dee43ac17d8487091a0ee621881f2861723b49b98cb90262314c1e0938726e60cdc1c99363022e095401e8cd10eb24b0a098c8ed26e630f49a58bd126fa328c3158b6316364d8c08b80f508d207641dc844d0896264465c8673192e1bbc7df895510a225dc4708131061628d45458aad08f20ff420084030aea1c6c44b866f1fc919ce476937326fa328c9a58bd10c5607649b18117187a0ee4226844b132232e45b18b1b01ea1c2c4708131146a2a2c18584790802100c2ba87190e361afc3398f10861723b49b98cb926c6045c19b830b17de0f0c1c98255007a16b446d8759271104c665c833702620f0c9c3c7d717dd1c2e23488ed187a328c65d8977080a364c33a8955159e1aec385499183b223b431593811f7e325c61e895912a61aec4ad8cbb080a364c33a8990877323b49b98c3d26fa328c9a58bd126c6045c1dc90eb26f22fbc3eb8cb927023efc64b8a0f161232ea1dcc46911da4dcc9be8ca326962f449b1811701ea0cdc37b938719721f5c5f783c3077223849c5c97712a90ee665c81d90c5604c451a847507720ff45f7837904764e263e48cac826332e44e78131019233443eb837d04762fba9c3d38112b145ae2eb83e30cde45aa507c405141e28cc6e38d92a6fb4d8c08b86e526fa25849c2d38112a14e0e0d480f0a70321dc43a89dea6ff1f5465c537d91da4dcc90c4325851a0a2c16a8324a6f721fc4ac5379866e0f0c84d5373a6c6045c9b3937326ea1ed426f85ff250243aa9bbc06f098a17629bac7610ebe00f29b9d363022e09948ce89dea6cb3b84078806904814d8e47688ef1912317c19b87cf0fb6321c5f393578eaa0f0c96153518ab613829a5c337078a4d2c9a8935726c6) (ReplayFast.packedGroup 6 0x44442fc85fc830323b45be85fd12b221d49bf40ef8bfa23bc4768b7d1912010c63c89cd0302314c1e3914701de32ec4af8f41058e1be484c8437062607cc24640ef91da2df42fe88ef19120604629914719460f1c0828c0b008631e44e68bd1076e03bc3779099192e0964189867516f230f4588821d25ad03be47685fd16fa23bc644804318f203bc00d92f90c12256408c938124310b1e8a388df12be3d0449c84890df23b020c0c8ed16fa17f44778c89008631e44e6856d230a328c0c080af24310606476804316fa31e446f801b11de4be46448105181617f437c86ef21320964163932d1faa06040bd8d8f0d62127c2f042c791da2f440ec83b7117e0b1c5458a91141a26541ac8479043a0c1c0258288858f23b44778c890dde325c84c86bb03b218ac46f83b725f209b445f90810e2a1c6433786770ade22541848a0b06b60d640648229058e1782184ca3308f20c2465c895b1ef122561db88ed174e2c6c4ce89a5140e27445058a3308f2225417449d1876e124447792f911da2d8c58d88bf06b6032c1ac80c912f2178411182c7898632b2068c1d90c560edc45f8acb159e2b445068f33132a0d6c1ac90810e320b1c23c80d1134a225450382e88adb11a45be88ed0bfa23bc644804318f227345e880ef00364be40828c0b117232ec20a85f90d761b943778ca3192e18ac0ec856c8bf318244ac89551ab20464318938112ed03be476804316fa31e463380ef11c64e3a1c8c259073503be08288ed16fa17f44778c89008631e44e68c67094a126400d92f901de274c2fc8395073609ec3c8938e81df23b45be88ef1912319c24c84d90036010c63c92f9020a17f44e689d30bf217d44ac83910bc23f5407781a1039e2e5443b937e8723006c24c89cd13a617d44aa895918162f441db804b067e30f4633866f072227449bf49d38bbe2d9407749d19142256c4e88288872327345e883b7067e30f412c8391213225644aa87d5197222844ad828f13a332ec10e8b10939b044489483cb09aa426209dc5e102761762279c3cb270d0eb69888c8686171ba48fd4285a5fe3232021c5fd020a23b447780431806302c12e828506161d848b9430b8bfa041402188ed181609745ff8e490faa303a142c105008623bc60188ed18160d0c1a093731529010e2fe810511de010c1ce83b1076e0a1412e830b18962f2458c8e7f270e235c9b387ac861709741798bc302220e5c68f84dd09e50bce12e8b791cfe2d741a08d1f09ba2d12142c043076e0ec41ce85b70bfa041447688ef1912314c5e8811126862d7496883991a2a49344698341168a4e449af84992132319c0f18955039e258c7e58cb90f960534656827d0f21010e2fe88ed11de22fc5be8c8914c603d40888119022e2f443138285139a32ec1798ca3075a314c1e3830b008632e2179c8ed0bfa2df44778c8914c604445e8862701ea046414289cd1976034c45f88bd228e314c20a835b1422368c4e885c5026613c4633404381a6189c47688bf117a1a142e18da114d2299410e89d3159604cc7808043196e2564145937b20150a1606988bf117a1b9437b86ef19462e5464b82590ce2170c6d08a69043a274c179813318a6010c1e383130509273647688ef191204445e880d30c4e03d42fe88bf1e82314c4e68c3d07fe0d6c50889d105e6461465149cd91da17f47a08c5301a6189c4778c89117e22f419f9185015e328c17989cd1b3a282c75585c506b63c543378671095a0ff410e8cd1192e4aac5da88dd0f1e378c7de82191fe9298e47788ed16fa32242fe8a63222a4874967d1110df24d2290ec8ed16fa17f44778c8914c648742d78343003616dc27186f70c064b44320521d80361b9488884e30ad22562531c8ed16fa319c31288ef191216dc2fe88bf1172298c04586f91d5e2a3c20185ad094a25c424c8603259e48741ca92d104f60f1c5e8864118a6034c8c28cbb082a1dd4406878f271f1f3c656521d91de23b464485fd0df21894469833f12aa30f490e8ca3271e32ec057937ea71f189447688bd0d0a2c44597821d159629942e084b50f2232b290ed1850c6a1ca465d921d17a14b3e37c860301163abc20189710b6e2c141cc833f0796255461e8bd10c8225743948cbb243b48746cf8c969d5f0d0412a8b0494c723b45be8a631d5e4e3c5474eaf91de23b45be8c890bfa1b942d693910c06345431a918518a62f4465d80d3259e256465c88811d5e32da531c8ef11da32242db85fd117a328c9c78a8f0b5a4e4412c8d150732314c1e58bd10c82180c35d86ef14c619c464b5391802e13649af538f868209541cd5115868609649434eaf917e22e44088eae96fb09742fe88ef222a317c9c88b7d0736044c9ba938e96fb44544778c5f2722097413685fd07360e4c9b38b7d023a006c3d984e10ace25629c8c8ef04ba17f446b938f9c921f546465387821a0e6288ad115270e0d0c68f938d89ba01029c4c11926cd4e1e12e91730bf94d2688886f7002545ce582839b250e4d9c9ba935b0079445612e85fd06821d845828501110a1eb2816c6270c4a2f122fec8ed11d623bc6488cbd205a23647f28263073623ac4768cbd11de32448168fe504c617f446a87b0a05b23ac4768cbd11de324488a93490232045c816826504c6424c05d8ab30c0215ac7e4502d91d631bc9a488eb11da)) (q (ReplayFast.packedGroup 6 0x50f661d844f18a150ee87184c90a7a1992a1ccc43089e3162a1bcc3f089e3152a1ac01302f15036a06891f1ebe3e1a42ad43510aa214c65b54359972216c65f543398460e8c6045431854e2022a17c8db068e0d147f65163a2c6321aa16ceb3267550ae5d08606a7331bbc9cc53ff86724ffaa14c69900dd508e63d94231901509e5978c0f1e023032a12c37f06f20f1407854239d6631e2a10c1a903560dfaa0fc3c327b150767808c3ea83703ec5e054198f7a3312a0bc7a121bd4e5619b9394a82b189c3088bc89cc7257c7315413878a4f62a08c40b080a2ff2a07ccbb0f8a2fd2a06cc3b0bae3142a05c7a106f5502611b87a106ed501e1e0837aa80b14f4264540386820d0c04454019952185c64753ffa4460dfa9feccbd0f7a331a9fdcc2307562f3a9fccd3b27b619929fbc0130ac649262d99248a7eb080413753f38f423c8e19e8f228adb0cac2b65391988a332460993911d754fc64448b8ca7df186c3088c5ca2e345c460953d18c064f449cc53ed8a62126c26353eb8f420dfa9f4c2e100dd4e466618811198d40f69c88c35207a2f029f3c32b07fe0f8a9f2cc7f27c747dc64753e1876247da9efcc551d66314a9eec85b12994f6e7b5849b01114f6619b837ca4f349e460553d7985a0e8c60953d598ca18a465053d3876e240e0218902a7a3045c26c8040a79f1d0c61f53cd893213829e5c0bd02394f2661d93c78f9231029e2c3d106f54f0e29b8584a78332f43e18c6e99cb004c00f4cd399a633929dfcc49074e306a9dec3371cbd4eee3798665277316c42d98088a76f4edc488890d187d4ede622891519854e7605b939ca76b41bc621891519814ece2d885b3010d4ec669b891ca75f31a43128c7aa75b01ac0368442a75717d427053a98f92331a407cd37101e32ca9d3c2a90435203e660880f19894e8e98893a2a74b2fdc3e28cbca7474e3c66453a191e623dc612539f92da22ca754cea919014e760cd81789c3f0cac70f539b98fa163c64653998b5618029cbcda712794e563d0939387820de29c8cc350b1e30ca311c62318ed4e3e482890d19814dfe4738378a6e70f3c8e4535992c21cca9a4d0a723ed4d1e6b88c58a6834cb4662530ba616321a99dcca30d8e3222997ccc7191a1b1c653532d8f7a32ea98accb909a231aa781cf03195e1d246565311920a241c661425184a232aa987c25504354c2e3638ca08c471a146504619a62a321a309c6230c262f1c30c8c748c2718343098bcc8c4732146388623179149ce93988fd11f63222939cc1d11f2309290ec685189d47ee216806ea36714dc263451f8a3e09da8ccc06f0a163fea8c3c1c907f545be0e480bd02414456035806d088943f64b692729d5318843088cab0db6324222dc5b11d51116622c845b1a25437e11d83cd06ed2b0e4b591871585426646a87550c0a180c2b392589e8b010c7a2508392da46ca840c313091940e669e84350d461a5c6f38175090e122c1e481f29f9710e441f8ff68fa7238419c87d29f4f16948b78f6b0cd53de69a3837e9c87010c72185d89d5f1a742d288e3212e498c4168dcf033a069c8b7866b1ed617826d1c06f0f424d026d0c5970d7a185c2f44d8b90f225626afc8e511b60cec19e804096fb233c46b837c91e330a4033c7d51831010e478804300ce30625a2c755161708c46b94b09867a0cec9c64ab5a5f218cc91e4a9191c218cc47680eb0bba14f47c9915114c708dc1bb406791e2010c0338a118faa30a2503c6010c06137c08790ea91df1f2461148ed91ce03ac96e48eb8216182245ec7550f5917f60ad90de8bf30eec87e406780ce010c478851d984604163e78c1881df256c9974067808623c460c87db17ba23c402188eb185a4cec4378fa70eaa39347528d3f2399010e47788bf117a22e408285fd008603bc2fc8c0316162e5c5f383b511da223c4378a070d7600c46258a1112a6256c4b08c8f190a10543d687ab04ca159c13a86f5190619d474b8acb158a2b3c5068a391e66019c1ad864f19b61c4c3ed851d0a8e40e2508c8ef0bf2010c5f380ef0eaa1f446434a0781de17f47a188ec93a30d0c1a08368939b128427049918dd62562476c8ef0bf23234021930e912b072c19f83fb20020b4415945f981de17f447885018bf21be437b8501129e19dc7d688d7171919de37c86f70cee099444a88d706824e343da489584ca0e6c8b985ff1cdd19de1a1930b002514062fc86f70df2140408b8343259914064a985f90dee1be4442886f21323eb42808ab48bf317e4888834312b21ea494345f992b24a049c48f89271a18249af88d9007e0e6a09ac13514f915b62058ebb23320f8a23cc3410109100e0649126841f083c1fd43099b1624e421b8dce858f04441e48398841f0bfc1cd418190ee2c22077c8ed008603469ac8bee808717f408288ed11de09b40218b7d1816322458d8ba718f24be407781810d761b9437c86f70dde328c5ca8c9704b24454547834125a239fc1cd8bd118a6034465d800f1abe086484188ed11de32244c88cd081a322e420a867501a2247a0c0c8ed16fa319c07788ef11da2df464485fd0302023404581191d5e138c201418191de23b45be8c89008631e4894804b01de4be42fe818109c62e548888259151e0d0473f82c7001e256410782fd05110b1e5be88ed11de32240218c7925f2) (ReplayFast.packedGroup 6 0x295c2be468f87ea0fcc0b7868eaaef55dc60b468f854e01ba173cd3d05cd106620c868e9fb30b3c7ec55a9884624eaad3c967127507c60e1819903e140b68168bc70c5a3172ad2cc310c4a30ca99cd339275a52eaad1c3bb077a2eeaad0cc3d10b630faacfd59f047a34f46f1559f85b620b43ab823522a2142c94a559d98663cfc624559b8bb218c44ba55998cda067c89c5597821200f2acac0e706ed16e62dc82f49a8f282c6e38ebb1af620346a350c5aafe4b84862559397fe0e8c60c559198020e8c60d55798b562a328fcc5a52af12b4e8fc8ad3157155e60769578ab1f102c19583e0aa57186ca95558d876a0efc5de558b8b4a1a4ca6c55898b564444546558797be0ea460a5585a612381aac1c41f2b030b4c1f9557fa5c23a4aabec4ab010d559e62e868518c54fde9fb8d3aa777559c9dd557b98da1344647524f868e493a71fce3f128955e697085e0aac705dcab18d3aaaef2bac5e155758b62199c332816f0a0e01baab9c1771a76471c1fa866d25c250a40d585330d71455646991c722a955c620f8fc72a154556469915507e9368e1e78da2aadf005400b801304ea186c5535215867e4852a14c695285143f631a90fcaadb043c3205203a40608faab5c51110d6200aab2c5d90bc203ac31f5111a2225592ab4d1c725c1559e2868088aa67143400b50fb80da43ea681d5330c42340aab2d55f0c11558e33685332ac3488c6f5555f8eb21d6c01e555d846e1e84170555b8b62005c0ba866caab321dc4ab5063a0c645d2a4dcd412935555e46c865b238d15ee63a857b18b94e667f9872927315556397848aaa5f4ffc19c82cf2a5d554e905801eaaa331a43148ca4aa9f0b44404554da6120fdaaa5c30105fe1ed2aa4c6f30dea474400b400d91c20032aa3c7d518615516633862518f1550e1a282a307f5550637686f1002d54fe36e86e1002d54f619c88daaa7730843428c1aa9ef53dc652553987e60be42435537862e122aa9ac31f078e1212a99cc5d0c5231d2a6ad4d5128554c647488daaa5f488c1f94eeb928e548477592c0aa5b0964182552b8b1e3a6aa94cce32a4f0e9c1d48be0aa4b186c62555238aba15ac459552198aa38ec613551f8b6201245159483002d200646b8661100154761a28fc2aa3719aca8cc3ef101154061a29500aa2f2fbc42d8bf0aa2b1994333853102de01baa89c03d007e0e741d18399157154460ba83faa2af237c8ab550f8ace15ac3da550d84c20052a85c2a30435542600f87cd14f94fc60438089010a4fc2960d2c11851541e4b69028aa0b314c2298c249d8f319c6238ec71831540ea748c7ca9f3236446a94f8a5db01bc20f92ecaa030abc1fd54ff867210749b954fd98a2204c62a54fb898a4ffa547caa70f862a3aa7cc01504a64e9aa7bc68518f553d60ba86e10cd14e9e9d38014a9e7319c30d8c88a6b31b7c9ac488b9006520c44554c7a98e0472a78c2db06f553be2d2945b1f4e3daca76c08d27392ca659485d6a9d7521c63c54e9998a1a146535487a90e32eaa12c4392849474e8e985d6a9cf175c71e8f3ea823414448f9411188a2fec8f48c2ea9cb247ca088bfb1d2e30baa53d411294e2feaa71c10d21d5538648f891b1f0e204462085d718ad509619b8a8d0b6650924e8c9d111b5537e35d8664a9bb0e4c09c839aa88f511c316861d18bd536e618844f188d536631b923ca9ab251ca6a9436a9af02ec8758398a9ab216ca6554d38ace138aa68c5ab0db61992a62c7a1079a4dfa7a9cf53298a30faa67c0bd007945d68ba8c449b6f16ac6db54cd988630e43428c32a99730f42278c52a98f0734a6354c983921822a63c1c90cd145de8bb8c80a98b3bac62054c381d24dba515c5111455530601e803f1631268e28889a2a97f30e43638c34a97b304c1d88c5aa2cf459c62b54bb866e0f0c1bc54b985ae1112a5bc19d1e2552d69b783daa9670f1c00982591a2a0c4c08492d6a963144436e8664a95f0f9ca56c3e1295706ec0b154a999123bf45e85415a82a31c430e8bc6853b0f9c1f182ef0539517e485945ea94f105461754a59832528e3e18c24a94321a44ab500d833a4032a4fcb9113ee4732a4ec3b11205526e1ea814ca933306474d8c249d97069c76550dba1b62e7aa4bcc4f13ee3082a4acc850d0a31c2a49c48709160f4c7dd54919ed651943798956a91f38d4511548d98ae1124614548b971a39bc59e503da07a3052a44c0b50079521e3428ca2a90b0f341be548390060c04404548187460edc5df547f9876135c611547d95ae36eaa3dcc3d1b763092a3ccc29181e0e8c1ad5477845a086aa3ac08b111551ce6208b2f181d51c644082a1100951be0b9808488f30d0c23c49df93be4f2e12c839307360f2c9e5544591a65112a36c95928ca1992a35c23726fd51a636d8d58a8cf186c63754658aca3daaa31c2d106fd5186617845318293b062458487079e3b02a2fc40b07cd3fb630280b51fd951763b29317100951660b4817328b201baa2dc665289219aaa2cd1610109515e6478cbb1d3631b28c1cf712305515646c839b07260f14826545399163294a1b8e04a8a332d43db8cbca89f0e541c9803d04be43aaa26c45d1835512e7d38f4f2893072c9ce54479792186c5e2544584ca0e6a4efc01313be02ec1cd5443986218a461c5441856e0c12a1fc6311be9))) (q (q (ReplayFast.packedGroup 6 0x567ab1cc6e12c71584e4939646aa5f01b4a9754ef8baa53ba9d3c345274d2d1600e8b449a67241c6994dc3921e370a9a5d34b02a12a462d18a908ca7242432952a9803a4aa291fc96d247d28761958a1c9bb3238c6ec4ebf80863afab03c6372c0d57ee02195fa9f8b23cc7e246ff91ca1bfaa34c8812c25444646a9110a7e7239c9f9545f8656517a995c63128d1387e4858e1e9b43010c6d053258dd64c928d2c04323492b0e46e8ac29dcf1d847735081878e420255ac5e515694b7e470932aa27718d489d52c98a824b22942c75b2509185630a92dea54316949505237866e48da808c0432021424e1329092a147010c85150738eca41ca74cc0431d31418e1ef9062a12f239484b566192c65562ae8c75b2cc152de34e95d09e47239c7914cd38696334a731c8dd1cc54ef61e093bca757159c9d5536d86764db2945c08f251548ae2ea922a9bd31d546f443ed87da52da8f9c1c323e541362fd904c9527126c549513785be44da755c32b0d0a242c8ed8b2e8d93163c75587130e361b240ed468781aa1a1c75156a9905a5aa2b55c6c903a7074c38a56a991ba4602b53c6c71f895a9641b9262aad72094ab556a381520a72b50d1db29c95a7e4ac839510ee21d4a71569d8eae20b43c59683ad061e32acfc757105a567c3c6513d889e3cfc89e93e6a197432c33293ed0f221e3c46b8841243d432e46a85b11ae5184e309939b191a2f5499790caa95352a4612569bad3224f40ce843cad3314d44245697916e407c2c2569586b6578c50447bfad2a1f1c3df8bf2ad2b31ac3e08be2ad27488411d828f05160c4c13556918a6a1e2ab47c23b29753b5e2cd8ed6ad1b1d5c5465221846a4882b45c53d0f153ab65978e0b1d595a2642d82f515ae3cbab43c2d5116d5a1611a8d72ad074fb4b40d483174a202270ace1529c959fe46d820d0f1944ae4688013002e44acb2e806b0a6605e43334ee193ce0b12688cd1105891bee19b85b30b621becb388ee0acfb02dc0cd80f094ff2fdc53f8bdcacf70c9c4658d4906f5599e2a08539116d43de00d85b32cba19b284bd0972cce4542571d0f715c546568ca85c0acf30b74884967906f14c7e98f8938acf302e40785475811a51d2b16d62d17ad59de2a0884e8dff1d6c37f547fa8fe32d2672c01519c959d6297858680ff0cec03f561980265862b39c3311831294e52a8a52ace3082401f5191a3222f9aa27c337289d59be2d5966f0c055136a268c32acdf18044b892b4acdb31a442d8c6eacd731ec42d8c809acb30f46568cb71976314c4098d671aca3c9ab34c2d505b6122a7cfc5a50d3a237c7cf566790821a8493156658b061e8295ac665256a19b2b31ca2307c51fde3fb8b38a2631a14898566191ba210c1198792acbf303475e8c54acbb159428b565b91ba373c49e879305b610f2b2cc23b283d595e34e9622acab31541d38c26aca747dc6255651811a006c28681790cd9593e1de8bbcac9b0674037564b986659268fb8c34ac8f34f44978237297559161e2811cac8715944435641811a022c443563f987a58f63e18c30ac7725944aa5639a2721fd434c81690cd14ade2b492b69eb702f47ad866d0a66199ab1bd0fb284d56661678d34a84f144c22d95990e15454e11c9152a83b509ca0e9472ac6b350c1688442ac670f341178376a8170f34a0547f78a161fdab18c88712b158be18c84848adb242c2b6562d98fe323c7568c10ac570214ab9c5b32ae558a641d884702de55faab5c7572ad556e663c94872b7150d60e181992869589e11e92e12ac95896299866cab1f242cac752db866e4b6ab11ce93273a3962b10c95b2941578e48a95e2ac3f21dc875561b867e586a113c3b5044d587663f8611191d586e99e92ccac33005400b8a82aad31964ab454f78036145aa06d4f719813b8ea1a80171dc54aee9da940d299a188ca7b88131e4e312495d8c4eac2f07b439c561587a61232b09d06b010d37be0b18def0619547e3b185132a3d47e6473806923f15846085803c9477237c0508a3aac1f516c72c4a37946e3acab06c62b0c4e31d2b05cbc70c422f32b04cbfb076e2f02864c9112191581e074918cac0b314c1d88c0aac07238449e93c501ce3492b00c23700dd57fe3db8cbaabfb1e8424253318b6216cc99855fb87461fcaafcc2af043557de1d88bbcabeb06840d1837aabe73da449a55f1815a0362af7c9691276123c0f48e0eaa170d14a8555ed996a57ae3e78c6eabd3001419981fd07c20f9c2268162abcf0d141fc55e58aba150aaf1c32b1361578614f83f2abbf1a7446f8e910f0a24d47078f69033a3e9c72c55dd8b1e306a8e0c0172381576e984848aaba31694ae84fc5921a3f12a60c3c72b9e2d74a6055d987fe0ec423955d7986a0cac60155d598be1b1c63155d38136025c38d55d191be1762ae7c3411e7155964739564ab9b0cfcae5d3090d1d572618f83cd12da1e8424355c7988e189462455c58112145aae1c7652ad6570c00a470b803a1d8c38555c390da5172ae0c96d1b6156fe11682a505c156f61e981ef091d56ee3b1851315cd56e661e85d718a556de4b681e71b6156d62858d80ab6708dc17050399a7a0c7481c55b182ea56be8e3957ea0d71d941a2906aaae70d1cab951fb84d20e624cdc01313353fe63478ff923f556b64709151127956ae8fb8c8694af) (ReplayFast.packedGroup 6 0xa3c16c878ea18b16948624d5b8682356abacc6f30dea005ababc49928755d56009801700755d4e0fa81a1034a1772a0dcc3528363052b67c7bf20165b3aba8d0e3100e5d3e8718ba910155d361c48df127095d2e3de8c52a3af21f48eb574989c25c9aba3d72509425c9a9b2d36516615d16406878b101d5b7e43e880aac5719b4332819f2ca13db60ba86f501160234b1596b70b620ce43338f6d21f65b7a737c01d002a13844428e6eaa231d841a28015110a5442ba1d13711615d0671a87f2ae7f022c04283472d6d5cf672b80149e7b241479e8942ae770b34159573998b2114c61555dd983a57742f457378ace15ac3d556b7ad6e0feab9ac2fd05f61eb2b99c2ff06021eb2aabd55728515896153882b10094596635885318d12cf68b28cb496732cf42898b389aa705dc6a98d3a9edb40dc7b6903580d640d21fcc2a307f1354eb128d52ae6316c42d9803f807e01043d8572f8cca199c0ba97270942010268bc4db1a2d2e1662f8c6318d62e14634572d802e005478a572b8ebe1d8478a56bb811e02342d895330cc9546660483291845522e3d887ab06062222969d2d3291554463d6826104225444972529f8d424c0c69e86a31a4a0a9cb5d4e398d8e38e2695cd2b11b23fe4419850b127a54643344d2b91b60b9c6958835127938e671c929eae5331dc6438cb52616155ab93c7b120161eaab90c75509c25c846b957258aca15843d557238f5a15a43d85721ace21ec2b48c6691eda14c4b48571f89c200fc3d8571d82ea4552b8dd309091159b6b368c66ae330ce4911958110955c5e65c8cbf0e921fbab8ac5070a8553e6045808f276608c4a7c50bd865242f2b89c7590eb6021ab88c7590eb60222b87d6c12d99386e1a38e1aae1b24144a38e3d1fad5c2e01083fa9b0b24146c2570986420b3416b83f284870b741215707803a4412b82cd3b05520a7caba8086ae071d5c3d0842f0a1620bc94a57018eae0a9c89c8808adff012c14756fdadee1e2c29a806eabbb577460e4e3f920a38fab7dc85512895be60db8474adef1e4416e878aadeb54ac0ba95732a020212a95c08b011a54aab79c08d1a7e5accb20503f817640fab62c0d306bd59ae18b96c49a7359ac63c4b1f963e2d9c5d58d38ade32c5c5af8ba31a715bbe2a0884a9e2b010401e860887430e8478a56ed811a022c0ba80852ab60acc299954cadd70c5412c828cab7356e465d40618eb60182b74c8b7115a0bf41904abd8eb21d6c55e56e790263032b72c11921d5503648f8fd7281a204c31156e3862a0a32a90c45306520e7c6e3917a99970d146655505aa4254144a356d18b56180430189712da154867e29520adc3211c3c545bb8b760d6a4f4c9e904551efe05d83248ce71efc33956df85660fda8bfc66d22fe199a84dc33f21355b7649e854326051fce1cf87f2adb71a8c69e8e771b9e5b6611c878eadaf141c98156d58d4634f46e796d384721e32b68cba10cd95b3e17e828cad9b0b7c2234e4f8222393ab65c53f09953f3e16d8fcead9324bc981850b24915b1e01e803f072d5aeeb5d9430ad8b123424381f3834607ca784cf0912891d4e3a9891ead8714449dc866a9327163c4c95677a8d25acc00a4d0b909e59dc685562b8dea58aab60c06b00d2212ab5fc069047a35d2559d24915655af619c9223244a0dec11e80e700dd5aee32e83f6ad7351a444996b3172913a619684e8a42b02ec00b90eb239a48541cd56b7a38e0aca94fc6c7253d3856194839f1c2a3b82b5ac6f512a951a6a34834702ee4802b59c1752a02022c37a962b2a57144caad546991020ab4a3487630a26202a98fd0fb2ced3b86482832908a60e7c77050bf921624446644e4b92220cc485f4d798d0a36746e38e4b010122ee11d9221051e0a2c17d826a8e83256c7e58d3d263e3b7a022c75700891496306874d0e961d0446388bb11821014342891f15962b3c5328e371e6602046eb8ee92a56444c8af8713014e149427441d98c1a1a142c7890b0bae2b2c5678a651c6e279c7998dd701023ba48898493066a0ccc6bc871512f207644da80d6ad630d0c08e521d92163c9c90e891aad5f09a492dc23b24b53b4e4b68317104a21b445744d58796135270ac1b91da500a646388bb11820d2c306868529ca38543448acb0052299471b84970bd15ab645a8f839f0622bab53ce0b12355a2600980172d112a9e0098017002a2a9ab44c0151579509622693e681ab03542e1499f90be267a90dc8e12849358e4738d628e1b010c3864f0f8032486a47cc90f1e1d134e47c84d2a8971a74a2556278e0e5a9a73ac4311ce9370e0218dc295230f4454846538b22194a943c343250d48de21392369cf33abc73c4e7d91c2259c7e58f8b26412b0e46e896b158639f46d351a9921e46a28bdc8f722f5509603494248ef3010c3bc54e18b4a589a775c9411dd506e601b81b8a0e3026483844978072125a977c8f32d1141be83794e08cab239c32a521ba5de05fa8a2c23b24353c3e47a8f0e809b250402644d389a6451289ec91122791bee46886faa89f0f04a2752db91ce4b6aab8c3452ae14f2e04593caa897512ca5b53d1a7724f424e8c8df13a1383630b8e0c8cef221433b56a78086002244ac08b11294cfe19c933e9f5b1bdc7d64e7580d239d28adc60d22b5391646e8e44ac8f23d4b53559f91ca)) (q (ReplayFast.packedGroup 6 0x182c2e9977f1ce60f34a044d178b4a13748bf976502e6180c020860b0ba23e2446d833b2efd2d3659c888511062a0c09a86ef0b4a199433390e32256481c0e4972b1b6e180c26e80410c1618ccb2e8f8900da2d34473977e969b169446d833b21892ce67df8134950704d41a486ef0b4a4a045a68fbf1106354cb958a8325c21a6c34e8b392d6a05d44bb9543261255349c682cd0c1218040e2860b090a2e361ce89029673220c68b8d6b25a52a0e333972f02ea54421a4c6ef287e36ac99581c91ad63efa09ac349026a05e636f8d8a826b04d41a48a831b1504d61a48d8b069221e43ae81350dea2e3459a8b392ed63a940bc974896731bcc37a8e6f06921d7443c8b35026a1694b9384e11e26006c2898b390cd601ac82e4f1389c21264aad94b686931694b67834911c63d0c78986932eda55743324f13a86a0d243aa85a511c6236cb67813525025574332866d0d3e4b840618f132dee023426193cd08f245a486087b0aabb1d54b928f6b0f165b04b7e543586921d54b6781350b4a1a7473186652ef25c947b54349ad9e04d42d283490d2636ac33290e312aa4a044ac896112ca220c895943502e6557430596750e69557673996570d2645a425085070f62161c12e87350c6e50ee99b890286935b3c09a85a519b60d24970869b0d3a557487197572876491433687b1003a58ac7e48955250250d415c886f12ee39cc422825d2d361e84bbf555d86921a7409a869b25c21a7c66d96cf0b4a5e04441888510de3b8c9c58e73108a0c64afe965d003a1d7c25082b90f620974aae977eabfb4ad4336943502e6595c8b484ab0f522c64bbf83cd2bf95e0e3ea8c64af035b3c4ac4f9fa14e240a1a4d6cf12b221bc73981352d9e336c2d2866521c655947cf92810cce2564441895512ee44ac0b996570692234c753977faefa240a8b4d65722d20212bbed5930f9e50cab4dc319090a09ec17043498b4a39642ec88db1faa052c99481490691595e3af876101090d261a4820d04260a2a895d12b2c453e7e2d2866521c6199c5358f9f11be257c84696572d3602dc046806d0a2e00743af84a111b60d2468f8e72aef70074106965d0a6a1e4abbcc5a50cce238cab2962302d2596abbbccc50f9232cabb6c95d1f3d5b3e54196cf10de1b7c66d86f50de64b94bb0976d25c21a6c188858511620b4c18282652ebe240c5f683a918455db6b6786f50de621bc972976b0dbe5d8409a817909c21ecc17d82652ee613246768537116105e66a085a500361d7cba38fc90f5a516c335849904ca176c0bc916f2aca0f5431f819902995dae4b191d0aec7256caef56cf95065b3abb0c88504b61eb4bb087b295071bcc37a8e6f0eaa2a0c2619748ad9f1bccbb1875f09c25b3c442976b0f655b3e37a86f32d9d5d8e37a86f32e925c9cbac8d6b2ed95b5e66295b18faa31b2aadc5a527561264250945b211904d609a875d10f251a46c58b8d8de61bd45c64d178ebe345c00b5549aec6021aa84c34506d14eee20f830f09091efe6e7893d2dae5b7209ac5a5026a4aa48718b4d0de61bd43df973d279a21bcb9392e51f924914043817725414aa647187550986018495488da969b4a04a1d90e32512556a3dfc1350de61bd48a49511279a5c9c3af87552a9249245a64135826a3d0c09a9509293e4eec3df5509a5020e0c4ac833f110656c490a53bba50216943498dab0cca34ec0ba93bb2d9d527e2d288e30eaa01843c596f711b64b24aba92a9868e00fa3dfc13525021694954869d1f3e52dc333908d0cca34ec4af863f02ea052c0a495330f7e4eeeb92876127751efea8896190f7e5422954ccdb026a4a042d289591106354ca4f92a91a4205d4bbb52a9826a336ca4f85a512b2220c94092a90cce05d4b6752a98b4a04d44ac88831aa64a04970869b083e5ddc0ba91552a9a45fc33691c7059a12849548a6f0c7e274a537c1e314dd5ddea88971f802e554aa4fc95911064a044bb96b5293d04d62d286f30dea1b7ca888a83026a21bc4a992e512c6256cb8f95652eee39642ec97730c7e0cfc13294dcaeef233c46997332e6a0fec1f9816f2d9a40d4bbac58511615dce2d295652ee3336cbb7ccd512055d7e3e797438fa22f8ab8fd2e10d36196414f83110b0a5d0c1fb4a838dbe1bd437988e30eaa5bdc3c897492e4e538411f97591ad60fb612d88bc826b1b7c37a86f307da04d41c19215110a474413289770f5a1eccbaf94b687db2a0c1f688df12be02821f6ca830dbe162437986f52a2221141f688cf11a65d24bac97472e66150c98483f287db1b7c2d286f50de639642ec863f0296051c06f83ed2d9f2a9c3e7961887db021c3af974711b65cd433583ed09092a0e37986f52a224b8434d86592ad2553446b8347053e5d64b8f41358dbe2a0ca5b908d0c7e052c09a4a838dbe336c541508d8b4a1a7446f85e095071bcc37a95110dbe25dc4a988852eb2004c84641358dbe18fc09a88df0d3a1bcc37a95110b4a178406f81492ede254cb678a82aedf253c97280870ebe5db63d6976b84b639cabb4c7c918a15d9e3ea8c68826b1bcc37a95110dbe25dc4a988852eb2004cbaa87bf02695d9695a851722fe01ac87857498de61bd4ba455498d364914b9341d783ae11d2541d5492a122a0abb1c3472ad15d863af84e0aebf1d7c9d5575d80420e6abadd0c50472) (ReplayFast.packedGroup 6 0x238c42383118eb608cc3c642538b4a030c33282530cce05d40b78d3b026a0c4447196fd2e222d32188c7bf0b4a030c3338175026a2ce41884f138f6e3c8a59cc875283d1efe12981350b4a030c33289710cce1efc30481c91e2643aa3dfc5a50186199459c87bea423336ca4f47bf826a030c2d286650cce094c3df921119a2238cb1192ebac822562908cd3b02de05d4a999211068a005428192ec8f7f169406186650f7e25dca48813525d62a5466852eb826a094c2d280c30cca199c69d81752a66484400a8f138aca256274eccdb12051efe2d280c30cca04d43df8cd1152a2ce6a3289589577373c037893d05b61e323dfc8df0186094c2d286670cca04d469d816f02ea54cca8487bf07e64c0c2818b4c8f7f0fbc67e893c8ecf0cfc7c88bb484a7030c12996610b4a19940478f6b011604d43b3962311c633423b3c5a5018619940478f6b0cce354c0b7876711c65c4cb7e47678186094cb308b3884a7094c43b831181862562129c253060b25dc061895484a7023c2d280c30cca3dac333813511be42340cd80b719a2373cb89878a8187030c09a86df0de6094c34d858525c21a7c37a830512c60c743b388b72eb22e540098015108e3a72182c0c3026a1b7c37982530d361614970869f0dde336c3df8877062222c489b884705a60b7418289030f720e7412c977f287603ac1bb4253818604d436f86f50de6094c272c7671699094e061813509ca1bbc36f8cdb0b4a4bac4718a9529de3e9c26184c50dea1bcc5a686df0de6161455d88470f0e05b40438253033a0cec1bf425392060e748538253062a0a1a55dc87711620c44037816d2e2659fc0434a9591c61694ab28e590bb2516c31f80e901be5bf43ac875b15763c4c54a52eb826a4316547905d995a3c8e3e18c64951f1edc3e78c668ecf21dc4b183172d59139606186f50de604d427289631ef62d32272c1350b4a13948a48fa724921d9c47184c300c22a3a3b3c0c3026a169479188e70672236c3b39245175221dc29b88b1062a1ee2791c1350dde1bd43798f23067e277c3dc4f238dde1b7cbb844e5818604d436f86ef0b4a139447180611cb2176431f80e901be211c3c58759151d139636f86ef0b4a559406181352ec61bcc27286f520ba234ca1a83832c3648544a78f230b0a4314034831125d53c8e03690351e4550d636f86ef2ee54316379806f109a05bc458866b0a2e0fec17c97589e471bcc37a8f2311a60fd40bb90c4a83f21dcb0c87b717294bae45896cd2b01431646988cf07ea0fcc330957d0565417636f86ef0b4a559472c85d90c7e04ec0a58ddb2ee13c8e1a2801505520fca3beccbb0caf1edc65940c38dde1b7c09a86f309ca1bd459c80c325c21a6c32b8bb10efa3c8a7aac9f719dd3c8e47185a51eaa53bc82e90c50dfe1e8411e8f232421431666d8ce7120619cc1ce83a3063208e4a52828f1ab652cc01d505d99b633bc4fb8903294a19cc1d88239283e339a7aac8e319b616947aa905d29c21bfc9f99210a0bb336c67389030ce60e741d196f70472529446b875b29665b1a7aaccef120619cc1ce96f70472235c3c7921f0762339a3bec0c30cb24b84aa181350dde1bcc2728b390186195c5d886f524225524009458987a24b0a061c6ef0dbe2ce447185a50b123d54a778fa702b213142618135218a336c37a86f320ba030c0b680bd0026236c03787810efa4bac9f5830f286a0b84a5b92cd293d52de66d847d072a527ea52944ba08a1ef4a1fceb9181550d6b1f93b505220bfc1cd9183208a50d49695045a08a32e2a1ad43507ce28945688fe1268150d63de94099816102c65d52eb8b4a04d437786df1672238c2c490c51eaa130c7d3905d29de131466d86f50de625dc975505da0ba4844b60875b2cfd4bae061816d11b601bc3c0877d0026254c97582fd05c210fc5c6837c9eab16242d28b3911c63964a2d86f3281200743ad851711b614d47aa54099672238c72c86ef0dbe16942ec863f01be03a42c4945b026a48443ac96fca18b1bbc36f8b390b12398ca25863f218a3e9c26284c30b4a502437f95ad2aa605b46e754098dde1b7c59c8e63026a463e90b918ea5a71ef465b518f991a329c8b4cc57225735c460750c591c61694ab28e5928b603a406f965b1b9e1d643ad893d1f1e57122c4cb3911c61bd437981350b1243148a484c3098a3e9c924816f00de48441a28233002a0aa43ad95710f1a0fccb8c96cca18b2ce409a87bf0b4a238c0308e590dde1b7c2ec863f01be03a409a86f309ca021cb8996fd09551efe37a86f31699162659c88e30dbe162437785a500c21efc8a484c32492554a3dfc8e30b4a39642ec863f01d2037c6e787bf2dba542404386612d6d43067d1918e9e270ec472147678dea1bccbac80150ecd3b8e46f915712712d365ca87c3154d2ce609a8cd0869342944814135826a1bbc6c58135169a0d243aa88e3026a1bbc2d28b391dc63c4c970869d2aba5bdc95a85cf0c053c4e3aa85a511c6236c332866728ca5dec0619623271a5322771c7550b4a238c46d86ef00c20d1c78a84c3293d0d2609a8349169b21bc7df4a838dde452a1a4c1350dde16945418b39110622145a6869f0d363b8c1a4875f2e56345e0b9917e86932a0c5a6869d026a0d242d28b39110a1bbc441869f0d363b8c970895512ee345c30486012712)))) (q (q (q (ReplayFast.packedGroup 6 0x54b64fb8c1caa2b47dc62c83a71855544637986ef2ec244b6baf912d17d91d064708740a6934d2462554f781861bbc66686f32ec23e7a824cd410dde030c31c86f50de649040fa8199034201ac0d293610cd653dc82454f18fa22f92a5bcd410c7249040fa81990342068c9b094b707e9538619888fd1ecd39be37794c51cde030c66694e119721f145f993791972343461454e18f7a1f5c6298bef26f241a2a62c6f30dde5314635976129931f6c5f954c58de61bbc3ea87d72ec22f8aa5bc0bf209139be7378d64a96731ac3e78cb08af715ec63e4e6f9cde25dc8e854af999a240a860c939218224d2737c8850de61bbc37a8e6f2ec252bc3aa88dd0f564f3488254af8dde1bccbb08e72a957229c17c8804828b122c0a28486a923240cb0294590f6e3022a31d2af0cd951663db944ba7a62f3aa1ac2b31769507e5c68394a813097c1a0839aa7ef182ca1d53f3862a54b24bdc8e712f51eee4818ccf0f921eea93bd48124ee2ef29e8c7bd17294d664818c0f0762315a995c239050d4abe2b084a122fd4aaeb8283f2a3271d5446d518fa81230f2293c5270a461c4a846cc0f0f92302280ccf8f12793fe630589029e0f0be45d24eafa40a2e521edcba528c504d622d86650cce142c0b48f7528b1030e1ed80c3026a3c1a72cc45b0cce138c0e48d949b5716943338fd51cb13596823921889cb3b5c53942538c52240a09ac2530dbe04d437a86f309ca0f6a6b1c95f21b10f6e82383da99970a44a574801a9560f9a1edc1352431094e061825307b6200454acf130f861f143ab88251c622f8a400c3db018604d463387db0f9e2fbc8a28cac87b71b7c09a86ef07b61f0c6238c5f18c635c45ff42538dbe094c4bb81350dea1bcc06188010f8641545534801a0aa2e52129c0c30b4a1a7446f82531d5e24d449c8d25033a069c33590e32119094e09a80c304a62004acf8cd0929f0f141ca4801826a1bbc36f918e87b7314c6448ca31ae2302a129c94f11be1a7437a85a528d24fdc665975906d2003c7fc88011066201c33583ef1279030e06181350b4a094c349866512e24cac1ed45d38c6e464a1edc253018658ec129813507b6562ca2385d3188e17445e245d3a88e1f0c6298bd10ba30ef448143db8186094c1ed896112a90f6e12983db026a174430585d3188e277ea4e8bfe8ba71f0cb0283048ba3169406186930cca36ac09a85d125d64e721edc1350186094c2e983db06721694349866513be10944ac92ab2c85277e06182530ba60f6cac58dab00420ce40b781750b4a1a4c332806f0a061efc96589588f7f511ca1d45d39b5605d42d286930cca25842e985830b02145caac95328ba725846d5869326b21ce431b81f08ba31a4c2d2919f21c6176a1edc5a50186094c3498dab0cca05d42e88cd5026a0c141ed87bd18d50f6e2d280c304a61a4c6d5866502ea174409a83da8ba30cfc4ac856528ca402c1c989df07360f7409c86370bb50f6e66a87c3060b53cc4814253818604d42d2825325c21a6c18285d107b659bc2e785d30f7e3c8c66847bf91ce08f437f96f70eb24fcc78a45d3860a04d406183db2cde094c2e9860b0ba2239c970869d0d364e2c4818d63073a0cdca7893d887b71744473830504a61a7434d92e10d3e030c09a833924464aac1ed8f2329fe3efca9783f32de6221c2e982a327a24aba1edc3050ba2239c19c8d0f04a61a6c911869d25c2030c09a938b0f7e2a5492288ed2da2174c9ff837b046e0f6a2e8c30504a64b8406181350ba23594b37860b0c66012c79189030ce633441ce8319203135962e882530d3a0c1497080c3026a1694791957319a2238c0308d648ba3094c18280c3026a507cb37860b0ba2173c319804b12060e7485396052eb63c4aa0fc2530d3a0c1434d92e1018604d49c587bf152a5dbc96dcf131eab319c3148ca2952b1694471962900c22a546b2cf150eb2130cb7b43059aca094c34d83050f4204d466d92e11eaa258c18e8b8d090d3d563d088e719b6240c3398cd1073a437c11b94bb117603ac02543059aca239c09a830519b6094c34e869b25c21a7c7aa8903073a358c96d83370096500c3dc8847047a1e3ca77837ca8070c6c11b828e9ac7240c1ce88e72876358c46b96bf27033c4c976cc5320d327dc6124eef8ade3bba7aaccdb19de3d54a52890325b60ef48344d65826a030c66d8d651e46491e4819211ac0a43de3e18c4707622ffa6b2c253026a030c1828cdb25c21a7c2d28ce7289652944ac89032c8219cc668839d076208e46778319050e402cb2894030aca4ad41ca430584a61a6c97080c3026a0c1420f8f231aca0ce41f982cf298a19ca6b2c1350186094c970869b060a3c8c34e9573083e48444ac833f176a56149558887054619742b480891762334254ac1771aa643dc336855911620b3416b924e860b336c129869b25c20c1409a80c30f7e5dbc4738339244654bc1f980eb053e0b3c16682a30096491c32a47bf87060cfc4ac91c710ee21d40ba9214860b094c34e830484a7030c09a85a50cca199c4b887bf04a6182405e81c927023efa129c7bf152a094a59ccd4102992a560618f2284a7094c2d280c328d9094e3df97630b4a04d41298a950186199427b905d12b221443db8d6484a71efc2d280c30cce19940b78b3904a53c8e4b189549673169487193f92a2a) (ReplayFast.packedGroup 6 0x44c26cdce1b0c42328c3db8ca08deb0cc437a4d4f9866188461c4a3f818651c23b3cdc714421bd2163c0291b320b1a37ac40522d50b1e01486f51a9e0b1c43b8fbe858f00a404787670dea28fc6a785ab011625649c5900b1b360b1c9438ee926c3023cbb29409010d3ba62d580c30a4a19043004d9b818628fc014928112b20bf4047808b20164e2c7748c7d194e32e46148cd1075e303c6cd92ab8f8a2fca774ca3f00524a049c5895905fa023c045900b24161ef4612943f0f9232b46cd890307522fba6a7cee91a9d446688c8c0aa417030c68151cda96635863e497829a9f3234940931a8ecf00a477487669337312c666952c8ecf353c4cd86f50116023c01493191f7e2554805830112ee1d9c06186f51336353c98c85ab005255cc9408d61239a31f46148cd12e263d6c1d78c0ea39b1ef46a74f5b91ca54f26b0c029250235126a7c02925021bd46448fbf10ee48624cdc0290116023c6a78f5b239a266c4ac900b16f20e746b0499ba39a3d6c014899b1a9e3d0466a8d619e8a35828e6cf5b0052266c9408f412227328cb028f44a0d334f4aba4f5b818600a49408d4f19bd1bd60148ee90de93cd662389f718311bd601486f51b3322044ac46f5818600a451f86f51eb641a42f28ccd00863cd490c858f0116023c4ac900b05fa50643de8ca7188232fc3a489031d561f141ce8c0f1b322fca834c0291dd21bd46684fa5a73a199a7adc0291dd2179437a80c3199a334490c87bd0f8a2fcc7ad8c571f82303c48183a3073a426c6144f5b818600a451f86f528d255cc66885e5199a5c4c90c87bd0f8a2fcca7c8469293a25dc607895711ca0ce4718823b06024a141f9913727f21e4279accdf1dd321dc4ac4e699aea08e40374ce1874e338251fc029147e353e43b8d4e9af30b8c6124cddac0a47da569c33714f20e6c2d98f5a94f30cdc1c996450735266e19c8429133528fe37a8d6493374aacaf08d3c8deb00a494046f398a21f2462b46ef8cbe19864778c288cbf0e9c7a245258b62128489041d98eaa41ea014c6f50de600a400a975900264704377827501865a2435d865f172a198455b899b239a485453c81d91722513c4d395131e89076602185251ae207624cdcb9501865a243068015002602ec2a48b910f7a007c3db961912061f141d1899b134e0c7c6cd466180521bcc37a865f172a0054bac8013238243ac05d86ef04ea198451f801f0e82269c6b88b911cd2234c1cd4a3f80521bcc37a865f27a11a264d38da51335198606186f30dea5a2437782750c1a0054bac8013239a1ef400f87411d72269a32fc0290de61bd400a97590026196400f886f25c9196600980152415152630689f6892f2e44171c3a723ed03fe1d191f68053196444086ef0052197c018931d0052196444080ff00621984a3486ef0186197c0218ccd0d76163c17185490d0a240c668839d0ed228fc9d9968d19ce342c5978eab0d122b2c5328e371bae125c2ab45498cb200a4569865f110200c49a042e3910200c46a240ff8cb21bbc32f802901fe32243de8f31191903fe330865928d21bbc061865f00522b4c66688810d763374798858f008611a417193410d0a342c4858903256633441ce83a307561d5c67388e5244235e47d2970314da2a242ab8e9f22261c4c38a80ff0a92074478e848503060c3c0374d0ba526310266ec6590cbe00a465187bd1e62329a330c0c30cbe31e466e86591e6200a232fc6590eba22047c286590eba00a4bb580c315a61bbc66688810dea1bcc481839d2e4e475cb9987ad214a4224402880b04c2197c28986610082357c06e91091a152b4e4af905480531bbc32c94690d762b4c0218f3528ba53dc7748c4f189630bc62c8c530b1e1edc54a8bfd00523aaa774c0c30dde33345698f350cb251748348ee91912527460187c526f22f9a774c0c30dde33345698f350d761964a34945d29ee41a477489030f860ec454a8bfe9dd3333465195b929d62b2c75f949d14ca38dc5e88c0b1dd23a7c1e29379019203d49b054f781863ed2834d47120d2313c60b8c53075e2a545fe5069a0d2240c54a8cd4a8e331244fb8c1aa8bb25dc82a4f35830219645698f350cb251a437780c315a6333444086f50de63344416959f11ba5174a38870b010e3b94bb74ce383663d8a569c0c30dde333456986590eba3a9444089032a4e1eb41328ce295a719645698977161940c67938c3295a719643ae80c30dde3334440890323ae5ccc3d68f9f2a4e202c132826111c2144c56946598dde030c66686592062060443b8963062e3f744578b8d298b121c24693090f420b7c0d18444a06340c46b250498f8632e2818c6592ed65312737cc2f2bc62ff270dd03118f1196682486ef1c36030c35d90491cde53dc3a086591f6a0d2c02190c523ee0e7491093b3296e54443e18c69188e30c4636874903b154461a58c53197630f40ec83a70e7e2a3461254b799461f0c6314659a0921bbc32c8e1ba5ee322232cd51129ee0ce40618e6f0dde412437a86f3218a23948fb839d244252dc70d83f307f65c4c04392230cb243fc41c84c12e2952de66682ff05f22de4a1d8d99296d544606190491f6953de37790490186333492350498dde39bca8888770eaa1eb413280c30de61bd4b938e5727663a9466693cd29ee239446d8e6b06ca4124a1d552f9896)) (q (ReplayFast.packedGroup 6 0x3104198906911ca1d5448183a907562fcc7d28bd4a0d332fc4078cb10e8644c2817d2ff0186333415a80290016273c19a89c71dda40bc6b094af20de309c3eb9068a0df1d54472802901860ea41d5906917e22f4c7d2cf491f4a1622834c58f0d0a1f5478b84ad1e922f8a817c029018630843e48ca111ca1d54481839d07522fac7a492c31f4b38c4aae88d92d8214fc8f04eed8052273c4818e0d9c022ef63ea9592947f30741d18c029177271c19a80290016273c06182b5199a0b1c4ac9573110628fc20e8339117641a251fca3f183a3ae46014a3f8052273c1638a3f148e2ef46138eb918192ef6342858f12062ef4700cc290746303a5dec7551e2e12b45de81750cb3005c32c4bbda2aa12c43c596f72ddd291e6108eb9180d28fe4078a3f148e2ade65f87c9195d291e3428043120e246c5658a651d46240ca19908d0e860d3c8984a3f984203fc60349df867e05d445d96b704c63e424e3c2b50052002c4e796d68e8325e44c0899d13b20a4c20384bd82c60f9a258d1552d210cd60058333818600a44e7902e85c725644aa886f12ed002e0618ccd00520b8c70687410016312c644949d2632300c19b89031d320e74b4f8bc880172adc51f80290e82383417180c3056a3334163858f12060e745de808d13be002c3db87c5066a3a64628833317c10cd63e28337011a00a478988e524424ee47a5971106660e540848bba866723940618fa5047643ec95e94ba82032f545f980dd2255002e4ef85451206163c9da83830086030c58d8b63194653ac62995b9187a41bc74c83bb15962b145368a8917de2994b558ea31dda03248958f03195a26c43e784b1066a0ccc0058983148e271c25e81010bd9277e481858f008658143e189df189e31546178bfd0e923aaa5decccd12060e749da8e01177a0cdc472922114f240641c996af07292ef648196052c622ef43428c4f0762301a5dec04329ca2b145de8c550e9239ba5dec39d00863a641d88bbd181a5a7c3a483272d4138066668903073a4ed40218f0319a24aec56589e7064e3804b4f94909c03486c70087b71d32586480c8bcea437314c5ca8e99239740645e8506f9b8e00a48ca906e956f00a43a082b526822adc8cac87512b145a606e97109f4b0cdc1e192c3225623547d2512b91ca596255bc2b518b232a46478e0d05c60b1c55b8e991ae22f5c80c8c10a12f00a44ac4ee9919e1d845984e0d856a0b8c0618ccd18e231247068ee918f12af65f2833715793ba6a4e8c01066e240c3db83bd077631dc5e38be5157b239411d85892826037455e4e0d8186312463a802912aa25dc4378e0d178e5274600890307762f946bcc1371c1204249ba4a3f85c60e0c06182b5199a0b1c0148959067e25544bb8875242a3db40ba83fb133708442a4cb8d16f10b8e06182b5199a15241718d7913363334a38858f00864e049768a3f276a1d2484b8c4f182e30bc3428ee906622034b2991952d42549c25690cb84761e3a84bc7490b1e010c4fb953b182a175ca4e8acb17f229944f3890328763a8c193839d19c21624064823b16f928fea8a8c7e85c7030c66682e32a5d22ee0ba83f485c715240618ccd005228fc17188bb182e52745fc8339212e240ca1d858919c1425e46a9563239522ee0618ccd056a152451f82e3058e00a48fb839d19aa4cdca93922111760ce447285891eda5d54b5e88d50a0623ba171d2ed1c020b8c3db8c229c031edc62845499c02030c014899b1e8631f46538c570a9230a23a0c0291e861d02819cc510f9e311a733c7cf18d9380615a888f12ee00a44aa4d7998aa27dc6134741856a25dc0148e01058e5ad4a7b42b580523d040148e670e820ad40578c8c8e8302bc62b42b5856a1d047339033018600a484b8d51194e44ac3e28cd11af22fca84bc029058e02bcb185033805202bc65c4d79a12e584c47083c31af1399e15a92169af308ec86548ef91b623bc3364a6b859e0aca477c1772e211f2e11d83d106f11d06061899b0f96030c6668a3f11de30a43a08cd523ed23be51f91f719aa0e9c3a08c568f970ad4061931b20661ef46bc8c52856b00a47a0802914d623bc3e58ca7191a45a415a85f71ccd29e600980bb14f1406619b94f88f9723bc3e58029018650fc6249769056a4d2467f95330ad240646b542b591de23743aa8ee50f9600a453582c71d8a16c415a93b9010a53da15ac3370eaa030c13182350436486c15a554999fe0974a9984f31ad554ce12e88bca87f23bc1638029287e0ef41d883bb2a230e744ac888329ae517419b85f7072a04345dd545da14e51745de54f9821a253aa2ec25d09e500b601c8035005a2d4a477c029058e29ac8a588ef29ee50fc66a945d2a5153de0099068a8bb1d5446e96d51c625174b4850198eaa2374b6a969102d2373c80c8abaa8bb05a46e7424d849a0f82477c02914d6030c4778c7d191a315c1718c2891df5da4a1f83a711dd50fe06194aea2d71f543eb8be2954f1d8412b97228f972a9c2d985b111a200a44ac888301865c843e55069802a5c7a3e5c02912b2220c55385b109c216cc46c88d514d60b1c3e581752e7e0fec10887b0954f00a44ac88831aa6255453582c7239a237403087552e3e05d4b9f86670cda41a424d892b125e1e4c16783f68f97005c00a8aa72c321f2c00f4ee998b2305c1988c4b11fa) (ReplayFast.packedGroup 6 0x315c3e484b118a109d6005896501865a2413a849724292ab6556852495a725642b2856927325342556c00b12c22574b6b47a5846a1e32258c00b0dbe45544ae896109625574aab866c858f0b1c292c00b0dbe2552286c5ab00161b7c33394630e521802163c50d0b56030c005896101161b7c3d28aeb12b24a041819287155a4d84292921718fa2f546689589058d2ab6005850d0f4a1b7c4ac830316f20e7457580c314f340b448146f5808616ac0058c4118ae30a419883a70dea285c76a89f701ea182c6fa46f5988252346e38a2100161b7c6208c570dea30a241ac7551abd1e9600589610dbe4a0482287bd0016259406186df250231e46128c53074e240c3128c668a1b002c4b289610a1a1e9441a80c3138e030c523cc7d191a315c9f08c0e938f1ef463c8cdd191120d600586df12b20c0c045808f15a51e9628680c3001625944b08619a63a337c30892ed25621844686450d80161b7c9404503a02a184430c42e785ce4ec44818acb2caa0e9c4f3874318a10b9e9e484050de50ad60f19614843f2ab4582402982ea45fa005c00b00520ad410f86fa85c720ec458421f81860ad400585ab0052087c4ac85691b2a18040888640858f4694607421f85c6087c15a800b0b5600a416386010c163efcab9919d10ea5c447ad949e85c70ad484b887523990b1e15a87a50015087e15a800b0b5600a417188dd05ce20d495b8951058e14443ab821e858f00a400582b505c6237417388350b56356c04682c7138e398496785030a1a57124e3c02900160ad41718a830b563544061856109b21994b6d867291df597c61f48358b56256419f856511dd0b9e15a800b00520b9c37dd2b71f7d0b9e00580290b560ad417187a50c02182c6ca86fb1cc60b9c08597111eb65dba3d2c5691f7d1bee26f8883158d0b9e06186412da10b8e01482b51aa2334415a919d00150ad60058029058e16ac2bc82b505ce5acc17186fb106a1e9245dccbb165e302a41ad6b30b56030c0878d951cb258dc27147d9ac1a582a37dc2b500520b8c3ec86fa8f4b030c320966e8df70ad401482e700c5164e12b8e4885cf00a400582b505ce030c32c82e30b260ad223cc3d1050d0b8e0148d8b056b00a4163800b0b5615e40618fbf12aa0ad4171888711321bec08c8d950c061e9423c90fb0186496470e84e30c8255e43c5878f003a234c968823e88f304646ca85ab240e51b4024878f094259c423c8b048f4b002c01482c70b5615e437d81190c0625547df82e3110e258c0618e1b0c82406478991128df7002c01482c70b5615e47df895505c6221c4b1920b0df600a400582c712aa3efc171888712c6482c44c938124b238743c588e52edd0b8e00582e306670e0c28042e3801616ac01480c3058e15e41718db72ada1802171c7a50eaa00a4005920b0b560ad41718333139e13746af9271148e20d41d78c28906b0ebc03347a580520ad417189cf23990ad601482c7001616ac2bc8fbf015e221c15a9389155a36547c4928727190ad6163800b1f7e00a4057888712aa257c15a920b0b5615e441a976522fe36540b987a5271a5dbc470833b1f7920d6163800b1f7e00a4057888712aa257c90585ab0af2137437dcdb7021e50ea2bcc0132e590b9e2d582e7106a0a9c215924f1a6a547478a42b5801616ac16380290186354c7df89550af20ad444389632e5a05d47b6801d22fd0ad60058029058e16ac6a98fbf01860b8c15a817522fe199c00e90fb2dd915e600585ab058e00a47df80af110e0ad40ba866d255e36dc08c8029058e002c7df80af110e0ad40ba85ab0cda4abc300860b1b6e043c7a0943a856b43ac6b58d948017002c44980c3056a15e400582c70052271c53c8d8b11761b2498e8cdf243250646a28d0b1d561bec342858f199a1ef467394731d5a2b2c5ea8a651a9234aa755d4d7073a3d12695c3c9021a078c31c81508df75a341e090190df533de0b181fd07cd29e60618ccd0016271c45d80291b1629e467b86c9208d33de6518c25075e302c48183a9228a2fba53cc6c919bd277e4fb8c2a938f002c0148d8b0fb222ee014800b056a018e4ac806312a91f6666886c992c65282343c80b175a1eb215ac00b0af2030c15a865991ba5a722c9c0292c4233422bcc579005255cc00596f5058e362cb5c889312b2005c00a8869240915e6014800b056a23743ab929f1a550ad6014800b2c42362c668400b80160ad4014895512c6359219acc291d72303a15ac00b056a0b1c01489cf066a271c45d895512b2220c4ef93b50af23234a748ca71882164c60785f714f240645f98ef517a9164e021832b1e8a3ab41da906917aa55245f94579856a0b1c00588bb005225544ac888313be4ed44e383350186333467b87c90cb2164c2bc8c03190e428c7d28be68b27030c1e085f720321bec76287d88af3163c0d786850f92273c02184690c8650745658ac5159e299471b8a1f1e66171c751802d12061f5c7768fa517be2f6c1a78eab0d0e2fc453285952ba6164c3a8874112f215e44ee86c89f4b3a9c12e8cff11b211e458c84a125693bb661d908d0fb23ab49948bce99ef0b1c06191c11dda0f0480c86fb1d8a33da776cc070f92240c65091a5076a2f34aa48bea93bf0e0c4ef92149177271c19a80290016273c02180c3056a333445d93b51dda40bc6148c8d194e))) (q (q (ReplayFast.packedGroup 6 0x4c2889c10f02165cf401e48eb8f562354475972a9f0739c4b9a88731f0543ee2ff81cd2e4d425eb9b9727039a1812731c33706763a349c68e62a10f4a9c3d8507591960edc1ad4d5399fe137412e87552e4654cc943803f06823e2494296e4825b18ac2c88671120604b42e14ab3886620dc4b48ff694830cdc6d147e3a5f21772329d13703561d8c3294771a26e06ac3b187930ca714f424d954f00dd14a62d388e30986178489b87928047238c01144b58aba5aea1a8d51f15650cb60058c4d19363cc464c41939736002c5db40079b8e367448485910d9a246c2e082cb032614a44ce898900b626ec5208aa5096a001c06b8351065a354c5394007800e02ac3b884b8896b36742c885c10a52242452f84b5095e208c19680d7015602a453987e30ca50cb66ce85c10a5216541968978a0df1b1c35e8c2d0016307a834d10115b94186264853d0bb941662c2806d064140fe14b83e0990b4504433928f10052cc66428c8f0cea320a05acb31016a4d92817c5631aa13f4e46a85b10b6600fc12b90ce9dff1b3c2ab4d0da2ee002c638ceff1a1a31c27dfd17520c651827dcd08718553e968308cc89edb325464e881319313c5e2f885c51e2b31b425a8cb29dff34347dc4ef598b219ec6244eeda0c6416a738d7351ce13b8e04783209dab1b943994eaf84b239fa756d1c720ea0fd20fac1a3038607d20c4c18925d13aae71d84532e822b62731c1cd0c01046e2d186050c02073408d4d95a60636541fa4e619dfe51844a243f9868a0fe272cd46b00dd046e956811b0bba006c35784c89beb08f40374dd38412433a6cac3472a1135ae65887b71971357e4db8c9d195219c463f442b926e24d42158f8a9aa71d143a78822865b46dc19688230ea229ca688c4151a212cf659e947e9aa3073437e4d4991ae236425546fd8dfa002c3814d2b8a821aca686c5910b1e320a685c7a12c5e01ba146c25b06260a32675c7a114c601ba672c22f04aa0a2a090c01b0241337e49a853b0e7933762af856b0e7515e6301810f0af12d5619c837b244a03b416e806e95a73eac71e9410956f38d41624aad982a3aec5fc4a838426236446b97230f5a21f43fa804900291c2eacc870a9477224c48144bb8a4e12ea449c62918d51d9e4b5869714751ca668189028df732047a28caa8dbf05cc1d38cd682e7312c3088c48820332846288c230cbe31da061cee31c85002e080800b0dbe030c82c8101018605cc00586df20aa5ad44a888690de91a264158b55115d05ce08080c302e505e611e878c82e7002c36f8dd320aa5ad49e840c38202224c061800b12ca258408086df02e636643448179191a31f462b86f523ee0ec41de8c0f20322f5237ac01719c905e6080817302f21a2600586df1b32362c2d586fb023215e20bcc00b020205cc4b287bd02f1186687580bb0d110b9e0b1829c82f3002c36f8d991b16030c63c8c8923ee486cb0241738186002c4ae896512c2040430c81790dea33ac00589652e96030c005896112ca25740b986fb01ea16ac02183a7265a1ca4485833108923b541738a168e53002c4b0895d0c324a4a37dc00b0dbe37d46ca872908b6138a0b9cceb2e96337c1d381728deb31046628c7d1852315c48583a70dea47dc6464179820205e4005461980161b7ca348d8b2cee5acc00b80131d5d14b60d881850a591496629850d8f86311a173c00b0dbe1d9a163cf1318490a163ea8d2a820304042924275902e20644d04173a3ee4c6a080c101058e09d42d5800b12c21b7c0b992eb0df615e20b9c50d0b56002c4b286df150615e40e481731bea36543058635271a3e24a1d42758202002c36f82c70b5614340ba857900161b7c5694101801625840808cbf19164b4c0058961018631ec4b28c55156e18444fb8c2704ea4cd41dd954917e109d606191f718f504060058961050a002c4b289610202315cba582c7155a030c13a81010c32002c4b28c490c22163c36f82e719ba452c5c84cdd873a33745fe90a7076e09749c38bc299bb17dc80c89c797c20efc5e142e7873a002c4b0896518ae030c6248c2f12324ed402186df19aa305c198952705ce3d2447287552aba488425697311fa63c5a30cc0c3001625948fb8c488203002c4b082c70dbe18644e383b1077a0e9c1dd8c0f17aa30a45f98cdd2c62334419b8bf317aa04046864cddaa9252ca4e3c00b12c2030c8fb8c7c8c33002c4b2896101860b1c6a48d0b073a0ef41dd8cdd0c32271c19b87bd19a22f445f7912b22d24b0a66eccdd1a93002c36f80c31a160e746a4896512c2221c30c89c713220cdc81f4d4987760ef41d889650faa5444695c3a71831342e06193ef120509d6685800b12c209d498e800b12c2030c3088cde84eb342c005896512c233bc68582750016258455689190dbe34ac481839d07620e9c1dd8c0f18522fccae795732772022466887591eb534ae0058aad12c209d4685808d12321b7c481839d07620e9c1dd8ceb067e0e54ab9811d0f7a33446738bef1a1b5c442c44d0b84ea337600586df229512c6258899b98ae1f5462344b1874e23c213ac00b12c20b1c36f9631018609d424bd3ef25ce31c213ac2c704ea05d424b833f07f6266cb5b4497955a0b1c13a800b12c205d448c86df2ae6595c24b89f718521f242588c22892f246400586df2ae6595c0ba896512c2) (ReplayFast.packedGroup 6 0x12aa494d0a11285225e3ae91d71a4a238421983cd06ee0decb198339067a34c49c683070f62077c91a46d98f920da69fd8902860f1d74009974723b10226183882d01110c1e1b4896b12d2257c4708433007e0f3440686d9282e0324183857b8eaa4b0a183cf490476235c19c8337067a021c18393cd29150c1e46c88d70086505404697252e6e136c89087ab1a9242746388851095a012c14783070c2615ec7a9461397b230b46488c81075647da2bdcad915b6299471b8aaf0b8a184c2bd88968db33e8cb3c884886d32104044c9692399021e46b833b067a4fc201fc03f00ba14fc2a080891e920f340438257045e4734128c31f050d022647380e50b521782043c087007e017429f8f49079a02142d38a4501d60dd402586d92399021e01f88e7079a0dec9bf80e5045e0224042c085010d022601f88e70b4e017429f8f49079a472429a875f0a8217641bd80e526fe08bc255938d00960a3426d8013239a56dc31f405d879a422c3d08e58807f0f3446b833b067a00fc02e808904a2130c29f91cf19d603ac1b58df084a3022402e88d911ce0f347a48845063e09442a085e101d60dacb7f4251811201747a48845239e0f34675806f01d6012ca01408980ba0cf419d88d7007e0f346e480891e923e8c128884919d60b74075836884a314d42a0825086d324a44244089879a130c29f8fa3109233ac16e80eb1be1021e04480870025094619e833b11b2235c1b48e17095625ac9c6956480bb01741b5833b01da03ac072875d079a00fc6f8825116a939463fa87aa9be314fc5aac06f1253012c72842518eba475c46c8535070212ac3d4804b051501763ae88e71252475c02e92c504a1291647383cd06f6502c89b853f0bc124a647388d90b52169ca42822f007d09461e69109282e502c4278867070101761e691090eba239c4168d2500ba20cc7c98e5f06ee58cc5aa88d9067a0da45d285e109325d3c3d8887b04f2402c0ef848483c3176c2f085a30c7d01069538867008222b40f08df0808307846559287185a219c3ae914d12d2209c62d880510060e9c8ac87ab04ae12840208a4500da14cc5d68347252624a446d8fe504a14a4e1d38d231e8a3202522d14d104e1d744338805100645643d582571d4a5c94009929303c201bc18d8a4511614a4e25080410eba01ac0348165251e2eb4b9886a32d92199c1a3900084a30944481514d83c225cc95381e1063e3bb643388b11be31d74398d23b10050a06433875d105222c4297880283c3219c14081e10e6220a42c188b08e630a040f0875d1d4a456412b92a70e6132160b4866a8e63219c3ae88b10e5a1c942c080130e625cc409a47318eba3212393d48f07c107869438c2d12da316c1d389670eba22ac453831b062a37c439387311dda01bc0f081eb00262f647268eb519213bb618a88670eba45643d5825710061424b92801309c207147f286029be30c5418d88670eba37c40378eed002614144014eed90ce1d743d6808d0636219c3ae8df100de0c549438c2d18b60e9c12b88030a6614243d589030c161cd48a684e09be30c6c9438c2d18b60e9c66488670eba010c03592931be2201440182af1dd937c61838c5b250e30b46228df1048a4562949c315250e30b462d83a70eba004c726873b9922519c4814281a50e30b4433875d255e0c7c18d831518b60e9c39d806f0502004c726858119223ad494981eb17b10a06433875d05021eb2949c90323ee182c64092a30e791cee414858311590a0694392af063e0c5418d825704fe0a046168c5b13ee219c3ae873b100622b42978eeda526450239dc60b1eea22a40f0873b0e7a45340e692a303520534a0a4df1a12a37c477652af90ce22bc953c8252bd94a4e3ae928f2e620bb4947528784ba4562942c87310e2004a92fc6310c01178e4b58da70911176e2ed88d10bc545663ae9158a49f1d747fd52258912123480694b8a43725948e85215859a0c8a315c62b1205482e4b086e512ad481641b8e30a3c30824133512f81d63d2e31b80169b0f16448974ba99496361c57c400d91c200345d48f4aa383316c0058c4c95db2bb45f0517f8df21bdc0095177a5c2583a6efc035006e3c8459f42f792860bdc4a346ad87a6377a216c6170e2910ae2158dcf0d5a10b449c4fa9985a30747d48b40a2eb498c3c591698a7a3912887c9390d5a44ca875cb21100a201c35587630a293dde29f85d89297497c3c54949929622e44a44f2fa19e128c3d84ec98d8202c201dc8df007536e640c84171fad149e29385c09a23244c8874b958bfa0a725c8c7550f612d36111859d14e52ae602183b1058929f64288f2e934f0b34144401f9a4a24f2009c013003d1bd635387848c33114c1cf83291a2102ee07481eb029d00ee92986a705be2c8200bc8df0d4e1772009cb4d002602ec00a90eb002e0104305956f1d921ec200fc903003e18645c8401f873a005c00a8013007602ec00f8b950f7a1f1437a8da914f9007e1ce8017002a004c01d90eb017645a453e8da90516007c7bb8db9134e0e8c6ea8ab8a2d3005c00a801321460ea44d3944f1571186600b80150026240c4fb83bb0762186455c4edf906e3b7a813c969204d35de0e688e7023a41346bb514b8c6e008a898cc810d0a332282cc33725853c5678a90b519393dfe7bf8c43066230aa098d6ad20b2)) (q (ReplayFast.packedGroup 6 0xff4210930908462fd4671807d0a363f5c5628acf1b2e3ccc76d871910a215bc23f8847226911fe458847f1159146e406851b0a1614c42838bf1010a204c5f688e30eb61e2a28dc80d0b4a002c332866b00921c0c2ae856b07de150c40384c503f32fc44098bec80fb010c5ed83b7074614845f5800b17ee4294853854d17be0e745dd833f21aa2f9c30b83fd08462fd467185a5120a4c2428d841f0c761b1c1d88af116f62cdc03e8ad915ae38dc6e38fd71fe220342a9899d1312278c0ed81af036617ac76b81f92a26141caba84bf2bca1c0a2a9c3fd00162fdc7eb880d120a36e48dc8bf117da142c3ab951a80fb24143638edb1c0a0bdc0db8467145a27244f2807d03b6154c7ce8e370fd5338e4828be70d8e2dec59b8be523221a1448f8acb158a338c567463b8a422fac0058bf7214a429c0218bdb0a9a2f7c1ce83b717760cfc86a8be70d8e185c87783a316f62cdc337903917ea241431d83fd2612247c34d8acb158a2b3c5f2919119c7299471b8d970daa3ccc2ca915f05ee338c38a463ba14e1484021800b0a9a2f7c852833f232a43bc81c8e0707e6196c56a863b0a7a1a6c3c788e90f724ae46c7463ba14e4294290804317b6002c2a68bdf067e0fcc56a8e0702de4654877903917ea19bc5f58bf7073a0edc5dd90d517ce1b1c30b86b900de572c18e82a317e21214a8981d10e2a2a245438dc71b2e3d7cb238bed17de1d54261863aa32b150489b9264a07325a481c510baa3a547ca894effa5d2254a2f1d10b17dd14865ed90a7073a42941db83a30a4225b48bc4521a2f22eec0f785210bc64fbc95145e3977607bc290926727c22f9477f80130bc603d40888be7232a4fbe18e848ca32b18449338bf528522fa424483fd0d9a2b2c71b8af91d3e2fdc35d9194a4cf499c7c545e3977607bc2448bbb0a4206ac5dd81ef0bc6123277fcbbb0a4207bc08693ef091212340d585e385ae3bfa290c1ef27c22f6c2f1852100260434244848d05ae35040a681a71dff4d0c222452197ea07bc5788b7b0086160439e873917c6182c31a86370d761b743748be723222f945f48bf7253a19ec77f8a7b15962b64328864f123e3d7452582f70a4206ec5144eff8086299471b85c109d63bfa2f1c1ef27c24fbc00985810e7215ac2f1883d247d499e21a9266a7df07bc2f186ab0b0620f439c922712694f8618b848ca0d325545139068a7a33d0451389530dd20bf40094031806221bc43a8d511d994ee66358c6929b6453a9dac6a72b4d421e84387aaa7530f44aca539992d624ea695c9391a5624da949c43b252541a63748012a0bf41a40584f6fa0be41547b78012a177300c85d86c70016304a9c3c75720b120d626e8834929700743ad968482130424aaf894b010924b63aa823b1c62373c4969594a7071d6c11f537785aa0c829b2c7550f154d862d78d8ea6a30cec9a4c33d01094c6e98d84390876373c996531b92ba4c6a98ec0e726394cb67c58b20a63b0f141bd531b9fee24e498cc8431f154bfe070808482f3210c0bc52ed9d0e5ba2969c6e925a54ba62b586fca5cf37d41bc52d38dd6004a1a3c3470109380e27093511c054b3e2b381cd00254b1600e8761219d3c1e45688af0b022a4c7838806a5775c8c3d890cf279a5c1a95bc86b10da004a95ac2ed00914ac646f91e6a55f16bc8c9505b8662286482d52a7900a1594404529b91aa16b42d590bd900a202c29a85149e2b42f471d45af8b5e16b40424d83878e376a346c0e90356177230fcd1f1ba906262c8861f25362a2c5448a651b8e297c78a8ef11b061a347ae86cd0ca22e8c0c44a4f8a8e293a949cfa3126d3cde3608f36a4cb0fd4ac1819f00dd48d6071808487430ca41d04d3b88b634ec0424e0ba4fa382c2f851d98eaa39ac3c6853f243d36b62d88daca3370abcaf3514d90c6117c6b451218cea466c3ca511f92da585a4d3c74b223d08b611689a728ed44263af84dd21f7180437190158c0a43ec3004fe5a5464dda7a9c1c50e69397e2b18518955f40b43058e5f155e511a73dc8e70f1a1e2c11e84c500dd398e47380ed0d521772557c75511ce464c5b08aae9cbf168ca234e59ae6e5c9a557ce63155d39463ae808f10f6499270bc75d0a6a4a3c7284df198c61b046374d49996a32843608c949a6321ec43e801296ab021c42791392399213e03580690862039c86f884e810f021c5aa8433079a0c7c4b48e0f1b620694af74b5588662d5486f91cc96ab021c0738dcf23992cf65378012810f238421983cd010e2cf45aa4c718f5a5c8c4444b55810e10cc1e68b551c2e150467581a509112d56043803f2706385a59ec33d1cbe0de407082dd00de150470b4ac197b20eac6164aaf91b20cec9c68604912f16cc096c5b1010903c63e48c2901130eac5ea408792d2257c4708433007e0f34044889701e239ec09688d7066e0cf4043938d29160234b9b8ac0825b10cc1e688e11cf624ac4b5896912be00fc72f837911b6464cb3e82dd0ebe37acb4c948928b64bcc52286bb155e2b6456e8a651e660da43e4901519362f540968ca686d32dd41b44aaf80862cf47a993a8948b190430140f1879a235446c85af2586397c7d180f0912f238421983cd0eba349444b80e1148a0de446d822f0b5a34c2522cd25112e03843ae882d106600fc46c833b1a624e343d587f50996) (ReplayFast.packedGroup 6 0xd1c00e82ed0ff61fd400a8261099617648fc8dab27561eca265c7570f0e2a0c10d445b8b4a238c28984c322ed0d1e4189429068e021422d953f0eae144cb9996de868f20c4a1485b3296244e40b6866b0fea20940b694290b66199c37080130db6006c27087b304b645e2191d3172dbd04b6265913902de20c43ab812d28521b8436e8013055a0c8c28987f505a63862191d501276619aa096c82522720d1c265882d001625bc28d816f025a0ff41fb83f50ff6236419f82d30cd60c8ca5782ad2a810c8e1ce92b919a904b63ab8825105e44e4418834709961aec416800b12de04b428d83230086203445f8ac5159e365c7998891181e304c60389050d0a188436a8942917f24747eb892322620fc2448c757104a20bc89c8831068e132c35d882d001625bc096851b0646060c406889127fa010c4828fd7158a365c4a188bf013a351245fc3b10746459cae692b291231aec45f8fd7158a2b3c6cb8f33112122fe0058ea91206428c1ce93d720762fda448d1a5008624144a182f711222dac65395030c42527438a8e27036e3c72448c7d518c61a1431086d591221c4a191c16f001620346008c81120a1b5445f8fd7158a365c77d885110160ab463a9011178e0c8c624892587621ca2191d3091a1207a4191848a917f05bc1fe841507ee0fd462482ad11b234243358323034a122a36ac5130ff60b4c1fd451ba27205bc41888e30a3504b61a3882d099644e40b78831105e1da4654812d18fe3b0c28dc5a525c219ac289850f85a638ba096cc1102de143c1d78c2b2b0a04b462c8aa907624f8a096c16f067e4804009900103560fec3fd8c85249204b2287d19b261231641d88f44899744e40b79501227205bc6d6882d2ae602121a3d13902de20bcab0432f8b1e184436a42d3868a0d1a050c3270142303c21988e106f2473411d8552838708ec8e641bf877e240a05ec8cb0c42170a050c8bf11960c9c4628baf16d60cac194832f188230a42118de724120564050896b12be329c66380bd0cde0b4c166829f090a07440e18fbb0026048c86a8545191a4cbc30b842d15162a1c71b8d970bd60bdc0df894685a719bc46588c51a7a3e4c64d8c7d0d8218848da8a7b14ca170c1a78902817b0c9c1958c41065230a405e80a112be331c4b58ca72412108c49e82d3105a32c43e88bf3163a3342169c2d3101a0a441948c29064e231465f851b19722154b8b8aa115b64044b238bd521aa323205ec0a12412379c21188cf11a2237446f8927124a376c1c980bd03923f1c17f8013010a143c159806d00d205ecb5d84cb20d9143e2878fb71ad502869048de7084654e42438489201a4854166806f0142233c6ed95cf017a021415991f310664a7ca8f40a18846028449b92b98a82122424381a505b201ba79bc5e50e0e1af479b932ea55b3ca42a08ff6a53704241ca413f827e154ea648c6a827f1c1c2f2863907a6411419a8553185209747538b1909e6235c09f94b32a665c8c14686bf1111065e3aa80871c61063e0c781970859154e822861725350cd68228617066a33142a9929b920647341d18755181e3d8e01f8e308aa7002c64d861708d2010c0918c29163a31042fb8553181d0cd630b895f1ec64ca419a4f63810e4b7a0dfc1bf1ec54a6639b873d0dd2161a8b6c0e90d3e1772899ccc512124a6479bc00b19352ade0759412956319d479b4a29956e45b2307c9390d6244ca040c60f0d8e1a140408a611b3a29946cb8a891596251c17b8577123e2ac4514410b82164dd2709ce1306b1404e16284152025405626e9014a4cb2d74932526788621212932d38d0bfe3e228a1cca3228632aa8f6c75f0cca01249d5906fa50a1eca68bcc2120de30724e9c5a51a2e19b49ed89d29a2f16cc00d808d1a2d3e7646b833b1f39465626e8fc8a2fb069c16d837508793aae47b8eaaa26b30344868c129983419c89a8cc0a2d34c047c9884323d9457e22e89c0a27f1bdc934513592263272885c5af262e4a6a877c87f1102004a585c75b161540e6064912a9f8b1b047e24f9d866e0cf49c690869ebf13ec97e4ecd9be6123a748c013021a3b32736c44920b5046e30086050236073495685de9ca751346404df797c62f9c74d8bee9b733a4435395f3002d338e22e8d2695e30234045888c93cb31342278c36818f031c042471da27e595a381d2851ca6004a10bd17d1811044e0cf8e6d07ea085c159403d822600f231dd333187e245c64c45e388ba4f72290d16924c5140618182fb115d12d60f7896d091d0b76045966a8303150416e8f75108e213203ecf7b20d100c62908bdb076e2eec1d183b1214e42941ce804321de01f45f484b517be15344b1803117ce3dec280871c80632fac02185e50c2e154c5fa8f41030200c22a9c5970d7a245c33a90b7165e2b2c5628e37147202446fb8650896b4294853839d17b60edc5dd833f21de4d3c2f193691d060e4c009928504c64daca89407d8a422f6c1db8bbb214a0e74021800b0a9a2f7c19f934f0a42002c85290a700862f6c2a68bdf073a0cfc877863b00fa381c1f9816f02ea154c88585e326d2146c18e82a300264a14a8984b51161154e19f95831eea211c5f6851b0f6e2fba28dd3690726098c159407d8c7614845f5800b17ee4294853804317b615345ef839d076e2eec19f90d517ce1b1c30b90ef0746)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e5e98813179d48764b687a10912121c0f6831d00dd48569698956a40f258c43788ad0aba273a8b3d167039200628b3d4cf039205ea7f6c96509193f5e31884df0c013ae626e94048deb259c37a45f19fae3ae461891670c4a234c2f889030f862f7c1ce8fec9d732fec61891670c4a3ae460a4fd7986223947eb51f98c3630d28f9c3a3065226aa8b3d167186545de43388cf22b21a245d6516d863e48cc458896d2475118e02184629573114c55c51679862238c7eb515f8da6115c4a3514da93a2fea8a2c1ef12da1ab22f8d0a30be11c2e4698ea68d0f0054343870b0f191a1e3ae8686a2734164895922122631d64042510983de0f242464fd78f9e30ea185d0eb061618ee7eb863aa1d7310c0ec800b16b10c2e8848c4512ba002c87591311f161aac89c8c3b0eae23746c4830b05a20b6c43f88090ee2145289cd109188a355c9e35131a21231144ae8d57188243ac9319296a21344244b390bea21343ac850869724c640fa875c82d1876209c9e3430b80162d646218d57061620b49e4430ba21e002c99682d1061643aa85fc911216141b634e88df20d942c6aa38c40a0db4e5c4ba89348aab155417589a89c534d441bf4a3d8a124a5225cc4b9147a15f21dcc31f12c636fc8348e29038a0ee2834c3c7090d4146472904f9aea10c49d445cb8b9608d40bf503f98761f3c618500d8192031a42cc85908aa25127f6cfb1187917c65fd88e52161001e6ce80070be13f5e00593b69fa74b4c4aa497d83ce1ce222cc331130225f44d68459207d005e00b86a701d2008c6e78fbd9fca0c4406f4fb7807a3c560b280c69e1318dc2ee802301bd3b962c3855b0dc6356272fc63109ba008c5d88d590d4a397a48ac63522491d0648a874095a741445694e1591f63852514c39f145105b648c816c9d8723dc78a4ea986525d3274dd38f28190c1e2f283068c3323dc30c435180160d42740d3a12a09394647b8f088bc724342f14e4f83964baa725c8f71c9536ae47b915e961700745854ce38662338a6ccc911229935ae2d58fd285fb0bf4a5543418682393a6a7c1712e7d2a5654a90469a8b16bc7f64d29912e4fe2365c60d0d95038e19d80e2970316948b64b61866e4c725aec867249d2d562d69108968323d45a04adb80164b522d4c33f2401169e43c8ef68047169c0114343839a5c720bfc5a7068503961a0817e810b0394042416b82d602120b2c165010905c60b88084822f045c04240db81b6021206fc0df0109037606e808482ef05dc04240b981720212062c0c5010902fe05f8084868716a404240b7816e02120bfc343010903060608084814b0294042401b803605fa0bdc01b02f5006600c817a823b006408e4a83978e2f2c3668bd694833bd46264927898e1e3a491d2ab197123c63138902917f1ef45ea489184624b5a417c6e512ed074e33881d28feb0f3493345b3811e022c37e8d988a3720b44129340875f25941d7445b991e186c63643afa0aa41a21a3cc9d19521af4647433dae723322183d273295252642f58e9b01f62f1210dc1eb2531038e11a821a81c32d848278084802b038c4729139105e1d5c00a9579066e038476285b30b62021411a82632842487c10d83c50ff6531c1cd416da99a3c9c90e8c48802b0054070c0e3104a411c8a28672802b0c1c0718015025a20c428d8cdb001620949be80e3104a04b40708903182a561c1d583a717822d5461740e181c620b44128831227220bc3ab8903073a23c41d583a9074e0d1c0718015025a20c43ea922101c22b146cb8dbb0d7605b404285b3075e57520b6c5b1284d038607188e5001620b44128015025a07644189139101a247448d83fd0cde1fd45c080e1010a116c62e40e182da0cf407095f503591fd66278bcd16aa2faa28dc5ab075f1d5c1d78513284e1374aa0954b2dbd0ebe47287571f7a1bfc9a44307905a2094b6b40e38eae0c1c47185a5106204b422d8687002a44e41d78c21180e0e8c07189030c1645b21d7c757060e238c2d28831025a116c34388252272038c8b6860b0c66240c51f959319aa1f5409f40e390620c1c97085a511c6146c0718a832325038e418812d060e116c97085a511c6146c00a91390eae0ebc042816d01c655fc2ee863f2756481cb9346879dca34a404243af8a223942183c82524e2002c00a882d104a25bc28d812d22720ebc6228c331872353ca4e809d214630bc1ce960907462f7c0f4830718290ebe00580150086146c2a683af0d0e1f649e986d58faa2f12343c0151a06146c021800b105a00542a683af025a20944b7913912060ec43ea8c47073a07a4ac983078eae09747d88d532102573c2798307219d0ebe00a88250eae329c63e9011075e2f54614825d2e46475c27980128a3720946b244cb96ba573c0424323a8524ad200ac015104a0c8c8224347873a23941a38bf320b230a41d383ab18ae213c5ea434787760ea41df8c57185229045ea4323802a485a176c16d01090aae91092ff06f5076685f9051188500563ab8347055614443fa81d91d020052130c23122f1076615587f50a2209841a3801d106244e43ab81690dc20bb494685ab03b208246b942ab868e20c4096875705561a1c1a3887b2c720052155c2ab2dbd09861a38831285244e43ab85a52962098464283230029098641894290b4a52c447191392c0e) (ReplayFast.packedGroup 6 0x203427e8b1f08de24640ed8fb909be39343d9876104ce231c2ae88eb150a487a023cd37250a203427e8b1f08de24641b48fa5008e119414a8f6d0d8219d423481db1f720c5c458856f1732240c1d583a3243e4924a7f924f0312499a237c629249d0da64b1920708dd011e48c81db1f72203469b84fd163e0a547b6867519824a144a086c11b56011c6dd924924e62b5c56e91951b8e3ccc9a8891f07fa0da4129924e86d32c7c69b880d12324a5c1d5831f243e22c49b9856f1a062e6214ac919101a34dc27e8b1f250a076c7dc800b0a8a11940239273232a493c31484bb0f9e240c1b483ab052a137c0da404792323e9458f8fb91c8e011c9274545901a34dc27e928503b61514924881324e616ac8ca881f05a60fd4984847f247614e4335481392323ee41d189068a8b002c4068d3709fa4a1448c81db1f720ce420e8d2107e605bc40f92731042151492789191f4a4a649888b1f008604a4023868b1025208600986fd062e0a7cb8288b10a7201ba40fd285232a05dc3b08e4d2e79205e0ba8d209027205c7f5882088cb30fc4098c3a83b734dc406924f03b6119440f84bb1c120c7c465875f1f31207e92789970975205e40f8817195d26662668d8f1332138425094f50cca004c35d8eb1288926662b385610cc9265e232927303b63824465875f132e1382232c99909ba039469b89cf212611941cd49cf93321374072811907360974946499983b64a34465c25d0f65208617b882083b7076c465927309ba03944e741db9a6e4a14465927313322c7c373891910de3e9408c924f0c12181c2d185af0c6a499c13181db1f29273e69b9285119649cc08c924f0f520e5c1ce89030fb6182c31687cf08362fb24cccd37250a232c9398119249e278c4e794fd1332492409b84ba93c7039426e87db0f9e347c5f649cfa49e34dc94288cb24e6046497984ba9333493c314949c919734dc942924f0c36232a4cbd4fd132e396c92749979a6e21c448c9297077a0ec45538e09243e49243af9597026d241e8708b1e91972464481929704ba13cc0edc919252e0e7469b921f00960ef46d494fc831f1f6c5f689191f7234dc406890313ee0e74a1994fd031e0c7cadb896d03b5231e69b831f101a22c2446c6f10dda004a3ccc8af203e223236bccad102632da2bbc31d254515ce4068d37249e25b491984ba89fb25b49428af308dd12ee3ed81f888df4a14009846b862e22ba232c4dd09be0464b9e811686a70d4c302441b9232487c08584df09ba06cc7dc841b073a0a5416583a72866095c628842d845e09420d9c3cb0365106e90f810b249e137426f880d0bca106c48186250c52499c65086e7250a004cb9e8ea5062a037c46788af0e421f8a20dd24f123217943018f4325f23e947ca9266871f1894481410b86a61814300810f021639621a9c8d51a0e16ba165c5af1a6e487c12784dd17462c5c5af888f12320e740d98fb900860e9ca198c5126a203740f180c702a251bc0e581710c1618cc31a8f6d1abe273c61d9267000e3e946a4947c852b24647dc839d1a6e4a14009973d04b63a9418a8287119e235c1d3943318a2037411b837b083a5102127c4dd09be444a0dad21f1a6e06d40879285232a1ecc12b9610836b24647dc8d37101a0e9c0da8c511f4a081e4b1886f246506d690f839d12323ee469b880d074e2404a198c51063e06d44b684b503b7599445b41b5928206d435d8d491ad618220dacd37063e23dc90f8caf120e20340da89431b76214461d88eb0f6622c420e855d04b62cf20dad21f1b8a188c58f926717462c5c5af8d37111e24644068ad715ba001c7998f6d0e2636dc2b79285116106ce088861f1baa1374072418f9e2632b43ed8bed195e205c40c8ba3162e2d7c0218b1f120a246494c8129008e1a2c4a38943133a25fc42e8b4915463e6c61d903b1f71011e58f81290d0a499c48c86751eda16943378f05252e179469b87cf1e2632b402383b1077a0e9c924921f1f72239c19b923d2aca097446d90e323d9011e58f8ad90f9e2c5c094868b0c364a6456e8f3321b632bc13a8999103223d471b908f0d0a12ec48c8f13195a2d7c56b8a9d132e38d433a852b1e0a4a5c136839d1a6e2034628831f031e048c02381db035e4a14458856f0e3213d40da81b3099a17ac3d988cb048a09741c78fb883b720644c489e300b629444ce88f5211e24145a481db0e3215cc27688210bd2231c76b829509f9063e0258e8906d104a6782861b253223d458f8905040e2b6456b8add1c6e371c79987cf123e436c2bb8713085a13b458b82cb08de063c2f7898902521e62103c9191e0a4a5c30d929911ea2c7c4828d37101a251c4a18851040e1c4c216856f08da1f3c628831f1161081e4828b1f11ea186c94c89432556251c17b89191e0a4a5c1ce8a8b15123ccc5328e371b8e1f3c48f8f13195e2d7c58b8ba3195a11ac3f087df18a2081c2078ff123ea30ec9248d09207653fc1b44207902e11ac1658919252e09b447a8905104209d44ce90e90836119436b89f31dae0d4c1a6824f040d4aae42e929f8f9e32ba782c61b1bfd2c7e7828ca090434a7c6578821163d4a7e40c88132de14a662f286c71e0a4c2a94bd231251b07e43ed924e9e0b204c65246d78dae3c12939cc8b1026321a933cc7b102631da927cc6910263192924d6e71811)) (q (ReplayFast.packedGroup 6 0xd7c1d1821d0ee62e0c5d18aeb172e1e3c30890ae8923010c485832b14e6371c75d8b9b00e601c40278a21092227644fe8163040a517a248c04312160cac5398b7b101a2cb457480511416102c4f689ff1ec23af41d18b8b170612444c087510e9a2eac5d3951f01ca3a9a248c4910e9603947538ba693ff1dcc8d143b39b8e19ec0c98ebb008601cc038804f1442282c485840b06560ed4026835b2b1e387c06785bd02c629cc4ed89ff0409080e1d9840b019636341018f998fb62d2a7c6c00b16ad3db64b590d89a7b1f145fb424186f60ddc47282408d730f2c010469180161ae469e8691195534f635c800b0d2632041c78c6e8d73002c7cd8c130d7252f47d293d70e164f0235ccd3d00163e6c609839d27ae0edc5ec86b911ae1d643ad8f988d73002c7cd8c131f4a52f42a09137073a5b547b6942925c21ae27b6c00b1f36304c7d296d51f1a5bda35cd37d0d720c7c7b64d3d80163e6c6098fa51f5e1e3411c8d3d1f1a1e2a7d7c75b11ae002c7cd8c13073a4f5c1db929b17b13e961da8bf69f370e7400588e51f4a4db47d7823b17ee0ea41df8f9b185a2f6489b836725353ebe4728b7d06ee44dc3c64fa5835223940058fa5046a08f411d806f17ee150429e83bf17b23c143c54fa5835223941ce800b1f4a0de446b878d108e4df27d2c8e5001644dc3c687590eb603743c78bd90a7a0ef43d08c5a9f3723941ce837b06ee0cdc11d8c2d07522fda7c6c39d00160d2c1db83b5297a4f5c5ec8bf71f1a320497084c30d3e08e418c80e526fa0a1c6ba82151f33565c1ca4f8d80163e34a14823906320a1c637825d0f8632f27c6c5b70a7a002c9be86b9063e06ac7b6c1a5090934a644b8d29229219aa7a1c8d91d4216ba78ac78b2dee212a782c75901b93b7647085cb0a8a03ac2f046c381da373a0e9c6c303a53b5ea5e86918d22240a6a5c25d050d183e6a592fb0c1d352e49a8d4b12713ac646e9300990b225c0d581a7190a144c0634e6da6d2538c1ca4e598d2605d43708e929baf18d42d782669a57037c2ef486d90da201415091988c1b4a4c69545959c7a49f2274cc990cf631ea249cadd1e662b6471b8a651f1a18346eb915b0926165427490d09b8b045478a4dab85a6236a119c23300dd35ae07589969a6f160c69b49e193c207726a4c1e72bb534de35291c49a4f350c8cd4d1f900a20242b285149a0f023c04586fd2501341606e80c697031d547184b3d91aa16bc3d587ad09be5432123c8fb048d2b8e5718ec8963f34146934af39f2644dc16c848694a3313433a8c589253219c40247679442371c20285d70c960f9a30fc76920fe1edc2a9c04119790cd620b90f5119104fe1e4813f191a3c7c8949265208904fe1e483351936002c66385530c3e329c09f904504ba0e6473f80f511ae234c07294b30bd22e042618dcf0f15187e2a983351936002c66385a507921d9c34985e901ea411c8e68cb9229603946ea45e9a26631ac30d80430f8632e42f484cd0bde38dc56c894310a254cc8e645e999fe473219acc6b2992165c8238cb90c860f2452885e915962b6419a8ca70c6e187a19ac597208e32e41e485e915b20cd46638b4110a254cca59461f866e2c7430f866f0d4e51cc662461f83de039446c88d311ae2c7412e80430792187c2ee84bf093203a403787b5063221447f68929198d2a1631b8c8d25f227ca528d0471d4e32e230fc8d311b217622f4cc6b0c36010c71b85eb0bd203d4266861f262927ce088826722523454371801293c70f240f7910909120b5c8ff8952927f457c4d48b49127d273e7ea8eac932f14a411e88e31bb2177c1bd890789864d42294c8e306fa14a41bb48c78d7a1b1c8e0482181b20014b51481f91ba24e498c89368f9b0b4c8c9452991ae14a49a846d78dae15167c984390a891b5e2e588e70dae373c076843b0bc21e1c2618e288daf239c3e686d710261e4c11d8aec90271d6c89847cd8b96239c2f086d7898a56b22a2c8e70d623e4c6e7823d0a8a0dfc46b93510ae7130c3c945459f2608f43588dcf11ce17543c995d12261028e0368841014512ee34089a088df01bc95187330a6e1762232c0c51db9115e19f970b2599106e7c29214848f091c73643699812303c3e68bda85973504786429581ba565c0a942678dce3eba0fcc8e7156a23b4687853d2489076e22b96f8836b0f148e440079e26001a0c7c6811fdd001e00386d683134a8c2e9404792c23dec90a4007a49e001ca7e891903b63ee44fb860b1a6e1f3c30d862d0fb649cc90f81f90216093c20d400783122c7c237924f123234dc003886f1f4a011c0ed8fb90f9e240ca19818f073a4a5c1d59273036a0b2c3d4842c8313246469b804703b63ee4406896d03ce4a3418f88b70b06493c0c48903073a0e8c24787a124910626305861b0c4a18b49399267243e1b9c97c90d28253079c4b688a30b06576a003c0070ae62c7a003cd37101a24640038fa512c648cc94b40079232001c7b68707008e023448c8d37101a4a5c18f88b12476161429c8d6b0091001e2378707008e0234021891903b63ee469b888f101a19d4481929707560e8c18f921f249222c42b78585249e2e6429b81290f9e2a249398b5f162e2e8c476800724cd011e69b880d123213f458f82951eda19d41b48fa5008e49cc094924e808f011c0098d37250a) (ReplayFast.packedGroup 6 0xe8c1db8bf318522f540f79109244a12248408319264a11149698013242a06ac2af873888d7002c17a840b1b8e3f8464d8b6b1646010c50582751af50cd61f6921484eb0ecc6e3890b08163aec48f8681066a09d217acdc71d76203423582f48407371c75d87dd000e238c2db80431032102c767890b123e19bc29587070766282c19590911af60d6c2048277019209d477985dd13da18dc19a80031666080c11543358a560ecc510890b08160cac2fe881d14e50bd652889a71b8e242c205891f1d7614ac1968961111e0ecc5108a0b0656010c1d88ebd14e642441ad8409066a46ac0ff873f134246fc17a874f0fca0f841f38449015226045b18b3f10de106a528c32b065a25844d3804314a2254a2fec90b0ea220642fe4a5190d221bc62a82f518a5269e6e3890b0816247c337832d12c2002c48c89a7148231342cb8c4b0dca18c46de8ed50e6e482c2c081c52c3d269e6e3890b0816247c75d852b065a1c1c1d98a2114160cac4d383b11d7a42441ad8409059216f413b89a1169e20724d3c32d12c216dc7f9832d0e0e371c485840b123e3aec29583b31442282c19583b11d7a424420482c904ee26842cb8b53103920463ab8869100911ae196896112aa0cb44b092d310ee11aa3bbc31f1f7a1e3a3b3c31f078e0a3a196c77700160ecc5058dc71216102c48c832b1d76247c4068d5f16e2238c0218767134e2c3c6498ff1065a204413a8c9b137229446bd835b043a437464b82f5192616dc056901101b12946005834b076a0ec41db803114a22f2c18f9233203e0ad443b8b9c865b371c485800b134e324c7f8840b123e1ddc5b889191abe32645988b9507620cb4665c7d518c12e563ab8b0f11c6371c485840b123e3aec295880d07662884505832b1af60d6c6a382c9015a1314261899d1a3e27546654b318eee002c6e3890b0816247c5b889a719263fc458780431d7614ac1d98a0b065629cc5988d7b066a2afc3eb91be9663002c1a583b507460ec41db8031183e0cb45e595492521269e3b3800b1b8e242c205891f00861ddc5b889191abe19bc195834b07be364c4d3839d076a0e8c1db803118422f34aa4885719462cc42cb82f520ca254c4349046934f102c1ef8dc71b262c4c5ad890b123e1a0402188e31d7614ac40683b31442282c1958d7b043a0b244d0881d237629ca2feca211de61f942fe481d8c9616740fe945e8ecf002c6e3890b0816247c02189191abe1ddc5b888e31d7614ac40683b314160cac1ef8d551b261a045ad8b13103a35ec10e82c91342269c65391bf21ba258c6518c4f05ea1d9c14c859c934f102c6e3890b123e3aec505881d1af6087448c800b1abe1ddc5b888e3101a3f848c09064903b102c1ef8dc71aaa364c5898b5b1216247c340800b00861ddc5b889191abe19bc75d852b07662884195834b073a0ed41d183b1076e00c46108c4f179a55244b188571946329c59889a71fc220742cb89a514e628043a68b949aab24640058dc71216102c48f877716e20d2c6498d55076a0e8c1d883b70062307c5288bcb2a92258c7f7cc970f7a326a6aacdc71216002c6498ff1161e2464205891f1abe1ddc5b888e30b6e3aec295880d07662884505832b1af60d6c16489a51342267450089b913aa35544b18c9b1fc2326441087570196351c26284c31996347a6aacdc71216324c7f88b0f0816247c75d852b0766282c6bd82c9133a27544d289ef043a24646af8b7111c620345108a512bd2437411587c5192d1dde0058a0b1b8e242c20589191fde41d46498ebb123e35544b1877714a135560058fef0ed2371c75d8d55000d17f62fe83e6a0eb002c7f787690766282c6e3890b08160f7c75d891f2372364c003852b0d022d6c5898869044e26845f58b4d189e258c83a4b4d8086282c485840b06560ec45a68ebca0eb20349194b4da3562d327f7cdc708160f7c75d881b194e364c64d47458e8a29ca7f6d1b9103a32c255fc2c9157e27fa7dec4c52d2d3ee610883929f5f01e40b14dfd8eba24a2272c22b13fe206c5b5804309ca32323bbc7771d7936366fe8eda8767014c027807300ea014403883b309235bc4201c7cf171d0ece02183b31726282c6e3890b08160cac1ef88e308062e6c0c985a51d76247c406866f092200244fc85dd0c16240c47185a50bc2130c03a807300e2014c027805107460ec45c18b8b171e039475389f293f3238c064835f043a1e343c7875729dd12466e3890b0816100c48f866f1d7620341d98b93173616944718491076e2ddc31b914b2c0e3ef48c64491971e371c75d880d00ea01cc0388053009e0144248875513e71f0c78844039b8e102c1ef8d93173e27e42cb8b9707662e4c4718a0b1b8e242c205832b13e62e2c1d88e9706b619bc20149f393f2165c5cb83b31726238c5058dc708160cac4f980c9224e19bc59749f38c6216341ad9075076a0e8c5bb8b7b13e62e0a4fccdc71d76010c485832b14e61cfc40689f90cea2e7c6c68fa5975e3e6e3ea8b8e9b1b12441da83a307620edc5bd8b8317162ddc596c31f15d325b4884449187662e4c4718a0b1af608743c643b39b8e2cbc33d8b9b0d0a2e7c505840b065646945bb83b30b1e16f45cb835b15d60e8c5c143b387660cac205867b234a2ddc6e38ebb101a010c5cd8685173e19bc5058d9d121629cc24880cf06b6))) (q (q (ReplayFast.packedGroup 6 0x10248df82750b7a0b0217ac0ad1b8e3aec164890b0816247c295802707660bd425d440d8b0202344b680ad043a371c485840b07be3aec48f880d0cde407c456831d10d615ac2b28569000e447c399840d0f1e01bc30584c1205211ac33485ab1e36533c304446b9b8e102c48c93d3150510362c0896d081a407c3c7831d098a4a8c88f806e881b20ec42392a3223d0d7e00e8ced0bb50c8e0f7813f09690b063258276840b0c7c24681e70026012cb75413f8b02407c45a9021226e0042056ca0b0656102c1af80251ec211341d98a211b8e242c75d891f0a5606541028769015a04fc4c491bf13b626ec02183b714e61f941f083e7037602a4235816284eb371c75d8a2112160cac539804d0fca563a09fca0b0656102c1af8dc71216247c0ca8a211d760b041f380a9081a06ec13a867b02c6275c2df96c50d0a16dc40c82bb015a0814406813f1ec20e7402d83b312320d2c1da8ebd074600c422f84bd179a2f4c5418bc32ad64cc47698323002512f62db890b12320f7c25e8b2d18b62904a1b8b472aee4a1c5518c4b09a6532a25ec6850b6e19bc48589191956357c6528b5b2a3e4a1c55180e5290e4b44269949488bf0d2c1da80310746117a13aca0b0656102c1af890b1442371c75d82c107ce02a40ac840d037620640568205123e0654406813f01923d841ce891906960f7c02183b51d7a0e8c1db8a730062036439f89b513aa058c3218d9304ea117e6108c17228a520213ac275178e31245968d5e84eb0f7c471845f0f1a1e2c11884c301ca031cacb803d179a2f4c5e192b712da3c1a056ca0b0656102c1af8dc71216247c0ca8ebb1ec20ecc51085bd015a09d4160840d07ce06ec325816313b226e425e4275815a16f40ca852b004a26244dd84bc840b282c195840b06be371c485891f032a00947b08043040a16f40568275097b0edc06c42759b8e242c205891f1d7614ac02d83b314420cac4da89bb13aa26248dc82c1081a32d41f384610c96058a102ca0b08163d841db890b065629cc6e38ebb000e1f74505840b06be247c0ca852b027e00947b0844d00b60ecc510834b04ea2d7c65a91bf076a50cc160840d00624a1c1f38cad01521d343a58983130e276c4dd8a01040a11ae36680d884eb371c485840b123e065475d852b004a0ecc510832b237246dc4c489a513b626ec5008821053a19ec25e413f94160cac205835f004a3d8422683b31442371c485804316d63aec48f83b70a56065409f800719623fb43ee8989134a26744dd8a01104216f40678744827f11342058a0b1ec20edc5ea83a318523af462b832b06be371c485805b1232247c337917901920e7409f950318fa44ec2de8c8d18d609d4385904884eb102c6e3805b1232113413a83df008645e4485832b14e61cfc75d880d0f1a08c444b878b198e4fb423585e9208e03d465c8d1504ba1a1c638446b9b8e242c205891f0cde537a09fc8e308be17743198637265e04fa22fc8d511b205fc1188fb9261d11361d98a211416371c485840b06563aec48f8fe1215a14ac23585b708be1a042fe8f6106be00944c489a51376280422645fd8086117c5108dc708163f8448590ad123e3aec29583b30d02009c4d28a010e9e192c4f7832b10fd13a63ab88e30f1911ae235845f9b8e223c75d881b121642b42058fe1123e2884021845f220613a40c5945f0e9e07f477c89fc89d3009c6e38ebb1036242c205891f0a5642b47f083b314420cac4c489a5157e276c4f78a0114e608ac3a780b303fa52b225ecdc712161064205891f1d76288419585bd019e29cc0b181bb09d1117e0218dc71216102c02d8919111e247c3378ebb0a5620348568fe107662884505832b06960f7c7b0835f073a0ed41db8025032a00c44c489a51342276c4dd8a01104216f40678a7309d208145b99391193e4f5ca8f80e51f622b9465e420588be118410284bc89d3563c70f8faf040911ae6e3890b0816223c48f8ebb0a5642b47f083b31442282c19586cd0d022c1c5a78989134a268402189bb1402440c17a8f6106be11361db882085eb371c485840b123e1a0475d852b07662884195881d09d1016e1d98a211416371c485840b12320cac00582f508d63aec48f852b008617f48488d7b06b610241648989134a276c4f78a0100b6290413a8fe10e9e02a422689ff02c5113603c844d1047469cac7427599361b3463e405b94160cac6e3832d05ea11ac2fe90911216102c48f840907663aec2958d7b0592016c55289a100861c1c2db827714a22dac62b8275169a208a528cdc71216102c17a846b123e282c19685fd08120ecc19590911d7614ac6bd82c90e0e16dc13b89a5140227bc0218a211fc21d3c4ffc64b10ff29cc3eb89fe8e9f242c205832b07c6517c17791a68bfb0ec44cd44e9957e29ca235c32d0e9e11ac4b28953144e21fc009446b865a1d3c9698a0b08160cac4858dc705ea11ac2fe835b0192259400593b1123e19bc27488e30ba6449c4d3d44712051d3e505840b0656242c6e3832d05ea11ac2fe835b0192424400583b314421d3c65f8c9927623aec48f90ad0d9a14ac337840909d226244d288e31376280489388211d6a322a3a7c32d12ca41522fec96506960e741da83b7006258ec9698313091a07bc82a8bd288d70cb44b282f51b8e102c48c834b07be3f84235839d076a) (ReplayFast.packedGroup 6 0x570c44b82ed0482199c06383cf0782047c3da413f80de1e840b481df0359032e472878c81670cdca0340ad988a010c020875d10ce1534402886d22c256ec3d088e7174a02147bc40798d2201e2052c01500f332d403bc7c90c3e331a032c7630a26547ca18942880b74df403b80650d22547c02d82d30a16572a03bc01500cb187c65a405b9b020d42002c8e3108e20eca61400380b601dc88e805b00ee0d2c13680a5000601e4a5e820280070294136805b00ee010c0568027076628846e3890b08160cac1ef8cab1b263aec48f82c90a56262455f89db14e60194001800503fa200203cc05b089a01dc663834b01660edc03c40b380b6113403b8cc7063e02b410e8a0b08160cac1ad80c918de032c65a819517b2012c06982891902238c059813f0bba05fc3e18257197904fe471896d063e4a8c354883b1aea48cc280901f21ba43ca059c05b00ee032c65a8a0b08160cac1ad819517b2034c64088e3089a331c056821d1216371c63780b30e0e0294021802707662a743e18cbd00824374661880d124204fc11081ff03fa29cc3f8864b0a3d04fe056821d00b6113403b8cc7019632d418f840b1216371c505832b06b60654025828917b231bc12280430ece30b40698c810c62324407d8f210f8632f412d896d11c61d546ba81ed0166056473585cf019206b409f8013035e437440689210082330c3168a1b14aa133c05480a516e6009c1d98a210316116402c85510c961d020cac05b089a01dc8a28cc68197016c03b95ea8167282c205832b06b6016c2268077198e02b4510890b28be0a440fe82bf228a2f6406580d3190202cc0ca4205895a176a059c1ed228a0c7c10e8c6f00960a3c1e3847b185a02cc64892f90c621f3c65a88e31fca211c170419594160d6c8a28bd901a6320406580c912da0c7c6e3848d09160f1c616818b863e08740c580b31921062e4b6831f027e012c144818b0cde1aa489b89212466402c0ca8cb511c635d486e875715e106563b487b70aa6001a0c5cc6f224e238c9b140b397b203ec30e826d00862dcc013821d18de012c14482451e42286c52a84cf12f21f3c4f440a580b6113403b8cc71416371c485840b0696247c207840919560edca5e8079a7ae2cb45ec40779b8e242c052826d00f2106403b40a58086371c485840b0002247c505834b2c4e429c004822704e901e60218dc71216102c000891f0cde3aec40680ad1442282c19583df04da01dc345818b08121a041f1945f073a0edc66983b1189a07f45e18c49168e313c31b885718960814111943c80ef010c6e380011d76242c205891f0a5602b41648027076628841958989157e276c539806508c2113c5a382f50006001467b40659b8e242c205891f015a2884ac78e1f03fa192c0014001814a11a4056821d1416371c485840b0696247c03280010d1610241138031063e117c574840d296d00066e38ebb1216102c48f852b015a0b240218027076628841958989134226944ed89ed14020654004826d157e29cc00082f5000600140fe83e107ce11840b14003815a371c75d82c91216102c48f852b0766009c4d28a01134227b44c489db14420cac1158ecf053a02cc0b180790376208a000c90b07be000403b800316b608ac6c98ecf05cd065603280a506961c1c4b681ef044e080c356803080cb371c75d890b0816247c2958043014a02b4013844d0766282c195834b16d6440c17a8c9b00ca329c0ca85b70832080c55f835714e651e4575939a832b11346538c9b16d60f7c021834b22f2371c75d890b0816247c29580ad0592203401383b31442282c1958c7d04ee18dc0ca818b28f2517c54281fd040a32c4111c9f9233d081616480271442371c4858ecf0ee60a745398a010b3616644c34065889a010c8818b6b05ea326c48c834b22f2371c75d890b0816247c295866f015a0b2440680a50246009c1d98a2114160cac38380651fe2540c4c489a1134a26744dd89ed140208143b482231d9e4ec427288212a3e51e4072811124950816406821d1962238c3c687552089029622680a500862dac5ea910305ea469423540a59b8e102c1ef82050086002413680a504d6364c5ad82f484d72f2c8088c92814b08140218009063e371c485840b123e19bc75d880d015a087432180a50f1e12f425d88e305821ddc26184c50f1a4374025875b05120a3c3b38fa708fa09ac17682ff27d102963218dc71216102c102891f014a12ec25ec685234a2f3225dc46b178d02966e38ebb000e1f74321890b0816247c29580ad0592009c1d98a2114160cac2db80a529020d6c2048989134a26ec500846b104102962db8dc7040a3aec406890b0816247c33780072a3e010c0048643063e14ac05682c9004e08741d9832b078e03941438255014a11ac5998bcd179e3fc411187731342260453985991792045c925446b9b8e3aec485840b123e14ac05682c9004e0ecc505832b076e3f9c8088276881b0f1c6a542c1904a13a2102c40d0e0e282c6e3890b0816247c113820504eb1024101420592da0d2c1ce9481040a00c2101c04312160cac1d980ad004e371c205891f1d7614ac55f8a730b1a0b244d28a010e0e2884505835b0b7a09dc17a864b00062d3c101829c844f02b46e38ebb0592242c205891f0a56010c013844d07662884505832b044e01341da8e1f06b6)) (q (ReplayFast.packedGroup 6 0x2cdc8d2890316760e741d585528acb11ac7cc8b37169e11345b18b4b0c4a240c1ce87cf16be1d542a88b4707620e9c59d8553a0b22cfa2a8c44d16c61d542958b3f07462cec11d90508a571d5412e8e0909e64a1228fc8dd1bf1142637286350c060b84b08888504b64dc214ec96500fa278a13bc035007217bc04886c70a1100b60008453120a2d4c47e8a0914622b1401b803515c2448c75591e920860ca41cf8415053a286c367819124aa14ac1ad8a5504ee16fc01645099f1a2dca274cf7b22fd13967fc826689a71b8c48a434187960d02267c62d169512f65af87cf169512ee11d83cd063e0a3c24890df0096050c7104491879a08ec18f828f244223942188d750eb22df406e804a88f71d645464477866e00cc01a823b225625ec5a580c9166618b4099446b96d6119e3ea8b4a88c3130c07244599a860abcb1a444d8f862d2a1c2c61b16950cbe3ad87591a5503f60008e331d3e03f46cb88fd065e251c17b8385231510665ac89171939103e85d8c0682cf0abc153817102ce1424037440987360e541e58b00880710cc7fb43e7ad5a156c45a43b389ae345c4a143579a2e57721a8c791093235ca190c06d17590b868bf8a06853b0e7c754422592da122c45a81e7064107fe2119026832720dc6d393b48317235446885af04121e3204cc58120421cca027c8cf0ec234aa000c225173e00045bb818b16f60a740274001971e000404bc62d1205013e5c78b8b009e2ddc31681932875013e02781ff044a2e7c5c78001012e0e3c5c94097972e18d40c98b8325f2025c2298bb70dca4a0450340978c6a064c5c180010086062c5bd8099012e11dc51a8a311c6a365c17080f52bf60e245bf832701350b866de860305c22eda190c58100250bd6352908285cf23748f342e18d761b6c4a3890f17350afe46a8f2e802f18dc471801680eb15142f084c50986454471440738fb2240a038c66f0bad014e4b08f7b1fa5014640985e0809f2e3c038807300a201d4027805313e507fe5c7861b03fd089e0b5806e832700040c9890284470e4c35c839a8327088c0c9822703162dec135c3cb02220d042d78dd7122a1b8c26a80128447088c5cb4227973e08960008225120507fe0008902832707fc5bb409b84ea089a000c26b173e08940008b8b07622dfc1d38b83077a2ddc0c58b7b1f362ebc15f8bb701362e9c09bc25d026e28bc72492c50ebe565a04dc00117160e9c5c183b116fe0ef45bb809b26aa2e5a04dc2bf032609ac5cf809701361af438c8a8b1c6e18545c742bf80022e2c1d88b7f074e2e0c03a807300e2014c027805105c20afc78842e1831617dc5bd42c1921a251a15fc26b173e00045c5809701360afc5cb86c70e322a1c6cb83b116fe0e9c5c1839d03162decb2387b717564e1c5d142bf80022e2c1d88b7f074e2e0c1de8b7703162dec03a807300e2014c0278051145e097478887c3171d0a8611d8220800300047d24203a2fe4ba2000c26b00022ecc5c7896903162dec18f87cf0f862e8c5d3883711ba26bc3aa8e872d2d00061508b7f07462e0c1db8b7704d62e7c1ce82bf176e241400086c705822e5c5c98aef0d0a2e1c2058202800309ac5cf82a116fe0e8c5c182bf176e089404b809b0e3224141358b9f07462e0c1db8b7708d20e74021818b16f601d4039807100a6013c0288a8b15122a1c71b80011b2e2e1c4a38943163a2bbc2338f11172e28b430b89c90f3a1faa160c6bb0d8e1b12101c0970136247c5678f330e361c5c30b86210d76080a15fc18b16f60c7c04b809b1282258c4aa906903261aec1fe867512123cac48f42a183162dec15f8b8307560a845bb42bf857e258c135818b16f60cdc1dc8dbf1d064cf215fc18b16f60c7c1ce82bf16ee0eac5c182c1174e0b460258e8885832edc0c58b7b073a09ac15f8b7707562e0c1608bb3120a0cdc5cf822500ea01cc0388053009e01441688685172644e43db96f085a309ac5cf839d03162decae98a891b8e1edc48f8ba307fa36d2160c43315f90afe0c58b7b05432e3c15f87a10f9e0a845d1823b27510afe5c7806b0543062c5bd87cf0f862e8c5d38847170109ae0c58b7b04d62e0c1d583a716ee2e2c14ed1451f4909ae1358b77077a2e2c7d2818b16f60c7c5c7804b03162dec3e18e8b174d09ae7d2839d04d62dfc1d88b8b03162cb45bd426b84d623540c58b7b080641645d1427592f608bc0bf426b83162dec19b822704d6100c5d188e512963c1482c426b83162dec03a807300e2014c027805122561242113c0eb11ce25ec11b936e8447186c5c74221866e2384219939284071b145c941ff8c5a2e3a0cac8e7156d024e19b809283171f6c5c741798eba2094494413fad5223740bc882d0f165a0429893ed1f2656b209ac75d10ce209c4028803115e22b434482f90a5e0c846d3806f204e24ec0cf88d307ea45da08fc2d11f15032e5ab8b4116a502b63ab95ec80b74df402d80412781016e9be80a500b6311402193a50eba219c40280ad0a9a2b544b6907f22ee1e32056d3a50eba029443388030a1620147ed80792a3e016c9a887a1019601a418e91610542225c009946f026a073437081c7111a031c056848501ba0f0430940cba74a1d740528867100a01e4a8f805b23322eb408f92ff20fe082c065411f90ce1d748cc88030a161e84a8f9351027e) (ReplayFast.packedGroup 6 0x22241288348813f1694169808d005255a4024851700d605d41fd8d4f0416084480085a502ea3e9c2ec860b0bc2073404f881701d60dbc1cc943a813f16940ba8fa70bb2178438b809f02960524145912c8e2f169447187170d711d060ba83f5238e142ca808c8500dd1c5e38b812d1a6a547c15392e08e2f130c3ac801d11c605d404596b706725bdcabf86c5803a022c2d292e1056601242f0909f0a0e4c0c0d39309088d1ae6030850f1a9d1ab644b81770cd51a4608a80c68d175844301468991ca08d471142a5854a01ba209c37506de0a3a0ebc41303ad17be3578f931b4e210c49b40fd873e0b1471a85ee805b00b407e4001805a000455c4493805a124a343c02d00022da230fc02d000224fa30cc001005a3d7a2aac001005a155230bc02d000228a2309c001005a404a040c0010101183601680010c3114b601680010a5917f6000802d1dc117be01680011c2917b6000802d136506e600081b8888300040168440858b000401682c48bd300b40008b488bab00b400091a88b3b00b42ce45d1805a41c22e4c02d1e3916fe0168001218516f601689808b3700b44bc4599805a00046894565805a00044d64553800200b44d44551805a00044c544f580022682267c00112fd12f6000899c891f00b48684483800200b44cf4477a56e3fea235cc4f118e312a0b6c16d1235119e481975f13e231da226c86920aa485220cd2a3224d1036a3d8cbc8717202c2b190bc870b002c470843312be1832155c75f0ec2045213bd2292911090e20c90ea82cb4d440b2424183c6043c0a8423fac2205420efc4330911059606e824080734c348fb803797ca1f5c63e403591ca5af2019c6e30dce004a016c02d168e154c2268b63169600cc01a8037167500d601c8b4b006a025c599403588ce2dac2a9844d16c62d2c01c87cf16be37a40168b471f322cdc18f803516de010c1e9852b1bbe285c0018b43261212d4247403988ce2dac0168b471f322cdc18f844d16c60d2c01983a3076e2cfc599852b081a3a9c1068242806f00fc01b403396961f545b58b4b00661f3c5af40339696154c021844d16c600cc01c875511c643743c584ad08ee2d6c3148165250a12f40ef856f21fe13d47268a4916a638cc13b41df96b618a42a988e3089a2d8c3aa878b098643746f4802d168e11ac45688b107160c7c241806f047e4d441554165969611dc5ad8629070a154c471844d16c61d543c584c321ba37a404690ff08d600b45a38553097a1f6c59b823900de077c0b2446b889a2d8c2a98de9005a2d1c02187a1261211fc59d8b4310de153448193d308d511de2268b63070a154c47187550f16130c86e8de9169600b45a384fd03ce11dc03784bd02fe48d40b2936f224e1e84599944727a62cea25ec231006d059691a8165035911de0168b4703ce25b4b3443858aa6238c2268b630eaa1e2c2e485d50b9e11dc33790dd043a2d2c01a8b6f070a2d0c5888b3b1c6200da1c2c55311c611345b187550f1617242ea85cf08ee37a45a5802d168e4c241c2896d091f094c5ad4477805a2d1c2a9839d132e2cec1da83b7166e11ae2a88b32871708e401b43858cde11345b1855311c6437410e8de90eaa00d45b7802d168e0e1427e92a303ce0c74b5f848f2bb62cec1ce8b1116850e162a9844d16c637a45a5802d168e5a5c18f80378fb62cda01ac02d168e154c2268b63097a00d401b846716d625a46f48da701975a5c49d831d1f2500de25e883708d500d625e802d15862d1a016cf99166e032c59f83a7005a2ccc2678902805b032c59f83a70aa6010c01b8035070a00b459d847716de15945ad809b29b20c9c19c866f07162ca45a145658aa603ac1e8844d16c643845a98633021623b455a89971d7111de0168b3b070a032c59f83a70aa644bc5488b5b21c22d4a016c38501962cfc1d38553008611345b18ddf1c6a2b642338b6b08ee2dcc481860b005a042c5a5824f0c521f3c3018b5b16be1aec36d8017253a38ea016c0cb167e114c02183a71bbe38d456c8d2f0aa62d4c6b88a4b16b600b45ab8b6f12ce577a23bc38508ce2dac02180cb167e0e9c6ef8a17065211345b1847704b616642b28b4a8b33032c4fb8b3e8acb11345b1860b0c360b845a94477889a2d8c437800b16ae154c0218e4922b222f439f88cf0ebe1d845b380df122629cc2cb8b530c66418496e438581962cfc1d38553008600d401c858d11b24be413a8b3b1bbe286c52a83850bd9032e2a980cb11b211dc1dd83b1077a2cdc59d8275166511de2a980cb25f20e142a980cb1b224be2065c0cb16e611345b185530aca2ccc23b839d07760ec459b8b3b04ba239c19b8ab71b4a13cc9b4822f00264a24acb447788ee2d4c1c28d90887b18dc4ae803b0d4e494c89788df0bb21a348ab843c8acb159423bc0cb16e611dc5ad85991d7e2cca2ccc44d16c6154c31991290cee0b8223bc0cb16e6154c372912916962ccc31685d08197032c7cc8b36819711345b180cb166606cc5a98385097a032c5998553079644e45408b3a819712f402183bd0b32187423b8e33019609dc5ad44778aa6272c9e984771675032e25e85990c3a17942268b632a66214467f87550aa6010c6cb8e331e7e032c5a185a50d2626622ccc44d16c6354c5a9456596a60ef475a4553897a11345b18755169e159459986271f32)))) (q (q (q (ReplayFast.packedGroup 6 0xffc1958a0b14420d6c1f093e7025e0bc4296418d87fe0cac1d88ad915ae2b7c5068a21132a3af41ad83e127ce11d4015847304e6063417281b1015237ba5a7cb4b19052c9664d83b112062d1c6498c610f8618943ed87cf0c3618b464b8c7317d232546418bcb164a397c97c8508969b325c3e18c609697240c5a4c61b18c12d1e1d8857112052d0e3128c60967f32540058cb496770d14afc4b37a82a240a599c8e523b1021e1e68086966308c49064b29839a3d4a47ec17f11ce23f2556c80d108e3d743ca8aad01d207a4337920f183d28463aa8f630a524cda4abd1d125a50f9e60c8a1107ce18fc60c860b2876258c3e18c2510de255c5638b2887cf18cc60e8c1907ce1f6c5ee43e7984230643e78c230a522fe46b887d5182e30a43e18963184a21bc3aa83e6965b239c9a880e096531f3c6114b2592c22c32577c8e715dd2bc601185dd0bb2037c07484c50eb62aea577c75d2a792bae2628edc95d33bfc4aa4ae58476373c8a893a895c30e7499b9059138f568c4e34ad591ca33a2228c24b08a20e1a4d4c919253a419c4b0886913512afe2c195c8957340840094ab78f9e325207ccbcb186e0eac671845d066203e4343408791ca3f0411d8e3120b24b0c3c8880d0a7e23641939351282e130c914849b09320324b3e804b24565a4c145828f0cd6021c7e48245063e090cb60885110f22ae455f8e5318362f1c55b8c80957330ac5eb8c431572332255fd02d26fa382c60f8bcb186e2ae622e8ab787563942552c74516f92a8e6518f45073a0e9c1dd8c2517de2a7619b912b0e8a4b0a384c70912051c4656f899512061c4423a4881910245fa543c8e501ce1d146ba4a8587a64092541c3410b5d2a061e08583243906fe31381be880725a42014a63863e56f2453c485114e122252bc9cf0bba177c29e86b5033e35322c6c4530c1a03f4064858d0bb929462298616939b5c944e64a498ec21d7c06e8ee88713029c1c44a4191aa181430186e324b128be0d4873c82ab07940868154945b004c2c086e321f90e7e1948453073e45ea4abc4dd2756255a33bc67722fd28a64aa92271dfd124e56e8f331e16317c2498bfe942b2ffc0698bc482c302a40c3816082c7058c4eb859883ef28e459241a1834207da099c389142a04ca503c17107e9280656b8a5f15b2299433e85c3030e19424ffd15f05ee16624fecc7f1952357c778454b8a96154c52b49fb927e02124fcc20904d127ce26d8ac693e3022cb5b45ad8eb216b47ad49ed8eb2126c3c5433b91ca0cec75049e390725a2a4edc9fb0b3121b64368ca693b306748b34807a476201a1f3c31f07ce1eaa4eacc57074e30a24e9c82d19a1272e6e482ce9393431c8508c44810f10cc043893c859f47346b18f6d11be1d5c41696a90f1613142618da720da347c6f182cf1f250fe63578f930d3a4c0c78783f8865f235419749b991be24d24dac8cf11aa17720ccc14f0332031a4d9c3cb2b2e0e5a4d6c7b719450cbe471832e9353254c94e44598eca11624d2c19d0b5126869cf85810b063524009408191ea020230bc8f70c2d267e56a9202933b1ef48994999811e022c37e499791c206a421d837a93171d546e9878c8327369c9cc40cb906e25a46f48da70326032a4c4c83d1275261e14b82930c31260e35d8669213926060728117072910fe0e2843f0346111c00c954292ff05fc2f049798b463e8249fc33b0ec2236a0dac337036924a61e88a6292175d7470348fd810a1772444c0eb111235aa463c0eb1d8a0f14444d36d02fd21fe9e696f690db3cdc646486b8c660b8213ac8d904e9208e707893b1f260c74243482182fe168c13182be903b13745d8452981d60f4411d852890375ba4b4b8ee30b09206640b817e829713140a547c798be1f1c644481784ae4b12400c06905c60b546ba434798da32a43148643191e0d1ca2b8da110de133456347e5878644e23dacdf527291e761228e508eef38743c54773a2fa1e4a3b3c7c517c51d3e72692851f0a004a0d6c0e903591d363b288088e972ffc75d8c308e8b1d643ad80dc8e2f2144a9988548d8b0f1c712414b90721e3a09cd5291205027e7fc85dc80932f3c30e8c868053022c0ba8029003a012404f83392d6d027e0248139013e00a40ba808b0b4a052c446866d28c612a46c7808b111a36dc6ac810f27ed012601485a52a56144c3b1804925c20a9ca1882df213d052e014801d02ea022c0a58343867e5ada0a5ce592ee204e604f8029003a05d4045881706865adc0a5833f0272078c4e9860b0a5f49dc4814507981a0e8c6134139902e05d40a58e930d365534abf82cd068602342d2866d1ed6107c014801d013e073c242839d02723fe44e94139828204e42ef414b8686205c04f8029003a05d42d281c70a5e012469485070bc2176436293092a9a01a41668e2d02961212297c1751cb24b8434d841f2a9a0b340e384850de20e7474e4343805205d42d2851300924a8497082a72a99027e014801d02ea022c2d288d30686455404f96b68693001c48d414982ea022c8e383f52d6e3214223402982ea0b4cad7802905a616940e6809faad21d0402440298b4a0b4c04680292ad201240ba83fb1a9e082c10c82112002073437887171cb2027c1cd8cdb171a239c046851711be40d4005852f0a6a1bc4045814915e211fc6684149a0f6) (ReplayFast.packedGroup 6 0x1b744d18015263d2a66b0e81d91206195c06e8bd7077a348462c465783b230441d890a3074631640188c2b163a195c9a04a7199924e3c94e956b0f47399c65946579182076494e8741256e2e2c0099287197655ac32b4741a50e32ec19f8043011600a40ba96f518fe0fd4a8086bb0dc207344468cdb0e8232146478f752af647dc2ab839d14e20e648738a99048a200c42887a297170ab49f94b0f97ae31641de8eb5191d2a4643b801292f723b429e8b0f12f62a4491192be970f240c5c3964f17f92e1e1d893d3178512968a68c2e82e3332446f85a317b218cc9ae8cc723ce2e1c616833f22523c7c0888d8f0ace12945c580df018e3d3c0b8870097170cfc10a839a970f33249ae8cc711be479c6558c6f0c5237244fb8c5a8d63372446f91e70c66168c4bc92dd0d5e1ac426182d307f2584484c80c702e25d4c734949a94330cc450c8ed8956f10cc2a28f3a89a31344a704a29956e3d024c3c8d3145225544a98393060645fa3f7c00b01f11fb63f789870fd9292646b8a4894d7097c01949db841629aa14dc9db05351f1e3e38be69707584484c4b7f8d8223cc8724b7b8eba0ab458a8e172dbd157e2b5855f0e692dce2a08f7696db17645b685410a66200a2f5c59714a617aa5abd6b722ce2d2e034819d28692d260d58446968f59040e6895893b308444ec8fc696771d9459d48f39b8e1e52430c795123a301c20a8c4e86c323cc43089fe804f0cac0ae89e72cc50096012802706c12d0e40980748c1f237c30747118762478a2e8c42922a220cc31d407591c2178403a84c50f0e56b2238c0431ad21c446c243e58eca3d1a1c4c0ab07110de619b88e122a22d84b008378857b113c2e8847113ae133c15e83e4964b0f1419b88e122a22d849734709889e010c388870901611e0640988e50f0253ea028c8d511ca15142628050929f1d6cacb894e8f9723943e54b0f91ce03ac9e245938ec2164a2b9c7590ae52ade8ea917e8d7f1d7412e8ea71632039408c86bf26b517be46e895f0bde0c2646e895f06112a0e4018a0fa47622c24f8c96309d23c8a4f5c43311c2409a4f2cbb512b20ab48bf43f98d620fe24d4c19d00311bae0e589f08ae3238c8c9452baa1e35420d8c95f0732073457440f98a5603e40d8890285e33f0c2d742279506245207cc0f916862d5a07cc9e518e61bac07c8c9f18c215c41138c4d164a325448182f10c1618b43e18dbd0b4618045e5824f192d25fe4739223098a1e4c11a837512fd1bae1138c4d07622d1a07ccccb193631cc5928c95044e313407c8c1f0ae21bac5e5912905e11bae04b8c608dd327ac11541878c6e0f1444440f998c21f541138c4d18e6326c07c8c9d11be479c61b81870dd103e664d8227189a0e9c6308c7301f24a8c4d486ea86ff239c1bf837b067608ec0bf94b49353240c3e787c30c16186c64a8c9700464be447187cc8dd7089c62683a718c231cc61b8187180a1f3c50787c3192a2fa464b86558a522d6a07cc0f90cde01a41138c4d074e318463987cf192a238c423890305e2182c31691270622008c06f8bca81f326a41138c4d0706318463980f90dd60ff420a8c05156e0ce4473806900da211c11e865527fe204c71846eb88a60e9c48f8acb15a21f3c50787c3141a265464a8be9192e2c3c48140f9844e31341d38c6118e61c1c61b81870bae301456287cf141e03e464a852917d115c629585708dd339f460245718ae22dcc5a48c828ae315c46ff8c9e8ae32dcc6418227189a2d2c4f289610dd64b4c3748227189a586c61b81870ae12d1e5a38c048fa759f43e94b7393ca00cc5b98c6096ef0c54406872496e71f3c3e187db192a325c5f48b718eaa3a92392c8af0e4a22c25b7c33f16d70fcc4ecc9d907f515c660293790ae12d2e60f83a716952c3e3cb83a7161e1da43aa8617180a2abc19c85888c2f105430b832927e92da61e4833f1cd92d9e44e896d107a383c6d381ed09152d8e4b68ffd03252d4e18f8e108a0b0ca4231422796a630146658c9b18c21f6c5f49145179618b49e94167855a0a9c0b380130a0a4a2c1134b539996326c2958903168631cc5078be9079a26345a98bca96bf0c7c1e6848696b72abc4814b5992ca254c90d8a271106004a07ccc371a5e365c02180f90662118a5abc52b120510be075809b11b24dbc217892896a718b46304b4f91ce05fc6e888fc931b07bc31b82f5131a1e84ae08d40968f0eec1d383bd17d2307c5e58337013514ae2b8852b073a2c9464a823b168e307c1d383ab189a2f2c6308aa5047623943ea904f19352d3611d8b4c968f14ac5928c9504760e7419b8b47189a0ef45e58b4d954a16225a3c23b11ca52ec19b8ea709223fba592c7cf18c114ae60283b717960e8c60f83b517d22d3463087d50f9e326c2958c9493cb332c64d49c9863e12d22b8ca0f17d10bc664182f117d20eec5a542f1969e0ec41d383bd180a307c5e5823b150e44aa070c8e701c10b96969897684e7484c2b241bd93b20fca0d8c5711925061e6658043164a327c1ef89c908d227940c68f3f07fe0ec40588ded02c611d44818a0f0361058e1ff832b146a28cc5068a2106b60f849f382f1037a02a40c381628363010c5928c9f07be11a44f289c9031a37b40588f3f07fe0ec40db8b47036228cc239855505d627745018687061a187402a81dc8363)) (q (ReplayFast.packedGroup 6 0x336c095c33f001627642a440a5a2fe3a7202dc33f0016016c0958959014a04b4154821125a645fc1cd8b79280204741e483c507963e7a052c33f02920e6c05296b705fe0fea052c149014a0cfc1c88bf5073609943e28cba814b0cfc0a483950256254c4ac805b00264b4c2b3855d03560fcc0ce847d00f22b1c42380a4835704ac4ac92d300b6004c2ae8567067e05244a98ff5158e02920a4c33f00162d5c095895900b60cfc005808f16de0bfc5bc839d02920fd4a67916700d6067c28c81ab191e4a0c8fb8141004631fa0d5c6e50bfe32a45d88f4518fd05260058b6f05fe2de41ce829f0256254c4ac833f1f2206ac22383c506de413454681490eb2045c4cc41ab867e04ac4a9800b16de0bfc7c88c5916f20e7414f8959034e06ac0ec95970222050401193e483b32f5c82681491d7e32a20a4c7230dca37649f2412b80b60cfc095814903b25adc18083fa83b3002c8b38069033a3e5c5da4149867e0e6c805887511064d02095c05b067e002c096821102560e6a096c3f313520fea095c05b26ce32ec180801310ea5062089c55f1692044c00c8e0681ff238c687405b867e002c045805b039a0724086811912aa0d0c1fa89d91f222c3a02dc33f0736016c4ac8895039608441fd405b867e0e6c02d8d4f04aa3e24a07405b867e0e6c07f886f0f5233fc02d8cc481ff023419f801d0dd625541ca839b0116221c134889912c60f2c13d8b0f0f1e12649af4015802a330400593a280530b4c50340158052005407c8909253a21e465d8869133900a600a80f9121200a43d140ad900a059c40140a5872a0e6c1348d8304fe22c44bb4029802a4a74014895880ef036c0634029802a01dc3ab88030ac62a4c01488d30f1500a600a929d048601dc3ab8805055a45fc96988030ac62a4c6a883f101f224240528c590052059c1fa80ad1822239491187930a6608ec1ba836d12fe3afc4a9934d17ad02b607c8909191e090c9a383f0814b005412180770eae2014156929d015a45fc05240ad802a03e4484929d1b161b244ce8cba814b005407c890904864a7403b8757100a00a440181671a42304415680a518560e8c9698e9c814b0e0c19f895912a60ebc6f28fad205d01de00a80f9121201dc41295b1226501e64a982e512b101de00a80f912121e8a032c551155500a600a80f91212090c6b7801d055e1d9485e856107ca00a4563851a80b71f5c5fa4029802a03e44848cb31c2e57fa00ac00b03b2005401482d302ee0abc3b28e190016076400a8175256e016c482937c80b7005400581d9005205dc169817502de03fc032812d1b02198c02d4065802a002c0a481d880b71d94ada8a2b00de004c7e790788053002c0ec80150c862e2c0148077120a2e3c00a40299966241459f40158016005401489050b62144c03c866a802b002c0ec82d307ea11dc00581d9002a241402d8065084a488c213850b08b21ab489b94290a7225cc456937c80cb002c0ec8477002a241403280a507c9019600581d908ee0054482805b206a0194b618d3b112e0b4c056806f034e031c0e69201002502b60058905054e0b7c056880480cb0054482868e80b7002c02d401580160764169812b18b200541de83b1074e2f5c6088c2b2a02019444b8d04802b002c095847703b200542129223084e142c22c86ad0ca6240a095c4770016076420f93090a1635bc35686530cad005600581d905a60054a80889700ca3ab406340658016076423b95010b52565c01e811717ae004c64796c30c3a019200acc5918220ff423b800b03b20b4c19e8c2b1d5a04ac1f280150f4504ae095800b03b20b4c45c8897018e03d43f98e35146a11d4481812f17ae584422d412b8016076416988c511720d6c5048a0b1a5e28cc1c395fb08e611d4481824501ea09c40e8812b0c162fd45eb8151029e0a0c59d8897018d11de00581d905a611dc3ff83fa8d1f002c03c44778016076423b866d0cd2225c157874d226e466a23bc00b03b20b4c8e3856b2a02225c356942925c20fec1fa82ad111a336c6a880c71532241402d903718b6240c06e83bd17b100a600581d90a2616c4335802908ee194ea1492e11952188463f44778ec60a9c5ca943081ff002c0ec816f0cba03fc0bb8763171611dc7fd87f688ef002c0ec80ff02ee2e2c0a4c175256e5dda07fc65d001607640ba82af1ade1d3495b8a7080cb00a400581d900ca05dc32e8d6e80cb002c0ec802905a6019403581ab0d1d019600581d900ca0abc3b28d2680cb002c0ec802905a6225c32b8c5900ca1444554866d0dba32a475f8bd701fe031cacb89de81ff037c54c40658cae316400581d9002616a44ef4029801607643b18513005205bc0ba8477001607640148b8b2eed00a65c98c8f0b62144c3b1801d0cde002c0ec8cc91186230402186571b5a316435d806500521b840e68c7f195203fc1fa8149226e194c40184ab10a213344c991f71c7203241dd8c2b17ea1d0489591cc80cb36b43b1800b03b20194add8b352852268c37e4065a5d250a403282a7172b0b7c1fb4b938a261d8c00581d9171e36b444682ad290644dc1fb4b8f8a261d8c00581d902de05d45c584772eed2e2e0ba816f0b62144c3b1812d2e02520c0378f4d002529c600a97768caf002c0ec89031a42195a07fc339067e304407f8c2a934736b43b1800b14e2) (ReplayFast.packedGroup 6 0x2de44ac839d01fe45cc08886e500e503fe024800b16de0c044ac899900b61c8c39082ff16f20e7407f83c51aee2cda07fc04901fe002c5b7830112b2266402d89650e461c8417f8b79073a0cfc09693cb07963ab42ee8b36825b0124023800b16de0c044ac899900a639ca07fc04700162dbc18089591332014c17f8b79209a0f2c739405b8116023c19f800b12a64b341808b6e8093016c024895312aa0734969820280930cfc005805b018a27645bc814907ea0ff41ce81130432236c07f8291008e05041e2904d12b221440968013023216d497c80492461050619f800b00b603144ec8b7902920fd423e81130432236c07f820b008e0f74086814082930cfc005805b018a2764089821911b603fc1058047039205069d3812da5ea1ee207fc00b01fe381c096916681ff573c1e5904d12aa256442883c3073a0cfc00589d91cfe044c10c829104160a8c02383fd087e2d2407f81190b6a4be458780499206012430e8d3317a504f60468587165103fe9d380ff023904b6ae783cb209a25544ac833f0016276473f81130432082c0e4822303e2067c9d380ff8be621d42af8976818b5adc09e81bc80b7011c19f800b0736016c12e82552d6e02dc7278465169605ea05bc053067e0e541e5839b04ba0e74023807392062dd43db8f5480b70cfc1cd80470016016c4228073042204b41fd81cb12b222644aa4073808e016c4228053239e0cfc1ca839d073609a47fa886f14ee0fcc4ac96cd22fe470c481405b867e0e6c023805b11b60854134875f0f4e353c4ac92e50aba39cc53b97091161016e02387b9067e0e541ce800b1f125adc2d7817f018a016c15983f3033a05ec375895910de00e202dcf89067e011c005806902f61bac4ac886f1ce5011e19f80470736016c7e38bb51c0e0bfc7fa89db00e602dc134875511b61e4c24e80c4816f011c19f839b00b63f1c5da82ff1fea0acc0368069059a01cc05b89db1c0e0e541ce825d0796360c727878d00f2004c46a856b0ad209c205bc33f0736052473488d50eb21ae4009887512b21574458407380b62ed419f804707360bfc7e38395073a238c05b805302920f2c03940b791c6016c5da833f008e0e6c7e382ff056601a403689db1fea381c00580b71c9e05ec49340b791c6016c19f804707362ed417f8395073a02dc009919d1106256496994ae816f0cfc023839b04ba016c4718e07072a0e740a0803880b70cfc023839b00b6084417f83ef2d6d016e19f8047072a0e6c02d824305be212c29f80b71f12097413281ab03b239ac00988e50dd65c3c23e8954816f090c02d833f07f6011c1ca839b1c9e02dc472970f1b0609ea05bc00b067e016c1fd8e4f025a06740bd80b7018a090c16f884b0a7e5bbc0238395073a236c2f082832d9a0f0c07f803885070cfc02d8047072a0e6c926827b88fa4d0c07f81d908ad090e02d833f07f606740238395073a0e6c0058243072209741e58d8304aa393c03c817b002615ac2b480c504e318244d3424380b60cfc1fd819d008e0e541ce839b001603fc0ec82711c9e04b40bd900b259a06ac05b89590dfa1c843918243136a00e2121c33f008e0e541ce824284e30cfc023805b01fe0e541ce8f890eaa06ac121c78d11c600e20ecc33f00160234047812d04d2220c3aa818bae6e256207fc33f07f60e6c0058141025a03fc047919d04d1050619f8e4f043e34fa07fc33f072a0e6c80592cd12b211f4417405b867e0fec0ce83fd008e0e6c02d800b002a211c07f814103b205248bf801d1f1204b4046818b23c9076602d804701fe06744238053067e0e541cd808f28120c0c17d81ab11624f0c3c741ab86da267a0a0c053067e0e6c0a08149060626644ac414180a60cfc1fd81590736002c00e875b1f120824096808d0396139c3c7878d095a23444718d5d02810526134886f158e25642b3889525c903fe0ce884700a605641fe833f072a0e6c0058015072209741e183cb1b06095413d878f095a03fc5a8814102fe238c31f8a568283002c07c8941136e343448f8acb158a299451c85c12172194207fd17f0b5e256430488751c39011e19f800b16d603fc19f800b027a023c18082ff05f225644a9814107ea3e440a480471332045c2d685fb0bfe1d6481a8d8f0a3212ac3c1977482930cfc00580ff027a0c044a982ff02820fd47c88b79073a256414f89770e421c8c372814926f20f2c756904d1bb22cda0a4c39d0292565c011803882930e74045928307ba23f401c414180160cfc07f813d0602256417c82ff011e533c8b3875900d614640a089990cee17ec2ff811111b612ac3c487830b0a012c45882890ce5050607f800b22ce067ca67833f027a0bfc5bc839d0602254c4ac80530e461b9401193cb007104f6b5b82b300d2459a07fc33f0016044c15480fe8227461c09640ff867e002c4ec8b79073a03fc0298113078a04f45ad8b46827b0cfc00589d916f2044c1e286ff11ca03fc969963b12b2014c10582a30eb6004c08e8adb0be604f422592230abe14f4b778792827b381cb3e833a822703fc969963b12b20a8c19f800b13b22de40a4810d027a05040898012829303fc02992d312b20cfc00589d916f20e740a4964114f22b6c08e4149867e002c4ec801d26ce220c10f84e1172103fe19f800b13b22de41ce875b0292044407f80728293))) (q (q (ReplayFast.packedGroup 6 0x24248904657811e3e0a329cccf2e51187648c8e9a8bff18eca6a45fd80863baa2fdc90916fd0d8648783608be7237c57845e38b2228022e8c7e5142116ce32189fc8b6324ac579432392da0c8a2d6c06b1a6d028e46e80a28b173b942c545a987923a422c3c9671b7115ce3558cde8ac3010c730455f91ba2aea2a8c04314fd152647b85fc837306e4528451b80863eaa03bc5af00ed01d62a280748973148c25c445191f6114227bc6771b15139e07289b289ab03947db404f91aa013a22fc3b108bd1326487915e877301f41dc449b91f6178a23ec8e31fc911de1e8892c88cb0f346854379878a0de222dd351129d11661e7898c88af168c40c444d91ca1ed2225c7551ec504fe3ab813e888f23447a1443f91ee448a041c8f7010510ae46f90cc884f168c7eb442587863392204c43325590fee89b92b887f323748b443f192ba4f421f7c3c320b10ebe472894a80fb258c03e4391879a33aa1c5c8e1264102ee31b80ba86e319c4778436f8eba475a1b6c75d2dbd0d1647296be8687237479242af91c615ca0b3c2af02cd0cf643788bc865b0d141fc42ff91ba3b7a17ec8df0de9038e3ad80e28303383c0c040418016010217dc8e126350be646e842a85cb174400a42cd893246ca10ad285042909c613882a987620a8e4cd822399aa429c13883b121ee314c1ce821504464a12141d4d5128621448ef427b8cd203e2138cbff17fa429c66a82710f86302c3e787d51812303c942953284e309c4b0283b124d509c666a83b1077a5172121c66d01f1088e8538cd5073a0ec41db8bc3021a088c629825d0731088e1d8850c842b382446b8fb0841715a496542038c12156c27141d98eb21d6c08b41bd9222251a0d5c11109a9062e00a8c2b2a76246a03bd61100ed05ee14483d30095052668a8dbf0a9905066088675180d04b648187b707623022024c17f010a0122089d33700b7412c481404991ce23f4a0285de8017016c8628869001604b40248d3f0225012643480490b4e1d7409ec9cd0f5504b602485a710d21d74402800b22b22eb4036928f228101e66e3800b01f2529c6c98c39065a301a024c00b1056012403c8e1722b22eb468e412b8c6603a478c411d8f6e2f3a070cebf1781031605c923525fe54c2039cf270f2a30e2024cf7500e6012402d88690016038469f80c5022604ac09e8013025a41ac15688d70ec6047209ec60b0dee340c2d18d590c06412c4b884d91ade5842096c60b10d234fc6ab80490016004c8858959055a41dc1c5880b09362db468141138eba044a070cf7501c2235c3b287630ff204760b583fa81c3012466d807300b60474070812b93ee0b1a070c11d0092336c021880d1aae01cc234805b10d2002c07c87dd067e256483585b30d7604ac09e80e1159638dc481839d072a03d4855812c827b355c02d877c825b321c3db8fde81c3005448d886101c2357a095c33f259e507a08ec04919b620a44068d5700e611a4434800b01f2341c3d58e17099a35bc08e92e512b2072c35d812b1c0e4a1c9118f9e8257336c0218469025604b47f1952c825b00545368dc71236277a095ccdb1abe05fc577976e823b21a40c5411396f6393400940c592b227944d2917e814b25ec55a40739e6201ca03cc05b218901ce819805b80921d5c43488251006016c005807319b601e46ab83e502ce3cc405280c511a623944ac83f50ac6354481a928f158e1024bb740c5808a21a441287571006002c54980b78ac64dea052c8690eae2094401807300f2355c052895900161d5c43488251006158c5498044814b005427b800b01f2250446988e311ca34346af89590d76158c37e90010c9e0ff453d8a5d14ca2b3c48f962c80f31d5c43488251006016c91d88b105f22e943c7878d11c64fb2039c86912b22094434875712a6200c8bf82fd141d016e4128810809325842264047867e002c05b805b018a276402380730256011c02480a511d2002c19f80b700b6031408989d916f20a8c0398079025a0f2c09e9641110e04742b58adb271504f65bc83cb073a0cfc9b39389039a242c4aa9035169225dc481860b027904b61ee87b9021a4d9a095ce7f1ce503fe969963a814b0cfc00580b700b603144ec8b79008e01cc1e18e7280b702dc024833f00162dbc17f8b79014a016c1e283711215016e02d800b016e2dbc1808959014a26644b287230e420bfc15480470092233c474812b0bb604b4acb8499204603fa096c047009223a402d800b016e2dbc1808959014a2664391872105fe259409585db01160cfc941890b206a1322095c33f29ba273a07fc04700e63342052c00b016e2dbc17f830112b20aa402d804700e60cfc8b986e512ee39fc3dc40738092233c05b8053008e0cfc0058073018a029443a8013021a04645a8812a814b0cfc00580b7008e01244678073018a27645bc839d00a60292039c0ff00a6002c43b8b6f12b20bfc4cc8b7902220e7403940ff80a60cfc005886f12b2073433b89990dfa03144ec950e816f0cfc1cd8395073a02dc13280ff00a621bc052c0a512b103fe05b833f073609740238e72816f0cfc1cd8047016e09543dc40b781fe011c19f839b04d202dc66840ff808e0cfc1c887b88093011c19f800b0092022c07f839b28120bfc13283f307f611940ce817a81ff0124023833f00162dbc17f83010552) (ReplayFast.packedGroup 6 0x4f440b8ae70dee231433249a38c6a465445e82570b5e1a2a4cec8c50dee144436e86649327238c23e80e90831264620f842108f9263631a8b5490f3237c43c498b8faa38024c0c1e3250925fe4b4831f135e20f47078da7150925ee0b780f8876b0d2c1da8030917f339c9e98bd1076e22fa4abc60b2096008c45c40e38eaa038c67f494f8cde47f434b494ba6d2252a3bbd2590eed2536302839b0c0e29ac2d7494badca0e5249dc91511c618c489382670046180493f84e30b021cd249bc6e311c618c489385d9004638743d2cd5b1a891d6e3ad87a4925b05dc333492b91a2401a489d2851c123e14009858126ee22c20e4c1c90735244600992852045242e1e2803492135a1c86e48fb8c0e128c271472d8e5a22ba3c9c9f90f251d3e3aa874e91eb23d43678f3c91ef1a9435486a71d0a497a474c169039d231634a869900dd2056305902b288d1f8612e8b188e5f25b45a94553862e0c0c45944a18b021b7439c412992d6108c49d8f8b063a48fc45b901f02521cbca9b8012893725b418f81e707c73844aed42c98c16434c816407b894201ea14bc2c909360a5c36888150aa627a2123c749048d0a5e1f183e102ba056c3f08297097a25343688552807b258c46b87590eb627c45748f7b04d200f2066c64f019a1c52461c8ed09864d442d1863311da48f429e86b52842067c11a807691733c7ca699128807b00f41cd48978a6614623ccd0872e4e04646df46c9867210a47ac83f513c6067c335465b8d922b24378874e8ab324346cb89b10fbe250a1f9c25d18e105ee18f817b04a10c0645b8799115e0c041fb83f302de235c4698e871cd10b8e46e866704861a8c35089ed0a2e5974037855906360b8a030c5ab067e018432d83f4912b3ac449b86a126050bbe3ad8f7c85370bbc14d488d91c61d6476848838eaa5b4a43cc5a322351e0611d8e310f021e3a40cc6a3103121d60bb80c690d305dc07c486181d6238c687878125b921162d59192855f0abc042447b88f6260232dc1770cb61d6446d482f87e62de4a9c84871f8e5cea40cc6a100dd203e4b495a88b9b1bc437680128b4f24dc49a86a11b4d13de3af80b7022e2912270c6330c123f5426e89fa894f1994a2480f8873345247b594ed0ccd0dce3b0875f01bd0d8e3b0942e864322b480c92e8843f2384337892f2cf5038e9e6878a815b02b419a80e311fe17dc73940e3866a20340568ec50eaa0cdc07187ef0b9616d42e588e1066e1e2c24e8e77018224f41b18394815b0cd419b80ad103225544a980e311064ba46a89019072a2d445c640b78ec21d7c19b83c52b2e37543be40ad815a0cd419b85f701c602dc3aa929681c719dc8ce89592502087c00940b7866a17dc056880d016e0994071886f12b20c8494b88e521b90c8619b87ab2e6e4b3c1ca837311b6128c27040e3816e098c132880f1d8a038c96989771b7e03049448d5081c702dc131880f1d8a05fc472833712b2220c80597452032127401e8395073a2cda05bc047101a0cdc05b88e711b651540bf8959250221bc40780e3046a1e3c99385cc816f0cdc1c983c50bee02dc5fa8bd7037e31fa05bc33707260e742fb8007067a00e2056c3350eba21e47c2880d0b4e21e43ae800b073202dc4a980ad1bba20ba05bc75d10f220142d3800b066e1fbc586882f11c2236c27b84a7016e362c28a832128a902de05b85a6905f25dc4ac8dbf22fe40ba1ccc80d0eba21e42d389912e4a004a19acbff07322ffc936880b180e49bc607925d12c20cd240cc95712a920464ae8b0c90172ffc31482130fff09c448144e992b613a405747f9a4c230223fbc27114b2240a3f6c63111c61804287802309421c0495144d18e921342109c7ed24de303c3fb8cdb1206084c9378f23181d1fde93789f1181d1fb64b2927119b22f6c5ff87cf0f863024605833590de0cd23dad277228a42921ccc7db17b5084e1388999073a258c1099277214a0c7c15a8ab88427258c4cc87a90dfa35440e38399072a1234109831f1b9a09a23d4c96310ea254a3c4c59123b61b323c1c32b2d291df63aa8a488ecb098c1c9474d8c6e16942c342278066089a1d2c7b718a5046e2d1811a848f0e9412343b392220eca3a0c5911e2d194e02186528e4718eca29458791be161a056c3e5015901d62e580748e0b220c4f9404f8ebe013a22dc75908b5109e37184268813257c204470180d25c02321c6430e091ad632186b48d6f190c38046b38c861ada335c6430d65006e321801a8033190c00c45b58c8616d228cc6430a311456321851482fb190c0be40f98cd603e2332c66501f1199e33380f88dff51bc07c417782ee03e2176c2ed01f11a6e34d80f88d3f1a7c07c46a38d4603e232ec65d01f105a60b480f882df05bc07c417582ea03e232dc65b01f11a7634e80f88d431a8407c46f18de203e2370c6e101f11b7636e80f88db71b6c07c46998d3203e234bc69701f11a5634a80f88d271a4c07c45118a2203e2376c6ed01f1144e28980f88a17142c07c46f7912e03e22d5c5ab01f116962d280f88deb246400a891e8dd7246400a8e968d931d7c00e84dd210d046e46f811a8d73010c56946ad92261fb2238c90508e103f622980fc81032414040468f8eaa4aea282c3a30a0919ce48789fe8cdb00744c543b380860eca30fc90d0c3d19a64b08dcc8cc7)) (q (ReplayFast.packedGroup 6 0x1a2a263c6e10cc908fe28887011b0226720d7cb150eba0f9440185110a26142c00993090051062e471888d05de037c11f4141ab26262c0c5814107fa429493b8cd5073a0c7c0d78a6f250a004c4e7825b23de025412841af835e429466a831f031621c4458855b158e5df2242c55d11d5103e3ae887b11d10e8e20788028317062c1d189a8883f200cb12840f8a1601ba0e8c0330af105060a0885103a242940c583a3066a304c0d7927719aa0e74480977d11c62234177817f01be49ac60588830eaa564c9b7878b0f1a1f5460384c5181e01bc18f88b122da07a487f90a90aba26cc3d98c0304fa17d40ab814d15b2173c07a8e3715f219920a0c1d103160e8c0d79277214a33541ce81412efa18dc0f788e3111a0bbc263817f01be304420f85dc82830744852818b074606bc93b8cd5090a0054608840f1b8e247c33781410b4a5df4471888d05de037c2f0897924d6564c2628c0b0faa220c3aa8c0f00de1e340f482ed0cce03e40d6899922924c245d28dfc881f062c1d18c07214a0cd46098043035e49dc56b84d712862fec35d840f0e1e1b0431987b511c6223417782d32c2205dc06f80c68f6b062c1d19277214a50cc84687b70906302a242c7b503a1107e19a8c1325460c6433792a31d1e2fec20f84848f6b33546e48e0c8e37168c31988df11063e4c2f944c792d61a9c4dc41d19c1a5644852818b074606bc93b8cd5073a0c7c26384b5180e188457e801518221a1448f8acf1e66121453781d10e3615bc45892851351131e0c583a319aa131c6088da719aa42940c583a3035e49dc4bf85372b261f3c3e19433181623749b244c7ab22062c1d187b5180e188485283351826335418f8043035e2414342891f158a2b3c6cb8f33139a103cac990a503160e8c19a8c13123206bc93b8cd50f9e1f0ca198c0b0eaa26dc2408e4d098d27364a18eef0e25131e35d86c1098d26de18f9233056a4a123dac7b519a906be0d7977c8a0f037c12044838216093c301436d80264c5c1b641af93b6120c852818b07460cd460992770086203466a839d22e249e418f8837108e30440f481af090a1ed44ec83fd034e2fec0a8845d2e1a103c191c24f021506be1ce8cd5214a062c191927707460cd42419171226a304c93c8837182226dc42381e9030620e4283885f10ba0eac23489cd002606bc2e495932b221894852818b0746335418f9277073a12143da83fd180e18e434289850d763cb24e6d0a503160e8c19a8483182649e442883ec936f211c0f48837182220e418f8335182620344db8c07139a18cc60185f515ae371c48e83fd114d2736423845711c607a434688a68907564c4ed89cd2b22062c1d192770646429466a839d1316120c3da8c0689070cd460988371822211c07488e3101a120c55884570d3e17843c38f6b0986094412b82ed01f127364e689db904a38324e6c9cd2b26062c1d1833518260e7466a927708ba2fec4c589d9908e07a421088a6939b42940c583a3066a44d493b8cd5073a383419a8c130086203418f88371822410471f8ad70d0a371c603891d07fa12d24dbc457000926160f18a6f021e0b7cb2681ce910b22141f643238646383222fc4df02150c8e406818b106e211c41c845f130a429466a831f03160e7493b83a30646301a4c2c015214a335418f818b24ee0e8c6088985136626a62419592930b33540f493d703160e7460185f515ae371c4c2891c8beb391c5fd93090909120e3e18c0a88bf0e8c19a418b99aa42941ce92772efa2ef4614831f031630b44b182b508be20dc41c94c488bf258c18f9233203e2a420c5d0a52efa2ef46148cd5063e564c0218af717f226a4615845f0e0e18a40c585f510a222c42b7923b136e30943aa89cd139e161487f808b035e0a0429c8de911a2141c5638483099a2b2c5678e371e660d5c5cc85cd0cc927360c590a52efa2ef46148cd5063e17d442889d88beb062cac9845f13524294bbe8bbd1852335493b839d139a17d24ecc8b10ab62b1a4e6d27719aa078c0e89593177a30a4bbe90a5139a528c4e7cb71002527360c5959308be18a438389a918564294bbe8bbd1852335418f89b7184a21c44d988b1147e345c2b78d8c936f1f0cac948e98a22200a2fac7071856005418f8bf9090a23a468b85f5294626ce3aa8e4c91d30ff4383804312863cf456b953b00061f0c60a8c251bd24c222fac7070d76345c36094a3098f16ac3aa8ea50026043c0e786030c1205d40b4863309ba445403784c72db1062e22f89a918564294bbe8bbd1852564c93b804319aa203442381e90f8630943aa818b147e39347528013021e17d42fd85cd11d117d65de8c292efa335493b90a5108e07a418f839d0be9062e66a92772efa2ef461489a908be062c5628d97108e07a461590a5063e0e7476d85f58bea12120c5c80d0e0e30ac556818a8beb0e7466a90a524ee2ef4614977d1352117c4238851104a141c42d8c250eaa217c42e81e903062034615801517f20edc021846907fa069c0ce8421123a30545658ac5159e38dc6cb8f331fd217242b289c51366393456383ed049e004c0a885f5039d26ceac9845f0c521c1c5fc83b7147e345c38c84ed1ec9117e5de8c2908be2fe24d4d0a52efa2ef46148cd5063e564c5fc927708d2395446e883712fe407c22f870721fe1f0c3aa8c24934b) (ReplayFast.packedGroup 6 0x31a46328c310e861e0a01dc6a711be46b47b4842a802f005c01d821b0d4e237c31885a30bb2340424c80e504ce134c0098bb901be097ca6e421b80762ee435388df0c62168c2ec801704ce003c93f91cd0046162c072873500661b8c10d84e30f4909361779178843709946a983dd0725085e15183bd2bed00ee00c803b002e45e4077c17f11b20f2c79c403ba39a1a9c4558019801e511c5c3401791be1a9c00b8b2124a625747f980191ed20bfc2af88df0d4e2c8431b85430879006646f86a7002e2c8400c881113a5006600b895d11be1a9c590828b0c6e00646e788410435006621e817f11b218dc4ae88df0d4e2c8401d87ef001e21248608fa30a7615cc39981e525a6006467d40178abe03bc2d1821718de1f3c00b8cb4842f09342af86a701de18dc2d185f3001e1a9c46f897908724942077c24d25623efc007855f02821cec31b86a701de20dc49585f281df003c95891830e9a0bf431b86a711be085c21c85dd0bb603bc495443985fa4ac431d800f2306259c0a080c901d2383c9da83fd1ee60d6c50488af1b2e21442b04217842e23e4601424d8abe18dc353824d0b4617cc8e642618db62152126d37d0d4e157c31b8439239a09847df800f2306378c1fe87690086050485f80170b4a4be45258ad915ae2b7c5068e35144226544818cd70c360e1c6238bff18d630c42fc83590f7a0932455c6370be5098641685f302fe098498348558b4a43b433244398abe18dc02186a7239a4df400785f30282169497c843915b238d4481861b19ae311c5ff8c6b087e1ef412282bf18cd157e2af828b0ee7168c31885868b970504481455f801e1a9c46f91cd0516168c5dc86310bb213142e581a7220e42642af45cb8d4e348c00786a7239a0a2c31880231772012c1eb8dcf246a411c8bc8b3124310a2e0078141134d046e2d281a7033a17f42f040519956113c61c400f82364544357800f156a0a2c08d91510d5e003c028912f0b9624ac8e647478f9231aa2d6c44f297e17fa1f4d42d0bfd003e1f4811b22a2003c3a389671ff216b23a3c11b22a21abc02891cc8bfb03e48a486668a631b0c6528c4f1872328c2278eb2893f237c49c87471a4510e6298849f1895030e061937c8237046c2a28f930bfa03ac21c912c8bfb003c08d86a700b5046e08d81b50bfa0fa2361c6c10bfd17f608d8e7d0bf9162e29b858a8bfb47343f291788237046c6918e7d00ea47322e5c0eb0c6e44bc2a1c0ef0bb514c648786cf0bf9127e6458c1d191a114c8a740758d8601d20a6c63f0299046e08d828b99b60a2a08dc49f156a14c42d188df0c6217646918ced0932046a298cbb901da373c69144a99f7e370c8a18560893f2ad41f4d04b0517003c4814051a2a210a446f85cb1082131402887730bc1061e5a7806e829b07842ee80ef893a33b2007c9050d5e0e74298814d138e127c0c38337001e2d0c07791cc83eb2f141de8c46830f053448281f5009614c41ce89c7093e1abc19b88df07d2236c0c3883d07160a2c42a85e086eb4adc971428bab9e215404284a90a8622ac2094187920a1abc1ce8531029a271c24f81f5066e237c46d83e9030e25d449a92c706ea0a2a3a3ce0f12e907d6298814d138e061c0fa89048de7113c5d44425874a31420fac6af009618fc2128b4e829b241435781870a620cdc1ce88df032a03ac0da86f3093e08bc2f084bf2b2e031c0fa814d04fa139a379c90515d644b20e1cc5b07762fda0c3c531066e39f40e18187013639ca0e1ce7d138e070c1ce8531138e1bcc73e828b80965bfc14582590e8d1bce73e8531066e0e740da937f138e08ec37983bd17aa1f245e749058a620cdc1ce88df22a206d41bd937f01da01bc11b89c6893f573c0bf43e98b4614c419b88df11b60e741bd83e91272348c076849f1c1e566a42ac4bf099510e621c89288a6314c4419c6d7206511ae23583a71a2d1b5e1d3851c8a634cdc36b852919c113860f7863705e90b9646c82551cfd066e46f9365110613147c98da71a45030e02188df1b86169434e80c30336369c2118437217e251c4a28e050d76199433385310a1643c42ec85e110aa1384482419b8086066c4a390bf1b861a7469185a511be0b9400f883302de25ec2898d9485cb010c160894922ca1f5465f419b9b861a7469185a50086237c35d86c70cca199c29a82e500f6241448f8dcf02de066c85f85e12df65194563491f8d3a169433386650086237c7d190e319fa17642f086331faa48bc85f90f109c25bea482c86d229e322a172c69d0b4a237c00f8de30336438c2f040c38d3a16944a0804311be25d449c893505be1aec4a382e5217e09c406142df926a24e416f86650cce263cb2647418a221992325d0970c0116f633d96a70e81167e0378da306f618f451744f591ca5a3a1f4c8e726a24c8c042429994423bcc33f859f0c9613d42de829907d1240633d8d8691d312fc18f923312da22c48ca85392ac921ae0b7870f20e605da0dec00308ba2b5c0de47b5a2da3bda3b1d16d10051c3e289876310050e363b0838c890b137c242470199ba2682345c00324710db6207850b252a03e433281cb06d9197615394310cba55322fac45710d516762ce91a10b79173e31a81d088fb18dc47184570bba220c074847c850f08c412b82868af308c412b8b3a8ab718d401985af131a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241b9842523060504781863b1f7e17940218e1b1f2a3a642c887f9186229cc4d88ec307fe285c56b8a090da21b4c1ad8561019e16fa24fc6970b56127a23bc43f1f7e0de4021801712ce11dcaf58515196911de4b384770a2b237441b84d38eaa14849b2447788ee002473e851d2306050431d89030c16134c505863b203a16447ca8a7318ca1d0c3b788ee89a7460c0a08a1715ae45ec1c3856111aa36ba23bc9671cfa1a5c2d586db0076199c25b807b08ee180225bcf8f131110fe21f801705ce57b221fc0171cfa479c46882e706f2002421f84b7084a0b1c4878f030282010c4818e1b0c1616443fc832914e60e7a25bd1e711a21a5c24fc6db0076199c4b8830b08ef182431a8ba0887f005c73e82e723ce0de4004843d828210e646888cf1206182c726902d225a3a940e842db85b64a9c40487710a2910ae73e814087f3125c48143dda626321a1d1c9670d2e24e449a8e0f0346128439c86e10e050e4e0ba86e10ccd0de6004849706e6172a1bac69705be0e3437b43739cfa005a1b1c3a718590d7e19f92d0865b10a427a43158a2e09ea17fc2ff17a10c2e2d586db0c010bfe1358bee84e7243c6cb8d2f1bda21642648273087d0bc63ae88e1067210a4178953c802f005c9be424d80860e9c7c04017802e266a061c6e10025005e06180170012473446e882d0eae0bf481684971aca09342ad8b150cb10bf63ea890322f20ec47188bfe85f32f8c1358c1884bf1c1c2f6825f0d0d0a0e2c884b70cf1097e058830a845734941d141fd82de466a061c0170012030c32c94b28187002463e8c6b002e030c7ca833f07760ef41d88bf317aa303c21483790d56580a061c00918fa030c635406580ca219200bd1cd01c24d7402181fd002e473407088dd001245e46b287d50eaa311c6188c5d27722b645068e99178a26346b9821d04763af45ff41fda39a0384004849722f235943ea8755188e240c1d883a717fe0fbc60c41d791ba2112070cc6b001231f43128c5722f235943aa890313aa0ec41f78c0e818727547ca40a98dee2a3201dc6db0d2e16ac3324017802e5d9c00b935d239a237401d801701520024486885322f235943ea8b0b0eaa2ffc62385af255e363c154832705a6306426e84530f3a2e4200bc00918d631f43129359001252cc00b82f8815300ec0048a470faa2ffc62f8c5d055247da01dd1cd05f2002400bc42922f2359423b823b0fa637aa007c6f71259002600b8009189e003c1388253188d00260549217002e0024054803b04be030c822895b05fe0d0c89f8f930d5e0b5c2c288b310ee45fc05740c3815200ec41b9044815302a401d800f002e09c40618e9d1206412c38d916a81870024061800f04e223fc51d40a9818600240078335015200ec4218f93001e005c13881fc818700ec3aa8009002e318c06187d5194e256c6f48e448187005c631803b106e1f5465340a99ae24be2004c009188e002400b800f189e09c4129400983ae0bf405480c304564f0401d8837001e005c138804311be038450489030c16336ca21904b00123af444682ef043a584484c878c81c3005c01d94b70d82243c0218d971c663b24298851b187a30c43ab8615050630d44b88f1f01c108ae01d800f002e09c42d2869d03fb240c30585f32095075e05480c3001e005c138803b1d3a168c41b89030c16412c2f9888d065a22e406f86b08187003c00b8271008600ec46f8755015220dc6f4888d0186075c2a6888305de39a422b8f93246a027a0ebc27101b3510c48140c3807620dc446851f1bd2003c46f930305a6348c7c9832d1106267a054c00f002e09c401d87690b6e4df44ba8e7907f218ec858844f05fa0cac1ff910319f2030c56c8ad715be283451089951d7a0d6c0158ebf27ce0f840eb81fd045602a44f789bd01b10bf600780170fed0a8e48b815d284905c618a96ac807705c401d905c82e32a3c01dc00f002e09c401d817104374f5448141e18c52319201dc8ff007505c63ff8d2d0c521d1a01dc03b002e168c10d403babda40cc2db800f002e05c401d81e104e23464021825f05462ffc618962715c62f1448181b325b50a8e007801704e2094c68c41e184e2078468c8043121e460c7df851b15b22b5c56f8a0d1c6a28844ca90331d7e240ca2186291ac244b45ff8c65183209b438883ff27ce57641ad91971fa227d418641e18d82346201dc01704be05c40f0904b0075078634e88df12f221e487184a682e305c412f800f002e237c13881e10c6634644818629225a3c4c63382a30216137426f942f0d6e0dcc38e42a38c02180c26e83632c210786007801704e2016a0b8c25f001e005c48c81e1182605c48088caa83c3005c12f88df001e1a740f086f10b9a0a8c34e88df0c1e0ab44ba8375104e142c98242a38546243494f8c688547003c00b827104be237c34e81e10d76494401d860b209617742ec80e90192127c1fe9303097e037c1b188b91d022b64506835b06520b1a0f0c8550cce19943198fd521c60782028c051189d0a2e28580f904cb21ac0ba92b684bf005c10dccdb0077003c3ff401984ae1eca00bc0190c62168c2c380168033005c00c88370855006600b80190c6e1a9c10d817f125600ec1af421b801e494415483ad002e00643a68597001e4ac417e92511e9603a470793b507fa032402189030c36) (ReplayFast.packedGroup 6 0x324407080ab0a3e1d54054824684070bf410f82590ffd01862d580e1015620dc46e806111ae03943c584c113da39a4351866480c316ac07080ab106e0b8c0eb802711ba356c46d875903b2444410182ed0dfe082c458831b1ee601bc350893c804f23742d58d5b067e363c3ac81d902ee009c007820f0b99009e01388dd125e018212cc0ab0b56005c0048337151a116c0ec82e70b9a240c1ce89c704b20e5a173c5ab151a076422d8a4483af16ac0eb874f01ca1bc408c8dca843f1ffc05582fd05ce149417e80ab024a0b9c1b9890d0086038441b801700120dd456c8e9912060e741dd92210dee0de410f858f23222f2422d8e30843f0e7471b8a65025a010c4f3821f1bee20dc89590cb07330e642534379a6761f0caea43758b5a0fa21b9c0e1015620dc1968f590d42242c1acc9c712050bfe655865f18590bf63ff80ab05fa038441b88dd05fe314c3e28be11c6208eca1d88d70e8a1ff217fc01705fa525c092865f29490bf605587ff01c220dc5c08138824b049400480ab1f6a0b9e070851f0eaa0b6e3ff80a9846a02a2092c00928e102aeaf69033016e243c092804301c2223c00b80090156328463b8caf0ce218847a282a38b220a5c141cad915ae2b745328a5f1e6617040f8c64f0e26125427d84ef097102ae05580d78f9e31a2055c00901c2049405b890f202e3a642c88043111e1d0c0f886710c423d143e783b1052e2b6456b8add0bc629944f38a5f1e66170c141864f0e2602ac27d857d01ae26fc52d42978ce216444878943128e1324058885d08da19cc38a89d715162a24532824994be170c0b091b4816f431481981f104920a5c16d8ebf1e8a2f3c1ce8271016e238419b88db0eca1bda14bc24903e20a5c75f87cf1e8a0e7413888e1066e1d9437b88db016e2f1214bc7cf0cbe3062124c0092039049609286c103e104968629033052e07c435d8009054631dc092800918ee16ac00b88e104920b6e32f8c2285470a5c0f886bb00120b6c13882a285b7002400b85ab11c2092436b800905473d1480b429783e21b1c643801704971f3caea4249927e0cdc27b88da848f09c48fb41f1802e34620aecc4f077a0eec2358bcd1af22faa096c38b1f962062092c2711e89047e32f8c2881c303846b2411d9892188462740e1933647343aa80170012038480487d518c63d1432f862104e20eec57082fd11ba373c420843b16c22b945ee40e181c2473201dc4291fed009e46e8eb1112a1a8c6e74017802e009c01d812d024a18940ae8627023e39f400487b90ff209b415483f905fe09ac08e415d802e00ec08f8027250e04d6ba18c64824b005c01d811f026a109400b803b026a047c73e8124826b005c013803b12ce4a1c09a412d823e002463b8d6d0012047c63b928729e1047e4138967023e07c201dc03b2782005c096815c842f282c2dd8a7282bb57b401dc15d002e00ec096852482bb005c4b3803b106e07c409682e7008600240ae83730b22491c312966d2b4a3cfc56b8c6717fe4ebc3a490c883e31a5c931415d802e00ec09680091f6904b64b38514807700ec86240d58b2219f406a4125920604b4b02403b804e002401d8373225a06cc10b8a788077005c0138373206600ec092815d0e0e091c0f8844f2c91091e154925083e3164431d804323ee300c8b195d7186a0ffc86491a513ce28cc56b8a232bb211d479f8ded27ce057e175852c82bb0024600807b85520fe201dc12512ce39f434b84b702ba16ac36d803b122a0b7c333807b03e2233c30484a1023224420aec967024a39f434b84b7048e05745f087d118a1057673e8967024a1a5c25b82470c76057473e90a72b561f440af42478d2e097412388cf11a238243d8928500f6131a123c25d0d2e259c49a83a3113622a470487b30ebe380a0aece7d0086259c447800918ee30cc600844f031a02c43e8959d0d762f944288e09119e0dd2092c00923ce39f40ae812482bf47dc5f3415d867e057c467843902b9057e1ce8217214e3754086821482bb47dc1ee8e0904ba4a142798b36824b479c73e800918020aa421c83f8804f005c1bc8027024a127c08f815d2bd9047e73e882712ce237417387571b12498c08f8f8f05b63e2a0aec017024a39f400481411c363e547898c6682b7243c6cb8d2f020615843cf8386824b005c0138e7d104e0de400488670eba201408f88dd0879047e4b38785023e443a081cd971a5e13242318440804f0de42f28043002e002421f8fbf0c7611dc24f802718b632046168cc3188a32f41d385910662091c3a489b1119a416c50c8a09144a0924af687691cfa304c1ff8ebd05463a543c183e102060a4c37489c2804f005c1bc8477093e10fc31d8fbf008600240138c1b184e30942c887491d662b644f38e7d2305009e00b851708560de423b849f087e18ec7df804312ce00240928aff189231546178c530b2239f440f83310f8a216c3a48d111cde2ff41fe88cd13ce416c56b8a0922ba009c1ac8201144a2a7c12582970d59049600b8517085620dc46e837908ee127c21f863b1f7e010c383800906e6460c09285911f2a59b4728856115b228344f3873f0f361e3488c8c3c824b18ec5838c7b186631e46008d3928460ffc89e81251ca22b6451b815b02ba057c124859d13c1145e23b8517058d14863128c188a2f11dc1bc849f087e)) (q (ReplayFast.packedGroup 6 0x90a124c065032e1f6412482598212240a124c009239a23740ef882d048f038c6b2420391ba1d5c1018009078e20b46f18da7086a132cae78a3c84070024211951d26c1038ea9986bf10f6038a0cbd1cd00ea065c0848202832f065c0ef91cd00ca0024825804b00b622fc10fc3c70eaa0a341f9420f8eae197203ac545001210cc46e80751279077e0ef90890407019402d41dfa39a077c066c0cd1ac907f666d85ca83bf01940e9c14100b5070e9048008832f0b3c004416193960022016c58f1b2e3fac01640898db2240c0448660827f30e461d8c3306e230c209cd4bf207904762d586650cce25c4a15401f8012108c08e801f03fa1bda08fc9710cc904760048423127a007c4bd85130ff60b4c904410182020022084d58d006104061e781de81c331f43128c6a819b065c00440b78b223ffa057c6cf18bd01960048ac32399009e5618008802f2c7c77e400d956e00260138017001a00248c28496804f0024681800d8ffe009c00680091a06461400b4027801a005c0048ccd1cfa0bec281400d815e019419b8017004e2384481839d244200344e38395164a2104084400d866e44ac27a92c3034e359446a8e0f12b6003486540af80ca009c05580b722f102ae19b935680cb0194013890328760e74a94823b1aca2a1c5be920480cb009c481943b2a522e044208ae4804f009c00b87ef0012019419b91cd015e256c274838b015631446508ebf179e0f1449989970cd614e419040b791fe005a055c02700ca473405587cf188e005c4ad838b001213a405783370fde3a6448187b7073a265c707866b0a7222b447f91cb25d102ae00480170f6e23fc63c4065804e00240808065002e02ac47f83a48157005c48187b7074e23fc612403b871610a419c803b1c1e067c1fa4065804e00240328c5119421bbc63b4065804e00243e48ca718ae047c63e40279cfa473200bc0170012340c3ff8139004e03840328203038638ac943945080cb238409c80e1004e209c00b800900ca047448180ab18a21d5c09f878b15c23d6429e890a81571edc3e88c53250e2f82032c0170012340c10183bb027202dc01387dd01c2223c00b8009041e01945f58e2b043d01962c8890f00861b043388065089e3b2482f81d715ae148c2778a5f0c9e12542a384ff149a15f2032c6710d821644487806515b22b5c56e8a6514be3ccc05585c30b82193c8da81d30e261254527816080cb19c43608591121e010c2648dc305ee250c123846d00ca153c066421f802e0384013813904060eec5f58ca1250e26b2107cbe51c564a1c70d4203802e002439441398272005c004821e8273005c0048d0301c2009c1018e2b0271080e05b80e1004e209c00b8009043e083c831804304061ca41248125824a0e9c08e42498e5251c42c88249189e314460b86c103ae1db472542498b22245c1d38c2118461edc36086711d92309456b88670eba297c80d864e843f0504394420f802e0024107833901c2009c4138f59016e005c004821f073a265c335853316ba431210fc027002e0024a5782f11b36240a0f8c11d120502de0048027016e07c432c420f982a30bc619865f1871082e43388bc83e3038401388270416009c070882704ca4c0c1fa83f711a60a9c0f8893c84171a84285828b1b021bda0f8c6a300dd049660d8621184102ae3418526804f005c0048d03024a02ac004802718b632044818e9904e2070c1058bd8804f07c431d8125004e010c07080ab111e005c004820f0b22087c3608671120609c41248c5504b21b0c6298ad91eae1f1453280bd20722f8212cc337073a15ec576424980861da41dd8249266a082c5f842498ce21b04151421f8012005c0558125041e313c4818e9904e20eec5e6820b17d5083e63a8c4912063afc13883bb157a2f1a105c45b07dd07c609280ab03e2240c138832d038507c61ef802701c202ac41b8769111e082c2c881f1041e19c410f8c55196e091c56c8a650b82240c3e284ad04e2432c5f842478ce21b0448780431b860d8426489d7048e2a2438a846d1205091e2c88d9d0491087e33886c10b22243c14186c100863f1462982971205083e0f881250156005c65187ff002e0cb4054420b80123ed40f8c02701c202ac41b88dd002e00243aa86c90ffd049600b80091a06009c07080ab106e237400b8009024a07c4101cc5b05fe32020f8cfbf0c761da44479471040612a456b8add14be3ccc48196550b22525c360867103e2075a101d365095a525c0ebc5911b8619c46f041258156038441b890328760e741389529267e00d429e90ca804f005c0048d03004d02a63e28bea80c31f145f24027808602ac0708017004e330c62a82fd015218ec61f9437024a1c8c4a382590d7601842a64125987e18ec447818d181a240c10583bb17e1009e02180ab01c2223c00b802711821cfc3a482fd015204942d581d7151a32f46298c3d18161534a65818d00c21aec160412581520bf401387490e7e23040928043015603844478017040632f46298c3d29960dd40c68c0b12062a8c57042038e7e038416d851e81530bf41b987fe804f1ffc10180ab05fa02a407080270416083a054c20305fa049405580e1192202a4107820b048d083e0e18902841704b441b8e3109ea44ac86588d5125e0e62054c203024a0bf40548cbd01561ffc1968d3c8153) (ReplayFast.packedGroup 6 0x10c0048017158600240068017106e26bc18f8100802f003400b88ff2189005eaf6800d007203dc07f8017256218f486291e711a6233c004831f12d23a9409480e31262026200bc00d01ee39f401c83ad01421b3c2cb801f0c76003400480f7007204ec07f9447063e25a48c1819b002e3d9c06a84cd048a1ecc8378b6703ce26bc2c18da70915005e8c18141002e4f3c61d401783261d0c6118017179d064e613801717a503568c181410b2e511c06a8a730326506a0cdcf0314a60c1a050c00d01ee03fc004831f12d200e434b80751b92233c468863d218a3a9404c80130dc202820c9ca1701061472071c0090846038c801801281ef003409d80f7007207f200fc00d003e43120b0c1411bfd04ee00690c500120f1c18f870b001225a409d8da7107a599c49a413b801225a47664075801225a403a413380123724006401788ba005a06ac90f0d9e17aa01cc0430012003418f80f7007220dc4d780d5020300244b488372d2e14e4b5240d5801225a441b80d5246503de004896911c210cc6f98db081af0024211882e81ab002418f896916ce26bc2c18da72aaa064a01cc0392189034e0f3848c807300240068dc90072340c004800d063e01940a08a291bfe57b203ac5a7107e383c40c8e64807300343b9901d001a002407f902d063e01940a0801f145225a403a8b17196a308c6578bcf2a32302463280f701a6479c61d80d7129e040422e890d001a00242c880390e7e035475280328073233482d8a1300710356004800d01ae034c2c885c5095e1cfc3a88ea51c9a004c0f380d480eb002451495eb001a03fc004831f00ca007c4b480f700ea1a5c080c6db0b560b7a07fd145001101d6816807481ef0024006831f00ca050400f8969119e23447528e4d0066004c0f382c90b9e0284487859100ea2c5c6118caf179e54646048c6501a6038c2f8845d01ae17144a784af16c62d9c3d6824520b61d4406a40e38012108c24540d581a61644487800908ba035c2e280d5129e12cc2788b6302662d9c07b87ad0b36091425e8083080e0a4c39340d794c229a46978a13010600e61d082450071028600481e70d2e199c5b181691c1d01d60a0890f0b2201d43e78bff142a3064194877880eb1d0c06b4065878e06cc1684039843a05ea00fc00912d2219c4139232801b002403a800d158639ca006c0750012007c01b840908663ca44af87ef001a19ac0d28489073a00e401b8009003e257c79484090fde003433581a5020206a49de8433091235f44708f6f070a111c05088db00ca4d4424c864112aa181437c8e8c8143235c3bf942080cb00dc47088db06ca1e42006c0750012007c01b895f001a01941ce87bb006e002400f8d7d1e523e4c16c843312be255437c8ec080eb002400f80371e52257c6be83cd07f501960048d7d0b623ca201bc0a100ca248c004801f066a02841da806500ea2b0c2f780e31e8a00da071cbeb0f82328a050c01f00ea02840048ac30bde340a050c009003e01d456180a10b95019600f800900ea2b0c2f783351452019405083b50071033646e800912be45d203ace730012007c4af8075014203fc1f89147144e3abc68a91092d6102860048f4112be254c2b580a1019a590444392e903560c4c84081f320d10336004895f078e261c7a089530ad63dbc82a90ef148635440e383fb072a493424483eb101214cc6d340a180120f1c7a08a2904ba06c203accd100cb050400f800916b228a474e405f879e07a40738156803f4df48bc801f019a473200fc075239a019400480a10276058402f801f22f232fc6538c7d0e2e038c56c8e371aca354c3f08b891919038e4868043128621b40d98d64803f007c8bc405f82c204ec8e6806500be2b6471b87d50086340c62e91791aca354c67f8c5f2baa33c202fd179027601940b080a1239a007c6b28d530faa2e1200fc8dd001220b43ab801f01c6169c0cd88190d4624bc8a983192b7e4fb473b86f700bd066e00488dd105a038c00f87571bc6080c6d38435086e142c1159295111651d497482e50e81065e71387130e2a152c02b85c8803f20b446e8009003e2064350820e814301d48e6806500860024487813b032e329c6078c7d0d8218842c88671033632fc0df83c901423d5c65c81df21462fca0efcb230ed21c5c6a98943091e32320dfc6210b95066e0328197194e04ec63e8621181e473446e8009105a428c4818bf3048e05020cbd17902764734032819702c233d438b890f0d823bec3ea8769008631743de867118ce354c2494197a39a2374004882d048e05860a0813b00ca1ca209dd17900ea47340cb816111ba00246b288210eaa33fc0cd87e113a2126442192c90275065e0a091cd02c201d40048d6508ae066c48188432592182c2f941918322172203ac19717aa473400481df043e0a845f983bf00ca329c7a2807518f9065e0ef91cd00ca00240cb821f05424ef411083c12cfa08d411e81bf0dee2064762847b01f2199c2b18d51133247ea0dfc1df0012065c10f93bd2cfa379c8e68221047a08d406483c105420cdc03287d90086243c12481bf0d8209644a187d715b22f9453290f884b3214c3eb8bf0837f2f3463a81bf17d509260048433105a1d5c6f19295132e14cc335421f80ca065c3ec8259239a077c12480090096087c6b2405f9006222ca3a856b00be))) (q (q (ReplayFast.packedGroup 6 0x10c621943906560ffc0c68f3f016237b40b195d9019a11d4175855514060c3402a80590056168415e40f79c12232c1c6875f231221a2071c4530c2d003e34985a5001e199c0ba973c8147219c207870f162a0f94061800e80af008489680a31962086c00a80390b4a1a4c4b680e300ad028e896802124a204048e680a300721694021801501ee240c3e7860b20963064241810b0d76173426e81bd04b63a9472b944302f6235c0bb92d907e903de74e80a3a39a00e434985a5002a25b405180e38db6109c318813516aa01d424187331742160c18a40a38276240a012c80d0146001a010d251225a009465a80e318a2008465081e1293900860068c51196200e402b85a30c6204d463280211206371c316839f179e06cc611405780ae321a071d12d004a32c410d8c65120618b48a28bce80af396c6324025abd644b492880390202240c3e78129004a336c2d1800d0c16318c623904b0cea06cc3759521183100968e6800d0e0e04a4481860b0f9e0404896826d24a200e42db80570b4604d4623800718d2105468d802515962a5c50680fe80af04a43e78903020244b4928804318be2c0c62394470b2e1b3c20a805723d65c34618845319ae0f2c81d4057800e1dac943854919ad009600680431a362b146cb84c9082a2b2c506802515a2265451c8acd15421d0c07189dd140603dc174805709f207746b387f1025e217c42e8a1d06ba0c3414d91f082531f3c4818101225a494402180390252336c8e685a30c160c7c6318133209617ec1e98483021621442b384dd071a141c35b412992061f3c8e6800d0012182c01c831f12da04a409d85a3084e04d40968ac5123a1d2c1fe848b03ce4a1427e80131fba47bc14f884c825b003401c85a3026a31a43a1801518320ca458181290086365c54d8d2f136214148f9812d1596371c506917b08ba45146188bc51fce05843248619082e08a47094161801a1d0c4b6831f1ace1fc442882911fba47bc9848224825b00346978d97237204b209dd145288d04d65aa886722820dbc1c68575006604543014133901a3bb4003412d801a063c0218015063e25b4094891b123a19fc1fe8b031832133c25e850523e616643688943091621442f481ed24ea3dd46344129901a001c43392748203002473340298052004a07fc2bb0452104495188c9019208143bd40f7801a280c53a84bd05d21a040ea81850c5e165c367865081c7010c264861f0bd21154820402783da009a06ac3170025033600681da807300e48e64015878e005201cc039073a09c40a080cd181231941da80150f8632b2066c03904e205041ce9243076a431400ac015009609742798214819721bc4b1831f2d5a22d42ae8950807300e439440bd801a1a141a7834d14ce02f2051c867035d02564b681ef1e1a4f841138d40807705bc7ba82648073431480e8039012a00ec31280a3014204d2051c49700750286433836f071a156a04ccdff00810256004800d008600e4928803b0c16189424b8c6d18ca4ebc00387430fa22f8c0d9810b1832093c194890100e900ee928803b120501d636d85ab0c0500ee1548141003e0ed201cd02d24a2512c9e980378f9e2f12013c42109150086004800d18a232cc0038d1a803f25b418f83c701a6085200ac31f1d15003600a8009808600340138008802f148460d400d802e44b2004c133002e007c0068009004210cc1a180a280430024006801f15660024010801f1a06003401c89eb11c201d400b803717da2fac5fb8bf117ba2f945ef86c10e8616447254037806e0ea43e880cc807300244b4803a806f1f44611401f802e00dc00f800912d2237441b8095013217bc06580a101c600e2050c0a117d502666818037003e002446e8837002e026418483431b4e10d429e878b27061e3a04cc099002e447200fc0370012372400f40cd9bfe32d200fc037002e007c051c8ff0f71007e00b907f003e336c04c401f802e007c051862129e231da051c03709d2005c83f80998042058200fcca1002e007a010c00d00420cdc00483c1013200244b4812d24ae100c4cb85410cd50266004843312d2422c4114021801a0084004896911ba20dc04a801701320cd401c4099801a008406a800912d2237441b8095002e02642f780cb01c5026600b800d0042026406a800912d2237441b809501461d54066911d076a589cb2540a381aa00244b488dd106e025403a801701c60c241a1803d1b4e14f405185b51ab5035600b91168133002400689690042237441b8095002e13a401c80d5001a0084274800912d2237441b8095002e0264071d3a52c4e035e5ef87c5187903560068021002e2fac04c80a18f8a328a04cc83711ba00244b484d2812b3f340044021801200344b480170042028404c84231bce0cfc0e18af51f760254a9b848b063a0acc10c8fc7160a4e9c72687b88143008400680170012209c04c84231bce0cfc0e181ff101e54740b382ad119e067c8ef8b5d256e09a458240398a9a2fea010c009001a25a401c80990846379c19f81c301ae0f240108fbb073654dc2458211063a0aca04cc009001a25a400b80991b9a1ee204cc0170a9a42ca01cc009001a005c6e4800b104e00e42118de7067e070c0ff880f2a3a059c467819f23be2d7495b8b01039100e600b854d17f630d461983b523ed007e3e88bea802f) (ReplayFast.packedGroup 6 0x62e2f2870702d217c40018ad7120640b41358fbf03160a6c206402b832600ac13682268537000c56b8a1706563efc0c58c2503fa0a8414f85ec84a7020c3e28bdd17ca24548d28bba8317000c56b8a330106366460b80cd053501369368177009e01440c5896d0b561b6c08f82531a82240c305902d2b4a4ebc89281ef0656000c2058737142e2b5c3378699118a092418e80c9029e03d42a8804d108e29f4457425380a2091e8a28a788317047c02780510b561b6c01082c9120505a641287572d06011208fc051009e05a408f80d882d31a4c2d28131023e269a098c8e3000a0bbc089c8e31e11036648187c729e6186c3b340a3863e1cbc4b693090602009c4234021904a0082028c04300a101de3f3866280a3044c0988c07189e24940988c6302d2013c03b80d9022606ac22b805101463a72028c1130262313c6558b1302ea301c03b8797009e1da461c80511d3a000c1628a3315ae283448181b101c6182c82586bb224a30820b4c7db17d504c639481131dae05ac02780771bd2238c06c811303561d5474e8e4d0cae16140b4813110a217ec40689092dd105a633a86c103561d540b480a388ae238c6f487551c9a028c28c816f903a1f320b4d4a70d723cf44288e0881b31ca474e85a5009e01dc47181690a9a05bc06c41698e5201dc74e804f1bd21d544718e690d3e16947268ea50b9a004c0b4866682d7094c0b341138e52044c2a6804f00ee05ac481416f8eaa196c3e6416b99b6412ca2185a325520bfa089c729009e01dc3aa88e31bd239a448184570c16336c825864b07a607a4074824f02a100a601d9501100a200c20f870f055a1444210802880ef01dc39440a391c62094022888d098a028a03bc077296e240c31491af210901de74e926d02ee4f04027818b03560c1c17d80d9062a52dc26284c30146168c03b880d108e05bc36088f315ae091a03bc4c509860b4c47182ef2d2e0c6c037816b00ee044a051c2d30b46238c3ab8825014639a417792b702d648d4348431585fe044a183c04f12060bf62d1860b2096340445c849905fd062e936818b02ef05dc175c7c302cd062e74e804f05d60bf418384c509864c240c5805a82df05bc34f85fc8317238c319818b0613211c73482ef1705062e31983d303d2229c0c54307809e016c17fc5a311c618cc1978b652dc10bf6b1f82fb920652dc3148c6f18ce0bc60418c1885d7013c17582f11d390bde19f83c711c62764177888d02fe565c06f924d018e1e2c0b584c51cd10bc619f83c711c6168c57a84cb2136573c717888d1fea211c21095351f760fda175d63f11c60cac20589030c16336c8258957022222e43378f1901920922174c89f0e69047e31885a30d261b6c08f830a835b4a8c0f784e1261201bc05d916f03590b9e0f784e107925c6a031c9531102018a0dfc25b10fa0ab48ee40838006285c345879f010506ee7ba916c832f28e42ea81bb037d00360068196805b003401642e5801a37ea10bc00d042d040e006810285c700344804009801200342de4299801a0a6216fc00911850b6e006878885b3002435a42d180121aca167c00d09a10b0600487a2818b002406240478012011a15ec0090b650aee0048346856700341a4416d801a05b2151c0091e290a860068462853f00348f9429b801a1a1a14bc009257d0a4e0068e1285230024427428d801a0bda145c0091de90a0e006856084cb00248c742618012531212cc0091175018e0048062849300343a94247801a3a0211ec0092ab908ae00696a08453002495e42278012503a112c0092671088600493ac843f00349a2421b8012445210cc00d088108560068efa842300247bf4205801a1c32101c00d135506de00681b683ff00248e741fd801a37b20f9c00d22f50786006848e83bf003446641dd801a26c20edc00d20ad0756006851a839300346b441c38012212a0e0c00d128506fe0068650836300344a341af801225ba0d5c00912e506960048c2a8337002462c4193801230420c7c00912ed06360048bd6830b002463f417b801233120bbc009197505d60048ca882e300246644167801231b20b1c009191d05860048444827b0024221412f80122132096c00919650406006891a81ef003448e40d5801a2482053c00917e9015e0048c4280ab25b453184e12611013e00790c4804325b495b88ad115e160406a400fa25a00848e6800f007221bc2c9817f1206182c66d919520960b8406f8ea5009e50144da4021a39a19a4007cd612bda0084896800f1962086c63289030c16186c3168c87179e0c8c03a400fa39a0024896805700420404007897300a9028e39888ac80ab00e42d28e9d1206182c825810b0906137c2e6887302e1003e01c85a524a21a4c02a8393250a03dc007875d014601647ba813d12f5003e01c80071206182c05386db084e003a053c00d19ae511c194812301fe105468d8d7f0eea2b2c56280a71c6a04a66cb800d08a6010c71d8d691bda07042f385be81ff549462340f78b4a1a4c1c9928501ee382431888cf04c1015638380390b4a494402194a700aa4a1c4338fbf00b203fc35d86e10dba5c345bb801281ff1d744d240598c6204d202ac00d0086001c48e8903158a2b446cb89950f9e30c462394db18d228742b68f3f270a37b442f812f0a59003e5aa800e805700240068c59164e)) (q (ReplayFast.packedGroup 6 0x1d5494288e30c6e49040f588471aea01bc18882d5100205fc3968112800b013c010805500a200a44d3882111c61d5431b8005111a437433695971226037c0f2934a8053013c028802100aa00a40418055134d02ee7d48b4109ae30d2041c1e712da37a447187550c6e020c051845714c61a3473440a38116238c6a080a323c21a3a051c63711c61d546ba80a3039a02ea05cd1f91861020e00f8082815f1b3c0de408391c61d544108d5b11b611848824029809e008402a80510052269c94287550f56020c2b38642810718dc0f7896d031259a40514055809e01440108055010602bc53c86e7011626cc3aa863503ca043c2e7855b0c0e23445a283511a8208240a788bd01e606a41748736815f013c4d98755250a004c3a797272e7a2cf475297351a820f54057902d0a5d02be8ca8635049e054c30180db108e1c92041c75511c6168c3188b5501061b9c30181c5022a028c10688da8147238c3aa90dd03722292041c8e313665cf495789b32e7a4a143188b550b46238c3aa80b9017e106489386030e3e200202ac04f00a200a40108055015e020c051817118263204637862517b2367c62287db09362fda051c04f015e015405140b18fb6029a057c05512da26cc3aa928500261d3cb93973d232a2cf43d68e71062e3a942808583059a35044238261220a3b2c1ec88d30c6a093c0cc405592da26cc3aa8de90b46015494280130e9e1eb418b8ea50a0200141ec826080ab18c44b6875503ce1b9c39b92a32cd206e2011c595038100860148051009e008c010817724da0fe49e083051206511c06c8525082a238c31b87c318be015405880ef02610156471866f0d4a1aa447a8e690eae59b2026cf95030900869e0926d00420344886802180a20084633804d012e2f42026c04f00aa5514481402180460084014805105d602bc53c804f11c618c4026850d0f8602c65818c1908a610542c68a510cde1e7c6c2404d8c62238c02686a50d5239a40ec8a40815f013c1af80551f66164448186251606311c07e8c1880ab18d447185a302620bfc35286a909860c22013c7c51775008e9e0802100a2013c011802709360362013c02307f2008c0108051009e009ca238dfe804f25b431b82e700aa07bc2708d41261206b4a9b883b063a1c040094023804200a40288023004e028e0c580838dce079c4b68635021e43f439b81cf0b06067c16840278dce079c4b6863105ea1cdc2bb95da80470084028804f004629e44b681ef145a0c5c1f1402380a225b402780830162179497c86311322238c4b68e5d00461f8c00982d309c60c5c0a28487004e441c4a683d88107179497c86311322238c4b680550162008c3f182d31faa0fd2010d3c102ee49b4b1f8083004200a4028804f0ed237fc001860b15ae028c05794f301fe1f0c2278a4b18bd02be04686e704ce046447d40a3800628cc7df80af1636314c61282c5141a038a041d3c124da0084028804f2c7e028c0bb8dff205a020c24b40a382ee37fc30580a302760362051c40b0656079c4b686e70e6e19bc12480c901450086010817681634a8c18e86a9108e223445b901f0e3e138c47b4021a4da4f04010866f0052014402780b12c7e0cac6ff8b2f162253cc24b8ac5043a1f0c47186a918be35d42cb873f03b902c6010866f0052014402780b128222b14481860b2c7e2c4410e8193023e06e647186a91ae9064e1958a1f1b2e1cfc3ab8a4103ba17fc0ec864d1f7e387a058c66f009e58fc1958dff0816092430580c9014640b4aa2913b015f1f0c17840a392da238c2d186a92546177c423831d116e407c38f8e1d1ab100860148051004249b49e081772c7e37fc00194f3092e2b5c05180ff01621f0c05740a3a88e25b440a85810c86174a010d26d278205dc0108051014658fc6ff811fa05a020eaa287c30f8a020c17c40a3a94e00a4028804f11c6449c064804d23063efc1ad82491412284c6cb8a1f03aa191c3228e1f03be30f457d8c2f03723052026c5a3126e24ea010d26d278205dc028896d009e0134b1f8dff0006182c8168ad703de1cdc35d8021038259b43128d38809b25b402788e30b4618c489385d91cba032470e8013062e0134b1f8003143a2b5c40688af10a2070476586bb220e181a026c6310b46238c00289930622044a01dc25b2dc500ae93d8902805300ac0288029009e269c1fc88e31bd216943498637000a177486e811301d208ca015c0510052013c3aa802b0b561b6c01d89030c1640b403a86931742199a01dc5ab09ca1d3a015c5ab0c6a43ec127807480534f04936811f07f2047c113811f005206147ca8166805316ac02886db005600a408f8fb30f86240c6238c69205a10543a489151d8e306456b8329042d00ae028804f005600ec08f83f88077209411f803b0eae1b6c2d5866704861a644628513083e0a9c16992b7230e4792014c04f00a200ac01480a3009a0362014c757104a00ec0149501256e1bdc1c98695041e2312026c02b023e0144026818ba05a37fa026c6db12da07bc87e86350e6e160c4629309237900ae9e0811f0056125c6ff402b823e00ac6008f9517fd00ae4478051023e013401594a70b561b6c2f287070316064c0018ad7120617fc81689150535062e4478051023e013401594a70b561b6c027818b0326094c113cc671f2a31e20c9d5a50949) (ReplayFast.packedGroup 6 0x1458e825d2a6633fc38584f3219e5c8c24c8d3100260a8c10d86c480630014018890280cf044c2ec847d04ae08c4a8584c5038500ae0028077001a00ac1ce814100ce0ed408480db06d1019e179800c805701d40158075012e03449ae800d001e1d5403b80670faa2f144788c5d0c62238c2d18b5500fa50bc6184075812e49bc03a809701a24d74002800d00ee003c07291790c6a010c4c680e901de551c68487d501e62b146cb80fd07da037c42885af2c22370410a40fd8c6a117c2e7855b11a22d12079c67b0d9a3c041fe8c692a3a06fc2ad40ef8d1606f442886bb134503a660c838f1835039603b8635001a003c00284270b46264c0e89179061e0f4c12d932a80eb01dc31a800d001e00142d5830b00ea137426f961103a245e406fc3d306260a1a04bc00501be2f5404b8c6a81bf00140688cc722f201dc31a80051852303c006800f07a6117c06f80e11205037e31a81ef0b46264c03e81d12776310206dcd5305950346006800f1aa6020a03bc005008a034403b81d281b31e54080867b18e901de06880770426036405f8e9c81b301dc199800c81a303440a08e9d001a03440a0800f00ee001448180d38c16340c2d182e1110a45e2068c00d00ee084c19980d1076a097475387e109e6235c9b3852b12b10346006807706663a7205ec5c7160d01de04080bd000a02fc03b8cf8817f0edc00286d517a901de05e8141001a0ed412e8005073a01dc0d7937d00864734962870b057e1d54a998cff09ce5c8c42884f32312126480286fd101a0fec2fd8664817b01dc74e40a38b56238c2878513103901de03b8083800a45e203bc005001a01dc0a08d53239901de03b8081800a49c203bc05b001a003c6a98755000a4df4481860b1a06042c47185a309ba01dc3ea8c1900fa36aca21407d8652000c22e81f280ef224c653404582f61f540b340398b561b6c48a4031991a186c63540219476329a00fc167000a00563ea817a801b3594002c0050446005400680050282007c018958d000a05040068015003e25b41ce802103de00e49f0863709c235040ab815501d24a14009806f0b020c748d8873d226e12d200ac00504e200340028141002a0ed4603880b000a00340a08015076a0424021839d0a9a2fec5b48b79268621c4131959709b62b1c928400d800a003419a82a9008a01f40064045800a09c4002800d066a0ed40028141073a258c0058047063e41a4246821b03460984022907d12a9011618f896313e23c8c15a95230df90036936800d000a0edc1da82a9228a2f4400283b7076a0aa48a28076801b49b400283b7014643143b48005076a0edc00682710282011406893c1076a0edc2348383017e3424a5b817719b6010c05e868501062c6c6448c67267632dc04081e109d63b6c36587df043d020e0698ad70105034e3428d9d1b8e1bd41aa8ea325ed0346002814104e20ed486280d3104a1d5c18f833f01a22a0a069d0c5104a1d5c0028141001a09c41db83b5008a0c7c0b48a8311a6034674192b6808b11a41c182f7008a4f0405fc04302ee336ca5b963f000629b45448ad71fd2020c6448c67267632dc76d828d10ba15944e287eb09da2cac0c8871881071f0c62f964718d1011617b88e3063e1d5c4128045111a1e3417784c52b2e037c11c817f1cd2345415884d5256e201c041400da4da00141ce800d2422050404a83b7014701dc5e8400d801a49b2045c25511210036002800d076e2f4400283b700ed020e41292b7116101de3e18bc4801b49b40028043028209c457a81110106022c09180a3073a0ed405f94b702ee340c002827108d2010c4478675001a32f461e826518f209644e086c11e7a0cac2c882db158a065c2ac8076801b19d4b1e800315ae1f0c6378d991be2000c56b8a89216e06dc00640bf868216bc08885cd0c1225c418f90d52982439c46984d90cca004c3bb89e31309028e3fc8039011600141db8bd120965162045c00504e20504021839d022244a457a88571e3e159c86a88d301ca04ac04185cd0b52004c16c831f043629ba041c271028234540a483b517f50016021800480f321bc3aa8961083500a607f8cd70172000c50b824c800b020c74e805b00f200a40028335017e028c027800510de2b1c127919511c6168c31982e10116221472b975301be526a05fc67722521ca203cc0791d3902a633a8c7480f3016c03c8029000a0cd488680a880f301e40b5817480f300a4002833500f202a66518c5321ae527203cc029000a0cd403c80a3924a07c203cc04f04da028c091800500520cd4005888f0b6e238c2d1863305fe13142618309030603a434689790cde067c0548749017e01e416983f480f3529c03c822b04920a4c50b8a332c7e1f0caf88c47183226ec84a8451140a0b0c18640bf864e0fd47b840a9aaa2527462a40a3809e240c17e8d028107014c002405580c20154054406198f23d1465140559e8a0182014c00500fa00a2028d10d01a100a600289f11d3900160218055000a0fe2010c01f12da07bc1e493e10042023408680d309122ce418e81a716d20582010c755250a004c3d68ac70b02098c26d88ad2b2e211c06d8b38800b0154027802100a200a400280a307aa1efc6a0808281470014014804f004237a447180550eaa014422b8e690d5204c43df40838106079405140839bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x3dd441580ed0d3e1784676975109322eb43d74019800202bc47388670eba200c402870f23124d4400c87af010a096c1ed8bac803b44b405f800d003a125c04c40a390ce1ed200ec00110ce239c2d280cd014620a47ba882b0f4203b434f8e75029a17844b692a503da5d4400e95370561028e00088e70eba028c402870f1fb24d449f580ed054a0212066c00110ce1d7401f8762817f003405f912c818b0cc422e82a10406086205fc0010b56219c3ae8ea5071a45048ca85cd0aea4d4408a86ff018e090c06281ba815f00042d588670eba239c82991951659028e2d2875d00da1a6c1b6409780021d541a24081851619ec818407380e61e54627407d8bee000203dcbd9179a2efc7238bc8801b00346b2407780020f3c910817f11ca0cdc22d88da80c30af40b3400d80c2269c00690c500f6258403086e524d201dc481407b80b6018600090c5001a01844b080510a523fcc1fc406180c6431474e800111ca00343f782df005601843e18d031e6901de00088e50c1640b42d18d591cc6211c3bb404f80020f1419b88e5032a06d40758235052e0e540bf85e10986565a01cd2c3000100ae9aa8000801b05dc6b293c1111e003403390c5008600ac7df8039187a314c61284050662013c63c867b0d9a0b6ca738ac5143e040c3f481da809f000463389030c5a2f4429493528073019c0158fbf001a43140218039009e58fc202807701022b1451886cd1e4e175c5838c1b18f6508c92a868106622b5c14c92ee80ef00040278405111e010c3ee8e2b0f8a2f745f283310d9a056c562404f800230bc60b8c49066216443e292ef17c238ac62a40398002019c0158fbf218a239401c963f009e240c040860b158a3c9c2eb880d0cde22343ad88fc809f000471580508073019c286402b80024314015803918f247dc6ff8c890c4e4d545e8403980021f94028402b801a019c862804300fa01dc286802b12061f1401c951717ca19eca734039800208ec8958a87205900ae00090c500ee30cc06b823b22562a1c0278dfe801b4f04015800d044d00ae00683f900ce00e47df807b001a010c2f2807d0f860204518890300562b5cad293af2cda30646238c5d29ce0cc42dc402b85063acc0fe93df10c63e1c01540819b2e34bc1418eb327be1e7cad0824d184d01f654a8000807300341fc807b001a00e453c407b801a1bec033807b0f86536c03e400d80021694040869329b200344d34081800243140408cbd195618ac3e28bd90a522fda040c06700f601dc7df807d8002019c03d87c3188e30c46318a95080a59b4238407b808630f462994cb19461014384820523a501de00090c50fca4432034c00100d601a40f684310b3d01d600083c12442239422d805f108e11343c584c10529019e6b280638002431425d8050801b18c436d800d0d260472027c627178100c600083cf0c662222015c0cd04bd00a64068007256e22ca010c96d00022a041e085a30c62398c4738093243a01b45b9846f0aa600ca006c0010c62168c47385e50d2600343f1400f800208dc11792a3030d003636d8267273a199a002c00101d62ad434f869b0721000e1a5800181020014022800f0552000c1fc8003012e003c154804f001a001401080010faa45e46378c5d110a23c45e2949d01fa034a000c021000601dc04b800f0552013c3b48043001a1e5c3ea8c5d18322c0c194845300010086057800380ee025c20a800d001e0aa40278755000a238c001802122f21f5422b92a918321e44194821d1c8619bc14940038006003c154804f11c6003403b8755000a240c8bc944719b600a440b824500ea2e44b91887f25450086001800f055200c2001c00f0552013c471800d0b46000c0338021005601ec9ae402b8006019c03d85a3001e0aa402788e3001a0014663802180c61f3438284c3103a225c721400380f6168c006800f0552013c03b8097008600149be802122f21f544428c19186217d4001844907ae012c50b8eb70649008600782a9001a0014015802080f7168c00782a9009e003403b80970ed2010c3cb800500f6019c8bc826d00fa1f5460c8b030652114c52882c50c2607ec50682731462038a03ec94100ee025c20a800f0552013c3b48043001a1e5c0028b23258230a416283290c1a29445068e35040209bc3f98389120628c4093812880cf003c154804f001a0014033917880f701dc00782a91206182c03d87d5183201f4618407b800a30a403e8c4080ef01dc051800f00f501de00782a9009e238c00680a30eaa00148bc88172a6633fc2b493cd12063a74b7b8077288d02be04b800501c25272051c00f0552034204bc005001e266a031c5a300c61b943f64063801e00140c780628003000430691a5141a38d406780e30fe6240c0948a308107136cacb4077a54601d60bf811280cf115c47180a3047a05ba007c00f00ee2d64006402b800a31ac481861b0c5a45e46468bd5003f2634284400f803e020400781410056001403b800d076a02fc0f780752399003e041800f0056269a007c00524e200149be800d0056003c03b81ef00ea00c404b80af07f20034007807707a607bc002863708ae2644033962f2545019e22b80db11c618dc3aa806681b7238c2bc8113254620c444140af80861f5460c8c5f015e30c204bc00d001e01dc1fc84570d26205c08940758eaa) (ReplayFast.packedGroup 6 0x1232061c01d225a000419b8ea6816f000419b801d001a0e7484580651bd21132032c01d00fa44b201cc01d001a0e74031808d0e9e00e2031c001066e252a01cc01d225a00a618f8064803b0004006839d00c6036ca9493371f7e03bc07f801d0052030c4728e2b04762a947188ad5068a35d4b2a8a8706ee00e46b9880d093a06741fe8229064e015c2fe80b70d9e4bbc64440c3801a1b7c9c0402980024cdca94852921890076000800d01fe4cdca94839d01f618d401488e504762a947188345150e0ddc6ba880d07fa08a40f5801d00ad00a600680fb2a524cdc07f80292702005eae383a7002d00a6000863511ce026c13a852901d62ad4476935108321264300831b12521aec37387210e3e00a406140fb81fa03ea07fc19b074e069207ec001001a03cc09293372a520e744728e2b04762a941d78ad5068a2a1c6ba83770b5e12b4a4b819d045217f40eb947081f7003421283a7058d03ce000800d266e54a4294883281df0d8c62d40db81b60142074d2f10c2205cc072c3bb17c9036e031800d01ca036c3e181f481cb00341ce90c501c72a7400040e1979e0ef462840db97a20ef462940a783360eec05340d3844a249a052c0a50001030e1fe805681631b74061408797a20eac6124073ab92000202bc0432e19013660d83ab178d01165f583a91841007e61083ab1799006625d90c4802b021c000400d8032059c00a8019008a058c00f87ef0b2e00340398043067a09140268a770422286c52a86690575013600080d302cd011600c8167002a003400c801f00e6059c058800110de46549a888e50b264aba00fc019008a00640b8800d00e6059c00f804d01b6069407080cb000200640cd8057001a038c0b1861b0de603ec0c685290161038e0008de911ca168c4d99193106a14645d8935081c3059c06780b081bf3e7495740db800200640b3800d01a702ac058404d803201cc0b38171009a0004006801f012e23946f485a500de03b434f85e10986034c08d833a80e70b0400cc019001a01cc06d800100e6006406f800c80e7003403980e10cd21ca2070c00d00e619a400080730fde0064472800d12062abc16f8cda80e701cc00c800d0197032c481408181020402065c001075e1d5430584970b5e20d4325409f800223940d592ed103501ce0398019001a45e432a800080e7000404f80cb0032239400680971bd201bc07680e300e62b146cb8903155e14a4463911d1f7e292c97c936f05be0382039c00111ca01cc07b92a307fa0cec0bf8ec50bc2241c1bf40e38002003400c8de9012e01bc472880d21ba223411a935102fe4abc48180e18002182c7318cda813f000400c800d013e037e48191790a522aba04fc0010b4a003400c88e5012e37a403780ed0d3e027a069c2ed0bf9032e06980cb0032003406dc0010eaa239448191790c1640b424b810b04760d4206bc001079e18dc44440d38002032c00c800d089645e2065c019001a033c6a080d30196211a069c001001a006406b83af01b613f404680d307f1036e39480d7801a00646f4809700de033c6a080cb8196240a069c001019e1d542d788350f3103460e68dbe80eb00041e08337019e35043aa80751cda393431c40cf80021d545c08087047612449d4884681970004305805f155d007e04b8179175a082a00cd1cd225a006400685930196240c394902d092e16bc00f40cb8002003400c859310de239c22b89030c1601248ca92891f92511c9e68cf2818b2d6406540af800200fc10340198032473202ccdbf0001006600c8007001a010c02c80af019e28cc56b8903225a40fc81980c5205a4ebc24b8d03203a3c9c09181b300b61c1c3128ac51f7e31bc60c8a1f08e611d417281c902be36ca067c0071b8e031407b40af8002016400c8007001a010c47380af225a40fc81984571e4e240c565860b19b6511c71a8e6301d60f4404d800f26de4f64193831b1f7e335c1c3824508f102be000801911ce0164003800d0b4624fc81f912d20663c9c4818ac50c16365c0248b55015d031681f8405206502e600085a519b6511c34994d8815f182c68c904b0c52120c0d98c6f0d76075202cc05908ce0164123872880e3188c3e7956680b716ac3058d03205a1b6c2414059a25a01c4000831f001a0f3402d88e70132012c02c94030826240c20c904a8133000422b83cd11da2ad4319914501d614f42418241248a5cdc35b405b80b601c6481800119b61164a23405b8002239c481912d063e001402580592096104c349912680b300045af896d00b500668e6805907f2016404c8019225a0004005888f0fba0034943804108ae3efc0578ac51206182c07f9447017201c491e40af801a1e5c6cb8d2f1496031461a4059a25a01640068867071a16bc3948ff9026901660068099225a00042d188e70016219c3ae80591c9a45641c6919503565ab49a8808504fe09e41be4099a39a003405780cf092e026489640c5818a3072067c00d019a44b2057c00d015e44b405fc0011eea219c3ae8ea51c9a0e348ca8381002616bc97f8dc4815f0034057912c815319ec05440af90ce1d7418f8e4d24ea0a04bba4019a39a0064896401d8d76229200cc01d001a00641fc800110ce1d742d58e41232a3a941c6857526a2173408a86ff0c06073c0638667028e1cac0d040198002219c47385a50032)) (q (ReplayFast.packedGroup 6 0x7c0f791cd00022e047a482910a7e1192010c0010022002400f8005001a174401080f127f5008e823808680430004473842e803f0004002800d073a06bc004801d0eaa2e047a48015052214fc03787a10632121a00ec005239900460008009000a02ac8e640099aca0016000800d073a007401080052a524cdc7df80ef01fe002400f80970af62e047a4823b26a220344238499150e0ddc0f58ac707fa08a402b86bb0021007e0068005004220ca00dc6bb10a2120c1c685ae801300040068021000a03fc0778fbf2a5200740d5800908d603cc41981d517022b5c4068dc702d90026000800d2a5203fc99b839d01e600242bd8b811e9208ec91088d926a2203424c8a8706ee016430483fd0d76015a004c00d073a00244288867000e006a004c001232a0e349a880dd001208847ee93c506ee233c8074009801222d4456831b017e04ba004c4850b0900160008021003a00341ce8005001242243be801f08b207bc01188e5244200bc94280290b0620e44f193652a0e13040e680dd167100be4b680290b0620e44564029a43a0002011c0092259007e0008009004200348448d41003a0e743be8005003e18e402f912d11ca025c910884700de4d9474384c101ba05940ab898108fd007e000800d073a44b404b92211bd21e84037816503d2229c44640098002001400e831f001225b48a28abf116a22dc9428073007e15040f3863d21050026000801d019e00341ce8039063e001401080430582002456093fb003e012c31f9403051e008c026868500520acc7ae880d014500a60068ac115962b1471b8d9702721f3c03d83ab1831008e00080cf08ae03340248007004621442fd80290d362d3a014c00111ce0174037836b0d3e1772011c00108ae00fc18f88b111d242a47e440098042001400e80cf05820c7c011803b2bda0024428928514de0ff430e8ac51b2e0ecc81f401b808601c471f4009803a033c011800d073a0084002863900760b0400395ed00720c7c021806100d6006cb6585350a8200a40f180650ebe00240a880f522de07344c18a6f04f60ff406c970d1596346481f8e5308ba38dc0178c1c80530004030801d019e008c006839d0042001431c803b2bda006c2a085352d960c7c7ee806b0072018c3af8121001205440a9848100520dda031c00100c200740678023001a0e7401080050c7200ec16080072bda006c2a08535063e3f7466d803900864d4406e806301ea45bc060898301f203645658ac51a3240fc71b8d97012236ec60e4063800205440a98481278a0ddc467802984fa1eb200dc061063e007445885370a7215bc014916d001a0e7401c8021000a008c31c803b00da0adc03580cf0582001c66d806303c601943af800902a245bc6a8898304f602a406c8acf22023462004c2c1000e336c02180c900d2036400d8009158a260c7298d97036101a616086f7095613340348071056501a666d804315962b1471b8d97207e194c1ab824b1b75019600080dd020e0542031d1ef00250186000801d019e00341ce803b00721e8403081ff025e0e44a018143114d018600087a1063e22c42c2808f057238840f495b300dd00ee000831f014600ec7ba402380020084002801d019e0b04006839d00720c7c01f80cd004622c44289285000209d403095ed0002001c03284bf2aca19bc34d80630565019600080eb26a2041c9b980c707fa1bfc07b80639c7a02ea030c0010f4229ba011c00104ea03ac0118391007707a43fa4023800214e429b9564800b00040068005003a0e7401188e52442037a011d12d000b000400e800d073a033c18f8005004625b40258abf00760a3c45a88b70066219c94281ff030225f2011c001001a00840028023003a033c9fd839d007216bc18f804b026636a401d828f00c219040268065002601a41a98b0900c501a62d7811505564052032c04309be3934300873f0b9a1f3c17196731861018e320904b0b5e29141a985cd09ba15d400481cb20190186000806300c20d9c74681c51c41018e00085af00c2235c9a883671c9a13740098609038e3882030c001007e239c2d7831f00ba01843d388da80c3000401488e70b5e465445880850a724f0c2f0402990e215fc4584023834a0eac0c64005803a033c0109145000a57b4000800d073a00e402c80cf063e00a42d780430046235c9a88ea509ba465400991410c12214453786bb0de20ff40e08ad915ae29946e3861d00c204b202cc10f049e58449428fc8804700341ce8039019e008c16040398002095c21640238002033c18f8133005200341ce8023250a004c1b7825b04a208dc15b91ee804716bc021803909ba465430488510d761bc42fd802318e900e600080dd018e056437f8a6f01b20ff45658ac514ca287c09f8db30a3900a6000808d10e2137c7268485154e2cf48ca8e4111d6235c458961101ba031c37681ff02f90016067809900090086000801d001a0e7419b802100fa271c0328e6d0002488419b8871158e020c1ca402180020cdc00e800d073a00e44b68a81004202dc06188e50eaa025c034806f108e278c456950701a24a12010c001066e0254010802900c6023443884df0dc61d3c77385af00b202d408b921d119e100201cc001003a00e4006839d016e030c03a8ec5000248844728dbf01821274251928326ca2b1c0e28899113a) (ReplayFast.packedGroup 5 0xc19c841d000a1f2c8bc8001000a0f3c001803506721074472837b0d12037426087cb10724d940284005a39a44b41608001000610741e789c9000a53fc684833900e2346486280090b22003415995ed03ee2b12006c0010b22000c20e83390082028c0fb880d158a49f2004c0010006107418f8a6f29fe0f3c4e48005218a4a1458e80391a3201c46818d09004a04045658ac5159e299471b8f33017a57b4004800d261631947a88652801b1f3c60c95d5005a317a004c0010dee0ce48ca805901ba21d2002c001063e107469089632925000e000800d073a002400189c7266e0014472823b225613d411281a7027a0b5c0458011000244ac27a81a72452088411d88e501a500461578000800b0034004800301c21f3c0fa4003802245e40018001001a00240088015000a004ca94802b01d24bc400e80a70fde010c02880ad00f221bc0408ac71596133471b8da102ba155a00ac00d00120044a94804f002500460048015001a12c400080150022004a00ac001002614a4006839d04762a944728009000a1fbc0718e3101fe35d456a880d275212b41fe80150cf603545658a65002e42d200ac009277e0032009d12d0026003400488328027473400290c5026e0002004c001000a00341ce8009002a42240498013003225945ac922104d20c0c4a9401980260014004800d002a42241ce91790002024c4b182dd003201fc53b8268803300044728093066e422c22688471bd2131401e8792802b00240068015004200643ea801e803300240028a7700a1005600491790012001414e8013002a01d402840158002004c00480050fde00341ce888901ae00c430580772b0e011401083e707522f9c2cb86bd0faa2fcc0058a7717e20b3c5f74013a25a0026000800d0012004c01480150045004e0008019000a004c014800d073a08ec5528001047623946b28ad50f1a0d446b982910a7e1c143d0806f2e4e0c645374029a39a00660008005018a0062009c0010012003400985d10a52008e25d80228027001486280af23990026000800d073a0cdc6df80090052004c472925a805300043f280138002001419b8ea700120ee466840098002001419b8ea71aca000419b8eaf1d061ea40094005800a00248bc401d81ca3122008c0ab1ac900260008009001a0e7402180111f7e03bc07f8029005e0074472823b0af61d545c08f4906a2236440693ed158e2e44428825b050638fc56b866f1b8e05b404080b10cc900be004801101e500a60068009002200144ea828519dd00865f183a91831007e61483a917e500260029179000a00240088021003e40b404480158eaa005200fc0050012))) (q (q (ReplayFast.packedGroup 4 0x2024c049000101367158000808b2d7c000404381660002020c33b000100fe4098000807b398c000403b9cf6000201cc3af000100d65578000806344ac000402f8b120002016d3ff000100ae03f80008053488c0004025a46e0002011cfc1000100867108000803f0f04000401d81da000200dc3390001006620e8000802f08ec000401587860002009c8e50001003600380530026336c003800b0006011c002800c80270004003800b0006011c002833903f2004a003c00100060ce40038011000a014400d8015002e54a41d7801907f1006e000800700060ce400880510eaa025c4728005013e211c41c80e7006a4ffc1ce87870e520bfc74e401980020ce447292ae802f000400a8755068a0ce40758de924460dfa00ac0010eaa0ce41e2890b166620e480c8912802300041e88b4c80132f943e28c78800f44b41608011002a57b400080030672026c0029033218a002480e88330cf6240c00080030672026c021860b092e18940508c19000e114c916801b1c7d0056af68009000a00544198d19013a407200ac001000a000c19c80a519b620cc6ff40118022002400080030672026c0028833218a240c02d84968023001400480110027340c0064011800200140018339014a02e4006c8331205002600083d1000640ec86240058002) (ReplayFast.packedGroup 3 0x348628039000a012c0268003003600c400a96eb2cfa5ada006cd65218a000c00680508023007401f88470075003e00180190026001400f8025008600ac13b8dda801b004c00b80570296211c00e802c8017115c3188b55007a012400782570ec20e3472b822d051200cc95188a111461cca003c0030032001400d804512da0fd47dd8020800b0014001801b0016001c3aa802f22f1002e00291cc800f3594002c00700a6000c003800b008e001400d800d002254a474e80050006001c0058047003600340089529009e032c001800d000e006c02780050016011c008952900a90006055800080af1e04000404f90c2)) (q (ReplayFast.packedGroup 2 0x8c0048005000200d4a1d40078016001c819901d1d320032005c0050012001c8168003163a240c006800527f60eac082400780120014001801b000e012c819800d077a3afc4818d190016511a006c005006e2f3a004cd6500ce00340028013138e240c00480052a8a189c013401380ce0034002902d2876) (q (ReplayFast.packedGroup 1 0xd4000800f06b1000e001801b0012001c00091791bd200a4008804102fe15c2003d12d000300240028003000e00d401180012875001e8e68003000e) (ReplayFast.packedGroup 0 0xa000400190890012001c01a89028007001c0048003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436973 : (runProg 6 (evenMask 217) (s2436973,get4 s2436973 0) p2436973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h52 h58 h60 h64 h95 h100 h123 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3524,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1483,Z4052,Z1483,Z1483⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z302 71),Z2847,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z983,Z3754,Z983,Z983⟩,⟨Z1629,Z4122,Z1629,Z1629⟩,Z2339⟩,⟨⟨Z495,(R u60 (R u52 Z3072 52) 60),Z495,Z495⟩,⟨(R u71 Z1152 71),Z3914,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,Z2432⟩,⟨⟨(R Z632 u69 69),Z3321,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1321,Z3984,Z1321,Z1321⟩,Z2045,Z2577⟩⟩,⟨⟨⟨Z35,Z2771,Z35,Z35⟩,⟨Z850,Z3591,Z850,Z850⟩,⟨Z1510,Z4069,Z1510,Z1510⟩,(R u60 Z2235 60)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2894,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3806,Z1034,Z1034⟩,⟨(R u65 Z1679 65),Z4140,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2363⟩,⟨⟨Z526,(R Z3183 u58 58),Z526,Z526⟩,⟨Z1210,Z3930,Z1210,Z1210⟩,(R u6 Z1915 6),Z2464⟩,⟨⟨(R u70 Z670 70),Z3375,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4000,Z1378,Z1378⟩,Z2086,Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3641,Z894,Z894⟩,⟨Z1530,Z4086,Z1530,Z1530⟩,(R (R Z2275 u100 100) u124 124)⟩,⟨⟨(R u65 Z409 65),(R u57 Z2923 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1725,Z4160,Z1725,Z1725⟩,Z2385⟩,⟨⟨Z563,Z3211,Z563,Z563⟩,⟨(R u121 Z1257 121),Z3950,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1951 70),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z704 7),Z3422,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z4018,Z1402,Z1402⟩,(R Z2138 u58 58),(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2823,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3707,Z937,Z937⟩,⟨Z1550,(R Z4104 u100 100),Z1550,Z1550⟩,Z2317⟩,⟨⟨Z453,(R u121 Z2979 121),Z453,Z453⟩,⟨Z1105,Z3895,Z1105,Z1105⟩,(R Z1794 u100 100),Z2412⟩,⟨⟨(R Z601 u5 5),Z3298,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z3966,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),(R u121 Z2529 121)⟩,⟨⟨Z769,Z3471,Z769,Z769⟩,⟨Z1450,Z4035,Z1450,Z1450⟩,Z2168,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2751 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3563,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4056,Z1487,Z1487⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z310 71),Z2856,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1000 u116 116),Z3759,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨(R Z1636 u95 95),Z4126,(R Z1636 u95 95),(R Z1636 u95 95)⟩,Z2343⟩,⟨⟨Z503,(R u57 Z3111 57),Z503,Z503⟩,⟨Z1178,Z3918,Z1178,Z1178⟩,Z1884,Z2436⟩,⟨⟨(R u6 Z641 6),Z3327,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1345,Z3988,Z1345,Z1345⟩,(R Z2062 u100 100),Z2587⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3606,Z863,Z863⟩,⟨Z1514,Z4073,Z1514,Z1514⟩,(R u60 Z2240 60)⟩,⟨⟨(R u1 Z373 1),Z2901,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3824,Z1041,Z1041⟩,⟨(R u65 Z1685 65),Z4145,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2368⟩,⟨⟨Z533,Z3197,Z533,Z533⟩,⟨(R u57 Z1220 57),Z3936,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1924 6),Z2473⟩,⟨⟨(R u70 Z677 70),Z3382,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1384 60),Z4004,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u121 Z2100 121),Z2639⟩⟩,⟨⟨⟨Z163,Z2802,Z163,Z163⟩,⟨Z913,Z3652,Z913,Z913⟩,⟨Z1535,Z4091,Z1535,Z1535⟩,Z2281⟩,⟨⟨Z421,(R u57 Z2927 57),Z421,Z421⟩,⟨(R u6 Z1076 6),Z3875,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R Z1742 u100 100),Z4167,(R Z1742 u100 100),(R Z1742 u100 100)⟩,Z2389⟩,⟨⟨Z568,(R Z3235 u64 64),Z568,Z568⟩,⟨Z1263,Z3954,Z1263,Z1263⟩,(R u7 Z1965 7),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3428,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1407,Z4022,Z1407,Z1407⟩,Z2148,(R u60 (R u52 Z2658 52) 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2834,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z3715,Z947,Z947⟩,⟨Z1587,(R Z4108 u100 100),Z1587,Z1587⟩,(R Z2326 u125 125)⟩,⟨⟨Z460,(R Z2998 u124 124),Z460,Z460⟩,⟨(R u7 Z1118 7),Z3899,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2416⟩,⟨⟨Z610,Z3305,Z610,Z610⟩,⟨Z1301,Z3970,Z1301,Z1301⟩,(R u71 Z2003 71),Z2541⟩,⟨⟨Z777,Z3488,Z777,Z777⟩,⟨Z1454,Z4039,Z1454,Z1454⟩,Z2191,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3569,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1492,Z4061,Z1492,Z1492⟩,(R u60 Z2226 60)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u52 Z2865 52),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3764,Z1004,Z1004⟩,⟨Z1640,Z4131,Z1640,Z1640⟩,Z2351⟩,⟨⟨Z510,(R u57 Z3118 57),Z510,Z510⟩,⟨Z1193,Z3922,Z1193,Z1193⟩,Z1892,Z2448⟩,⟨⟨(R u6 Z648 6),Z3335,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1350,(R Z3992 u100 100),Z1350,Z1350⟩,(R u57 Z2070 57),(R Z2591 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3614,Z875,Z875⟩,⟨Z1519,(R Z4078 u100 100),Z1519,Z1519⟩,Z2250⟩,⟨⟨(R u1 Z383 1),(R Z2908 u116 116),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3830,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1701,Z4149,Z1701,Z1701⟩,Z2374⟩,⟨⟨Z550,Z3201,Z550,Z550⟩,⟨(R u57 Z1229 57),Z3942,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),Z2480⟩,⟨⟨(R u7 Z688 7),Z3388,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u60 Z1388 60),Z4008,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u121 Z2107 121),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2806,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3670,Z924,Z924⟩,⟨Z1539,Z4095,Z1539,Z1539⟩,Z2299⟩,⟨⟨Z433,(R u121 Z2933 121),Z433,Z433⟩,⟨(R u70 Z1091 70),Z3879,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2396⟩,⟨⟨Z576,(R (R Z3258 u123 123) u125 125),Z576,Z576⟩,⟨Z1275,Z3958,Z1275,Z1275⟩,(R u7 Z1976 7),(R u57 Z2506 57)⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1415,Z4026,Z1415,Z1415⟩,Z2155,(R u60 (R u52 Z2662 52) 60)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2838,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u52 Z958 52),Z3721,(R u52 Z958 52),(R u52 Z958 52)⟩,⟨Z1601,Z4113,Z1601,Z1601⟩,Z2330⟩,⟨⟨Z469,(R u60 (R u57 Z3003 57) 60),Z469,Z469⟩,⟨(R u7 Z1126 7),Z3905,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u52 Z1815 52),Z2421⟩,⟨⟨Z618,(R Z3312 u124 124),Z618,Z618⟩,⟨Z1308,Z3976,Z1308,Z1308⟩,Z2013,Z2547⟩,⟨⟨Z786,Z3498,Z786,Z786⟩,⟨Z1471,Z4043,Z1471,Z1471⟩,Z2197,Z2725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3575,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1500,(R Z4065 u100 100),Z1500,Z1500⟩,Z2230⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2887,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3789,Z1022,Z1022⟩,⟨(R u65 Z1670 65),Z4135,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2359⟩,⟨⟨Z519,Z3158,Z519,Z519⟩,⟨Z1200,Z3926,Z1200,Z1200⟩,(R Z1902 u69 69),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1373 u95 95) u123 123),Z3996,(R (R Z1373 u95 95) u123 123),(R (R Z1373 u95 95) u123 123)⟩,(R u57 Z2078 57),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3620,Z884,Z884⟩,⟨Z1525,Z4082,Z1525,Z1525⟩,(R (R Z2270 u100 100) u124 124)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2919 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z3840,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1716,Z4154,Z1716,Z1716⟩,Z2381⟩,⟨⟨Z556,(R Z3207 u125 125),Z556,Z556⟩,⟨(R u121 Z1249 121),Z3946,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),Z2485⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4014,Z1392,Z1392⟩,Z2118,(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2815,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z3690,Z929,Z929⟩,⟨Z1545,Z4100,Z1545,Z1545⟩,Z2306⟩,⟨⟨Z443,(R u121 Z2944 121),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3883,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2404⟩,⟨⟨Z580,(R (R (R Z3263 u95 95) u123 123) u125 125),Z580,Z580⟩,⟨(R Z1291 u58 58),Z3962,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),(R u121 Z2522 121)⟩,⟨⟨Z758,Z3445,Z758,Z758⟩,⟨(R Z1425 u124 124),Z4031,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2164,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2843,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3735,Z978,Z978⟩,⟨(R Z1613 u64 64),Z4117,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2334⟩,⟨⟨Z480,(R u57 Z3013 57),Z480,Z480⟩,⟨(R u71 Z1139 71),Z3910,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2427⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1317,Z3980,Z1317,Z1317⟩,Z2025,(R u52 Z2557 52)⟩,⟨⟨Z792,Z3517,Z792,Z792⟩,⟨(R Z1479 u125 125),Z4048,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2205,Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2747 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3545,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1484,Z4053,Z1484,Z1484⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z303 71),Z2849,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z3756,Z991,Z991⟩,⟨Z1631,Z4123,Z1631,Z1631⟩,Z2340⟩,⟨⟨Z496,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z496,Z496⟩,⟨(R u71 Z1155 71),(R Z3915 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2433⟩,⟨⟨Z633,Z3323,Z633,Z633⟩,⟨Z1322,Z3985,Z1322,Z1322⟩,Z2051,Z2584⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2776,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3593,Z854,Z854⟩,⟨Z1511,Z4070,Z1511,Z1511⟩,Z2236⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3816,Z1035,Z1035⟩,⟨(R u65 Z1681 65),Z4141,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2365⟩,⟨⟨Z527,(R (R Z3184 u58 58) u64 64),Z527,Z527⟩,⟨Z1212,Z3931,Z1212,Z1212⟩,(R u6 Z1918 6),Z2467⟩,⟨⟨(R u70 Z673 70),Z3376,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u60 Z1379 60),Z4001,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u121 Z2093 121),Z2620⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z896,Z3642,Z896,Z896⟩,⟨Z1531,Z4088,Z1531,Z1531⟩,Z2276⟩,⟨⟨(R u65 Z411 65),(R u57 Z2924 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z3868,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1727,Z4161,Z1727,Z1727⟩,Z2386⟩,⟨⟨Z564,(R Z3232 u64 64),Z564,Z564⟩,⟨(R u121 Z1258 121),Z3951,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1952,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z714 71),Z3424,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1403,Z4019,Z1403,Z1403⟩,(R Z2140 u58 58),(R u60 (R u52 Z2655 52) 60)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2824,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z3708,Z939,Z939⟩,⟨Z1552,(R Z4105 u100 100),Z1552,Z1552⟩,Z2320⟩,⟨⟨Z454,(R u121 Z2980 121),Z454,Z454⟩,⟨Z1110,Z3896,Z1110,Z1110⟩,(R Z1795 u100 100),Z2413⟩,⟨⟨(R Z602 u5 5),Z3299,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z3967,Z1296,Z1296⟩,(R u71 Z1999 71),(R u121 Z2531 121)⟩,⟨⟨Z771,Z3472,Z771,Z771⟩,⟨Z1451,(R Z4036 u100 100),Z1451,Z1451⟩,Z2169,Z2706⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2752 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3564,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1488,Z4057,Z1488,Z1488⟩,Z2223⟩,⟨⟨(R u71 Z311 71),Z2857,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1001 u116 116),Z3760,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨(R Z1637 u95 95),Z4127,(R Z1637 u95 95),(R Z1637 u95 95)⟩,Z2345⟩,⟨⟨Z504,(R u57 Z3112 57),Z504,Z504⟩,⟨Z1181,Z3919,Z1181,Z1181⟩,Z1886,Z2440⟩,⟨⟨(R u6 Z642 6),Z3328,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1346,Z3989,Z1346,Z1346⟩,(R Z2063 u100 100),(R Z2588 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3610,Z868,Z868⟩,⟨Z1516,Z4075,Z1516,Z1516⟩,(R u60 Z2242 60)⟩,⟨⟨(R u1 Z376 1),Z2905,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z3825,Z1043,Z1043⟩,⟨Z1687,Z4146,Z1687,Z1687⟩,Z2369⟩,⟨⟨Z534,Z3198,Z534,Z534⟩,⟨(R u57 Z1223 57),Z3938,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),Z2474⟩,⟨⟨(R u70 Z679 70),Z3384,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u60 Z1385 60),Z4005,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u121 Z2102 121),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2803,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z3654,Z916,Z916⟩,⟨Z1536,Z4092,Z1536,Z1536⟩,Z2283⟩,⟨⟨Z424,(R u57 Z2928 57),Z424,Z424⟩,⟨(R u6 Z1077 6),Z3876,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u100 100),Z2390⟩,⟨⟨Z569,(R Z3236 u64 64),Z569,Z569⟩,⟨Z1269,(R Z3955 u100 100),Z1269,Z1269⟩,(R u7 Z1967 7),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z727 71),Z3432,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,Z4023,Z1409,Z1409⟩,Z2150,(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2835,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3716,Z950,Z950⟩,⟨Z1588,(R Z4109 u100 100),Z1588,Z1588⟩,(R Z2327 u125 125)⟩,⟨⟨Z463,(R u60 (R u57 Z3000 57) 60),Z463,Z463⟩,⟨(R u7 Z1120 7),Z3901,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1802 52),Z2418⟩,⟨⟨Z612,Z3306,Z612,Z612⟩,⟨Z1303,Z3971,Z1303,Z1303⟩,(R u71 Z2004 71),(R u52 Z2542 52)⟩,⟨⟨Z778,Z3489,Z778,Z778⟩,⟨Z1459,Z4040,Z1459,Z1459⟩,Z2193,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3570,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1493,Z4062,Z1493,Z1493⟩,Z2227⟩,⟨⟨Z315,(R u52 Z2872 52),Z315,Z315⟩,⟨Z1013,Z3773,Z1013,Z1013⟩,⟨(R u1 Z1644 1),Z4132,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2356⟩,⟨⟨Z512,(R u57 Z3122 57),Z512,Z512⟩,⟨Z1194,Z3923,Z1194,Z1194⟩,Z1895,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3337,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1370 u95 95) u123 123),Z3993,(R (R Z1370 u95 95) u123 123),(R (R Z1370 u95 95) u123 123)⟩,(R u57 Z2072 57),Z2592⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3615,Z878,Z878⟩,⟨Z1520,Z4079,Z1520,Z1520⟩,Z2253⟩,⟨⟨(R u1 Z386 1),Z2909,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3833,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1704,Z4151,Z1704,Z1704⟩,Z2377⟩,⟨⟨Z551,Z3204,Z551,Z551⟩,⟨(R u57 Z1234 57),Z3943,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),Z2482⟩,⟨⟨(R u7 Z691 7),Z3390,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,Z4011,Z1389,Z1389⟩,(R u121 Z2109 121),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2808,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3675,Z925,Z925⟩,⟨Z1541,Z4096,Z1541,Z1541⟩,Z2301⟩,⟨⟨Z437,(R u121 Z2934 121),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3880,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,Z2398⟩,⟨⟨Z577,(R (R (R Z3259 u95 95) u123 123) u125 125),Z577,Z577⟩,⟨Z1280,Z3959,Z1280,Z1280⟩,(R u7 Z1977 7),Z2511⟩,⟨⟨Z749,Z3439,Z749,Z749⟩,⟨Z1418,Z4027,Z1418,Z1418⟩,Z2156,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2839,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u52 Z964 52),Z3722,(R u52 Z964 52),(R u52 Z964 52)⟩,⟨(R Z1609 u64 64),Z4114,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2331⟩,⟨⟨Z472,(R u57 Z3010 57),Z472,Z472⟩,⟨(R u7 Z1127 7),Z3906,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1819 52),Z2422⟩,⟨⟨Z619,(R Z3313 u124 124),Z619,Z619⟩,⟨Z1310,Z3977,Z1310,Z1310⟩,Z2016,Z2548⟩,⟨⟨Z787,Z3501,Z787,Z787⟩,⟨(R (R Z1476 u95 95) u125 125),Z4044,(R (R Z1476 u95 95) u125 125),(R (R Z1476 u95 95) u125 125)⟩,Z2200,Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3578,Z840,Z840⟩,⟨Z1502,Z4066,Z1502,Z1502⟩,(R u60 Z2231 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2888,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3801,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u65 Z1673 65),Z4136,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2360⟩,⟨⟨Z521,(R (R Z3179 u58 58) u64 64),Z521,Z521⟩,⟨Z1202,Z3927,Z1202,Z1202⟩,Z1905,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3357,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1374 u95 95) u123 123),Z3997,(R (R Z1374 u95 95) u123 123),(R (R Z1374 u95 95) u123 123)⟩,(R u57 Z2080 57),(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3632,Z886,Z886⟩,⟨Z1526,Z4083,Z1526,Z1526⟩,(R Z2272 u124 124)⟩,⟨⟨(R u65 Z403 65),(R u57 Z2920 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,Z3841,Z1057,Z1057⟩,⟨Z1717,Z4156,Z1717,Z1717⟩,Z2382⟩,⟨⟨Z557,(R Z3208 u125 125),Z557,Z557⟩,⟨(R u121 Z1251 121),Z3947,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1947 70),Z2486⟩,⟨⟨(R u7 Z700 7),Z3417,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u60 Z1393 60),Z4015,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2121,(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2817,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3696,Z931,Z931⟩,⟨Z1546,Z4101,Z1546,Z1546⟩,Z2309⟩,⟨⟨Z448,(R (R (R u121 Z2945 121) u123 123) u125 125),Z448,Z448⟩,⟨(R u70 Z1100 70),Z3884,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2409⟩,⟨⟨Z590,Z3292,Z590,Z590⟩,⟨(R Z1292 u58 58),Z3963,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),(R u121 Z2523 121)⟩,⟨⟨Z760,Z3446,Z760,Z760⟩,⟨(R Z1426 u124 124),Z4032,(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2165,(R u60 (R u52 Z2667 52) 60)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2844,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3737,Z979,Z979⟩,⟨Z1625,Z4118,Z1625,Z1625⟩,Z2335⟩,⟨⟨Z484,(R u57 Z3014 57),Z484,Z484⟩,⟨(R u71 Z1142 71),Z3911,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2429⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1318,Z3981,Z1318,Z1318⟩,Z2028,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3519,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1480 u95 95) u125 125),Z4049,(R (R Z1480 u95 95) u125 125),(R (R Z1480 u95 95) u125 125)⟩,Z2209,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2748 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3548,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1485,Z4054,Z1485,Z1485⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z308 71),Z2850,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3757,Z998,Z998⟩,⟨(R Z1634 u95 95),Z4124,(R Z1634 u95 95),(R Z1634 u95 95)⟩,Z2341⟩,⟨⟨Z500,(R u57 Z3106 57),Z500,Z500⟩,⟨(R Z1158 u95 95),(R Z3916 u100 100),(R Z1158 u95 95),(R Z1158 u95 95)⟩,Z1881,Z2434⟩,⟨⟨(R u6 Z635 6),Z3324,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z3986,Z1334,Z1334⟩,(R Z2059 u100 100),Z2585⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3596,Z856,Z856⟩,⟨Z1512,Z4071,Z1512,Z1512⟩,(R u60 Z2237 60)⟩,⟨⟨Z368,Z2899,Z368,Z368⟩,⟨Z1037,Z3817,Z1037,Z1037⟩,⟨(R u65 Z1682 65),Z4142,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2366⟩,⟨⟨Z528,Z3195,Z528,Z528⟩,⟨Z1213,Z3932,Z1213,Z1213⟩,(R u6 Z1920 6),Z2469⟩,⟨⟨(R u70 Z674 70),Z3378,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1380,Z4002,Z1380,Z1380⟩,(R u121 Z2096 121),Z2632⟩⟩,⟨⟨⟨Z161,Z2800,Z161,Z161⟩,⟨Z898,Z3644,Z898,Z898⟩,⟨Z1532,Z4089,Z1532,Z1532⟩,Z2277⟩,⟨⟨(R u65 Z412 65),(R u57 Z2925 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z3873,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1736,Z4163,Z1736,Z1736⟩,Z2387⟩,⟨⟨Z565,(R Z3233 u64 64),Z565,Z565⟩,⟨(R u121 Z1260 121),Z3952,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1958,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z717 71),Z3425,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1404,(R Z4020 u100 100),Z1404,Z1404⟩,(R Z2141 u58 58),(R u60 (R u52 Z2656 52) 60)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2829,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z3710,Z942,Z942⟩,⟨Z1553,(R Z4106 u100 100),Z1553,Z1553⟩,(R Z2323 u125 125)⟩,⟨⟨Z457,(R u121 Z2981 121),Z457,Z457⟩,⟨(R u7 Z1113 7),Z3897,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1797 u100 100),Z2414⟩,⟨⟨Z607,Z3300,Z607,Z607⟩,⟨Z1297,Z3968,Z1297,Z1297⟩,(R u71 Z2000 71),(R u121 Z2532 121)⟩,⟨⟨Z772,Z3473,Z772,Z772⟩,⟨Z1452,Z4037,Z1452,Z1452⟩,Z2170,Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3566,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1490,Z4058,Z1490,Z1490⟩,Z2224⟩,⟨⟨(R u71 Z312 71),Z2858,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1002 u116 116),Z3762,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨(R Z1638 u95 95),Z4128,(R Z1638 u95 95),(R Z1638 u95 95)⟩,Z2346⟩,⟨⟨Z506,(R u57 Z3116 57),Z506,Z506⟩,⟨Z1186,Z3920,Z1186,Z1186⟩,Z1889,Z2442⟩,⟨⟨(R u6 Z644 6),Z3331,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1347,Z3990,Z1347,Z1347⟩,Z2064,(R Z2589 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3611,Z872,Z872⟩,⟨Z1517,Z4076,Z1517,Z1517⟩,(R u60 Z2243 60)⟩,⟨⟨(R u1 Z377 1),(R Z2906 u116 116),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z3828,Z1045,Z1045⟩,⟨Z1693,Z4147,Z1693,Z1693⟩,Z2371⟩,⟨⟨Z539,Z3199,Z539,Z539⟩,⟨(R u57 Z1225 57),Z3939,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1926,Z2475⟩,⟨⟨Z682,Z3385,Z682,Z682⟩,⟨Z1386,Z4006,Z1386,Z1386⟩,(R u121 Z2104 121),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2804,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3661,Z921,Z921⟩,⟨Z1537,Z4093,Z1537,Z1537⟩,Z2289⟩,⟨⟨Z427,(R (R u57 Z2929 57) u58 58),Z427,Z427⟩,⟨(R u70 Z1086 70),Z3877,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2392⟩,⟨⟨Z574,Z3237,Z574,Z574⟩,⟨Z1270,(R Z3956 u100 100),Z1270,Z1270⟩,(R u7 Z1968 7),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3433,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4024,Z1412,Z1412⟩,Z2152,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2836,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3718,Z951,Z951⟩,⟨Z1593,(R Z4111 u100 100),Z1593,Z1593⟩,(R Z2328 u125 125)⟩,⟨⟨Z466,(R u60 (R u57 Z3001 57) 60),Z466,Z466⟩,⟨(R u7 Z1122 7),Z3902,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1805 52),Z2419⟩,⟨⟨Z613,Z3310,Z613,Z613⟩,⟨Z1306,Z3972,Z1306,Z1306⟩,Z2005,(R u52 Z2544 52)⟩,⟨⟨Z781,Z3491,Z781,Z781⟩,⟨Z1460,Z4041,Z1460,Z1460⟩,Z2194,Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3572,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1494,Z4063,Z1494,Z1494⟩,Z2228⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u52 Z2878 52),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3774,Z1017,Z1017⟩,⟨(R u1 Z1647 1),Z4133,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2357⟩,⟨⟨Z513,(R u57 Z3123 57),Z513,Z513⟩,⟨Z1196,Z3924,Z1196,Z1196⟩,(R Z1900 u69 69),(R Z2458 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3339,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1371 u95 95) u123 123),Z3994,(R (R Z1371 u95 95) u123 123),(R (R Z1371 u95 95) u123 123)⟩,(R u57 Z2074 57),(R Z2593 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3616,Z880,Z880⟩,⟨Z1522,Z4080,Z1522,Z1522⟩,Z2256⟩,⟨⟨(R u65 Z396 65),(R Z2910 u116 116),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z3835,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1707,Z4152,Z1707,Z1707⟩,Z2379⟩,⟨⟨Z552,(R Z3205 u125 125),Z552,Z552⟩,⟨(R u57 Z1235 57),Z3944,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),Z2483⟩,⟨⟨(R u7 Z694 7),Z3412,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 Z1390 60),Z4012,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2112,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2811,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z926,Z3686,Z926,Z926⟩,⟨Z1543,Z4097,Z1543,Z1543⟩,Z2303⟩,⟨⟨Z440,(R u121 Z2942 121),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3881,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2399⟩,⟨⟨Z578,(R (R (R Z3260 u95 95) u123 123) u125 125),Z578,Z578⟩,⟨Z1281,Z3960,Z1281,Z1281⟩,(R u7 Z1978 7),(R u121 Z2516 121)⟩,⟨⟨Z751,Z3441,Z751,Z751⟩,⟨(R Z1423 u124 124),Z4028,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z2161,(R u60 (R u52 Z2664 52) 60)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2840,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u52 Z970 52),Z3725,(R u52 Z970 52),(R u52 Z970 52)⟩,⟨(R Z1610 u64 64),Z4115,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2332⟩,⟨⟨Z474,(R u57 Z3011 57),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3908,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1821,Z2424⟩,⟨⟨Z622,(R Z3315 u124 124),Z622,Z622⟩,⟨Z1312,Z3978,Z1312,Z1312⟩,Z2019,(R u52 Z2553 52)⟩,⟨⟨Z789,Z3506,Z789,Z789⟩,⟨(R (R Z1477 u95 95) u125 125),Z4046,(R (R Z1477 u95 95) u125 125),(R (R Z1477 u95 95) u125 125)⟩,Z2201,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2768,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3579,Z845,Z845⟩,⟨Z1508,Z4067,Z1508,Z1508⟩,(R u60 Z2233 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2889,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3803,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u65 Z1675 65),Z4138,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2361⟩,⟨⟨Z522,(R (R Z3180 u58 58) u64 64),Z522,Z522⟩,⟨Z1204,Z3928,Z1204,Z1204⟩,(R u6 Z1909 6),Z2462⟩,⟨⟨(R u70 Z667 70),Z3372,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z3998,Z1375,Z1375⟩,(R u57 Z2081 57),(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3633,Z889,Z889⟩,⟨Z1528,Z4084,Z1528,Z1528⟩,(R (R Z2273 u100 100) u124 124)⟩,⟨⟨(R u65 Z405 65),(R u57 Z2921 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3854,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1718,Z4157,Z1718,Z1718⟩,Z2383⟩,⟨⟨Z559,(R Z3209 u125 125),Z559,Z559⟩,⟨(R u121 Z1252 121),Z3948,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1949 70),Z2487⟩,⟨⟨(R u7 Z701 7),Z3418,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 Z1394 60),Z4016,(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2124,(R u60 (R u52 Z2652 52) 60)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2820,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z3701,Z933,Z933⟩,⟨Z1547,(R Z4102 u100 100),Z1547,Z1547⟩,Z2311⟩,⟨⟨Z450,(R u121 Z2977 121),Z450,Z450⟩,⟨(R u70 Z1102 70),Z3885,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2410⟩,⟨⟨Z596,Z3293,Z596,Z596⟩,⟨(R Z1293 u58 58),Z3964,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),(R u121 Z2525 121)⟩,⟨⟨Z761,Z3469,Z761,Z761⟩,⟨(R Z1427 u124 124),Z4033,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2166,Z2700⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2845,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3739,Z980,Z980⟩,⟨Z1626,Z4119,Z1626,Z1626⟩,Z2336⟩,⟨⟨Z490,(R u57 Z3015 57),Z490,Z490⟩,⟨(R u71 Z1146 71),Z3912,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2430⟩,⟨⟨(R Z630 u69 69),Z3319,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1319,Z3982,Z1319,Z1319⟩,Z2034,Z2573⟩,⟨⟨(R u1 Z798 1),Z3521,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4050,Z1481,Z1481⟩,Z2211,Z2739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2750 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3550,Z814,Z814⟩,⟨Z1486,Z4055,Z1486,Z1486⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z309 71),Z2855,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z999 u116 116),Z3758,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨(R Z1635 u95 95),Z4125,(R Z1635 u95 95),(R Z1635 u95 95)⟩,Z2342⟩,⟨⟨Z501,(R u57 Z3110 57),Z501,Z501⟩,⟨Z1163,Z3917,Z1163,Z1163⟩,Z1883,Z2435⟩,⟨⟨(R u6 Z638 6),Z3325,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1344,Z3987,Z1344,Z1344⟩,(R Z2060 u100 100),Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2781,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3602,Z860,Z860⟩,⟨Z1513,Z4072,Z1513,Z1513⟩,(R u60 Z2239 60)⟩,⟨⟨(R u1 Z370 1),Z2900,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3823,Z1039,Z1039⟩,⟨(R u65 Z1684 65),Z4143,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2367⟩,⟨⟨Z531,Z3196,Z531,Z531⟩,⟨Z1216,Z3935,Z1216,Z1216⟩,(R u6 Z1923 6),Z2471⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1382 60),Z4003,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u121 Z2098 121),Z2633⟩⟩,⟨⟨⟨Z162,Z2801,Z162,Z162⟩,⟨Z907,Z3651,Z907,Z907⟩,⟨Z1533,(R Z4090 u100 100),Z1533,Z1533⟩,Z2280⟩,⟨⟨Z417,(R u57 Z2926 57),Z417,Z417⟩,⟨(R u6 Z1074 6),Z3874,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R Z1741 u100 100),Z4164,(R Z1741 u100 100),(R Z1741 u100 100)⟩,Z2388⟩,⟨⟨Z566,(R Z3234 u64 64),Z566,Z566⟩,⟨(R u121 Z1261 121),Z3953,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1962 7),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3427,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1406,Z4021,Z1406,Z1406⟩,(R Z2143 u58 58),(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2833,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z945,Z3713,Z945,Z945⟩,⟨Z1555,(R Z4107 u100 100),Z1555,Z1555⟩,(R Z2325 u125 125)⟩,⟨⟨Z459,(R u121 Z2982 121),Z459,Z459⟩,⟨(R u7 Z1116 7),Z3898,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,Z2415⟩,⟨⟨Z609,Z3304,Z609,Z609⟩,⟨Z1300,Z3969,Z1300,Z1300⟩,(R u71 Z2002 71),Z2537⟩,⟨⟨Z775,Z3485,Z775,Z775⟩,⟨Z1453,Z4038,Z1453,Z1453⟩,Z2177,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3568,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1491,Z4059,Z1491,Z1491⟩,Z2225⟩,⟨⟨(R u71 Z313 71),Z2859,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1003 u116 116),Z3763,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨Z1639,Z4130,Z1639,Z1639⟩,Z2348⟩,⟨⟨Z507,(R u57 Z3117 57),Z507,Z507⟩,⟨Z1191,Z3921,Z1191,Z1191⟩,Z1890,Z2446⟩,⟨⟨(R u6 Z647 6),Z3333,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1348,(R Z3991 u100 100),Z1348,Z1348⟩,(R u57 Z2067 57),(R Z2590 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2785,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3613,Z873,Z873⟩,⟨Z1518,Z4077,Z1518,Z1518⟩,Z2245⟩,⟨⟨(R u1 Z379 1),(R Z2907 u116 116),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3829,Z1048,Z1048⟩,⟨Z1695,Z4148,Z1695,Z1695⟩,Z2372⟩,⟨⟨Z540,Z3200,Z540,Z540⟩,⟨(R u57 Z1226 57),Z3940,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2476⟩,⟨⟨Z686,Z3386,Z686,Z686⟩,⟨Z1387,Z4007,Z1387,Z1387⟩,(R u121 Z2106 121),(R Z2643 u116 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2805,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z923,Z3666,Z923,Z923⟩,⟨Z1538,Z4094,Z1538,Z1538⟩,Z2297⟩,⟨⟨Z431,(R u121 Z2932 121),Z431,Z431⟩,⟨(R u70 Z1089 70),Z3878,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2394⟩,⟨⟨Z575,Z3245,Z575,Z575⟩,⟨Z1272,Z3957,Z1272,Z1272⟩,(R u7 Z1974 7),(R u57 Z2505 57)⟩,⟨⟨(R Z735 u95 95),Z3434,(R Z735 u95 95),(R Z735 u95 95)⟩,⟨Z1413,Z4025,Z1413,Z1413⟩,Z2154,(R u60 (R u52 Z2661 52) 60)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2837,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3719,Z952,Z952⟩,⟨Z1599,(R Z4112 u100 100),Z1599,Z1599⟩,Z2329⟩,⟨⟨Z468,(R u60 (R u57 Z3002 57) 60),Z468,Z468⟩,⟨(R u7 Z1124 7),Z3904,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1811 52),Z2420⟩,⟨⟨Z616,(R Z3311 u124 124),Z616,Z616⟩,⟨Z1307,Z3975,Z1307,Z1307⟩,Z2011,(R u52 Z2545 52)⟩,⟨⟨Z784,Z3495,Z784,Z784⟩,⟨Z1462,Z4042,Z1462,Z1462⟩,Z2195,Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3574,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1499,Z4064,Z1499,Z1499⟩,(R u60 Z2229 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2883 u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3778,Z1019,Z1019⟩,⟨(R u1 Z1656 1),Z4134,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2358⟩,⟨⟨Z516,(R u57 Z3124 57),Z516,Z516⟩,⟨Z1198,Z3925,Z1198,Z1198⟩,(R Z1901 u69 69),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3341,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1372 u123 123),Z3995,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2076 57),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3619,Z882,Z882⟩,⟨Z1523,Z4081,Z1523,Z1523⟩,Z2262⟩,⟨⟨(R u65 Z399 65),(R Z2911 u116 116),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3837,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1710,Z4153,Z1710,Z1710⟩,Z2380⟩,⟨⟨Z553,(R Z3206 u125 125),Z553,Z553⟩,⟨(R u121 Z1246 121),Z3945,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1944 70),Z2484⟩,⟨⟨(R u7 Z695 7),Z3413,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1391 60),Z4013,(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2117,(R u60 (R u52 Z2649 52) 60)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2814,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3689,Z928,Z928⟩,⟨Z1544,Z4098,Z1544,Z1544⟩,Z2304⟩,⟨⟨Z442,(R u121 Z2943 121),Z442,Z442⟩,⟨(R u70 Z1097 70),Z3882,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1770,Z2401⟩,⟨⟨Z579,(R (R Z3261 u95 95) u125 125),Z579,Z579⟩,⟨Z1283,Z3961,Z1283,Z1283⟩,Z1979,(R u121 Z2519 121)⟩,⟨⟨Z755,Z3443,Z755,Z755⟩,⟨(R Z1424 u124 124),Z4030,(R Z1424 u124 124),(R Z1424 u124 124)⟩,Z2162,(R u60 (R u52 Z2665 52) 60)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2841,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z972,Z3733,Z972,Z972⟩,⟨(R Z1612 u64 64),Z4116,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2333⟩,⟨⟨Z477,(R u57 Z3012 57),Z477,Z477⟩,⟨(R u7 Z1130 7),Z3909,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2425⟩,⟨⟨Z625,(R Z3316 u124 124),Z625,Z625⟩,⟨Z1316,Z3979,Z1316,Z1316⟩,Z2022,(R u52 Z2554 52)⟩,⟨⟨Z791,Z3512,Z791,Z791⟩,⟨(R (R Z1478 u95 95) u125 125),Z4047,(R (R Z1478 u95 95) u125 125),(R (R Z1478 u95 95) u125 125)⟩,Z2203,Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2770,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3589,Z847,Z847⟩,⟨Z1509,Z4068,Z1509,Z1509⟩,Z2234⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2893,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3805,Z1032,Z1032⟩,⟨(R u65 Z1676 65),Z4139,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2362⟩,⟨⟨Z525,(R (R Z3181 u58 58) u64 64),Z525,Z525⟩,⟨Z1207,Z3929,Z1207,Z1207⟩,(R u6 Z1914 6),Z2463⟩,⟨⟨(R u70 Z668 70),Z3373,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,Z3999,Z1376,Z1376⟩,(R u57 Z2083 57),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3635,Z892,Z892⟩,⟨Z1529,Z4085,Z1529,Z1529⟩,(R (R Z2274 u100 100) u124 124)⟩,⟨⟨(R u65 Z408 65),(R u57 Z2922 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3861,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1724,Z4158,Z1724,Z1724⟩,Z2384⟩,⟨⟨Z562,Z3210,Z562,Z562⟩,⟨(R u121 Z1255 121),Z3949,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1950 70),Z2488⟩,⟨⟨(R u7 Z703 7),Z3420,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1395 60),Z4017,(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z2130,(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2821,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3703,Z935,Z935⟩,⟨Z1549,(R Z4103 u100 100),Z1549,Z1549⟩,Z2313⟩,⟨⟨Z451,(R u121 Z2978 121),Z451,Z451⟩,⟨(R u70 Z1103 70),Z3886,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2411⟩,⟨⟨Z599,Z3294,Z599,Z599⟩,⟨(R Z1294 u58 58),Z3965,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),(R u121 Z2528 121)⟩,⟨⟨Z768,Z3470,Z768,Z768⟩,⟨Z1428,Z4034,Z1428,Z1428⟩,Z2167,Z2701⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2846,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3746,Z982,Z982⟩,⟨Z1628,Z4121,Z1628,Z1628⟩,Z2337⟩,⟨⟨Z493,(R u60 (R u52 Z3061 52) 60),Z493,Z493⟩,⟨(R u71 Z1148 71),Z3913,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2431⟩,⟨⟨(R Z631 u69 69),Z3320,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1320,Z3983,Z1320,Z1320⟩,Z2040,Z2574⟩,⟨⟨(R u1 Z802 1),Z3522,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1482,(R Z4051 u100 100),Z1482,Z1482⟩,Z2214,Z2742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436973 ok2436973)
