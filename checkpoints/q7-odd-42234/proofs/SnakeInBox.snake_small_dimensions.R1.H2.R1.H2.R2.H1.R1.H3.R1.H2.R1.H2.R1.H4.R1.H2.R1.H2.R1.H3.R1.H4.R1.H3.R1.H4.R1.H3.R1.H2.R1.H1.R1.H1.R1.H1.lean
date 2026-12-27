import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1836905 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 16040845519) (lf 140203907735727)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 35737953443865) (lf 136904298930391) (lf 140754603065534)) (node (node (lf 6241361941) (lf 131957099724906) (lf 6241361941) (lf 6241361941)) (lf 140200551833775) (lf 140202699612367) (lf 3391797)) (node (lf 1026913085091496068) (lf 963883583378350214) (lf 62129454227529) (lf 3416479))) (node (node (node (lf 1351813) (lf 117659019165736) (lf 1351813) (lf 1351813)) (lf 62126769446953) (lf 14295916739) (lf 141303419363561)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 103916399648939) (lf 122610379350227) (lf 70926889525313)) (node (lf 10805829787) (lf 106115691389105) (lf 123710025212121) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 128106595131529) (lf 1117024664621220008) (lf 12483338298))) (node (node (node (lf 1417373) (lf 15033172020) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 972894631594852500) (lf 991285)) (node (node (lf 84628054252196339615170568) (lf 125358687682646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738221977645) (lf 68725987057749) (lf 3195139)) (node (lf 53330676293661) (lf 13624713411) (lf 15369789603) (lf 3490139)) (node (lf 96218878664867) (lf 129207314800843) (lf 1062978719843958954) (lf 10201653272))) (node (node (node (lf 663569) (lf 128655075131446) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 66526426882133) (lf 136904768684216)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 69823350956063) (lf 69825498701855) (lf 3473689)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 3441003)) (node (lf 11879686315) (lf 15906480325) (lf 132507057823917) (lf 1015815)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 62127843418185) (lf 1144046262788374702)) (node (node (lf 117108525670547) (lf 12885737536) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297257) (lf 136904298930389) (lf 2105473)) (node (node (lf 14832345243) (lf 136355548954736) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751548574) (lf 9371954918371161194702) (lf 3473719)) (node (lf 56628003282983) (lf 48933703852041) (lf 66528037642281) (lf 3359103))) (node (node (node (lf 581639) (lf 11275124776) (lf 581639) (lf 581639)) (lf 106114751783081) (lf 14430134419) (lf 9445818464107210014928)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 105015911276699) (lf 122610245066955) (lf 70926084087873)) (node (lf 10671579287) (lf 141300197744801) (lf 141302345490593) (lf 3440975)) (node (lf 128104984289447) (lf 8560262142083443769480) (lf 1630363545496281162) (lf 14228168788))) (node (node (node (lf 9961593105864873607174) (lf 16107044916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 1540282755513507910) (lf 827477)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (lf 68723839311901) (lf 123709890977949) (lf 3514795)) (node (lf 123708011454623) (lf 15235342531) (lf 1876069) (lf 3440993)) (node (lf 129205167038635) (lf 1053962173398221003) (lf 68727060930667) (lf 12214919222))) (node (node (node (lf 1712273) (lf 105565599039546) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 53332287348761) (lf 14020102025498287898684)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405487) (lf 123710025195735) (lf 3440927)) (node (lf 12013854883) (lf 1630279) (lf 1612345848116068390) (lf 3441009)) (node (lf 11879686309) (lf 5436465227) (lf 1080994217999302828) (lf 426001)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 132505178579145) (lf 111225898279995991999184976)) (node (node (lf 954848892909928580) (lf 12885917760) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614182553) (lf 136903762026649) (lf 70927023841345)) (node (node (lf 12684861589) (lf 139654620758136) (lf 12684861589) (lf 12684861589)) (lf 1581121) (lf 9371954918370892693662) (lf 3391803)) (node (lf 56628540203047) (lf 99135754527527676485877768) (lf 132506789388457) (lf 3473791))) (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 132504104607917) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 6715326495144419672198) (lf 14227914836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844221082) (lf 999920078253801626) (lf 141304358904001)) (node (lf 14966579351) (lf 7121298999747529801888) (lf 9445746397716005191888) (lf 3408215)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 131407546245291) (lf 15301910628))) (node (node (node (lf 1695879) (lf 102266795671606) (lf 1695879) (lf 1695879)) (lf 11437260579666835849238) (lf 999917878962176198) (lf 13872528070709319761976)) (node (node (lf 101715094446217) (lf 125358956118106) (lf 101715094446217) (lf 101715094446217)) (lf 105565801365660) (lf 123709890928797) (lf 3178765)) (node (lf 123708011454617) (lf 55530236715075) (lf 130307766132933) (lf 3539297)) (node (lf 129205167022243) (lf 14027432139) (lf 68727060930661) (lf 14228185172))) (node (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 66526963769429) (lf 1720445434923302974)) (node (node (lf 102815008776339) (lf 136354743648356) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117047) (lf 123710025162959) (lf 3408169)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 62129454243941) (lf 3252619)) (node (lf 15906349229) (lf 14027448519) (lf 69826572574823) (lf 15033573472)))) (node (node (node (node (lf 172037) (lf 100066832859176) (lf 172037) (lf 172037)) (lf 62126769446959) (lf 8855446076609906933904) (lf 111225898279994892218925104)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 1414164371881812010) (lf 52233044189259) (lf 70926889590897)) (node (lf 2080595991) (lf 96718788228421268019740704) (lf 106390194929471084095537184) (lf 3473729)) (node (lf 783718705347707014) (lf 119310502125705) (lf 136905372803273) (lf 11275378728))) (node (node (node (lf 6198790635083801870468) (lf 13422362676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550856883) (lf 121510599237829) (lf 15168323762)) (node (node (lf 1253401) (lf 14228095060) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 53332555817045) (lf 141303956119745)) (node (lf 53328528793625) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 3539287)) (node (lf 1400875) (lf 129206375243971) (lf 129207851638955) (lf 16644087928))) (node (node (node (lf 927837191354318982) (lf 119858981978166) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107859607) (lf 999917328870719638) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 14630748250) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956091) (lf 53332690034775) (lf 3211535)) (node (lf 8265006124671624741008) (lf 125908377182403) (lf 1062977070778040516) (lf 3457383)) (node (lf 1053944579064422562) (lf 14027432133) (lf 132507057873069) (lf 1106022))) (node (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 35737953542169) (lf 123709622509781) (lf 141304358887615)) (node (node (lf 837756402579759250) (lf 16107044966) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911309471) (lf 140202833862815) (lf 3162411)) (node (lf 125905424130211) (lf 118211393167559) (lf 62129454243913) (lf 3187075)) (node (lf 7449485359) (lf 14966972619) (lf 140203907735787) (lf 10200973336))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 29138736029715) (lf 119859653066816) (lf 29138736029715) (lf 29138736029715)) (lf 66524816023593) (lf 136903762043081) (lf 140754602934462)) (node (node (lf 10805813403) (lf 136355146301546) (lf 10805813403) (lf 10805813403)) (lf 140200551833759) (lf 140202699612319) (lf 3359031)) (node (lf 1026915284114751620) (lf 963883583311200390) (lf 62129454227497) (lf 3441021))) (node (node (node (lf 1613957) (lf 119858042454056) (lf 1613957) (lf 1613957)) (lf 91882494582086001678942224) (lf 14295916691) (lf 132507192074417)) (node (node (lf 100615582834835) (lf 136352864600136) (lf 100615582834835) (lf 100615582834835)) (lf 103916399648923) (lf 122610379350219) (lf 70926889394241)) (node (lf 10805829783) (lf 106115691389089) (lf 141302345490653) (lf 3424585)) (node (lf 89464347826474012186542088) (lf 8560262142083443769540) (lf 1925227) (lf 12885991488))) (node (node (node (lf 1679517) (lf 15301640244) (lf 1679517) (lf 1679517)) (lf 837769598262853778) (lf 990909030104334484) (lf 1024101)) (node (node (lf 84628054252200188107210760) (lf 14362132566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738221977629) (lf 68725987057693) (lf 3219847)) (node (lf 53330676293657) (lf 15235326147) (lf 15772442819) (lf 3318163)) (node (lf 129204361732267) (lf 129207314768067) (lf 1071985919098699946) (lf 11275395112))) (node (node (node (lf 1187977) (lf 131953610063926) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 48934106603545) (lf 1153058409375531192)) (node (node (lf 50031738707987) (lf 131956428636256) (lf 50031738707987) (lf 50031738707987)) (lf 34638576148511) (lf 52232909938767) (lf 3490073)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 61029808136231) (lf 3457387)) (node (lf 11611234469) (lf 15906611405) (lf 1080994218402152652) (lf 1106044)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 62128917192777) (lf 1080995317913600174)) (node (node (lf 117108525703317) (lf 128655746220096) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 123709622493337) (lf 70927023841401)) (node (node (lf 10805813397) (lf 16107143280) (lf 10805813397) (lf 10805813397)) (lf 9371810785588751483038) (lf 8265145767599913156766) (lf 3506487)) (node (lf 56628540153895) (lf 57729796874249) (lf 62129453998121) (lf 3383707))) (node (node (node (lf 1122439) (lf 128654135607336) (lf 1122439) (lf 1122439)) (lf 132503030849705) (lf 14698569923) (lf 9445818464107210014896)) (node (node (lf 100615985488019) (lf 119860995244116) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 122610245001371) (lf 141304358969585)) (node (lf 12819095707) (lf 141300197728441) (lf 141302345474257) (lf 3178833)) (node (lf 128104447402121) (lf 8560262142083443753096) (lf 1630363545496281130) (lf 14362386518))) (node (node (node (lf 1302673) (lf 16643981364) (lf 1302673) (lf 1302673)) (lf 1396149973103861798) (lf 1540282755513507862) (lf 827445)) (node (node (lf 119307280507029) (lf 14362312790) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187757) (lf 121510733455565) (lf 3547567)) (node (lf 106113677893785) (lf 15235375299) (lf 128108474425541) (lf 3473761)) (node (lf 102816082649251) (lf 5436448843) (lf 62129722712141) (lf 12483354682))) (node (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 66526426882121) (lf 2089087)) (node (node (lf 102814874558611) (lf 15301656676) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405471) (lf 123710025195727) (lf 3391779)) (node (lf 15235080355) (lf 56629748359235) (lf 13208364209916567142438) (lf 3457393)) (node (lf 15906250925) (lf 7449862223) (lf 1957999) (lf 1187892)))) (node (node (node (node (lf 1597603) (lf 10201563160) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 111225898279995991999184944)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 864792845495894168) (lf 136904298930377) (lf 70927023743073)) (node (node (lf 14832345237) (lf 17046683772) (lf 14832345237) (lf 14832345237)) (lf 35738356162593) (lf 9371950412022486253726) (lf 3375425)) (node (lf 100616656707747) (lf 99135754527527676485861384) (lf 136904835899593) (lf 3506559))) (node (node (node (lf 1122313) (lf 12214255668) (lf 1122313) (lf 1122313)) (lf 7084346957107568115856) (lf 121510330785989) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 128657088397396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844155546) (lf 990912328639266970) (lf 141304358772929)) (node (lf 14966841503) (lf 9445602264933595545776) (lf 8302034753247350751392) (lf 3424599)) (node (lf 8560118005452542083208) (lf 58829979607107) (lf 131407411962059) (lf 1089638))) (node (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (lf 1396149973036613654) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 6789122479188201341064) (lf 14630568026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105565801250972) (lf 1008927827197264028) (lf 3195149)) (node (lf 7084274890716363292816) (lf 117111478853827) (lf 130307766132901) (lf 3359079)) (node (lf 837765199746654370) (lf 13758980293) (lf 68727060930605) (lf 14362402902))) (node (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 53332287332377) (lf 14093889002892771967038)) (node (node (lf 120407194820755) (lf 15301836900) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117039) (lf 140202833862871) (lf 3424553)) (node (lf 1351717) (lf 56630687883331) (lf 57731273498697) (lf 3424633)) (node (lf 8707709976289488486564) (lf 14966989007) (lf 62129856897103) (lf 1015825)))) (node (node (node (node (lf 303109) (lf 102265856147496) (lf 303109) (lf 303109)) (lf 35737416605737) (lf 8855446076609772716176) (lf 132507192107241)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881811994) (lf 1558297154291458122) (lf 70926889590881)) (node (lf 4228112411) (lf 96718788228420168508112928) (lf 106390194929471084095471648) (lf 3506497)) (node (lf 819750800968704134) (lf 128107132035269) (lf 136905372803241) (lf 425989))) (node (node (node (lf 7379382255801213173892) (lf 14227767348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282388643) (lf 121510330671253) (lf 1024121)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (lf 35738222026805) (lf 68725987057755) (lf 1157564758318907584)) (node (lf 53330676293663) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 3359067)) (node (lf 58827831877675) (lf 129207314784459) (lf 1071986469458690250) (lf 1015813))) (node (node (node (lf 139273) (lf 123157516910646) (lf 139273) (lf 139273)) (lf 105015642841239) (lf 1777753) (lf 140754200363224)) (node (node (lf 7969822190145161560200) (lf 139652607492186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356211759) (lf 69825498701915) (lf 3293455)) (node (lf 2885984291) (lf 117111747322053) (lf 1062977070778040484) (lf 3506535)) (node (lf 3288703013) (lf 14832771277) (lf 130307900350669) (lf 15704580202))) (node (node (node (lf 12013756563) (lf 12483264570) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 119311441764553) (lf 141304358756543)) (node (node (lf 981871590655615122) (lf 16643981414) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866551) (lf 122610245099727) (lf 3178801)) (node (lf 125905692565667) (lf 118211393151171) (lf 62129454243881) (lf 3219847)) (node (lf 4228243495) (lf 16040714443) (lf 132507192090831) (lf 100065759117336))))) (node (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1712209) (lf 140203773485231)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 136903762043033) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 15704490090) (lf 10537361557) (lf 10537361557)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3408183)) (node (lf 1368103) (lf 1646665) (lf 57731139051561) (lf 3473789))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 14698602707) (lf 141303419347177)) (node (node (lf 118207768879251) (lf 13422788680) (lf 118207768879251) (lf 118207768879251)) (lf 103916399583387) (lf 122610379350171) (lf 70926621089889)) (node (lf 12819112095) (lf 141300197744825) (lf 123710025212065) (lf 3457353)) (node (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 59930564976683) (lf 13422362629))) (node (node (node (lf 1679533) (lf 835636) (lf 1679533) (lf 1679533)) (lf 3557072917) (lf 990910679573102740) (lf 1024085)) (node (node (lf 84628054252200188107194376) (lf 128657222615126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311925) (lf 123709890978005) (lf 3449251)) (node (lf 106113677910173) (lf 13624729795) (lf 15772442787) (lf 3375457)) (node (lf 102815948431523) (lf 981897982156300482) (lf 1941613) (lf 425991))) (node (node (node (lf 1319057) (lf 12214829110) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 53332287348809) (lf 8389500989)) (node (node (lf 10404224882845128286226) (lf 136354475212896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705591) (lf 69825364451415) (lf 3522841)) (node (lf 15235063971) (lf 8412670170696942895236) (lf 1612349146718330950) (lf 3375473)) (node (lf 12684992683) (lf 8707854109071898132676) (lf 1080994218402152620) (lf 17046757502)))) (node (node (node (node (lf 1597575) (lf 10201382936) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 101553310987325458780586000) (lf 1144046262788145326)) (node (node (lf 702645114753925252) (lf 131954281152576) (lf 702645114753925252) (lf 702645114753925252)) (lf 136902151184553) (lf 136903762026697) (lf 70927023841393)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 9371810785588483047582) (lf 9371954918371161194654) (lf 3522871)) (node (lf 56628003266595) (lf 99135754527527676485877828) (lf 136905372803301) (lf 3408255))) (node (node (node (lf 1237127) (lf 131952670539816) (lf 1237127) (lf 1237127)) (lf 132504104607919) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 123159530176596) (lf 118209782145171) (lf 118209782145171)) (lf 102816351084699) (lf 999920078253867210) (lf 141304358969569)) (node (lf 14966579355) (lf 141300197728417) (lf 141302345474209) (lf 3211601)) (node (lf 101716168319113) (lf 1663051) (lf 1630363545428901930) (lf 15033171973))) (node (node (node (lf 1302663) (lf 1015860) (lf 1302663) (lf 1302663)) (lf 1396149973103861782) (lf 1540279456911376406) (lf 696373)) (node (node (lf 101715631349911) (lf 139652339056726) (lf 101715631349911) (lf 101715631349911)) (lf 106115557187741) (lf 121510733455517) (lf 3383707)) (node (lf 123705863938201) (lf 8338874188302428700867) (lf 130307497681093) (lf 3490145)) (node (lf 129204361715875) (lf 7315497035) (lf 62129722712109) (lf 12886007872))) (node (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 31339772813353) (lf 48934106505241) (lf 1720445434923434078)) (node (node (lf 120407060603027) (lf 128658162139236) (lf 120407060603027) (lf 120407060603027)) (lf 140200686117051) (lf 140202833862875) (lf 3178789)) (node (lf 12013887651) (lf 47834058006599) (lf 1612349146650951718) (lf 3482023)) (node (lf 12684992677) (lf 100949364644900102929465414) (lf 62129856929895) (lf 12215001142)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 8855378520966094717072) (lf 111225344864161882050265136)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 1116998273120665752) (lf 136904298930329) (lf 70927023743041)) (node (lf 14832607389) (lf 96718788228421268288241712) (lf 1843297) (lf 3408193)) (node (lf 100617059377319) (lf 128106595147973) (lf 136904835899561) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 12482723892) (lf 40134926082057) (lf 40134926082057)) (lf 8855301943827497320592) (lf 121510330785941) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 131955623329876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846779546229620890) (lf 999919527894007962) (lf 141303956250849)) (node (lf 8191210140627843104918) (lf 9445602264933595545760) (lf 9445746397716005191840) (lf 3473751)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 131407411962027) (lf 15704563818))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 105015777091763) (lf 972895731106496662) (lf 141303956185273)) (node (node (lf 7969714099905612644488) (lf 131956025983066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 1008927826794610844) (lf 3244301)) (node (lf 8264866511433774596240) (lf 125907571876035) (lf 128108474179749) (lf 3408231)) (node (lf 1053937981860438178) (lf 14832738507) (lf 132507057873125) (lf 15033491552))) (node (node (node (lf 10403111059) (lf 12483084346) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 53332287234073) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 139653278580836) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117023) (lf 123710025162911) (lf 3457321)) (node (lf 55528357437477) (lf 56630687948871) (lf 57731273498665) (lf 3449251)) (node (lf 3288719399) (lf 16040730831) (lf 62129856897071) (lf 1187964)))) (node (node (node (node (lf 1122437) (lf 105564391079976) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 14430150867) (lf 141303419363565)) (node (node (lf 47832447000599) (lf 13422608456) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559987) (lf 1558297154291458074) (lf 70926889590849)) (node (lf 4228112407) (lf 106115691421881) (lf 106390194929471083827036192) (lf 3522881)) (node (lf 819750800901554310) (lf 128107668906181) (lf 136904835670185) (lf 1089588))) (node (node (node (lf 7379454313395251101828) (lf 14362001460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388627) (lf 990910679573217476) (lf 991333)) (node (node (lf 48929945346057) (lf 119861129461846) (lf 48929945346057) (lf 48929945346057)) (lf 68723839311931) (lf 53332555816989) (lf 3162371)) (node (lf 35736342732825) (lf 5033730115) (lf 15772459235) (lf 3391835)) (node (lf 58827831894059) (lf 120410416439491) (lf 1071986469458690218) (lf 1089660))) (node (node (node (lf 270353) (lf 125356540198966) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 53332287348821) (lf 140754200363192)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 53332690001999) (lf 3375385)) (node (lf 1306066984232058915) (lf 125908377215173) (lf 1044961022799544484) (lf 3539303)) (node (lf 7315267629) (lf 15906513101) (lf 130307900350637) (lf 16107233392))) (node (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (lf 31339638497305) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 1286173) (lf 1015910) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 140202699612375) (lf 3211569)) (node (lf 125905692598437) (lf 927851487757353094) (lf 66527500755017) (lf 3375485)) (node (lf 7449468967) (lf 14966972615) (lf 132507192090799) (lf 102264782405656))))) (node (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 53331750412361) (lf 1144046262788374734)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184567) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 12684861595) (lf 139653681234026) (lf 12684861595) (lf 12684861595)) (lf 9371810785588751548590) (lf 140202699579551) (lf 3424567)) (node (lf 56627600613411) (lf 57729796874311) (lf 66528037642313) (lf 3539325))) (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 14430134467) (lf 141303419314353)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276715) (lf 121510733373595) (lf 70926621089857)) (node (lf 14966595743) (lf 106115691323553) (lf 141302345490649) (lf 3490121)) (node (lf 89464347826477860678565896) (lf 8560262138234951729288) (lf 61030076604459) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 15704342580) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464596172608667668) (lf 1761367) (lf 1024053)) (node (node (lf 88520954929301) (lf 131955757547606) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311917) (lf 123709890977997) (lf 3482023)) (node (lf 106113677910169) (lf 14161600707) (lf 1053967672365564066) (lf 3408225)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 62129722712165) (lf 1105972))) (node (node (node (lf 1450129) (lf 139650191573046) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 66526963769431) (lf 8389369917)) (node (node (lf 102815008792731) (lf 15033401440) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405495) (lf 52232909938719) (lf 3195163)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 1612349146718330918) (lf 3408241)) (node (lf 15906218155) (lf 1695823) (lf 1080994218401956012) (lf 10201735192)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 954846693886673028) (lf 136352327729216) (lf 954846693886673028) (lf 954846693886673028)) (lf 136902151184537) (lf 119311307448473) (lf 70927023841377)) (node (node (lf 14832378013) (lf 16644014200) (lf 14832378013) (lf 14832378013)) (lf 9371806279240076607646) (lf 9371954918371161129118) (lf 3359035)) (node (lf 56628540137507) (lf 99135754527523827993837576) (lf 132506789388489) (lf 3441023))) (node (node (node (lf 1368199) (lf 11275305000) (lf 1368199) (lf 1368199)) (lf 132503030833321) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 125358553464916) (lf 118209782210711) (lf 118209782210711)) (lf 855787295844221098) (lf 999920078253867162) (lf 141304358969537)) (node (lf 12819095703) (lf 141300197630113) (lf 141302345375905) (lf 3359063)) (node (lf 128105521160357) (lf 58829979623499) (lf 131407546245323) (lf 15033475168))) (node (node (node (lf 1433735) (lf 17046683700) (lf 1433735) (lf 1433735)) (lf 1396146674501730326) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 119309428007063) (lf 123159932829786) (lf 119309428007063) (lf 119309428007063)) (lf 105565801365676) (lf 123709890928845) (lf 3227913)) (node (lf 123708011454621) (lf 1613893) (lf 125909316706469) (lf 3514795)) (node (lf 129205167055019) (lf 6241787981) (lf 68726792478821) (lf 13422878792))) (node (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 53332287332425) (lf 1720445434923434046)) (node (node (lf 120409073885339) (lf 131956697071716) (lf 120409073885339) (lf 120409073885339)) (lf 106115691372719) (lf 123710025195679) (lf 3375401)) (node (lf 15235113123) (lf 56630151028807) (lf 1908841) (lf 3506545)) (node (lf 15906218149) (lf 14027448523) (lf 69826572574827) (lf 13422362641)))) (node (node (node (node (lf 73733) (lf 11274715176) (lf 73733) (lf 73733)) (lf 62125695688745) (lf 8855446076609906966672) (lf 111225898279995991730552880)) (node (node (lf 47830433718291) (lf 119860189937736) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 136903761928345) (lf 70927023611969)) (node (lf 8117414157133615939732) (lf 96718788228421268288241696) (lf 106390194929471084095537232) (lf 3440961)) (node (lf 100617059360931) (lf 128107668906183) (lf 128108474212521) (lf 10201636888))) (node (node (node (lf 79790579942186610048679940) (lf 12885426228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855301943827497287824) (lf 117112149942421) (lf 1728691)) (node (node (lf 7896026205551422750854) (lf 136353669906516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855786745484361882) (lf 1810525) (lf 141303956250817)) (node (lf 1318945) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3490135)) (node (lf 8560118009301034107016) (lf 120410282221763) (lf 131407411765419) (lf 16107217008))) (node (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (lf 105015777091751) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738356244535) (lf 1826911) (lf 3162383)) (node (lf 8265006124671624773776) (lf 117111747289283) (lf 130307497435301) (lf 3424615)) (node (lf 1053944579064430763) (lf 15906480331) (lf 132507057873101) (lf 15301927012))) (node (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 35737953542185) (lf 66526963769369) (lf 141304358887647)) (node (node (lf 120409073868947) (lf 15704342630) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309487) (lf 140202833862863) (lf 3522857)) (node (lf 88255274414894044026257412) (lf 118210990497987) (lf 66528037642343) (lf 3473785)) (node (lf 4228259887) (lf 13893198023) (lf 69826438324327) (lf 92369177608216)))) (node (node (node (node (lf 1220741) (lf 109962437656616) (lf 1220741) (lf 1220741)) (lf 62126769446957) (lf 14698586323) (lf 132507192107185)) (node (node (lf 47832446984211) (lf 128656283091016) (lf 47832446984211) (lf 47832446984211)) (lf 105016045559963) (lf 1558297154224209946) (lf 70926889525345)) (node (lf 86441664369572614550798358) (lf 106115691421857) (lf 106390194929469984315408416) (lf 3547567)) (node (lf 1384489) (lf 119310502109321) (lf 1080992018976014504) (lf 12214902838))) (node (node (node (lf 9887797121271134814212) (lf 14630469684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550824099) (lf 990910679573217428) (lf 991317)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570860085) (lf 68725718605909) (lf 3187075)) (node (lf 53328528777241) (lf 13356277955) (lf 15369789635) (lf 3440987)) (node (lf 10994520702001000833058) (lf 129206509461699) (lf 1071986469458493610) (lf 17046741118))) (node (node (node (lf 401425) (lf 12214648886) (lf 401425) (lf 401425)) (lf 855785096552530086) (lf 48934106603593) (lf 140754200232120)) (node (node (lf 50031738724379) (lf 15033221216) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956087) (lf 69825498701911) (lf 3424537)) (node (lf 11208532131) (lf 125908377247941) (lf 1062975421309026468) (lf 3391851)) (node (lf 7315234853) (lf 14832738501) (lf 132507057823949) (lf 16644104312))) (node (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279119913) (lf 119311441764505) (lf 140754603065566)) (node (node (lf 6241361947) (lf 17046683750) (lf 6241361947) (lf 6241361947)) (lf 140200551866527) (lf 122610245099679) (lf 3309873)) (node (lf 774711505958748292) (lf 963880284776317062) (lf 57731273269289) (lf 3391869)) (node (lf 7449600047) (lf 16040714439) (lf 140203907735759) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p1836905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242033c0670465054e033823680cb01940a9415980ca056201cc02b007100ee015803a82ab01940aa43678062250a058c02d016102ce01680b2816b00b405a419b805e066a05bc02d016d0d860118360846b019c11a415780ca055a0cec02f03390666017819886c7008c1b3418380460d8a010c02103050606010818082ff00840bf4a3f87a628fa168c02305a129ee2ca866094f3050c13c831694ef01141694a75878212b2539c3c10b8129c631583f50c6129be1e084028edb09bc49647638eda1d8a536c28d14b91d7e3c0875e866b040c19a45d78bae176402346d78dae01220ffc1ff03fa092a270c4e10ce122ae25d88aa8ed71dac3b6874a933f0274137824f0e16113a0fbc99f055d07d60fb81f5049529ae0b48167055d29a60c7856694cf17dc3364a6583a20aba531c37708a9298627e868694bf166c32e4a5d8b2a1972503c6110ea7281c3a94a5b8b3a198252cc3bf06991b663bf87668bcb0adc15781070db1177e2f085de8bc7178c02285e48eaf01f43ab45838b06279252bc2d910a5285e04e8a1714a90c26097813312910c1e1848053060d295604e846d08991d663ac866e835f082c0ea41ad835e06b41d54a53881617b42bc85c90c21294643b82bd1115293e1ee8412949b09c416b824a94970a4c32e4a498afe1b1e0c586c70ac9262e017898a948f180417e8680948b16342b04a43883a11f421f4a418fbe016236bc7790dad28fe1a083c691af235c2468896947b23cc325884c94770bec1334a39945a112251bc6ab0cb51dd611c86388dbf1dd436f47598eb21e4251ac6af0cbd1c8e3ba87228e1b1c7c38645b98b720ada519c07b01f128c62f585bc945f10ec06a4a2d926a1cd2515c2430c711c66512871893eb11944fa4a298bd616ea513c5411272058c2af4a258eda1daa511c579134d28862328a1f86e2102c1c64a1d8b1e265a50dc41d08a1286616c866e935317c41b889a90cd9285e385824c942b196419c4a1386e2284622487350eb31db43ac8564941f27c4126474d8e9e1d32506c14313ce282e28c8a098e5e1d123c4c789140f1e2c3b247f58fea191c3f54a0585160362501c5ed0ac9280616a868093ff17ac340475793d618e2363c7590d8e1c2412545b58b6a0ada362c7570d8a1e3c33649fd8c1a16ea4fdc4830cc127e60a1851893ef062c2b3446f88de27d6205851693e71a5416f8983135927c63c787078eea1c1a4f7c78f13db1dd43ab470b8e6e1d3c38549eb801e00442a349e9844206924f3c09d08952796110861293c717bc33649af8d2e26ba4f0c28904c5277e344866c92cf0b644b3471d8f2a0c5c365c6cb0e3927761b889db8bee15924ecc4df0cd9275e20586108c331aa4205861893ab17dc2b349d3813a274616b824c939f12dc1a784428e071c0c3c586dc8da71b4c02449cd8ace272e4d0838c939318444e3c765123f1e2c48f46d185760c5a35fc6d1007d000635f800092eb10944ba42d186820f4c1b342cf85a2010416749c5883e12ba4e1c077016127061ef8360937f26fc416881f0af220a24dfc9bf0b1615fc47c49bf914215ec44e458584fa00d406245758aea22742c288288aeb15cc2ba881e937b0bc434149bb8c6611024b4c47f12d11c963b68724937314a406c49b785ca263a4dac2df0cdd26ce0c282628d9b1b343a98568936317e44a049af89be26b616f86709357137c4c789a992aa1122399c7750e651cbe3c5872e834f08840d345778aee269e1b88564934b14f431c49a3857e0a6a4d0c7530f161c824cfc6350b792676134865e93370cfc1be499981ee0ada2efc5df008d1bde36586f68de71dd4379499786ba15624cac5f10ac9264e1b8844892f70b9c4bd499184720bec158498f89be19c24c6c66d12ba1d124c5c20d00b1262625d85188e031e04380498792421bba371c74f0dc526162cc865a8adb17dc2b649838f1e1b14383824a93031c0c3c587128ee71dcc3ba871687d719c41f5866e92ff0b7c125477b89e61a0a373c77b0dcd25f636687890ce125ee11c826092f324d42b44977926a159a37ac6c70de925d627d8973878212d23bfc7810efd25c6240896f8d72196a4b6c47d0cc125ae23e865e92d3107422a496789b619c24b2c4d708a5258e279845292c3107c26284ae92bf0d6421e495d8f161e224adc4fd08b12566143865c8e1f1b343874727850e197a364c6c90e4d255e246865a92ab1ccc3ba878e92a71e6c32387ba89c717dc337437589c60dd42244951883a11ec22a494f8d6a196a4a6c78b0ea5252e08a84d307aa0f8c2e04949883a11f4229494387fe250a4a3c1d10b852516345866e9287084402c49418d5619fa49fc1a1127b1d4c3c586ee927718dc15184ae9273150431c49378e1224d63b6875892670bfc283868692630454158492f81ee12ba496c09d049924ae0c5824a9253157c2ac859502fd1b662de85c303e20f5c02346d38db21b0e01f86c30da5249e2f688de8d7b17b42b340018d7a0002492c54307861702491c001007e1af43bc86d092431e2c381491f8ea6159248ec3c10a0212b248dc2e50cdd24660c781910d83000402486c10ef61b6248bc6d9009124561a183410b7511c6054845488cf0d642204461922a11844548467115911862388461117d245645b88c908ba2392025c01f00e2041407c804b008d) (q (ReplayFast.packedGroup 6 0x2c004877096971d4c3094b49825202c2573c6b715cd29f631a8a7c8fdf002c006802c872711541fe841880c31224393405b80c2016c1c987ee968f01bc00f4231846218b25a2c6b915212d0e0618b418dca1ce259fc395067e060a59ec41f098a10fa59dc5350a760fcc0464b3993da269a59bc4050a712cd620e843e9667121c262841f15bd2bce1408af295b720e456d881695f708ec57d41fd83f207f40d24b318af62112597c28102860c62596c34116570f4c0c149bb95f2110a367c48d0b260d744dd855c807f1b3c01f4b298d961d4258fcb1f07192c9e20e847b08792c9624b87ae9647156c2af859306c12c8620e841f1515174e1ae8440843b08742e98612963f1cbc3904b1d890a1982055c0ab04c12816054848514092c6e11e823b0f151ba6374874496330b64552c2bb15492c5e16c8670962b123456f4b1394862be44e24afd95fa12b2588c5d50ab12c3e3d385c0961b10b411e8638893b12f424e4b0b85b22c2615d8a78960f10242e58610960b08ec581c5450c712c060c588de893b037c24e4aff806a0e3a57ec12d09650f3e28e83cf0a312bee0cb825e95f30414038801e95ef04142214af5868a0fdc1be4407926a15aa1b6c40706da0e42579c2d915dd2bc61e8823695df0af40a183168fd71fac004800d00161cea455c4c111552bb620e844095d7002c02c4ae980161d3a571c47f15c52b9e2c6895895cb101c28e4ae3815209844b48265047608f421e833f005d2b861ae856095bf0d7421e4add909217c44224adb8afe211256cc16703a52596382878d049a19c4049896495af125c5684ad591260b5c4334ad3911a17c44444ad18b26196a55fc28f157d2b3e24183aa959b163432e4acb8a8a071c2de4ac9801a002401745ad8b560f342d64ac78a7a17742af4ac5806a0e4a561c5f711f92b061fc8a3e957f121432f4abd8be2246a55dc40b08ea145a55cc4d70126252255bc40b0bde184255ac47d0cb5062620e847f0152114a0c3c189030e1b02559c55d0ab207bc0bf4ab183162752557c58d1546102c47c4aad941227d2555c9550cd9263e4c78a7915531b2c3ca4aa78b1a156a552c22104ee0c52551c59311392a861478662953f0b941264a9d8f1a19b254dc42106b20d3254cc8ed0bee23aa54bc491152b0a2c32f4a938bee2112491c0e312452a46248827e951f08843d14a8d8e1a092a13fc28f0cbd039613f80e492ef08ec0cc46e7831625da141c83f09b220f213fc6e7122d09ee13f828304f6205a13fc81d04fe20da545ca8b151a233c27288be951b136c26f88bc951723a446684d911b52a260e185be950f1414283800c8bcb07442f24a85813a113a2e7c8610b9e2172541c12702a92a062eb85ba94ff015c1fc8a7d8b861eac0e94a57806200b422a4a53902220342bb8800949f0fcc20a49c38286146a4cac9c31329276616c82e510a5270e338894714ad27062f685a8933704b407c499590d226b442847d78fae24042e788ee8097001c29e87bd0095251e1728670924f102c01a839090331004287850d80a61832284c50d00aa14223f2c051009a14423f1c4210a8618e23efc13101651f7609880b680c7249c470403d80c600f23edc7d9103209cc3fb47d9850209c43fd47d78b921744476404b883e14f41ac83c3088616ec3d584b30bb6012a3eac8dd097623423e9c01302da0f142e147d18f9e134c21e47cf8882044c21e47cd884618e23dec7f509961ef23e5c34106ae1f0a3e4c243005a00bc13247c7808603e23e1c5bb0f5617a23e0c16704bd1e9e0b087a68f7f1fe414588328f7b128c26687ab008d1ee620f83c30776128c0c1843c8f6f0b5c13883148f6b215411d823d0e791ece1e1834c8f6312343d7c5930cc11eae2dd81e70b851ea60a1828106351e9e0f1817e8f470b5c138818b04961e864c083148f3f1a3c4ec479d8ae2265200ac7b700291e663d587c88f2f1ea43e3478b8f461f0a3c0c79f0f811de63de878a8ee31ebc3c0474f8f721de23a1c7bf0ee11d063da874e8e7b1e9c3a1473b8f3a1d0239bc7970e791ca63d9873a8e3f1ec439b40598f321ca2015c7a10e3d007600e802a807b007401e4039803a00e201dc01d007500de02d8025006d003600680588017002c02c40098012016200ac7dd00291f263e980148f8f1f4400a47c38f9a00523e0c7c900291e2e3f180148f031f5400a47798fbe00523b8c7e500291d3e3ed80148e871f3c00a47418f8e005239ec7c100291cee3ec80148e6f1f5c00a47298f86005238fc7cb0029013e0278014809b013400a403180620052017c02f002900ae015801480a3014400a402d805a0052024c74300911b3e3b886ce8df31de437c415d8f020572388c7810e791bae3c087108dd31e2c39d46e58e3e1b9236dc74f0e811b563a7873687db1ca41f6415d8dd6057208fc6e9023d012636d8048807f1b5401f49438a8a251a48cc02712311d5e03d87568aef1a7c529441b8bda15da112c05f0449088e02f822282ef006c0bb440d80c2103201bc017006d103e030840e80d301a452744198062266a011c0231381105e01689c2882b01a420c438380620e0a1bfc03106fd0e06018838086fb00c41be436580460d9201ec02b0079104e034841a846f01a4209423380d2105a046c0690829007e00f808c811f007c0474091803e) (ReplayFast.packedGroup 6 0x1a7c484469d8d321a744464c8f80de02c258fcb1f0899258e2408962991b1fd426784d1008d192632488b8991727bc2b34c89899612ca643c5c10b76082c0e94c858fea002c004800d005532062dd8c810b7d320e3fa85f9150216fc3408c818a8a31fe10481d298fb191441d4c7b8fea0d7456f85590aba1f3c1f181ef008d31e61468a7b18d131de3ad86d508ca137c4c94c7589be26a2639c18b0afe15a2638c37108da2dbc516ca2d089d31be1fb8345078931b6120823f0e75313e0948c4e98d717244234c699086190c4264c6786060c043f54c658bfe19fa631c2f505e61faa630c3ef15e1317e046853098bb12042284c5b909e2a4e549884698b30a1c12f4c5787aa0f1a62ac26b13a12f2641b8835057a2f22629c12f0609314625a84ad021203e2627c07501f1313641b88330ff220d4625c27305ae2bba001c7f50012000a5e6c8b10c9a2112455c849179a211225fc8ab115a12fc4674c4983960aba1e8c3ef07a208ca623c19504bd311608882d298870a2415b816703313106098820e987f0c0461b4c3d85ea0bfc44882bb10f530ee2828c398c0619fa61bc6050d0130d6108860a980b1fd4005800d00121de25fbc2030369083e1078ac8815f02bc2294ac98fea2b22128c46d04a118261398c048c0f1fd4082804688d7181c02b860884a309c41284187804e061a20dc46b083515f62be8bf697d317b45f44af38d2e2bca577c6a315dd1f2e1a187ca8fa718d43e94c1f8d42307a26ec46509b92b8e20e8ae296171a5c585436d88ca0db253fc40114fd2dbe2bc8b6e97bb15145ee4b4d84722d3254dc53f15352b661038ad897cf15345f34bb982c22ee25a4c075169130ce1d383f1075530c63fa800b001200343944c2f8fea002c004800d0f152eb603a8bac93171fd44c54ac980162b22616c28b164930ae0568b9c98530b7c0c58bd093970e3448f87208b0f08fc31c441b8b0e106c1b889ca984f107431c4c2584720bec12f4c2388ca264a610c00f003d2ade2c58ab6983f0af43db4c1d85be2f4260dc0050eb93066357865a982f1adc5504c158d5e2a42247c48f087d256e212895a9827064c12f4c1185da1a024c3c24f130e068a607ca91003d30363ae870d12fd302e34b84db1359302627289928f970d643e547ef8516198210cc2190fdd25de130897704c9301e2158638925f10b449741a7806a0a040d34c0585be24b2601c3c30959300630685bc97ff004400f4bfd86920df25fdc34907052fe607b82b497ef11ac5094bf5926a1e443cf4bf38c8e1faa5f8c34306c52fbe2bc89d697db03dc2594beb8686060a5f4c57917b12f9e1a18bc297cb01e403b863897c7036c06c806f016d2d561d48b5507552f862cd82890cb92f7e2e385a8965724545954b9d973a098a5eec1d10b812f6e11f82410f011b6e36d879297b311b4509411b883a046a5ebc5410abd046e23e843c81ff0f8c08a804681cb127c24d811b01fe03925eac2f50d051fb63f6800b001200343c04bd38a7e15043c0468b8d161a744494b61883e2d844e247e78fce002c00680090e6d2f46135824a868f0eac1a383a6979f20e4424883d0af20dc45088bcd8bda211a5e5c6830fbe099a5e4c817108a20cc4248837106a21043d1c2210d521e8a5e3c92b1185008e1ce80228fdf087c369400380061fba5adc00316b52b8e0018ae29593000c56445e580061792027c003009d1f9600187e49503000c54047bd80061ef2026c003009900b6001802c8f93000c3e4405180060142017c003005d295e0018a568063000c01845df8006177a2ebc0030bad24a60018928808f000c0234bc5822a04241594bc387c2060a5e0c4e50cd92efe21e8443091e007a5ddc0030c6e2eea5b4cb690e3d2ef61e983c4977711f452b41d983b207ca5dcc1e303a52df65be8796976f042c19b4bb5821e05525d9c09d017d2ec62cc8baf8926196a5cecb9d04c1018635c8060975b04a405944e789b2112210dc4ff08a5068604d84e7089505d610d8175034126ce04989b2975713942254ba989121ab432f4ba789ca19c25d2c4d908952e8e357865c974312b420085ba973f180c28086868c431a1c3108682973b08340cc4b9b8d620bc43404b9984422e5e205861695db11fc576403f839e0ada01bc03f006d2e56108830c9727073c17e82b695cb09ac16e80a104991b4613582d70da1137626e8ae49723197c32d859505251c0e0608703049d2e3e0c58b8d86e2267a5c5c9210e89001e20f8442800b1c3412740038006001c0028b8996e21cea5c3c3230a692e16323873a9707248412749f589b227d25c0c4ed0d052dfe3a7863b0ef12df631f874e96f704cc09682b296f31b2438d4b77890a2dd6148865e96e7105c02a837c96832d0406047b784421eda5b8c6470ef12dbe1b88a0296db036c06b8b6b8246055a237c993141211ba5b4c64b0e752d9e16a86810bd628425b2c2ed0d5e1a0a5b1c5d100292d861fc84b296532ca418b4b5f86fa11625aec12702ad2cd635489f488f311e459a4b5b8bba176c0234b59889a28b42b44b5793420e42128c18b013a0dc42bf803514aa1cd439c86f50dca1c340d280c3062609421a3c34707e20e0a5aac33f07052d4e15881e5056d2d4615e8a8e827b0b2409e831a969f107c59e84c515f212bc3dc84b2969b0bec15747f18fe2))) (q (ReplayFast.packedGroup 6 0x66c12e825705e20364193890f1216239c4178891102609ec23b432788c222dc1938777126a159c5e644c18a0212c202dc23f00b6107c49c8164835323b446088eb13ba226a0b2c7f51479016e02d801302ca16642c6836482cb016c00984730b1e0d841e98bdd0bfe059426b84fb03510c9e13d865083530c9c0d48cfb121e2294465857d12090c9e488863f1175059602d84730bfe004c2c7836107a62f742c885550a8208fc02b82d50ade22b425886a5055617ac0b8819b05ce06140b28327126a13040d445ff8b1e14042ff88ad0d490c9e3c883270c4b243c320884c864f1a2c33741a991f618fc458416592221904427405b847e016c20f8939047e06a402d841f16c20a7c07782ab0c4a003c19384fb07f213ac5ee8aaf073a0e842ce835b087e05940234b3583161b12557c7f50b4322942d0890a93ab190c4774327847e06a402d841f16c20a7c07782ab0026003c25683b507ee060c0238cbf073a0e842ce843f02cb0c9c0b28638920f244c46584df11cd22be46f84df11851f7648688c709be238a193c05700aa07cc0a98321064e0b9c5f1801e80b706a43128013069e11cc2c98361115e010c1e984fb09d62f7402d44c193aa15ac44f83711189016e26b85930b2a00f4007856f120e1f7422d86590982016c45285a19226232c48288e711fa31dc5b7405b8ade164c2608cff00b5130659a88c680b7164c2ca803d047e0f9c02b800f05aa15bc2d084c101222cd423786710f1e1e443c987230e6627b4512874d00b6112c224809312a6098c0698cf9026e028404f8aaf06e20dcc48c89d5113d2abe46f8aaf0a392cd648688f912023414551c5f7142113062ca859305aa15bc0c2819b05ce2cbc23786710f1e1e4c399874d089213041b886c5113d130644488df11622a8c2608b3488df23a445388bb11fe13042374b2f921a23e43628900920f2cbc6808906965f229448588cb120a23f45f48812920f117416a85a1120e19c43c787910f2a1ccc51286cb089611246828b2f05ce33e404e880914a7294c4074b2f979a0dc444c887f103e2cbc4004d0591f20dc44504907914e243448388ff17d22052681c19b02e1340667f890d0d1e238a67fc68d19fd1f7602b80551a020c343ee828f0122035a680c2e70d762a5267fc69f11d133f64868691111933ee31d88b78c8a22da457c8ad0c4a004c1b086a507a62f7423548ad8aaa150411f8057002610943ba84ad095e0ed4155836102e2165c0cd48a98c862372312c23f00ae004c17d8501035218942a085930aaa165431c819b083e05c41b082ab07a612c2312c50103520bb411f800f08e62d8420f82ab053e03bc2568639076a0fec0b28beb0cfe1674312447388e6192447948038d421a7c44244738c861914457445d88e6117440184691159117622e8463101111ce45f88a908e620122d0c645115106a611f88f10a82155467b8b6106ba0d7c155829f01de16840b88047035207ca67cc85510c6218442f857710b533de67b8647121e18fc45c4cf7909a212e31d884a8d4b004c1b083d307b20dfc20146998d32242c48786a511cd23c6478863d8c8218f2478c8f10c86243a125c919049533d66028cf38c861c7a540c04707762a02678c12f02520ada677c12900ea02da676c4cd148533ae323884e9807036c53d803c97fb10ac60146298c66115422983fd17f9080620f8b61147e12ca0f0c62d0c5208040f0859100cd1a2e345888f0d2224420a0c05300aa182a01bc141028600da491c0df124533a6052807e99cf204c485892711cd3396017826699c708ec026428581520a141324ce182aa0ce266fc3010606003266ec4410f9e007a065c443019610f2293c5270a4610f2667cc8d087e333c00f4cdb858a0c5a66cc2e70561335e20081330422002a66ac62f0c5207ac03347738786321a2c4c00d0012002c3cc447788ee16243b98b2e846b06d40d981e90469334e301868699a3011c1af843c999f010c085808d0a6533362458c8d087d1dce3b9865099970bec343498d931a146a0b4c16902c606c2664c2f50d0115f62fb857c8c4f291c34085ff0005189602b8055008e03ec1e0862502a6178c0f946258c4e18940f94cc79486046c08883e1008d330e66184ae998b107c4e28cc3895a03bc1dd804699830a2c1448038997f11f450d4cbd8b3a12341448660997712342cc8a36965f1aa45974cb982f2157265bcc8b0cd91b162fb86c513a932d620e8cb0965f08845974cb38c962302658ccad119532be32188c0978f215c5e38820995b191c41e4cab839a002a654c2cd0596011a1d7c3af0da5143602a850c994f231c2f688c2994b0b9c12f4ca3838a0aba31ec63d10851fd63218647108503fe3fa80fe96b71fd45ad45e58fea1792540c7f51501002e3fa800a80131fd4004400d8fea0032543c7f5150d177e3fa85de8baf1fd42eb40398fea00e201dc7f500750d9e3fa8366808f1fd40234ca18fea13342658046993f13644c94ae98fea00345744a418fea14042818a40993b1a0410782669937243416f888c96032c0442d4c9985be09323acc5f10af21d6264bc5350a720f6c0464c95940624dc1264c938fea13cc3bd867f05fe0d9c2288457085202c2575c7f5001a2baa648c6d90c21313e1fd8425096a256c256869b8212313a34ccc910d321a6c4714c9191ca) (q (ReplayFast.packedGroup 6 0xbc2a586a500b62ff41688a41063f10b453a800885a304ac026842d095d06064cd8d1106c100be017805b003a0b443eb841f03020d8c008800916c2100422e841b063d0d8e017805b003a0b443eb8363061e0c2c20f8473073a0d4c5e680510fca018431e4473965a12cc07c804300822fac6434363805e016c00e82d10fae107c48e8b00863f2cac23981828303107c25684af165a117420d402f80b6007416887d7083e015c108820904062a2448a8b2b0776013c1ce8395073610fc22e806f011227144a8804706c61444478859d030207cc01786b9063d0d8e101820905e600bc0c0859d09810b46168868b15120d8c32084ad14fe10045f88473808a32021b1c2d108e6003425983630c6634460228c86951308445448c80803b059400e854b0962107c1008d0f855218e2685c7810ef21d0c3a0801500b21ca434686bd1a1327bc2714cfd97e61de25a5c2210d4217b42e48b4a99f700340048b7c97db24bc67f84ac965f00241fc80d3885a2fb200ec01d1a12059402d80d309620d6420f835d09822cbc1878057009e28fc1be8cfb19fa1444244843f08ba080267eca4308fa01bc22a4cfb99f632fc66fc4890ca12cbe20f82ef00c2194423e8bcd165d2e1e482886511fa2ac44174ae9864a2e1a4cdc3d306820d823cbc8750be221e2069c01d02ca016c069841f0402007417881650a96016c31c807b0485034e179854b1a16034a193c8e311be238442d86bd1049034e6848ae90a020034004879718090076684801d0616015c51f805b064e080c10481650aaa12c41ac835f009e034c259402f811200ba425ccfd10961a84449463b86e21d62069c0ed005f011c16781f2803b34240b2854b00b60b540178359083e080406e845d15d21404276863900f603e4027878b0ef20074016802b0ee2040c18282bd0d46095414d8c6701a61bac3f3871514f100be0b285550a96016c0178501147e18ec6858639096601ec4cd80431646337c1214d0b885610b4520c7790f2f19143cb463b805e05942a58d090a0228fc02d8d0b0c7212cc03d82430602301431d8a409a1b220443f888916de2232685c42b085a2df2684c055147e1a2a683c2bb053512c62588c7d9172193442644b18c8e31f2017c05b005e12c4215842d064e013418244b1895e12b40958a3f052b015c182402f82ca15542a5805b06062ba431b842b085a00bc00e802d19fe098c258845d01f2010c081836116460e742cb80d505292ba631c84af095a01ec67f463d8c7a2ba267fca3f0682014267dc41f19ee12c267cc90510ca213446588fd102617dc3b689f10ce933de22e843e99eb1adc3934bcd89f600340048a56965f114c50d8003015a0dec01847778eee2c5a561cac312092c06006800919e9200e401888d0d46238a557c9d50c86277644d885d11da23ac46088b710151f1e42486a1106d1af60c586bc8c8310ac216805088e7003400487c706c50c7e18f853a88bb01c422e43659216224435488e6864f10ac216804e83973404489890b0d26239a02dc05b06ca1f5c005832702ca15042aa81ca8677244c485869511210c9e02d83650fae002c10182090422262c20f84730a8215541ae85bd02e2190451f823b040212b419381070206135c260858d0b2a1244329865908fa122419d86991273229448288fd1196242c40988b710c9240e47c882d1142218c4088b8f118d22de04e8c708faf04cc09589c48c83107c007864104011dde5548af28b1f1f5c3bb88f288e711cc2a286a488e7014c1b2841f0026003c10080f908ba010c20d818286cb016c009836508e615042aa88ad0396002c07a8133096228fc1dd81d106c216f42c7860c839708fc10681cb02e122b617e82ff0015212e3468cfc8eef24142e3890a86cb016c1b284730b2633da352c211041216f234cc64717910d96009836506c215042aa804307a60c9e193868b826604ac2584327801e002c4c580f9041212cc31b817083af0c0c180800a80b7016c0eb8327073a015420f800f16c2190621f845d820a03e2193c05b064e075c320845c8ca316343124641883e015402b830f0c7f150411d86388c4b16842ffc6470b23211441e8841109e212441c8c7708dd15f62c684c18c4a1186323884a88bb015402d81d70026003c0c1804301f22d821dac913120a1b1447e432783ae107c02d805700aa003c280891d095a2d841da83f707f603e4082832708370e7421f4327883e004c1a781830a8210fc22e8461064e194c33f43278c7208ec33f83050d660c9c260890f114a232c48288e711fa102c20d44c18c7623ec4518903119223945b784778ea615da237c845107a211c5b7883888c3150431c823b0cfe1ac4182445d92b6309c23f823b082d075e00984730a8215540eb83b507432c8c67b4327921218ec485409181ae0364085809084f72c044124257884a11420ebc4730aaa150402d805700aa004c0078257061e0c2c11d8cf716460a1c021804501f212c426b84fb09d610042dd81d702e2061412e80430b26165401e858d001e15bc2d08d01165e024419380d708b609ea193c45d04f709ec32288b30d8a22c213dc46f1199095e23985550a82016c02b80550026003c16a856f0a02130425680f90c6e1094021804102062c8c1b0839d07420e541cd85970b1e14cc20186990bd6180c0eb8171030a) (ReplayFast.packedGroup 6 0x348e43d8d218c8e20d268fc6530cb21a0c3408a410a0614043028d0b1a3b0024005824286cb200c1b244a989522242519c63709662bf45194b818d5a2e02645c18b1916246a68dc5f114312e365268b8d0e1129360c58a4c9a3308ec11e877884af095c53083ff06f9287e47e88cb1216239c50f88a4976f11cc5db88349a2f0b641904d15926a269a689cb1715a619b2688c84f1a1f20d458b883691772e1c4f788ba9a172b24001826499fb0ff41be4cfb8c8e2112679c5c90c2518ee48588fd119622941ce863a80eb01d40164c6b98d6212256acad510f9338e3928ac490d30b7c4344947928e19b2643c1e10b792e861e08ba08f4732ac3d1491d923a1172640c42500aa247427f84ae98ff13ac277891d095d30f611d823d170913ae1e084eb09591e8e2de820f0f4618325f9c20f04c92fc646f89a711312f3646189e71019077630b81dd0c212ede1628868866b041c19a4b8d926a31ca5bfc8551326217a5bec637032e099a595c111176d290651f8a410a021a12591c545160301bc016494595960eec4cd85bd03862512565c5bb041617024a3cacb0be2218c4a38878959721d44a3885e923b014c306891c951308f46714a7f89d2286a53ac64310b929ce114833294df191c4204a4187f628fa4e5c86905be21424d1c45500de295a4cdc545195616f24adc545038e170248ec0e901e624740234945808e074c044804e91e312b447884b2923b2b2c0264909919623f44c988a491e304b422e439d90f60b94432439b873a0e6c29848bb90f623f448288650bee246a345cb2d03060f7c256435590f60b64448429f845a18b200ec01d04b7096c0b2405b80b617c42f788f680b723e42fb8900805710ac425868a803b1304015801d07be22cc1aa81650a9615542ca8b23083e328402d829e86ab00741ef84c1116600ac16a856f02ca152c2aa85951646107c650805b0eea18e4120823f1a15054e20f8cbf06aa115202dc2fd05da054c02d48b38b1a16640c148b18412080c0f9484b85fa1404006468b9a1e12d231ec1c90b81016e02d86388743231426f88e086ab13ec001402f826600ba187c8cb109a21943b68812860f14043018a6e84af13f412b429f8d4a07242de85c10782183214ec12f0005016e153829d03e500ae00e83df05aa05942a5855500b61a94183802b098216342c98b23098a10ec65081cb053e0c3c18483210c8e22c2190c84f1092211441c863b10790c7e4388851103621f441a886b10ea21b43fe818b09be11945c6429f883e1634352863d0c721a2c14f83208057004c0158a7f02660032011c43900450c1e02d81650a961a942aa801d07be0c7c01584c10b1a1654591841f098a1334650863907420d5417a868b060d0d5618284c90c8e30f41aa44c9979221321d0c303053e08ec190c23d19f90c7e251867d0b750c7626284b0860f090c5198973001100ae2158011078600aa02dc16500b6096e1ac84b083b31324023405b80b6007425081650a960e84262835d087610e40ec84c10ca204cc27d863906fa115412d8417060e0a3c55f83291805076600e83a1194210e421d84cd02ca0d74262805b026612842aa854b09fa19ec28084c10b2a197c01e831f05e60c74190800b03b10c7e31c825502662d7418f405b803a016c008842b068200aa19dc84b067522c645288cb11fa242c31d8912911f22cc45d84e31161016e0b2801d0742131421c805b0afa13040e5835d05aa194412b8369111e229447e890b0eb2244a447cceb0c8e212442287591071016e00e83a1099a059420f854b005e016c2608639146612d451f83fb00ae19fc35783048fcb11bc42447d7920a229446588fd16de242a2bec57d02c9016e180805a874305942aa854b003a0f7c1d047a382e2013a353cbf318091a76353869d12121a8444746a79122243c353890a80b7016c14f86388e9f190c439463d80aa014c31e860d15951a2e0e3800b0a8a29ca31ec12f0256013411e807e8c471a6443d8891109a12a615d835488e70afc15e88368837106c47386971121106e348868f11090d860068009180a002c679435590f6239c432889111fa242c3d1882e863f18e41aa8077063d0d5605b831f81aa0a4a14fc23b047a014202dc02f147e0024015c02b096900be02a812b147e12d2015c109025603e200ec05b003a00ac0b2854b0aaa1a940178359083e1f5c1aa829f165e014418f858d0c1a11cc2de429f86aa1a944978cc5138a01440e4829f0b7a07cc311860c86ab107c1aa867d0b7a0a9c31c4355883e271415489a4805f00740b2854b0d4a00ac02d836102662cbc017859306aa2df2017c361026600ac00e81650a961a94254805b133600bc200800d08360c7a254c1650a9600ac00e83610cfa00bc2de84a908e70a9c4d243618056007402d8bfd125e29020c0c647109100be2dd85bf0c660aac259402b805e06041ac805b06ba1f5c00e854b0d4a0d3c1af802b14fe002467e431f80122dfa015c41f0d4a0b542b789c5095a0c7c06e845d01f20f04015843f0082040c22d8c7f0b7a1de42f583610e861fac4d186eb0f1a25143a7841b8b1a18321b0c5eb063e1cf40168031095a0f044ad86790bf21e64618808d002a0dc429b87f10816272a0c0c01d005e152c352805b06c204cc53f800d0302164c0998cfa86c710945e64361803a)))) (q (q (ReplayFast.packedGroup 6 0x242a59acca905652cbe460864b107928b64d3837114591286258816501a6328400e84a50942291c1ac8023038a0cde1208b7118d90cc619b8655066106a632181a911d524ee435881f113a2154526887e838b08fc0e282b682a711f40a9464d8c9a22e212dcd0d1115034e12d80d28e870d640b246cd8836244c47486a311251836321888687a72cac607439b8cda17dc44589ad10c105be2158afd17422b2c00640d3803a008c4ee84c102de1a24069892f095a326c1e988b30d06072c306839b17da28fc596823f038a015c2aa87428c1b008c0e483d31166007419d860d05962992152c8410c962372069c02313ba2cbc56080d3171208fc59a416f8982277401186cd02de312425684af17da326c49d8a3f054a07b402b81650e87152c2ca87428353230444d88f5035231dc46e4c49804605bc4ee86cd158212cc1518b3582ca291e2a586388f471aac52347438eea340a0b7c6cd09822774011801d02de2fb464d823f194505be56080d315fa05bc2808b89047e3124005416f8e8608fc157816f0c711d0e56080d309ae1d045b480d30e8615bc2a585950eea1ca402c8b350f011b3626089dd004600743668b2f125e12b42578cc3127603d415281ed0f46347c34347a387a622cc1e0860d0a8a1e8a306c3d311660f04027860d0b7a152c5b44b2f803a008c66f857d0d9a31d45978b8898eb00740118cdf18ea34a400e802319be27741fc85b9180218e263ac01d0046337c4ee854b174230044d246cd8046007453286cd13fb24bc5c446cd8afa00740118a65098227744fe8b8109fa2cbc3b887290f32005439d86cd18e9349615685c08d9b0d3c2b7854b0b2a164c4d2877500b21cf45ed840b08ca0dc40c5838d0d9a1c824fec01d004629944fe8d251a53034c5b44d2589560ac41208b6893fb15f400e802314ca27742a58ba113fa12ac15882b30482073c02686a69a4316340b24cdf97ba12ac19a45b98c6a12ac2dc4a65847e2992600c2410542013c6004335847e0cd2597c503048203dc5c98b2e8d63016c336429f8c021ac414f4c9b895a12bc1e980ef008d32060e2817098eb192c38f49cd8316273250fca1f14ff26843eb49dd883e12c24e3cc9b10c5251644482df10bd240e5bf8856866b074415b431f93ba23ba0e3c78f13da1f5a0e0c5bb159618320a8c64b11e5008e0b284c10b26165401e858d0aaa152c19a856f0962107c0a880230876328426281cb063e29fc129863b123a240c1478abf01b6035c196832f028e02940f98a570382071c0a9805b06d2205248ec87b11fa242c417884d10ca0e740c585f1123609b44c149039a421c0e3238849108a205c3fc8833031617c413a82e51306246a31dc1cb04a618ec65686470e0620e42328840902b191c41c8849108a210442389c70aed0c7e2c684c50b2a29fc311415189620d7c20f84c10b2616542c6854b066a15bc18f815119be34bc21f415182a2116c23e84890396094c38188e711fa22944858c7511951c0e6568647107221244228c751081094e675891282a3107c6968ba1011a10fc040891d138a135c1298689039614ec2748151102a233434688fd114a20bc465884d10ca1c0c40948cd9142231c424881108da240a40ac8151199094e20f8ba1123a271426b837d128a320422a89a30126266c2f58d2511fa20bc4898865073a062c33689f104a53496675866d0f1e27b4323884518ff205c4fb8832928b107c5d0891d138a135c040803d128a1444093813118fe0a3c06c4c7f9a52349447388fd114a232c63f89129a4b34a46568647102a20e4422884118ff11944d44945883e2e8448e89c509ae020404686b918fe14ec0a78151003e00244a285eb1a4a23f4452882f1196244c4268865073a204c1b8826d142d349665688150cda1e3c32388391672211240ac8ff1062229c4278867102a1c0e0c5803504da02742368702863f12c41af84c10b2616542c685550a960cd42b7833b063e349469888bb122534c6690864708e621244228817106e2a3c4194d2f883e23c41008a3f00aa117266fc59308fa337a692c54b096229fe20f8d2c863f107c5d0837d1a5a0c7c23e8a43190229fc22a86390d76105c4f9c0c90cbd0c7e20f8d2d13e61244244831f1a5e13224f9c41f067634b45d082cf0ade10fc48e89c509ae34c4039824302da16f42f5860d040a07cc023808b1a4a23f4485882f12262244432818b0fb227ca692ccad1a4a26543c787071a6621ac59c88749a67191c4228817106e29344194d31883e18e2697c647095134b631c8d2b847608f461e87789a4f222c43088f7151e20aa4fecacb174227f2692c87d11fe2434418889316a2219a68fc5b30c710cd619a81649a3323ac45bc64b10890cd626084b1083e00742a5858d0b2618e468c86af182a1a0c34084d70a0613f428083350e4e349465084a31a4e22dc49c487790d621d443b8878866b1abc01186591a3e28cc19a84b2916f1abc00e86810d06140427e850309ae305420f854b0c72164c2ca858d17021c9c6928ca10946349c67d88b71a53228447188c7109211944814d279596256c0048242916f191c41c883d0ff220cc45b88469a4b107c21f88f100e6290412186050015346626084b1083e152c31c85950b1a00745c08d231a4a213468c84a89a4b30f434c487790da1ff442888b710ed) (q (ReplayFast.packedGroup 6 0x18046364d6990b629344124d679186231c410857b0f8d1fbe24a87ee9acb191c3fc4d639ab609cc3fc4bb995962ee42e04d6182c6156a6afc2911649319e3238c6695df2bbc6aec98113a52a8635c84951541274e13989d29ab709ac13787fe9a9f353c4714c6d884a120c5af812b025e31b425a4d3d85221982673c57f104d321e4228817107a20e442087bf06e2102c01a8b5698c720dc3548840878f004421683c7096930f61108bc9923e1d9430b4a7f95522c2a239c4730c7733ec47e44738afa13042b7816519b2164c2ca863b1a7a12c46a88c3d08e6229441788cb109a239c1b88465095230546438a7f19cd11ce260816519b212c46a8857d0b2618ec2398d3d0fcb191c23bc849108220e43f28477108d11ce2be84c102ca18ec61e8cd9096235442ca864710922f2435786830cfe180c2394c3d8982059466c84b11aa2107c2be85930c7634f42ca856f1a9a0d9461e887b1216229441788cb109a239c448840b06e2119415d82211ab2124421e84411942021c63187d7120a27b42f687690c2d318e22c8ac702f61de261ec4c102ca33642588d510afa18ec2c98d3d0ade20d43238839107a22ac49bc371102920d620f853d08b230f431c47c781a624dc5e34473906a205c4198c6308e61f1c54788368f431e845e84d5992160884473881319ce2de65bc87a88c7713040b285930c763524258463b898205942c98cd90afa12c420f8d510ca218ec29e84591a5901b616b806c895312a443d4d3d884a34f4260471f80121c7a6abc20d0339355648585f1122523be47785f111e9350e1f185e8971b27b46a180d28f6721e4463882d114234144318b8d111903e63d980f90701354e341867f052a30d26a8c41f098a122421e4d4f904a216c5a8888496af2d5c2b24d3d8d36194c3418c4f0cfe34f461d821116bd321e35786830cfe180c6434bb380122eca6a6c6af137900163ae8275013a00126a5c9811499352623e869a952b125454a49ab86e226aa34dc4250d36114a6a3c4651421229e00880b08d37114457a869a8bef227c2fb88a695332a6447a4d438e0e27b46a1440f90f622944178891081e21926a2c6a310fd350e4d3893a989f19fc3418c4f18691a6e256869b09691b6615e89e50db219a21e3c3fb078d21864468863149a20b2415c8f711162184526882a852b015414a4d2786021a1a07cc05500220ef407c84b494a3294469346b38d662f52627c3ff189d116620f84590bba2b1c0f1c1e3124911661e18bfd08b21cb269bc4cd19422d6c56381e30b791eae1e087aa872f1a0c10884251a7a0e5c1b38c4f000521ce43982bd110d2d8e004800b16c61c7a643c2f305ea3012624c5690eb61b544c9440f86e22e321ddc2ff009a0a7e216840e846314f462441d38a7a17e42ea83bb1a6e16f44cd8c8704620a7c0e942bf8fd60afc6424d4196122132003c9c5000e04ac22e4d079772157a607c3c11a0d189e11c82fb0c4e32725d9c00b001a1c7a14ec4fd053a3502252c4a5181d188644888e710ca232c5d98812853b109469a8397181a1884300829c9a83109427e8d35181a18843008d3d16bd34fe18086809a7b13f4097812b1a7a12d25d9c143176534f61cb8c6c9a77140c3534d3985fa13540274d379a6e140411b43bb808601141dd4d378bf219fa0b7c543078605ba69ac4fd0cfd0eee1dd80468f6710ac3d94c83814a00b21ddc3bb190534ce47880069a631e3c38386088e3b1c742714d2981ee0142247c41f091d346e0458b3c9a0f1eac62a4773883e03dc120877295e3242c4488d1b10f518b63168af10b7d320611f8c8099d308fc15a4cc584120ac23f8c00d0fe1304e11d8c12805308e41738ca900511dce0438ce88bcb151462485e500151cb600985430ee517962fe899a8a37150c1e187aa82771cb409d44d58a8a08fc2f2440f8482135209dc917081e04ec28d4c5599423312575c00915d500a615882af01de00a205fc093017d1ece2a187b28053072402340278052009c2b44119815a0ddc018406d9a0e315408c806d123134364f789f69a071d8c3c84459896a04245ad40a3814600b21cbc459072e114a4ddcc65194226ea67fc083030d337e15f829899b3154400e4c9b9952326a4e3c6710cda271c2f889449987016c3374ca393da1f5c32387e4993708e466c4c7599422d82632cca1138930362808c64956322941b888ca92fb0be417b800a915f062c6068ab0874325744be88af09c60e825fcc24117f12f6e21583c3069a16ec497c3ff0381135607b892f16a60ac425a8ca103b204541ea84d4977f107c6508bbe93b31e9c4ec817e898f08e45ed41d9898e0762636caf508b12d7e006800316bd31261e085fb0b75303e5a98ca0844b1b5c37d8224980307b416949d983da0aca4e6c53f0a8200b2250c42b001a03d425a401d803a12c222bc9d915a9034e41088c313ee215a011c647108d00760b284a108ae007426086870bd6188406984c50872107c1a7856f0b2a164c1ac8a4704ae008c11f823904822f6c00a87990e7a1ca43b8805908ca102c1b889cc88af059426080d3098a15f46508439083e128400e854b0b260d640118c01181e03dc3128457047e291a600c63d0392129c1e081c516a630041594457806200b422b4c0f896a07145a9824119fd07960f285c0974327544854b718302) (ReplayFast.packedGroup 6 0x12341768681139229ce2f589a6916f2f543578d4d05e20a1c27e86810fbe2fca19cc03117aa305435788b7051a28d45d4847d091a08a400687e71862182c3f68589139200543a0867f013a135c6384229851a1abc1798a7304521a0c19c810d150522de20f803117aa3054357878105e6013c5c086830d02135c27e8205151a0e04615831f08ef0d64559431f92720c7c45b864b08ed30ae20f859f153633642518443087a2cac32c8ce0951b30541a9848d19b91e06575800d0fce30c430587ed002a1d041258681031609d43ae82d5151900c65ea8c150d5e303465d8c2b14be002c5758003001a00244e487e70062054c3cc8c3112ee00143c0497785e20a1c4bb400586e231cc0c5800497ab1abc2818bd49ab322444178d59114936fe1ed82329b7b1adc4ac4d7b8e0e366a681c053009a090453b4c1d91220b7c4324bb3909a30744484a779af60ada290c5210a46196a2ecc1c90bb216f2350c04314ed17462d48d030cdd15c617f82fd115a35c4263800d176600246188c0515d600542e886a10ae11e8625a80f7055236d431c42c585fe0bf416a87eb115a35c4263800d001230c46028aeb002a0b14110818b0d421e826ddc3f10a7136be6238dae8bef17dc44e4daf800636ba623c289188d36e61fb83a29b57202c4094c298af62792486c33b11fa244c4858891105e21944828dab13de092a47fc8ff121a224c433884f10620b14110818b0f411b9e47e891312162194614882f1aaa1c242bd86e69b6f14fc2a0804e9b6b14fc2a0805099cf179c6c74999848226622bac5751136339c4754db3975a0ada539c28d14e536c629e81c916b617026d7c239051227844c582609b5b07bc2ac83d7008d202e321880a99cb161c11c87750a7e273467241ef8aba07bc2ac4dab80b626d26bac8cb11fa2294409882f04a22192250c4a101ea0a7c19a804c8943014c02a84a092670a4453d422d80aa24cc17f8d750281055611682ef02a936a602180410bd1369e47e882f10ca062c1da4a5f851a1adc52f4d6990e235a44424d9f8b3608922c3c5410b0d331666282b4985323f44268891105e30a443240a588a611440528377139a161c52b4a6394ae02c4531471d91fa239c409889110ca24140a1827305be1c72581c23f160525161cd89450ce13656212845108a636541bc8d9e9b271094228845315ea364a6d2c7f90c8e204a6d1c86507b3191c41943a987520e9c1ec823290d3093454f886895931674112c291163902461128090846b2b2411a4da185be260a52ec28914b9367e5a48c57896a315c257405d89f613fc005805c988f08e417b8c469a1334244ed4d9d84d609c440b4d9b84d609326ccc7530495365e0be855a9b2b10942288453068a364e5a484b49b2308140da4d8f83e20b4a199c98b04c5055619c8333021a05524c1c9830cdd23d647a88ef0f3d19061e08641096536361478b249b171e8c3558c0d0ce616226c2c891120a219441785ed0ae12f4e17d8c128f171b3433643bb8a060eea394c5410a7e2f4c00a87410ef201643c58d850e51179e02185e69a73242c4528d391209179e02085e69b0b17b42e48d849b1334e443f4d878afe284a6c2c57b0496360e3a989e49b03157c00e855a8b5b2e4c5cf8d750b1106fe0df85ac972f15e45cb4a3b97262e7c6ba8c30898f2b2400680030fda131c51d4d7f8f461aac6068d71185e140c3414d7d97262e7c6ba8c2e9af72d4c0ea4219881608626bcc865185a229210cc2190c2d249e1b889269aef1634588471990921e8c3558c0d0fd619ce28182ff0d050c6e3098719063504fe09f851886271e3c3b487490a3a19cc189861693c308e44f0409f85be09ac04f4d398bda102c5b78579140d1c7e38f8d7517662e4e69c824101ee2e4a6bac0f5066a35ca38fc2fd115a0bfc006871e9ae7014c28184a1077535c617e82ff185d35be24b8d3d8b3a34f2250c3c3094134e630281cf1a72150c6b6c3c30b85310e11c82611886099a6a2c6710cda0b542f584d4980f150c6034d3789261eba588c53d1621331e4f3870b13a5198e1808b7c8b07103c46545718ae2160c3a989f68c5f0a342ce86628c57231461b858880d318bc034862a986f0bcc61b4c2b85e62df635586010d012a3e42a8a8f103d2726004800d00161cf22e3c5710bda171c4e443dd87ba08ca0ebc00b0476075c5be86389807351444c436390121a8c3ff4225801e089202ec4ff06c500de02e803696331a5458c46bd8ae6269a125c57b0d79028607f8cc6813f0934050809f049519462c986508db31a8436c41d38462074a3d0c26b0f4126ae23289aa8eef1a3c3bb402b85fe00aa112c23d1855017e02f8224915f09dc4574037802e00da55bcb2518051a4e3498ab696c700345b14d2f8a7a34da68dc43b1a5d0b4609982d08917122c68d4d6388be264a69cc6051a711ace27c86b2909704cc4254cc783e2331a64fc3e30bcd32262328c9e977b107c6444457852e115a48bc3111ac517d61a08bbc81ff07c407f418d8d861afc48b818d0001064e6098193060208d20c6c5f5031a159a6b5c1910acd31b626f8a66846317541184bcd979a217a08cc48308a604642284a718c6229c411b4c6398c62122515cb0913021db21a5c013069628aa627c4730d5e196c6b5867f189e1a0c61d860518d935ae33f8683181a))) (q (q (ReplayFast.packedGroup 6 0xc7e01881d30c45093632d865d0457124414941d7956a13f433f847d072e1a6a0a9cb2d02a616fa0e9c0070062303465d824d0bf226c4340850309da0b540e9859b17c228dc32e8069092209a411587e7180a162461787f10fd61fb40a1809d0d46075a0e9c0070bf21a0416a89b10a06093465d8c0d0062074c3d18d8b1afe131c4e48c3115d60dc40c5857f0fd62f444bc870883a7001c4d884ed0a0632ec0e9816482a72cb45f385c2800f107c00385010d0619fc1fd81530f42059218dc49116e90bce4858d8511e5054e00385010062303420f867f07f612b4262836500aa015c341836702a617ac6a984730cb619742468289137e08a44858891105e229447387d700c71d4c5cc40078062018c003860b0cfe1a0469a84d70a060034004800b0b121d04179831b09222dd4162431b898e30c40068009001600542f680310fce0274638873d091a0ef432d859d0ae10bce018830518ce3012003c24d000e124414ec57d146d093614e8ab4800f32ec031800717c20854341868109ae140c2f58c310fce27242c48aeb08da361a10ac3030d4d001e3078063000e19cc60286470e31075e126898119b5001e03181d70062107c1e980070b36197413482150d06140c61787e70fe230142c487ed190a0b5c5774215860a19f409584b518ae00441a540078062001c2c68a4a800f00c403183d30bd632ec0eb841f0aea0bcc2c185030d0611cc16a802f0256197400384b504d212dc26583ad0f8e08dc68c831b171a1c5c3b083a9063e17142e78631042a0d8c332831486c7300c1b186a3000a209218fc5a9063e1a8c470458398621f9c4e485890fda001457543d392821a04281830480c7075c0318cbb0c022df41018d2100d10ea644487ff110221fc1d2c81d000a214a18fc6690c8621ca18dc7830f0e27b45c686cb17e2203444488751896217a179c58311f908165f3801c83af107c2628d5109da28fc25640638062075c33f86811a6a0bf4180806309222dd4311406384060c0417e82d50062107c18d863905e6135c102803106ca24e4394806310ed0c6e26b8301040a00c41e982f3891a196c32f859d0525081620f82050c7201cc179848d063d08164f583bd063d018e028807b00c629442e485ed194e0814406885f0fb62bba0ebc03104221a0c27e81d709220bcc04580870cbe034454b865b16ea107c18d8639074a2b5c0b243a5883e0e042cf8cd9087a128c54d804f047e188a18dcbfb1b6e178c2cf801d177e0e94022823285e7196c20f8441063628520ebc20b00a6083c10885eb083e0bcc0eb848d077a196c2f1801d19b9075e20f83a900a617ac108820f04160bcc34184fd0fbe1e040eb8265009e0a240b287b386b22acc32c8cdc8f031a0c27e84d7063d1ca627e84d7127200ec55781698b2a05a412143a980a617ac108820f04160bcc34184fd006218d45e583a90bce014c2f58211041e082c179868309fa18d45e583d389fa135c49c8db7155d0ea65fd8365083e00e439485e307a612341d4801d074a36fc21e43d389ae0d9449c8729155d0bce34184fd09ae00c44cc82f3161a0f4c18f85e7891a167432d43d38526197c246805085e71a0c27e84d713d60ef41798a5d063d0bce4f583bd0c6a00c434184fd09ae26fc0288249193a097c049806f0636116c17988fd114a28b446542f3937e0bcc47c88a1145a231a18dc41f0cb6336422042f3937e191c643405186ca21dc49c807b14a2172410282bd0fb60142102c889110a3624440407b8f6623e2028c9bf14a21724028880d1052237c444822102860c6a028ca51137e353c5c687690aee2a3c43f403180f600c460a86af00a214045b289bd0d0619fc627847305aa17ac3018ba30cb609a4146848d1ace08a447e882f114a2194002881280a30814028863500f600c45ea8c150d5e00241798c370d061a044f584d709fa083c1de8c59063d0ef62c98956863f24e4114c7e519f508165ea86af083e08142808b65077908162f3805100f600c45ea8c150d5e22dc3c082f304521a0c340803909ae13f41028bfb1466013c2a0831f091a0ea41e98972946701443578c1517aa00c42f388b70f020bcc34184fd09ae01ec20f853f151a0c7a3c0c00b0d5e00342a38a6d0f01179e028853d0a8a150c5b4407b898a12242768b8115d22ea2028cbd50d5e107c31c8051001e08fc03d800b0a020ef633f83fb18a101ee3578bd500a201ec20f8639047e058c11d800f006230541798b810d061a0426b84fd040a0ef44b9865b091a0c7c2ad855d0bce290421c8a32877b2cac00f407b986e002c2808c3880a3107c31c8bd50d5e014403d83bd150614045b0867f09960f1a541c41f0d5e2f54028863900f60ef40398b0d002200c460a800918ae0bcc26b84fd09da1a04114820512e6196c246831f156610e41004973883e25cc66c8a158bc600724b9c44308822ed450a43bd986e002419cc50112e501465ea841f0672140402883bd16ca314219cc41f0c7200c45ea8c150d5e22dc19c8c37001a30c46028bbb002a1e645418059051a29b451a8ba317522d8c246856f0fe2272434f840b140e17ac34082ed0485281e50389a695071fb460a87e7001a2eec3cc809d002a15ec13a818b049e1c2449a8a8317e600144e44bf38b260d82493c4690af6249a541c00d17761e64357865b0486) (ReplayFast.packedGroup 6 0x32820d5c24905f62e4c5818b9f0355086613b87f6814b00dc0be81b703d6158201bc41f137500ae0048007083e1244145866119b210f42208087005611cc28085030cf6128c1c08d0b15362bec027402b85f63392005c5010a0619ec685819504ca097c11e87de8013001c35586ad0d1200c420f8009005622444738101006e13f423e8cbf06d208646ca8d3d014a002a10cc90b11fa24142f688a51b2615e42058a0313da1da43088b990b1e24cc4174037800e002401581010d561ab420f8037091a0d8c0b24101883e2e4c58183050672301201bc0070d5a00ac47386ab1216229420588fd0af2232c232837110ca00c444887e10fe61eec34487d71a7224143ad875d13da163c2e585cd0bda1b8c3a6870d0ed22d5c5cc884d006e20bc1358ae50a3e13741b0862102020862015c009000e1aac20f824309fa11f44a4822d06ce00ac6ca80a502c900ae004824309fa252400386ab045a0d9c65f836908fa1ab420f8d9315ea1dcc0b285871266273452b89bf005629842f5881486cf107c5c98b030672000a121c009000e1aac356841f02ca090c24683638b260d7463d824d0a0236d407b84b507a236e2121c41f001205942c382290c8e090a114c0070d561ab41144361892224ca19cc41f06710d2e3a98c288673140430183c1181e12d42a18d2884870c145c9841f04861fac2a185010c06303a18dc1570216043c21f430580aa35ca121cb9307761cec3f580f7067106ae6b984c681d320e4325889a8013001c35586ad0062002423980e909221984148862281d30024239841f01d211f46a48d9502ca03ce29e8c7a81d3001c3568689006203a4028c87b00a22242074c0e902ca12340048473000e1aac3568031083e2c541ae824d18f6132c2208055052a14f46da845d078e1a1a074c03b001211cc00386ab0062107c0b280f303561a1c12181410a7a18e407484b518ca16bc6cb4243801200c400384730076059407981ab0d0e1aac356841f045214f45cf86051a3a18e20d5c41f052a06ac0958c6502fa090c29e85dd0ab5090e095802f18ae14fc0f741ab852a107c182898b0356080c32b81b102fa31946508cf681e7001c35686ab00621a62074c53d01d203cc5ad8d6104850bce008801304861f8a113c68708e6089c5cf83fb096a1d5c6284227846a083c6c841ab852a0c144c58bf68013001c35586ad0d1200c427e85010a0619ec33b800905e6124442688fd1216239c4658c0509520a444998d3d0cc223cc452840b06e2171c48287b903a613346508b5d042606ac5f141d3883e074a109c1c3044e084a179c2f302ca164c12642f38922107c11481650a7a18e43de843f010e022c1218b5b1335075e043844083a723c421f40098062002403dc31f1121002620f8031000e1a2435686ab09ae13f433b800900f614f43de8b1503a621ec48588e710ca204c46588a5028611a44e9840b171614720e9c41f0062001c35684d709fa19dc004807b0a7a1ef458a81d311be22fc42d88711012226416b827306e2285a0e9c0070d5a1aac27e81d3083e00c434484d70cee002403d853d0f7a2c540eb80070d5a1aac27e81d3083e00c434484d70cee002403d853d0f7a2c546b282f318961c5c38389d319590bce0a1885510ae102c236851d0e921ccc481407b80f61834448407b80f621ec47388651026232c2348cc680f71d3c03d88a883af21b443a885110d6075c3fe407b901629d462587170e0e274c65740098a0213f426b80070d561ab4344803102ca00242ca824d00f624e2126c41f091a2c541ae8c7b09962fec11983a280f7001c35686ab09fa08a2028c86505ae0d2a004c039049a21dc49c807b00a229442f680091111093620f848d0b262c545aa84cb0465074e408886311c6231c43c800d9aba312a005c58f05e623f2004c80d1052230c43a885f1aba307a003c007049a00240058c3f14ba0a2432e84730a02140c1b04009849a0c6c2f381d3000e00c420f867317262c0c1b18b810d061a045cf8d7d14760d943f884d709fa17ac00487e7139200340a184750b1200542bc840b16721d2428e4363800e107c5818b930ce6093418d85e703a600c416a83630cfe17ac30184c7186200243f389c9001a2d7c3f58799002a15e43b68d150e110d8e26b84fd0a0213b44258d71098e30c400487e70b1227243f88365002a075e234814306e2102c542816994121472005c0070062107c00586830cfe11cc302865b060a04ac25a84af0b66133421c8dad02c9002e0eb824d0636179c0e980070062140428184ed02d21a042f58605190a30143f68c2f1862002400687e70b1227243f8800b189600542bc8b390e2d05a62768031049a0c6c2818159059e179c01d8007083e19f418281650412080c29e86390f7a16f42e1816916b612ac0398116869721ec44888e710ca204c4268a2b11950c7e3238836849b001c1268249187e0c7c33982fb173e131a18fc41f000e093461f831f0d062e7c69d431f987e0c0c18f867f08e6180c32e800904aa347c628431f86061404353424d83a6001c018841f063e19cc5c98b03049a15bc1a58b810d061a045cf8d7d14760d9427e85eb00121fc4575800d0fd616b400a82210c961c7c1de89c906e2102c5e4434b800e0c7c0e98031069619fc30182c486971404162431f863e122427684730cb5)) (q (ReplayFast.packedGroup 6 0x1a9a3a0c9a713de2f0239ec48d01e51cee0e8853d0ab21ca42fa8bdc848314f458189a5156609041ac8b888e6f198432f85990d7517ee2fd85fd0d4d0c3602a830c8e5b120c2148452873f17540b24399852206c401d8399073e0952394c6330b7a0fec2e043d78b7a170c1eb83c4885310a42138b88807f0bdc01f4721955a322238fc5f117811c6638c88448e3b181428245178ed6145a28fc6a90816147a38cc8391ac620f237ec4cd09611ace24486b3087e257c044c08917111bee0378cdc8df32ff44fe446388c62d0422543f787ee23f2360c1d119d101662118421171218cc1ae80588d7b048c08b46b3991a334234dc2eb0d4d1a2e216842b171119f627288d88cef1abc4ac4487890e2b7a2c4c01119b914c62c485308ce7224c00388828a0b141c28286a68ccb328469946318b2a2e8a30cc6b30d5a30dc305c6a709ee30e22f3c4e51545173e356865a8b970a5434084010d050f861f0843c861b015c18645c788d228322d4c43d087e0f84303451f828611d428f44e38bda30a2250c04502fd0f1e0c58982873728e42b54379826e2cda161cbab09ca2aaa160c48909610a5e2468304837f022c0a680d483231494517418f8942197a001c4b102ca239c2d4841d1122204c0a1886504e6244c16f86cd0fe61eec42683c717220a5c35d860f0b1a1984149819f11fa000c3838bb31b36063c0c880931292135c1bc890515861c741cd896505820b0c3ca875f0d960c6411186fb0dfa1be40df86c286f3163420e8d7701e60e4a001c8fd109a204c43282df0e2e1e3c53c8c0b09c60ae446c890506f2000a2d9c37118ee1e72250c6610b361aea1bcc30909fe1282001c41d00060de45818c05039e2fe466e8a6301620e4a1bcc3fd06f2364a001c45108aa13fc27d8b490006105c66245ad88820f7c52143c78d9a0f1a2d4c515097f232c36684be80d3135c279890880cf01a40338cd48a7314c429c8589821e01922c1c28914f5079607f81150a860f7c1a081e5008d15f626f84d910ce001c42c4571883a290c220856386be134a288c47d084a046c21f83930666323c27f8a1a86730ce44934391844215e420580350286147c3a4874b0de61c8c51289e90722158c5cb45018be215e4280450b89ca26a2281ccd91aa114065fa89a6846f122459e4067846e011403344fd8082134a276c91309b6236225fc813112212fc43244dd917e232c25d88bc898f34c44d744bf9226241c69889ac897b204c41788e71122219446c88a51196050c1a68035013a2d0a22bcad508ae272a25cc85905be220a255c805117e27e4440445d857a19a222cc6b50902196a199c39308320154647422d8516062457180a9045a08ec1fe830906650fde4898d550cd90f4e5a98c4505610f464d682df1af61e3a1e3c91311ce204c432884d112221ec58583bb8e26257438b8707132a2ae443443a986ce323a1cbc841110a216c16f8d9a872711f420e839312910d9e02a8131083232fa1b1c41d088233740378011129233f422a434d813a11a45d241d78922108c0eb43498922036c06b8445021e2daa19cc7210e5e3222183c36b06de1b02182c6b7130904fe25e813e857f12fc46c88e7097222e212bc1310499095631a86370699093628580070a21090e1fa84010a7108d6138818b127e27da116c47f08e108a631b895e844f191c41f402d88a21154282850700ee00b400186050fa5087e301837c83c7078c39642138982336408d84b083a7181469341ab85f61a0a0cbc6011a7d018e03189f6832b03d462b41939ad2237a080c21f0b9a184a003c0070961013e02784b481f307545a640ab840e0aba052c301032e08ec13340598b2e32e2027c3f7068a315a026c14102561a1a025c53d03dd00de45f86bd11b9001e00384c08067239c43d8d41112100c6485882f13ca2242015c90b120a2f7c479400b90fe21543db881e8013210442486191071001e20f8009000e13f400581190c7e0592005c00709fa32fc23e8009083e352417d87750692095a003c009000e1aac356800b02ca12343d7859306ba3304619824c802b2eb4133400b8012001c35586ad0d1200c420f801511fa242c44888e7119622941b884650af200cc0808b0510f600dc29e802b109a2c3415d87791ab20d6422c8289001500de00a80070066040443d86ad11ce232c452846511fa0dc400486ab0d1200c40ca804b0512002c01b404b921623f445285791122356415d884c8067001c356801511ce1aac48588a5081623f42bc88cb08ca0dc4018889100121a2448287d71a72287c2f689ed0b1e0d3c5ab8769005600cc5cc882f0b2a0a2400580a4802b002412480070d561ab43448031083e08a40d58b0502ca14f40158639161a012c144865504aa26fc3d98ab3173e013c5448b1b0f6a005402c87370ee21e641a782bf08ca102c1108b791589012e0b28009045214f4586841f0c722c1400381ab009a19ec33b804b0f91013620f853d00122c3458281ab106a0d645c24037800e1aac004841f035606540e98661006e107c345843917f900de0188009000e1aac20f81ab032a074c01d81930d5a00dc0228041082603e41bf83070426089c54480ab0099084e18183010469074e2cf800b08e5065620f8007001206ac3558491051619842cf84730a02140c33d86770f72342c0e981950426) (ReplayFast.packedGroup 6 0x49409386870b620acc34c40b597ca02d2004c1cd001209441d2887e84a310940e68b7104f6094426c88df104a001440442519046234c1288806839b35d44484009919a00f413d81cd058a1cd45128009074b22241d287fe8013191c004881684f7226444b880110aa21fc25d81b988d21e820cdc33116b617542e283bd085a00f44df819b0d061a0426b85eb0c061dcc12b81270372075c4668cad007a09ec1cdc647107109ee0e68cfb06e2247c1cd876504f61a7c4eb41d78116124406a41cd88b611942368809011603520dcc8fd10ca20bc47388cb114a0dc40c584650735066e5ad842d077a00f4198805d0baa14f416a819b039a075c1768c3705ea1a9c301867f09ae0fe446685c3037212f447e860b90ca181e41785539196204c00288a4897b0ef425e864710821fe4234883c897b32b416287310e661bac3a484bd0aa6210441f87f90d3e12ec55d455399be21d43fe881b171e214225ec83919be21aa162cbcd16fe112c4c9809d1001075e1de803d033607345ad842d066201742ea82191722116c25e86990baa14f416286030cfe0fe41fe89430b862a6c5c482a70f9907365ad853d01163054248865b0aa615443e781d7088a18dc2108b8901fe042408781710d8203540e68c5286632d6c2ed85d50d5a186427585a109622ea42688489077a0a4c0a683308b4330fc181860a8a771344359453790ae232c461886d10422d4444045118d5a13ac17f82fd0c1513ae35686830d0218143a744e984660fcc257c29519a5123e272885705be220223fc5330cae14da216c47d083a2ad42a887ce885711b466342379aaa23f202ec05d011f193c260405d8baa2dc404785dd16b601742588007083e328404582ef091e124423f88a3121e244447d88e50a02232202ec05d096103b63f2886a80bb175404785a10bba2d6c2e28ca1046e10ac26080ed08fa017458940ed8c76001c129841f162a001c0e5848b01da10b2245c5f1095e239a215c5dd0b4208dc650841f000e17540478b5b00ae130458a837d0856122c48988e711fa3554257c8cb114a31dc511448b99f6107c2ee85a1046e2d6c6508b15000e175404781cb0b8a10b40768cea885b21f443588710a0221b2215c41f08fa33b42888b05134503b62f8841f162a03b43c88a250c8e29bc5f7883881db107c336891b09ae271458980ed084a18fc5c4408f811e130211bc41f07860d64332408f8bba0764047800f085a08da047c5dd03b2023c5c4842b046f1acc258408f811e17742ed8607046e12c2047c9dd0bba07645ad84af09ae13a431f84b1091608dc5ad810b0bba076427585a1000e176c2ea808f162a1224046853b0d121ae412984570642251c22b878f0c8e1c1c18745a18b4212c2328c33519ae250a2d0cb5b01de177420f8ca109660f0c253c9a5066f08fc19b42cb888e145426c82cb0fb911c631a826302d62e72048c0a9051600f404843318a6a14ec27b808c85df022c266843e8597001c46a429f965a1f2c5e185ba850b134c1ea83e30b7624bc40541eb984a0bec35686830d0213e427b820e80df27c4495405b87f2250a00fc00704a612c420f866119b21104003865f0a06163435d87b114f61a242b7805b003e01bc239865109ae01741b182ef08e20a141b48185102a0ed2037c41f05ce25ec0378ce4803f007c063ca6f11cd007e258841f19b210f422087cf003e008e0118904803f001c2c6805b0962328466c856f0c7623c40f589350f4e07b40f4817b0f221ac433784d705aa11cc14f82b30662007c5c484a7018e0abc12a894906d220542d041eb800e163402d8cd90ade12c420f88f1126a27b43c8876910f21ac433784d705aa11cc14f82cb0b0e007c5c4853f0abe07ac19880c71292168444a85770fb923c602d8b870c8e31fa1adc41f194210f421f820106b6181a45bc48d0e6d21de533887713b5224e23e8ab50cc20a3435d487989be1ac243bc4d710e70da465f47fb8fe21fec419827910a515f641b82df109d109642d857d10ad086e2128485014e086a106c2b5198a0752031c6a900c5066e106819a90d3163451b48678be23682431c837102e213c56e885f85be0f1a0a4c055029213d464b453180ca090c1fa853090bb01943dac125192d08663da87ff04321fe23dac7b504fa09e440e47b5906e0a0440b4065992e1ed4032484b96122a943fb48359216224440988e70a3e2292418c6030c0a1a9a408c41d0961202e22884550262206428783f90b751fc648b8d5b106d1fb626d8a668fd711f425843af87620eba3f3c7f9107a316c5ec47e58ffa11d443847df86e231223edc82309ca20c23e9c005107910be21784b080ff01fc5c447c9891a12c2141c83d10820a0c41b8cc70ff11806353824d0c0225023e3c1330d011ef640b864b104d1ee6419864b10b90026110860f1072162c00447b78d5e30423dacc970086043c62f415580a605523a9c207033109ce0a182730ea51e8626c87a08f6720f414184df000e213a3d1c09d04ea279c3858a9e8ec3162c3b046db8db6126a3d0c6a914191e7634a8a188f3315040bf474f89ee1d3a3c3c58b1731030613e80c3018204e467f478189062b423bcc6830d0205043b9c4010499126628f8143093214723b8c78913c51dae29e85d5154d1d865cc878914311d5e3c4866c8ea72ca428f474f89f2))))) (q (q (q (ReplayFast.packedGroup 6 0xb6003802c884b19ac3c542c5888e0b12211c69510cd0fde354884a84e71aa413943ef8af2281a1ecc00717b50e8e07d86b2809b04b402641d7884e075a1c8c0fb0a750e0e34b896681e303c468143498d521e1a199c42913450cc63458bec85df107c17741198852046201fc239007d0bd6210895e81f7108407d40eb81d62e22078c0f1171102b60568b88810f021c5c440f781ee2e22039c073171101f603e8b8881f7108c5c4407180e22e2203cc079171101ae0358b888023004407d400f801e03ea058c00f016102ce00780b2816f003c05b41a79216069c417427385020e420d3c1a7114908965ad872883a71e244eb417181b613020a7c05700a609340e9410b8e5e2952076c8d911ce136446540db801a12c2046c4ed07ed0036004859500ba2d6c2ed85d50a7a00c406d800d044a11f41b1858306b20e4c046889309a211e41998c8f09ea32fa046cc2716e600b2006c00906c20032028c913091623f2006c0090062165402e8b5b0bb61754006814f0912160c2e7833b0119003600480310b2a01742ea800d14ba160c344845b021619dc03b80ed00a22352076c0ed02e1042e004800d0b06116c52e868901b614f43ba803100ba17542e28b71018e32c412c84d90216089c116c39b1149042e3a487470e661dfc48484bb07490036004803100ba1754006845b02160d945b880c7196208b412cc83f0c8e2362116c4d9058a1ccc3a4822704f62292113c4d9081627d428e84bb0249042e006845b001200c402e85d5051a18c40e5810b11c605c646788df113222fc28588e88217175402e800900620a3431881cb00ee003422d80ed80a2235446d88d3112e140445e40518c8e212442788451072142c41e400d801200c402e85d5001a0a3463c86310396191c03b400d818e175402e8b7106ca036c5ad87cf06b2002401884a700a22edc006885709ba2254402888110da0b5c139400d9aca0c7c1ec800d10de03b43fe84bb0f41036e00480310b2a01742ea853d083a108c2108361171205e42ae834f0862160c53d828d01b6173c5b8810b11fa219445288e71026232c20583710af211d404e8b1e82172dc4323883f106620e4420883d106e1fe425d84750f41039e25d851e81b700242ca853d084610845c481790aba10c432d868914f60a342c18361083a00c402e85d5011b01dc1298cad02e2271c3c78733058a3594236839a80ef242c48988fd11b2229440988cb00b711b428540318b2a016439e400996b60bd425880db09a2002403b841d090d002606d83490baa176c5ad800905ea12c41d1833100ba171429e89bf00b6023447e8d5515e21e24018408d8a7a17542ed8b5b00ba002417a84b101b6016c1a483a306621774046841d0a76039c085408d995a02340b8c4e5044d042e007848909a2107423c8425045a32fc667810b07e211fa073c2f5047614f42ea85db16b6017400484b101b6016c268834907460cc426b808d084a046c27a84f10aae0e4c655825902e102364df8cad011a1e3c4f68647108a2b744d38838811b19b4689879680b7122426882390eea1f8c20e842317120e0c02d8533011a0fbc1fa894280b7074411c84bd020e039c157851319ae016a25ec3350ca20fe44be4383821a040c36040db869217545ad800905ea12c402e86bb077a036a1a4c5d50bb62d6c00482f509620e8c198805d0b8a0a1c0308383137e10941a488fd11b23554452842d8e82232a1a4c9bf0691109620e847d0f9e154433040db952e10b406d43a38d12072c19d83bd029d0cc6004825285eb12c417a83310707164c246835d0e7a363420e8039068d0cc62ea85db16b60bd40a7800900ba1714198414f8d721344244814f16750cc64df81cb0706242c48988fd11b23554452833111cd0e0e0e589bf19d60d263238849107e2b7441c88410663136c3ab89d685eb00242ea826d84da0944323823c84db0cec37388ff05ea2b4c4448837103a214c13683c685eb0f646ce864710c62112128cc1d122508f62be883280130024258421f918615ec41041d7950e11420cdc6af186e05b461d85070d4d05b63578c370cfe1a0c30182f50d4d049647388910286204a004cb5b0a7a00240928c27083a11f411d823d0f9e0d645dd412580120cc402e85d500ee049424880da824b1754198800900ee017409285510cc20a2c06d41258012058403b803d06622d6c092808b05160d22092c00900ee04920b0c6af0e4d05664eb89e510fd04962ea833100ba036e65880db14de191c424883f108a205c3fc83391071036e48588fd11b220bc47388a50672204a03bcc2d0b2612341ae8039068e1cf2004c33100ba2d6c2ed85d50a7a066c35780090b261ec4246835d0e7a0a4c559855d083a10840458161088a03fc08486c109d20e8c637838307fe170a004c05d16b6176c29e8009184e107423e87cf07260d6403b8bbb005a05b4637821f0b850026658853d0baa2d6c02e833103361a2435780090922022c01e85c5024a075c06d809319de195412882cf02b2045c3c184c9096e12a41d2cbb70cd109466778241084610845c480b7025e0cd20acc7330e0e24ec0c98465174a208c469886f10b2293444141258a7a17545ad805d0662066c35780090922022c087810d0206111421f835908462e2436086228013171465881cd016a00240ac810d0206) (q (ReplayFast.packedGroup 6 0xe462ac855b06be05e40be8391008d1e2624485da874705e40be83a282170dc408547878a7a36023bdc08908851d5e463869f117d10c61ac84311a59103e319840e8e9f0a3453d472f86e2113a252cca1094a2d4c5a489488df30d4c5ff84408dc703dc15a43318d160cc456084b289df131407a84ef13891b5604384408d93004c2a283c489731c0c48e41c38bfa16f40e18a80891f19b4337848f09711b1e19b86388d5b0d6425346a581920e4a34ec689157e1b3234ac1430502030a342c47d06c5035620e847d197e115409880d48d07021c21f46198eea08e43f180fb03a20f143948618825704ac00746738c8e24721e2c5bd0b820fec1e246198d42186212bc2570c2d186615782f905ee1a9a30ac0db02c917b635a8bb080df19ac1248837108a20f441f823d102e1a440378ba68b9f191c066421f8b4212c2069c21f01a516e635c8a6c8b430ef42c28d8d0d7516161de87b10d760a3401c820a8a73164c1ae896d01a22bb2062c0c50edd14c60038912844f119411340c5850200d42c5814308ea102c37186c90e9a0314562851f0102273a292c28b09d1144614784e889f3222c44f88e10a3e203a27bc41d08fa290c397844089eb25b425844f389b2171a275cab509610e0e53f8382869b20fc3fc8833069a1c2c496442788ea09ca1e4c3c90c8e22aa207c54b08810f2647e890b0bda2412168c239180e107c3ba8b050df203dc01f84b316c21a9c16885b8871312042138c5d08aa13d445343238c6e10f2119c2330d390c0e2368c0885832be41e9429588fa164c1b142458c8e06fa121c4d909be19ca119c33b0046200a105c35d0b2612341d583a707e208ca0f5c37108da2a120dfc84d08c2069e258881710660a4c41b8d9d18d221140c587f90f6220e42bf8035000a20f423e836312da0e4c2c68093109227a45c186ee819b20dc33588490d2a03320c8cbff18420cca06acc8f114e060c220406982ca0196240893300d21fbc03240af907220dc40b884d0b161b62054c11105650196240866104d225c40324069890224cc01e881100d21a2435c8655015e02a406a412983ce0aca06ac0230dce191c066c837108a20cc6ce8862815f26e4229406580460192034cabf090224cc54a80230902197c134806586761b9c323884510c620ca011c6ad058205942ed85cf0cbe164c03280231022258c06680ae804705943568065152a0b042ed8b710cbe0a3c2e785930b2a32c4011806901aa18ec2b7840f0c8e20e43b8881681ab01a465881650d5a019454a82c10cbe0a3c2e785950b26222441b8647081d01a635680650582197c147807b0c7605940118cb10582176c5b885cf0b2a164c2b780691072205c3b8884c80d3059416085cf0b2a091416081650bb61ab409484f9028217ac6588065152a2dc42e785930b2a00f432f82690ade001c1108647114a1f5c43283710eb61d744f6818b046a1b1c36a86f70e1a1da4258817305aa27a4127868301261d3c27b8069037e082c1c083890c2a17140d384cf0a4a06441e480d517ae2a6c04341a785ea0cdc15b800f00e201f421f4023804604a60b286ad00ca2a54160865f051e173c2c985db0a2213ac06d853d0b961a943ab40af89e611446dd8c9680cb019405786190d5a0b040b2865f0bb619fc3418c350646090a057c2c102ca01940b086190b9e16542c985db09ae13cc49c8cfb0c8e1d02032c1650582173c2c986ad0bb6019428884eb0b42036c29e82950d4a1d3c42e406582ca0b042e785930d5a176c09484f3034e019434281410a61019627981650582173c2c986ad0bb620440578c5d00ca0fc429c41a785821ab40f58c92825318ec0b282c10b9e16542c9856f0d5a176c0d3888d10fe220412d888b0ffe20742f683710eb600d42368a110daa2d5c26b8a55080a214c29c805302820c0c09441a782ca0b042e78595034e0de640b82458c8e20ba0d3ccb102ca0b042e78593045a008c0b282c10b9e15bc2ed877b109a008c1b886ad058205942ed85cf0ade164c2ca877b0f0e2dbc3ae86f70eb61b8c2f68813034e2fa401a846d048a135c5ab83790b091e1e16081650bb6242a3bdc64710921dc65a58b6e8eaf1d3c35380550f6910ae452842b10251d06419873d90721fe43e988168d0b1a1414a885c89f31a0433f82fd0e9d07ae35682fb03d606ac340877b051613e43a784f704161cf2271c5c909c51cf611c8db3193913864f282578f122f020aac6b7050e05544bb8d4d1736100412b42e185c21382057c4f5015d1cbe1ef8bea8d6711f414583628d2f00746a84677880a263227fcc15096113ee27f84fb0d4d19a64f889b68ccb124425841298e9e1a12008c0110252003a008c075025200422f2c5e51905194602c8c7a8c9f12244b7412f825e02ca2f7c49117fd057e0af817e8123121404845dd8b26265a2d0c5a109d5176e2c6894e8adb0d8c2aec3590aaf02b41c943dd89ae2632119c35d07ba08cc4cb8561008a1e6213bc5f10d2a09da227ca670f1e1ccc4f6844f136615b229dc4bb0a1514ce3558be08a270e4c220450b89b2282c644418f8512063a283cbb91b0113a62488660897b34ac4d2427784ee217a245c47b18f5121e2e485ef09b61dc44eb447f81f618e20c6c8e70816242a013c027031911e63f38844877709241dd43138d2e0c4a214c48b1225) (ReplayFast.packedGroup 6 0x74e0e987ec870f102c24c431b8be21382183c18b05f107fe29f80a308e1057602284fc812b00d40c582750062261c0d18099012a1bc4377894d124231cc4fb81ff0b4e0574183431980ba1e1a18bc53d00ba141a00ac2fb002a2642175c33b00460d92170c15110910b2e16588c68593102c28b89d6846708cc41b42c7896218cc29f85410a9a1dea141c35901f61b1a119c8330fce20f2111c809117e216c04e839683f30a0c419413b8a72082a018c1650062118401882eb094212c41b086470ade20dc3fc82330f12210435181430092116c246847d107220f43d981f5106614cc129813b0a32147425b84bb070e20fc22487330f1e1e7c68782d1152507d635184c70b8e213c25d8007107d04ee3a4873318462112024c4b106c2191c3fc88370f1221040a186a30c1e1e6c0cf86610b0628dc1348833047a094c263883d00921c1c64c80931292135c4d687930f2a1d343658319062e07d416382c90cce050c4e1851907960fa423a86c30275012635187170f1e0c6418b82e10cde0fac0fc82c700921bfc111423389620bac1b080310c8e1fe425088370ade08cc424831b004612241298583106608f4256883d083a13bc2688c8d0a4205f42298b470d9e0eda277c41d0912212456f83b7876e20e2256c3ad09621824383878f135a2e9c26b883f083e1314256431b846612c41b086470ff220dc2b7884109de213c003883f09760c6c41e846909f50c6e32384b10ade21241b0847d12da161441c835d164e0c6c0d682148b0b191c1db44fb89620d843fc8143107a1ecc279851910661d2465e87331072322442244ef90820d843fc88370cd6224c35d883d14ba131c41944a18962191c1468a5f0f6220e442483b78af221121cecdbd0fc90bae17580310962191c2468ada866322542bf88c285d700c432382eb0bb6205c59888488603034401c42eb8062191c1d682eb15b50be660589f112fd0bae32388450c8e15bc420881709620d7433082690af621241828a37109e042c13c841d068e01bc66088328217191c51b884f060a20dc40b84b106ba107c56f8c7b08821f3c65086350a7e150403885df096a021c57084d70ff21e9c0f68777100d00c62b7808f075a12c448788fd02ca042c32d8689006220bc2bf857b114a242c1ae8cbb0d6a0c14588891311ce2b0c04f841f15be31ec22084b70a7e150403884b5010e135c01c81250cee0eaa04fc4b1114a0d745888905011e243c18288910cb61ad44738cbb1226213434488fd0f7623641d983b10fda1e3c3838279083a0d1c4658039013e35e213cc4b106ba2b7c63d87cf0a82177c26984a115c100c62b786610cb623f40b284b106c2160c3a788651122000c4858579114a0d740188059088210f43e78c7b15f22d1c6108635035a011c0be8ae119ce079c15a887b05ae08540118b330a4e244c396867d19f108562c2800709a506b61ae83e307b606b457040038cb61ad4001410b811e243c47e81650f7612c422d848d091211f424888a511ce232c55888130afe15e4417890b14be224442682790402219425f810b142e001c35586dd05aa0b7446c86210372020c34085f9120a0ecc1d887e88403297c46588e709620a2429989130d9a241c4d582d506aa304c11c80fb134a113c4824003946e000a0ffc1ff1ad507be180821481fb22944658ab10fc2268457f400186be0d64023806b01fa00020eac53d1772157a0cac53d0b7504a62a285c081eb229448588fd0af224145588d0906aa0e7403084c0819f03dc198404f883e13ec0278cbe8193033c0648440805f059426080f500a6107c2c3802f1942319457e81330096110c09483b70786011c0ea811116f504a62c384a701e1012e20f8359094e0802017c0f5083e012c1ac8337094e00bc5a9404b883e161c07a804b16a618d40f7859513b2157c0f881288097001c27780f5083e04cc17c82eb0612271402585930b1a16542868d2f0bfe2432025c05503de012c29f81948dc714fc2a086e28d171a2c07b84b28edb20f441c80050ff1181e0cf860704a6200c0cf89bf0ff91c2e25c8d228003000435f427184e224aa13bc8eb110e209c13b884283d720843ed88170fee207c3b6870b03d50c0e41e883f0ff20c0c41c4807856a348a3cbc0cd0c8e1b9a02dc8210f2e208c414882d0fee016c40f480384a61ffe3468b708ffb1ff42f888cc8ffb062c65b4797905a1a3441743af8b1a28f20ecc1d90f2e0eba060c1d901810c1e3cb81d9060d009e0ec8026813f076404f405f8f2e017a036c1d900d904ee3cb81d902751fce3cb81d9124503963cb81d901c900063cb80008daf07643cb86d680931e5c0ec80488d87076436146bf83b21afa0c3c1d9030d1fa60ec89188fcf131c3fc4243910a090c44041a78c8e069a3f2c74110891f862bf89a68fbb191c40b47d3905e219447e88a5156229223e6c2690f8b191c03787be84c72f741ea86c8825f098c097825e8f87170c1fc83d68f6b004422a4569983615a23d0c93d13d11e6636a8c7a8f2f1f8432387c48dab150429f86d48f171ecc42046d398de1f0a33ec67d119506e626c8469133d009647388d91122219440981b91195005e0ec8017004a1b4a0ecc1d90fd10c6e23d835d00b21f3a0ecc6470fe5062611c8ca4824f10742488189140a049c18d416f8a860f0c0b7863d03b1))) (q (q (ReplayFast.packedGroup 6 0x85c36b86ed0e561afc42383e90796062c01889f70eba1c3413a824f013a254c04986470a921bdc3ad874d0eaa1d7c0cf84b10b5602bc04a81a3017a02ec2068515016e03d426b8949112902de2618518815f056c0bb4017813e067c01c84c100620c4405780b705d60f2406c801711fa23dc47c880d0b9227943b2876f12ba1d3407389b504a5039e47c80070046234c07a88df01ce227200bc031015e02dc260831105d60f2406c809f04921f640cf8039031627dc3ae870d125625fc16e82db04a6008c07a8b7113ee27b43b4875d0dee062c12487d9044227a44f282350c2e0f340ef83e9002e048c0c688a4824727b43b4875d0d9633cc09e880e81eb082c25840d9974234642c78d8313ed02de260809f0492067c18880b680cf1aac4a0806707e6335205bc4b102ca0a4c0df858d0f6225b432381cc815f067c26083ad015e059429e80db161e1daa057c1650982027c12487d900620eb4258853d01b616ec2ee85eb015e204c47e890b114a062c4fb80350f4102be188819f0492069a04fc4c100620eb425880b9092205944998379015e0a2c14780b7013e0364434836516e203d432388370f7e13241108587020614f406d86c70c7a0d644944103908a211c4558d9919e503d626084b1092200c40b280d910d22dc40038933015e0a2c14780b7018e0de444888fd10ca03d41e481030442229411a835d0b2604ec18081730ac2057464f410396e20f2403140f5898202bc145886511fa0a3c44880d9096200c40b28491126602dc0638379075a14f406d85bb0bba17ac2fc88a500c62dc206cc4c1006205942588491126602bc145828f016e027c063837901720eb412986cd04da163406c8647112223f443288af120a14f43b580db04822ee206cc25304d220dc42287bf047a062c183898304b217ac62d805d032902de25880230f1209b204fc4b1083a1304057828b092200c40b2893306f202e4063809f0602036432388450f7e20e441e87b3016d0366258841d083e229407688fd1196219405bc46503161f7a04fc4b1083a107c31984c1015e0a3c1348165092224cc05c815d016e0e141de85930bba036c64f86ab013e1f1412940b7896210cc260803102ca031c20e80fb015e0a3c1458269092224cc1bc83ad016e196c2c6836516e209b40a683c9021a1de416a87d301af191c63540b78962107c0ae8433083a18cc147828b02ca124449980b90d1219542ac80db193e1aac1298a8b0f9a369a057c4b1098212440b28933075a1ec432f803d028e02dc0578435156e035c08781230a5a055a057c4b7096213a42c68b710922197c34487b112660edc011852d00ca094c55b87970c7e07fc043847f0eea2a6c691838100ae0ffc53e80f50792191c63580ae816f051c2608165096213a42c6849112660bd405b80870a82040c011825301b234b43cb40d989820594258849105ea02dc0438541075a10dc09484b1098200c40b284e90206140c12c802304a61ec42c68065028e2dc4248865f0d1224cc1bc83c901b217140a58647114a10b447e414b906e138441e40d9898200c40b284b109d216341e480b7086e18dc081850304b2008c12987b100ca124417a80870a82022c0a38b710cbe1a24499803d06f20eb42af87a7180205ec02383e5080a14bc06c8011056a03d465a864704ae088441b4103896200c4260816509220bd405b80870116051c274858d16e2197c34489330f6200f41bc83ad018e1aec00382590206107421b814b05a6011c0a683c9021a17141f28415149e0fd402a868702ae003c16a8be31322348c0e2884d114a224448288fd11960aec121414d81b62f740ea414b8a8205ec2af85c5158e04361e4815919461da2081c5411a5a161c31140b7806213040b284b109220bd40a384e90b1a2dc432f868912661ec401e8379075a2adc20780d7148610fc222812306fe18dc07d841f06be15442aa80b704b204340a58047029a040c06386bb08262644691815f04be2b6436483c9038a2294448818d11fa2ac461e41c58c8e12ec63586d9106d057e0f786790cf6100a0a5c0d7024601044ad8b6d004614bc294846b08061a9c4588afa821b048c167810d05a6003c640825d0389051e25884c10922197c0b283ad02be052c55b832d028d052e2608165096212441d6815f05ea305432f86b909d216343d8808b010e15040a5804706be046c312812981b604a45ee8acb1a0d052e01884c102ca12c424883ad02be0bd40438541182a094c32f86b9018e13a42c68b710d121ec4499817b029610f4696858719b2154448e825912b619cc63583c9108e21140e98838829712c420e8437158e18920a3c4b1092224cc3d8803d0cbe13a455b80d7148610fc222814702960ca4197863701f60d7c2a88555016e011c3e081f282bf12c4248865f0d7224cc3d8803d076e18cc31b80fb083e107421a843302ba2adc06b810f028e0ca41f580b707c6097c0af855e876f12c424883b7022610ec1f5804507c6289c1f7c0870a7e24a21f5c4d3008e007c6d88316876f12c42748491156e11040878cd90ac509de3dc80cd0c9609da1cbc46905890c2e286830a86030d743d88b150b260d1c222805906010b2e319899685330a641ac86b285331074359863f0aad090e2238031134e0dc4232875514221bac16582430532102c35485a507dd) (ReplayFast.packedGroup 6 0xde40ad810b0a7e01ac07e80230f122dc4175810d00ee354459e8d1b098a033a086c6471072211c41e88450ee220da07ec0c7011e001c43483c916e20bac08680d70137204c47e88a5119603b45ec408f818e094c0ac8647102623f445288cb1586241c5ec406b8982027c08e810b0a7e01ac1d680bb096203ec05f815b05120de4143803108b6122432c8657018e048c12986cd011e05341a781590c8e204c47e8ac301f9023e26084b1091202ec31282530a7e01ac31a80fb013e00c404785df058e0224266810900fe2a2c04d80930c8e11e409e4123898212c424480c708b60de405d809f0062001c04d8647107220f442287f90f662f645e785eb0183065c033409b84b213042588489018e116c05d809f00621eec40988fd120a232c060812307620ecc04d8186829b031c1bc85610f4e05fc02281ed03d229c431283c916e2001c5a682591a4607140a6410b851212c407d8d2d06b2042c32c8ab282b712c429e80db1a5a16ec54d815787fe0e0208ec4b10982027c05d80bf006204742ca8583028e14f406d84310ab1051e25885830912031c0a3862502ae191c0acc8390f6611e20abc4b10b06122422d88fd114a2ac410041478962160c24480c708b6297434480070a661abc12c83c9028e053647e88a5119603b450941478c8e12ec27d8836824723f445288cb01da1f7a08ec4b10982027c05d80bf01f60eb408e8489024614fc54d83590c721dd41c08ab300ae0ffc1fe858d0ca629f433f862482471304258809f023a122422d80bb017e03ec1d68d2b1a5a2e7429e8093175a051c21c84b304b20de40638123097603020a3c09f0962130405d80bf1a562e74580809301f634b429e811d088612dc091413d88b612c444a85f70586235a094c2b7040e29da091c4c10962122422d80bb013e00c41bc80c7024619740608647107221143d98bcf0d5611e2060c0bb013e00c43dd881311fa22944658ab1109a00d42268b590e6a1ce439286e5071e0db419e80c0824712c424480c708b61634329862507922dc43bc800705e20bec12c8d23038a204c47e88a504e6224208ec4b101f619840858d2b1a5a291c5ce86fb081d042e25880f586b2162205fc47d0ad902f61ac83628177001404f84c1075a12c424680bb10ca32f401c8165077a1ebc1ae85930d120a1c1d583a7002e10141bb841d023602fc31f84b70a560464473812501ea09e426b85311586263205dc4c1000a0eb40b28647096212341de87af06ba164c419858319820eac00b841d02361f3c29583db01ea031c08584d2802f0d741d383ab07e22fec1a38c7a800b027c26084b10492001400b816506f2165405d848d00b20ef43d780f306ba31ec3a78b150d120f243e784410c6a01ec25b81ad008e2be45a3821502fa008c599852115c2094c12c89490b8a339c0f382df19622f0427282b50f1a33e43bf83a48177005c5b88165013e130401883ad017a191c42287f91072047441e837114aa1cd449a80bb08dd047605e86471072027c3fc84c102ca00141bc8595002e2dc41248031075a12c420e847d06c62ad44b6874f06b20e4c06c868904d202fc0498c8f079231ac52184b701ce0da450d84d70a42031c23a82c881cf191c42383c9108a205464a80230af902f62608165000a0de42ca801716e2092404f8031075a12c440988fd109a09bc05e841d08fa0d8c3a783590726024c05f890501ce32fc1b48419192a0ffc16a868704a1039e25884c1017a092404f847d06c60e4c06c8c8f148612dc05883ad02ca00141bc8595083a0d6405f8905002e0f24049874f11222ad434488a5109a23f440987bb16e200c426b852107a2239c41a853108ea0b243a488d902ba0f342e689ed07660006534800081b30d9c1c940bf8a7a036c2538bb90ab502f645288fd013e204c0b28017098200c41d688cb1562295439a89350fae02ee4d3853d01b628a204ac3df167e0352040ca430236020405f8392802f0014260801714be0de200bc249013e130401884b1002e05943c4858d0fe2031c024881311fa000c46584bf08b6123400386ab156222940768b67142d012632388370ff220f43d981f4802f059426084b108fa0014124809f0b1a000c0248378800b027c2608017012a0014323883709620a5c05b876d108902de35b84b1052e02da002c4b11026224447e82970d6e229400288cb016f1a1455a816506be0d644594095802e027c0cf8039098200c41d68095016e204c44888fd04ea062c05d88cb013a001412788a50e1224d44fb8237004603d40b240bb849202ec25840b7802e191c41b80950492027c26083ad096202dc05dc41d08fa066c0b2853d01b616ec31c81c10a1a105c1ff8454816f191c4228647013e067c01c8249098200c405b86b90d5e02ec07a87408177190c1528b2f11de343447a40b789621d041de8164812b027c260803109620f2404a8689016e204c47e8275031627dc3ae870d049e024c04e88cb156a05941de8393052902de3238b710d3e1a341298023108102565b88165006213041e4863b13ee1d74386818b013e067c01c84b1012a204c13a824f01260274465847d1292135c1da802301ea02be1c98362812b130431d809f033e00e432387f90c8e31ac01883c913ee1d7438682751256062c127811d12a627b43b4821d0c8e184430983cb07d2)) (q (ReplayFast.packedGroup 6 0x62c2f688e705f2236425882ef0bbe05a2012c001004a0204015c59300560c1410f402b8d722eba012c8651196204c04e80011226224425f84930bb60bac2588b33109a19f41e84001800e008c473800100ce28f4071886501ca03b44658159004a357c06088130b8e2242012c0070046000451e80e502b2038c01580630d561abc4858025109a12a425880d1964a125c011800706ba005c086813d01a205742208c9f0595056625b82bf021b123418040e581c628f401580010046001c3c089fb09061abc258841d06ba31ec56f81470daa06b414940e3947a00ac000802301c603944fd828919822134105864c81cb000451e8c2d005612c42468cbd0072005a071c001197631f2040c48d18f9019e3448063805600043e4865a805700042c98a3c8003008c47388a50102232c232800701da00ac355806300ce000447988fd12122ac42b9865d0a661ce450882910e1a17ac500830e80cf018c033808100561aac47e865d1b7a0a3c3054067905e018c01188e7114a02044658465000e03b401588fd121215fc39a893501c607343318a7300cd038e01586ab0cca196a041c0350d29020601586ab09d6018e1d7802b80c60204479802b0d5e020c324896b156a0a342cf408380561abc031808111e623f448588a50b02008c473881308ea001c12c87bb01da232c5ec8c890fbe17ac2f989ff0e621cd43db82f10e221c94691886514420d44002849f01c2038c3f4402b91fa008c47388a500c6204c23a818d000e0bac0928083000e008c031808109620494175889112162294479858111ce204c23a818d04b2107408680e50c221d9c3b7875f0e9a147c28e8387096e135c015809b023632fc582833f0aad039623e858f01ca180c30286a701b20d8a072c58f0046001c0ac80e508fa06f2086c3c90bd611f40ac810d037b0f7c1b1410d80460f242f5800701cb051c5f5829e8107239c076810d1195018e03184ff1121018e25888a5121623f42bc802311ce001c04183c900c603b44658ab11a8d018e47e80830792229448585790622008c0c688e701ca0004048882f00c62192072c3c90046239c48586a90b1e18443b3875f000a00aa041c08301ca06e60dc84f70a86151404341b983720a7c06c88308373008c0038147023601141ea8d430b762b2c30185050d4e029c4a440e5810612441888023000e0004048853d01b6213461384a9066e08fc061c35905ea057449440838922229448588fd0af2008c47386a9000e09644658c890e6a1ccc51287250e9228844fa834f096e10f43198165000205c42af882f0f4e28c41a44081800220bc01188130106224409282810046239c45284751216162c0c6800704b223f41398339096e0afc465808102361b841a78ce281071abc01188e7114a204c23a8001105e242c2c5818d000e096447e83391196066c48284b1156a25ac14a8287069e219456289a10495000663e800704b20004465802301da239c4528595029a204c23a80c1024a224448488fd0e621ce43998ab10e221b943868749038229743fd88650c420c3c426842b013a06e404182d503f6030c34085eb145a0e2c00283ed01c900060118595029a03044b68ab505121aac0008835096e026a000c8a50046165455a86ab031a242c4b6884d05122194344847d01820534092881311221d243a587510dbe1c8c4f68a250d961b4443d813f120a06f41e48b0703ba0d8c20e8587114a008c55a86ab031a25b413488e708ea001c3dd834f071a020447e836b02ba00020e0c02311ce001c12c86890d56089c48541bd914a242c2bc88fc80a7014c34341bb820e00420dac53d01b6156a0d9c049018d069e00285d0832f137c26c8253000e09620caca6f0c8e1eca0bdcc9108b905e646f88e3104a0d2c1934037913200dc46f417798de0df41ff85ba82e70dec52c416986ba287431986d482bf06cc0f481b482b7352c62541598236290c1c9829f0f962c8a04dc09b0235053614884e8828f107423e811b0f9e134a089c53d083a129c17a8359050a044c5768294827f14f42ca800d0ab615640bc8282827b090407d800d0e75024661684850b0600f40938090825f12c42c9848d06ba005c1d5852b0235002629e80090c31048e4f68a22823b0bec34084010cc6189c098812d188504360b48c2280af095419b405380ae014c126410b893a1ba409f40df81be03840de81bb03b103f62c6839c81830a3431840bb8c861f5444388d10d46050c285409f872e0b1423288008137290c1d4839280630de4691867310662b746458844800b059400280311b4501ae3b4876513da257443b4031813e13041d684b100d6150431f823b083a00c406d8bdd12b616ec56585c11772059c3b5855f06be10dc219804701360a1c16780bb04ce2eb435e80b281770c2c30181ee813708ec097403189621304035863f083a107c05d809f0062026c0a380c10792191c2588379107220f44228b7106e20434030881481831304258878900d618fc20e80bb013e00c404784c10b1a12c43c48ae70062027c05d806b0c7e107c20e809b0c8e21a4355819708b6048c0338259018e20e441e88450ff2025c2f584d91459026e40988fd114a24144658ab111b211b42f382530046026c2f583c915ce14cc2c686ab018101ae05d809f098200c41d684b101f602fc08e82870512) (ReplayFast.packedGroup 6 0x23a004c4b100c2122412982590c8e1fd42c185db01c60bac4df8837108a2b7442488170012088463588470c2601ac0a540198032006c12341858026108423f834302ff10f42f7844282f30da46828cbf118d05de2a3847e82e3175429e85bd143a16ec63081e082d311ec2e9412d94ca0cd40968107001d03b62cb80ec8267084409984010d4d0566174869a82a3165c29e8650829b191400041498b8216f428683fb041d04f602e809a825f1ec4246802b05250496002849a823b166c0a641198c8e0002089c17f15c103ce2a086350f4e05fc371815c81cb0b0421f80e5088103b60be8ae081cb0f7c26981091261014611c802f083e2c0c2fd82d10fc61bf40288ca0805b0d7c1ac835d083a001c006853d0c7205dc01640e38f620ef4660812e8187074453286a10d9102f623384a681631654006853d0721012e24484c51aa2107c02582f50b0e03da055c49504fd01f635585cb0f8e180203bc6ab00ed01e611c86710cda0b542f58a9309aa17546bb853d134a16f448a807d039e01e4621408d91be238c412857b11c20f242e48178810b1adc56640818f6e1abc14381ab031225ec2008c4080ef04740d540678902008c1298c5d08aa135c0498a0f0ce9017623e86b70d0a025432d40518bae072407b85bf007e0f0435340338cd22a7a012c48d14b5000e0b580ab0331000642681510962000402e805104a2009400188fd156200cc452806712250146012800311fa2ac4019805d0002244c452805106aa12c4033c78912160bac3ac405191fa00cc02e80031196009445280011226019c12c805108b6117c2c185db1172242c175871f0012071a028c003000200cc03389130cfa0174028833b0f1212c2033c4b11aa20c7420f835905a218fc06740518472009400188fd156200cc000891311962294028878f14ce24144d284490e6a24d403387ef0ade163411b89a680cf12c40198003004a00043c4841f00ed014647e8003119600944528733132500ce02e80031196009445280011226239c48386cd08ca014425f84b100ce107c47e8ab1006608e44d289051586113c63682890f1e20bc2bf8b388067000c000805d00a2204c36689071122244c6918355162e1e54365803280cf000412c89130006232c02e889111ce0144409884d070621ec25884bf004a229423286cd120e23f448487330f1e31b448280638a7a05c430c405180a2018c43285250961018e000805d0d9a000c47388911226232c01288a505be26ac47e405d8006009400088fd00c6014402e8ae714be1adc432882f0cba0a3c2a9406391fa0004489800300c619f401285b9105e019c2c68081117201845a2860710c9020600080670b1a08dc01288a511fa16e4417857f0d72000c5588063122619f44658d630e6a1ccc49a878f0cea15ac16a8185031621941438a9504ca204c4268035010a09f4049846280cf16e441786b911fa000c0128aa112b2154c432406391fa12c400e80510a22000c012800100ba2b9c52f860a80bb10a4485405180060094000858d00a2242a00ec5030c9d000e02e882f003a163422c88e7004a2294000891311fa15fc0018485163a305c42682690516224443288af060e241446c853d0baa08c425882ef0436070c3534003803a163400186b7156a31f2001c01d0b1a009400184b1053225b202ec01d0b1a367c52f8003051213d2001c7eb00050076258802508fa018c00e864f00c201a435c82950292152c1c98417016211fa00ec0010396242c01288a508fa018c3a7882f0b161074489801d12da2ad4288828706560c9402e863900ce02f419b40678002072c385891280bb18d429f85410a7a18a445d80750561007623e8025003a14fc2a086291602103a00ec0010396018c20e847d1216009402e806701b602041ac835f003a05dc40540819216018c00081cb00ba019c06d847d0e9e1074489811b0f9e157c14281e3097a2472033c8fd11ce0094452847d0e9e20bc2c5841d0002244c48288bb00d61a4c1438d2d0c7e171400f80c280bb107431c80010396239c4858025114a11f4031874f105e162c3ba833706b20d8c147805d1b4e007c276405d883a18e419b835908fa044c02e83d880c7107423e890b004a2294000891311220bac03188e70d76196c2b7859511fa08dc4178761069221ec3b2806b12ba2414046853d094e017400e83d880c7000403185950dce018c012806900ce157414a4067883a18fa031c41d00c618fc175802500d225b4134800110ca094404089490126019a040cab50a46026a031c025156a11f4031852309e2290c17a837d0665018e48582eb004a01a4031896d129202041448477015902064a4809305d625b4134800110ca0944033c001122608dc507866e80c725b401288a50002244c29e8299120a23f404d82510af214844398d08804b00042c980250f02120c01580630d7612c420e835d18f61104293853f0a822c044a440638962000401284830056164c22c8063185a04944fd8cc111ce1e043448913083a0d7456f80f30c7e2b3c25b8ac3023210141ee4063804a164c00084830056000c258841d06ba1e62012c02500c60a1c3d884b080c700942c980631a6e124c660812f0cb5018e3e48001004a164c39b8cc1109a005c326402591fa00044898865004a125c6b78d8d164a20bc373889104d2)))) (q (q (ReplayFast.packedGroup 6 0x3600484d5001a004403bc7e300e20ada008c011001a002426a80fb0c6a0cdc2e18341087a12445ff8af90151004600680090006368c25b8bc50102011c03b81f10bae2d6c15782b30002134c31a801115f2008c2e186d3168a25a4129833b0c8e15f403c407789aa07dc2de8ca90c6a150c03883d2801b01dc006808187c60f542df400d801201dc5e2800c80ef002426a80fb087e110c24686ad02a5003600484d501f6011c00686c70bb21f2c22184410912134a006c53d0099002600482a9001a00a607d89a502c9003600482a90fc60aac5818545083e04ac02183c5073e01da004c00900522c0c0e886c1001a1b2439481590d41018e41b88390692205a006c0290d820744581800d02b20b341128164801b00a43608b03083a07442a28013001209646c7800d00c622b430187c3136201de06d8da880c700040ca82530d9a35143c6805b018d0036014800903a21514009800300460c341eb800d073e143201fc1d101fe098a014c009000603ec01f80290fc6150c153807708fa0c2400685c306820d141df811b0f9e110465f84550322018c287852313e501de01487e3054e150c01f800904b2000c00080810b8617042f5800d073e0bfc175825300ee123c3c68711011e12dc1148164811f0014323849b09ca20f2040c00100521f8c01f800905aa0d041df806304a601dc19184b700f21a4418f4079875a0964323883d09ca1b6c5d34077800600046d1848900d712440d9406385fe0bf43534053907a1c8441c40518c8e08ca025c4a702c900fe014800102b21f8c2a183bf054e170406d87f4805303ec253804c803711f42d6400d90622e52004c41f1606002420f81590c820f042658ca1096a32a40e48133056a18d43d54009883e0004017800700062e5400684b307860022006c41f0002328428d8009894e1fd2001c23909620024003841f005e094c00187e305a22c144d284c50996328402880f7000200a40e48d010d7618341528b53007e0ad454b82d50d4e0ae46d5897518d2263c597400380021fd40048007000212c4025800d00a6000c14582990035014e0018cc105160a1c00482390962107c31c848d06b6010437c81650a82174c2c980f70582005c17b804e809b1fd40004003801a002411c84b1083e18e4003804d0f621234330835b0b3201142f18697116e0b9c0c48ca9000501360068239001212c420f8639009a05942a081ff017d013625880090472107c31c8053001a01342a0853f08e2007c58080630cba01ac21c80ce80d7002411c84b1083e18e42a0853f01ee003400384430996133464d86bb0bbe291460080f280c7150400381ff00a615bc0474053891235441028660809b00240008007001a15d40d4400d801200040038253096208e465e8289001a0b54173804d0a4a19844b6865d0076116c24481950d121aec1d0874500a612dc65084ab045e06dc321817d00c6226a029c00d096232f41448009009a25b411c802f1b5e149401d8053083e18e44f0816b16c203bc0c280f680c723ac39788ec80a709745d6815f18e901362ca8164801b311c1448009047212c420f8639182629dc07b853f02c9002611c800905f600341448c4717a609840268a770022010408380f8809b0004004808105f608e4006828904c212c45e980fb197a008c3f1813f00c601d40518b011322014c026843e80a7045426983df0882013622d82a51b562cbc68c80bb01d10036026800d00120204011815d00d60bec11c8b4d13220424008875304cd0136006800900ee0bec040802302ba014c0358991009a0424007406b822a0b4a029ca650a8a07444a5400d80120bec0408053001a00565328335020e363c061400d8962002411c80530fc60bec040802301f611fc00689a5058203945218443091a053c5f581990d420052029c00905f6008c258823900d611fc03c8053015a0d0c08d405381f6014c03a8bad0686032a029c2b716a629dc0d7805280f30024258823908fe03ec17d80810046098414582c101ca290c2218657068606ac34080f10ee501ae004807705f608e40358267014a29ac6218107009a003a035c00900ee0bec04084b1047201ac612828b058201e452180b280f305040988cca80d7059c53581bb056d003607d84910d0500260008009050e1fd40428189001a0a1c4bd818905ce12c411c806b08fe14fc03a812880d7059c53582b719e20b34007400d896208e4006853d08fe07440a44063883a08e43f18b030159016e38884bb024900263fa84b100c60024129841b04b212c403c85a10d7629744df806b00b623e447b84871139016e1298259137e01ac26d84bb0d762a5c20d86b10f261d3402d84f91201016e129841b04b226fc03584db0d621e3c4f686bb152e276c1b4805b083a11f422a80930379016e129841b04b226fc03584db0d621e3c4f689db0f22289402d850904b6138c0bc406b8836238c44288e111be20942e484e3063601ac45f4079801212c40a3807914dd051e2c6835d0f6212346608017159e10440a3407984a6096426d858d0012106c2588079051225b40a5407989621634292818d0d0a0e4c0498079037b1e3c041c6df0c8e20dc40b87f9107211d4041407984a6096426d80090836191c03c418d84a6096426d80090836052e32384b10b1a1494422807912aa0c0a00dc64715b6) (q (ReplayFast.packedGroup 6 0xa401780010c8a008c12980130012000c6d1800d107a211c422883b0912193c63c856f102e062c36284d709ca096459e8af912c100a6017802304a6000400180130d121a34014800d108a21245d88a5f0e8100be01780010c8a000c0098da30052297c35b88451076205c14b8a910ed900be00d8837005e00043228013001231a441d85a10b2100be00980090d5e0bb43bc4029906e006e08c801b0042000435188408043008c000869104a5006e00d863b096200841298023000e09640098029197600040ca802f1182237444d805b0e623222017c0290002004c188802104a6008c25880031b4601ac4344029896200841298023000e0964009800900060f2400081950fea00a446288bf118e016c3aa876701a615dc0178894805300841298007004612c400087f500120f24001802906c200bc5b8831104f615e449b402f8b2a004c246810d0f620d7402c81ad0fa100a60108253000e096401184b100021fd400981950012000c6d1808d097613cc5b88721005e00a200bc48d0b26005a017c2210af6000c6d180010012191c08140298026207c3fb859301a1008600080031b460b7c18880290f1e1c1c01084b10c8e00243fa80031b460b7c1888013108a31ac3c4884104e208cc1b0881680531914335800300260024661866f111e251454c8789032900860018da305be002432380050cd6316c2e888468037190c0004015957e04f2009c1650962107423e8015002614fc1ac82f50f9e00841b08ab30b261634032801b0882011401483ee80370d84004800109a6001c129801f051e006a010c47d002a107407a4015883a161c00a401b8006173a00ac015066e11f420e800900362c0421f8021008204541064021883a006c580802108fa11046418337000600bc523847d12da0a4c3278570805f11f400480031b4616543a780010ae22ad4323802308b21a244238c5b0afa094c63581a68043006c641841d160205a401d847d087e110400a83370012000c66c801f094a013c23f8ab51aae0c94101854f03620a4a00dc015066e11f420e80090006252422a807f07fa0224043837d077a1ec41ae85930a4e006c003835b0b4204bc2f080ec80372b7c0ae84d3035a00a4089401588fa107400a807100ea05a42894015883a161a008c4db00b62a72007c47d083a006c2208183067e0352006c6b90155002625880210012004407d8335083e2994083800f00aa037401f812d04b2010c00685eb0002065400a816d04a600dc5ee83ad005e127c610871115221e344ef403796b61fd2017c253032a17ac1d685f5093e111439f8711091a27b43c6866d1a021a3c6bb80368043002400880fb066a107c5328107001e048401f812d091214d435c80148023012c01080090fc6150c156802f0b820d040088bc515ed004601087e3055a150c01785c106820ee45818011008e134c0bf404780421f8c1568543005e17041a08489088201bc5ff402f80421f8c1568009005e2f145ad8164805f00843a18443087a04142f7402196060034004800301661f8c01785b10b5e0acc0f880ff00ae0d5c1ac8047166a17a401081110bfa187430f861b087e067432e83990455015e221843d022217ba017c009001a02cc3f18b03005e01e404084410886122402b408186ae02a40234057891a004402187e3001a10e426983b902ae015a03ccb03001200340598011005e150c5ff849100de01e40e4804706ae029203cc543056617044a5834108790046008892480df010c0b784910006368c03c806f1b3a09ac040406f8046094c5a280010922000c6d1864700de02064998c6880f32d1403bc31f000100be004800d016600bc08882b30b6e1d0c004800d01661f8c02180570f9e0ffc051402f80120034059802f068216dc5e28442805f002400680b3008601dc246802f0c060e04047402f8086000c004800d0166150c03b8491016a122422d8b030b82004412c87e305422b2c2f58da304a614245458079022e110c000813706b200bc0a284250d9a1e3c0408792805f000412984910912116c2f585fb1a022cbc01782c280f310e40878057026a0ffc3534077817a0592021c00d0012000c20e8b03014201dc02180eb0165010e20e847d0f9e0104021854306a60d641a0833f01aa2b2c22a845105de022c66681d7014e1004287407781421074581800d001201dc023801b00f202b4059c3370b6a1b1a056c41d1606028403b8047003601e400685eb0fc6150c1ab83b90236015c0b9892915962ef45ff8c8d06d20ddc35380a71292135c38e82530d3a20643368d9f0f1e15d44f685651a3101e603887e30a860ee4692407781421074581847d0012072403c843d148601dc054c635066e0d0431e40798012107423e80a101520724022800300f22d4c31a83370c7a24940f2834509a6115422883890192148c32f40798012107423e80a101520a8c03c40a983920abc1598635066e18f449283450f69028620e847d001a00242d880a1056602a45ad804c815301045e285a880530f8c1f0400d801a00a419b8635001213540e48615122a02964948164814712341c0408f95360592040c7070e9a26241114079934a0132017c09d1ac900a600484d5005100460e781c9005e315465086a707f22d8434582ad180d003600484d5001a004431a8d6d066d00463f180f7056d) (ReplayFast.packedGroup 6 0x17c403b82d9005a286455483f68053003c5b8402180820e14013800f00ee008401488b4808312c40b2800f004e11f40098583012200e4105822c804f12c4007803f0026009c65e863b023220dc41e88490f1620e42328579081600d41298add02460c4a01ac00f107a004c3c58c63000e09640228000804f009c54b8689006a001c12c863b007e000425d8013032a003c5b881650c8e30b40294035804e2a5c00780130d75009e03b8039001e004c0018d230232318c013825302ca0b6400b8320804f010401f81190ff211a40a1800f1092205c422857b0026318c3cd8197043200e40018d23000e096401a810b002e210c02487170e361bcc39989ed0e9a0dd40d084e708960f3c1b98097004e061c0ba4049844200fc0018d230f520af400040418072003c0018d23118620f44408821118e01041298035002e32ca023c465008d00b640b88390ff221240628062801f000c000803f002612c401682530d9a003c08e80491b461fec02583bb0c8e3132025c051007d012600986cd04a6000c0008d23007e063c65e847d0c8e20dc4228839107a0b644d5400f9a42004c01682530962000401f81650c8e0de4422804909ae136c0ca8b211292096423e800f162a122c0b4835d099a1b545a34049906e004c3668253007e000c6918d110eee1e3c3fc870709d229343df402d8962000400980031a46001c65d86ab053a116c23e8491005a2f8408c81f8805b091401f8077152e00b2023c4691001011601f84bb0e422dc2021c0031a461c5c38a87070e22274455c849a80832c642f88aa90f3900fe000801314dd00d6009802d005f0464420402d803632c4116802d02321fe2016c00704b2050c00084650d4614ea014c077088e18ec0048da3001e008408c88488043001c12c863b007a004c25881270002046440b884110721fe425d842680370464422401580060eec258400f800233ec0098077018e059400084b108fa21a4129858d156a1a244b682690006348c00982d9002a14946d1800f0c8e0de462d83c6802b00043ee8001096205943428393012611f443482531b4a000c6918af301061c5a009c0010026008418f40138962004c00a801b0002000c0118253091201342c184571b4632d41b087fb0052191c016883910922b7442286850162019c2bc839306d2024c073402d82a22b7463581a7108d00a665680008037013400a84890046094c00080030b060d846d184570ff6006c12c8ba70f1e1c1c323892d0ff1006e2448003167a13146a883a30632346a00ac001003601dc00a86470046094c22380031a2e348a00ac0010036191c41e80690432005200dc04d0002008c129864701c6033200ac0130006348c01182530002191c5db8817106e212411082d9062a1c4c4ae8add0f39004e3c4804c801f003c1348d2112d9003e00082530c8e003c0b28817106e21042ea8d77060e0e4c06c83590bca0962007c0010c8e09240df400980120924014800f1042004c00482490052003c41080070006005429e80db0b2a06d42ac8bb90bea0fe42574015849200a4597800f833611f400a801b005e026c016800f08760d8a016c47d005a1a12017c361037100a600480031a46001c12c8023049200a401783c9006a207c44f87a511322284000869f0976172401d86af10fe0b5c15e845d0f0a1df43b1870f138216ac06f829a807711f44b58ab516ee00dc2ca809506c500d623e8035146a0a341bc403788fa107421f811b0d4a026a01ac02f0792008c00382590492000c691800105d60c7c01a88e10f5a20944718037096e026c1b088a8806f17242bc82bd05ae05ec22e84090f061e143be89ed144a1c3c5348a0302020a6c1b587f2806b000425d8001079200dc01a857916e100de06b8000806b000c691845d0f0a28944eb8b70805f11f44348a370b361ef2014c0090046225445f88210052297c08e8049000100a601188bf118a001c0018d230792231c2bc840b00522204354800109ba17240bd40299042004e0608b2e8013008c00484d7005200d43578013031611f44a48cbf156a267404983690ade093c01787090792101a01ac0290012135c0c5819f004609240018d23002611f44a48cbf0002024c1b4802f079226fc2b5875d13da1c343b48861032624ec2bb882a805f062c0cf86ab10d226742ba85688053002426b819f004609240b6801b002706540004009833e008c12480030026002400a801b117e220446386a90a6d006e001841d08fa006c29e80db005a309c220855f02c60bcc039401b802a167c4b681b905250056011800313621aac2fc807d187605c4340841d08fa1414104820302a618b43e785d68013004c2d1818b033e000c691800704b2008c12483110d5e30540cd8001100a225426e88bf066209d401a8009002a183c2fc8cc90d0218ac16a83e7178e1c2437a8935034a068c0ed805f03fa159a00ac8bf0eae231c55d805b0e8d004e000802314de32b400a80130afe0e6a00ac47d033e092400d8029005e1aac00a831e805f167c60c860c8053006c003825910d22dc402d87550ece092c5298c151115006e0018d23000e0964526805b0e09004e0018d23017209d40ad8249013611f400983c910d20174306401388fa062c2b3875d0e1a093c04980ae801304e404c82e301c2093c383811e80070004323801b106e))) (q (q (ReplayFast.packedGroup 5 0x340078cfb030214046564009800233ec00680130012094c002847d0e4e1a240008cf504b22dc42f880108027003428a800904a611f4002800300261444548869d000215bc35b864718f200c2009c003001a0024129847d001e0e140028d2306c6026c1c980d907be229c0c1874f00021a3c05b8702801311f4223800f070a00140b08da30012006a006c00d005e12c4000802304a6120400286b9001e0e140018d2312d62a4455a8061006e0a341b184cf012a0d6445987ff097100362178259001e0e1400280031a4600bc0118253023220f441d8845001a139403084890ff2368c63c846d05ca1e8c0f5400f8962004c0078015091a00140158164802b001435783bd165e123400286af0c5e0ef43de848d000a05846d18297182a1abc1de8a3504d2066c68c83c9083a196c2b789f703161d74386824f012625441bb83950f9e1104610807302ed004e009800f091a00142238015051a0a3c01c80170032008c1524019800a0a5c2468015050e000c147828d1a46094c00087030d1a275200ac0050f5e197c35c82a48027004c0078005091a0a1c3d781648027004c0008647107200140008d8d0fe9004e00980150072111c00b8164802b368c009881f008e200404e8275002a09645d287390e1a093c0c5889c802b000c691800704a600043478032802700141468025001f046441c4005800a01da005c0091185001608c800b0042368c0028917002a009c42140058042368c00280130f16003c63180031a460b5c005803f0032210c01482531a2208cc3c783611ade1ccc38c883a8053001441e800b004200fc003834d004f0d840a6883a802b00846d18005107a003c424800b007e245c6b78839004e00541294027801635bc41c8005004d0066002883d0042368c0018d2305ae002c01f801904a6001c1a68d6f1072009e01a884480330084002883d001e2124005803f046635bc41c80158b662112005c00f000600840098699000100162588077000a111c0108da3001e004c31d800900161aec01d400b8006348c0108da30c760014223800904a6004c36682d7083a11f40078d9d019a00544b282bb0e021bac5b88019157a108c005878f0eb21c1c1b7836b00d900160018d23004e001c12c80211b4600fc258800500522b240008da50ff612ec03d8043189500a62588021001e004c014896d052604ec0b240298b260592013c021001e094c01380290b261fd413b82e08053004c258800f0d762ad2013c4b1001e004c2ce8892804310bc00d8021004e046441d4027804e11f42c181648043009c02083851022003c01f80130006348c01e802104a61b3425881270052) (ReplayFast.packedGroup 3 0xe14002847d0016059400f8cd9051e0d8a005c009000e094c00280010d1e145425880030a2225b444982870e150026258800119f6002400685150022094c0028c150002002c00a80131b46297c00783850c8e1cf200ac00d0d3e0602005c259001a000425d80090a2a065400780050022094c60a800b002633ec0c087211959004e002853302a9002e00882530012003c1c28da3001600246d18259001a000425d8515032a00140088253182a003c1c2809f0e66191c3a4863b13ea1db40c08a5f102d0046004800d001e000c69180111b460b9400086470d1e20f44d588448023001414380090002004404281648023)) (q (ReplayFast.packedGroup 2 0x3c1c2847d0d0a25ac55a8cf519b2025401b40038012000c0068011000e00bc005847302ca0c5c251821280230024258800f070a001400e8b4509122d3a003c009000e0004129800f005e046441e88450a022122006c009001a12c4002801d02c9003601780090002001c00783850a2a17fc00484b1001e) (ReplayFast.packedGroup 1 0x13040078385000a0024258800100061adc52f8a91000e059432380fc800f12c400286b71522))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1836905 : (runProg 6 (evenMask 217) (s1836905,get4 s1836905 0) p1836905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h58 h90 h115 h123 h125 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1836905 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2841⟩,⟨⟨Z421,Z4092,Z421,Z421⟩,Z1392,Z2255,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4158,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1578,Z2422,Z3564⟩,⟨(R Z895 u90 90),(R Z1797 u115 115),Z2659,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4038,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1181,(R u121 Z2098 121),Z2890⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,Z1459,Z2303,Z3279⟩,⟨(R u71 Z714 71),Z1618,Z2462,Z3652⟩,⟨Z973,Z1841,(R Z2698 u115 115),Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4055 u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),(R Z2167 u122 122),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,Z1492,Z2341,Z3319⟩,⟨Z755,(R u65 Z1673 65),(R u121 Z2523 121),Z3739⟩,⟨Z1031,Z1892,(R Z2751 u125 125),Z3944⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4072,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),Z2226,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,Z1544,Z2392,Z3436⟩,⟨(R u65 Z824 65),Z1741,(R Z2593 u122 122),Z3805⟩,⟨(R u70 Z1086 70),(R u70 Z1950 70),Z2792,(R Z3975 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2023,(R Z2854 u115 115)⟩,⟨⟨Z454,(R Z4096 u115 115),Z454,Z454⟩,Z1410,Z2261,Z3264⟩,⟨⟨(R u70 Z668 70),Z4162,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1583,Z2429,Z3577⟩,⟨Z905,Z1817,Z2665,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,(R u121 Z2106 121),Z2906⟩,⟨⟨Z510,Z4113,Z510,Z510⟩,Z1466,Z2313,Z3284⟩,⟨(R u71 Z723 71),Z1623,Z2471,Z3683⟩,⟨Z984,Z1850,(R (R Z2721 u49 49) u61 61),Z3918⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4059 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1497,Z2359,Z3337⟩,⟨Z775,(R u65 Z1682 65),Z2541,Z3760⟩,⟨Z1039,(R Z1902 u69 69),Z2755,Z3950⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4077,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,Z2230,(R Z3182 u61 61)⟩,⟨⟨Z610,Z4146,Z610,Z610⟩,Z1562,Z2409,Z3463⟩,⟨(R u65 Z832 65),Z1746,(R (R Z2618 u49 49) u59 59),Z3828⟩,⟨(R u70 Z1095 70),(R u7 Z1962 7),(R Z2805 u126 126),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2049,Z2880⟩,⟨⟨(R Z472 u90 90),(R Z4100 u126 126),(R Z472 u90 90),(R Z472 u90 90)⟩,Z1421,Z2265,Z3268⟩,⟨⟨(R u70 Z676 70),Z4166,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1587,Z2433,Z3591⟩,⟨Z916,Z1824,Z2686,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1204,Z2145,Z2911⟩,⟨⟨Z521,(R Z4117 u115 115),Z521,Z521⟩,(R Z1477 u125 125),(R Z2326 u125 125),Z3299⟩,⟨(R u71 Z730 71),Z1634,Z2482,Z3718⟩,⟨Z1000,Z1866,Z2730,Z3926⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4063,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1347 u59 59),(R Z2217 u123 123),(R Z3077 u59 59)⟩,⟨⟨Z567,Z4133,Z567,Z567⟩,(R (R Z1530 u90 90) u126 126),Z2368,Z3372⟩,⟨Z784,Z1696,Z2579,Z3764⟩,⟨Z1048,(R u70 Z1935 70),Z2764,Z3958⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4082,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,Z2235,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1567,Z2413,Z3509⟩,⟨Z840,Z1754,Z2648,Z3854⟩,⟨(R u70 Z1103 70),(R u71 Z1991 71),Z2811,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4033,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1172,Z2062,Z2885⟩,⟨⟨Z480,Z4105,Z480,Z480⟩,(R (R Z1450 u25 25) u61 61),Z2278,Z3275⟩,⟨(R u7 Z697 7),Z1612,Z2458,Z3617⟩,⟨(R Z947 u115 115),Z1834,Z2690,Z3906⟩⟩,⟨⟨⟨Z188,(R Z4051 u90 90),Z188,Z188⟩,(R u121 Z1255 121),Z2154,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z527,(R Z4121 u126 126),Z527,Z527⟩,Z1481,Z2330,Z3309⟩,⟨Z746,Z1638,Z2486,Z3724⟩,⟨Z1004,Z1884,Z2745,Z3934⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4068,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1356,(R Z2222 u123 123),Z3098⟩,⟨⟨Z578,(R Z4138 u126 126),Z578,Z578⟩,Z1538,Z2383,Z3384⟩,⟨Z790,Z1727,(R Z2588 u122 122),Z3789⟩,⟨(R Z1056 u69 69),(R u70 Z1944 70),Z2783,(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4086,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1387,Z2250,Z3246⟩,⟨⟨(R Z627 u69 69),(R Z4154 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1572,Z2418,Z3517⟩,⟨Z875,Z1777,Z2653,Z3866⟩,⟨(R u7 Z1120 7),(R u71 Z1999 71),Z2834,(R Z4016 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2005,Z2846⟩,⟨⟨Z424,Z4093,Z424,Z424⟩,Z1393,Z2257,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4159,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1579,Z2424,Z3572⟩,⟨(R Z896 u90 90),(R Z1798 u115 115),Z2660,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4039,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1186,(R u121 Z2100 121),Z2892⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1460,Z2304,Z3280⟩,⟨(R u71 Z717 71),Z1619,Z2464,Z3654⟩,⟨Z975,Z1846,Z2700,Z3914⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4056 u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u90 90),(R Z2168 u122 122),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z552,(R Z4126 u115 115),Z552,Z552⟩,Z1493,Z2345,Z3320⟩,⟨Z758,(R u65 Z1676 65),(R u121 Z2531 121),Z3756⟩,⟨Z1034,Z1895,(R Z2752 u125 125),Z3946⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4073,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),Z2227,(R Z3104 u122 122)⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1546,Z2393,Z3437⟩,⟨(R u65 Z826 65),Z1742,Z2613,Z3806⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),(R Z2800 u126 126),(R Z3976 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2028,(R Z2855 u115 115)⟩,⟨⟨Z460,Z4097,Z460,Z460⟩,Z1411,Z2262,Z3265⟩,⟨⟨(R u70 Z670 70),(R Z4163 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1584,Z2430,Z3578⟩,⟨Z907,Z1818,Z2666,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,(R u121 Z2107 121),Z2907⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1468,Z2317,Z3295⟩,⟨(R u71 Z726 71),Z1626,Z2475,Z3689⟩,⟨Z987,Z1851,(R (R Z2722 u49 49) u61 61),Z3920⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4060 u90 90),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z557,(R Z4130 u126 126),Z557,Z557⟩,Z1509,Z2360,Z3339⟩,⟨Z777,(R u65 Z1685 65),Z2570,Z3761⟩,⟨Z1041,(R u6 Z1909 6),Z2756,Z3952⟩⟩,⟨⟨⟨Z368,Z4078,Z368,Z368⟩,Z1376,Z2231,Z3211⟩,⟨⟨Z612,(R Z4147 u115 115),Z612,Z612⟩,Z1563,Z2410,Z3479⟩,⟨(R u65 Z834 65),Z1749,(R Z2619 u59 59),Z3829⟩,⟨(R u70 Z1099 70),(R u7 Z1978 7),Z2806,(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4030 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2059,Z2881⟩,⟨⟨Z474,Z4101,Z474,Z474⟩,(R Z1422 u90 90),Z2266,Z3272⟩,⟨⟨(R u70 Z677 70),(R Z4167 u126 126),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1595,Z2434,Z3614⟩,⟨Z926,Z1825,Z2687,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4048 u90 90),Z141,Z141⟩,Z1210,Z2148,(R u121 Z2942 121)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R Z1478 u125 125),(R Z2327 u125 125),Z3300⟩,⟨(R u71 Z732 71),Z1635,Z2483,Z3719⟩,⟨Z1001,Z1869,Z2738,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4064,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1348 u25 25) u59 59),(R Z2219 u123 123),Z3095⟩,⟨⟨Z574,(R Z4134 u115 115),Z574,Z574⟩,(R (R Z1533 u90 90) u126 126),(R Z2379 u126 126),Z3373⟩,⟨Z786,Z1721,Z2580,Z3784⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),Z2768,Z3960⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4083,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1381,Z2236,(R Z3236 u59 59)⟩,⟨⟨Z619,(R Z4151 u126 126),Z619,Z619⟩,Z1569,Z2414,Z3510⟩,⟨Z845,Z1760,Z2650,Z3860⟩,⟨Z1105,(R u71 Z1993 71),Z2812,(R Z4011 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4034,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1174,Z2063,Z2886⟩,⟨⟨Z481,Z4106,Z481,Z481⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2297 u41 41) u61 61),Z3276⟩,⟨(R u7 Z700 7),Z1613,Z2459,Z3618⟩,⟨(R Z949 u115 115),Z1837,Z2691,(R Z3907 u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4052 u90 90),Z189,Z189⟩,(R u121 Z1257 121),Z2161,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,Z1482,Z2332,(R Z3314 u126 126)⟩,⟨Z749,Z1639,Z2487,Z3733⟩,⟨Z1013,Z1886,(R Z2747 u125 125),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4069,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1360,Z2223,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,Z1539,Z2385,Z3388⟩,⟨(R u1 Z798 1),Z1730,(R Z2589 u122 122),Z3791⟩,⟨(R u6 Z1069 6),(R u70 Z1946 70),Z2785,Z3970⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4088 u126 126),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1388,Z2251,Z3247⟩,⟨⟨(R Z628 u69 69),(R Z4155 u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1573,Z2419,Z3545⟩,⟨Z878,Z1783,Z2654,Z3868⟩,⟨(R u7 Z1127 7),(R u71 Z2000 71),Z2835,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2011,Z2847⟩,⟨⟨Z437,Z4094,Z437,Z437⟩,Z1407,Z2259,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4160 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1581,Z2425,Z3574⟩,⟨Z898,Z1799,Z2663,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,(R u121 Z2102 121),Z2896⟩,⟨⟨Z504,(R Z4111 u126 126),Z504,Z504⟩,Z1462,Z2306,Z3281⟩,⟨(R u71 Z720 71),Z1620,Z2465,Z3656⟩,⟨Z976,Z1847,Z2710,Z3915⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4057 u90 90) u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u58 Z1289 58),(R Z2169 u122 122),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z553,Z4127,Z553,Z553⟩,Z1494,Z2356,Z3333⟩,⟨Z768,(R u65 Z1679 65),(R u121 Z2532 121),Z3758⟩,⟨Z1035,(R Z1900 u69 69),Z2753,(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4075 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),Z2228,(R u58 Z3176 58)⟩,⟨⟨(R Z601 u5 5),Z4144,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1547,Z2394,Z3439⟩,⟨(R u65 Z828 65),Z1743,(R (R Z2615 u49 49) u59 59),Z3826⟩,⟨(R u70 Z1091 70),Z1952,(R Z2801 u126 126),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2033,(R Z2857 u115 115)⟩,⟨⟨(R Z468 u90 90),Z4098,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1419,Z2263,Z3266⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1585,Z2431,Z3579⟩,⟨Z911,Z1820,Z2684,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,(R u121 Z2109 121),Z2909⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,Z1471,(R Z2323 u125 125),Z3296⟩,⟨(R u71 Z727 71),Z1629,Z2477,Z3690⟩,⟨Z991,Z1852,(R (R Z2726 u49 49) u61 61),Z3923⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4061 u90 90) u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,Z1510,Z2362,Z3341⟩,⟨Z778,Z1687,Z2573,Z3762⟩,⟨Z1043,(R u6 Z1915 6),Z2757,Z3954⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4080,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1377,Z2232,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z613,Z4148,Z613,Z613⟩,Z1564,Z2411,Z3488⟩,⟨(R u65 Z835 65),Z1751,(R (R Z2620 u49 49) u59 59),Z3830⟩,⟨(R u70 Z1100 70),Z1979,Z2807,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2060,Z2882⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R Z1427 u90 90),Z2268,Z3273⟩,⟨(R u70 Z679 70),Z1609,Z2435,Z3615⟩,⟨Z929,Z1828,Z2688,Z3886⟩⟩,⟨⟨⟨Z161,(R Z4049 u90 90),Z161,Z161⟩,Z1213,Z2150,(R u121 Z2943 121)⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R Z1479 u125 125),(R Z2328 u125 125),Z3307⟩,⟨Z735,Z1636,Z2484,Z3721⟩,⟨Z1002,Z1880,Z2739,Z3930⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4065,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1349,(R Z2220 u123 123),Z3096⟩,⟨⟨Z575,Z4136,Z575,Z575⟩,Z1534,(R Z2381 u126 126),Z3375⟩,⟨Z787,Z1722,Z2583,Z3786⟩,⟨(R Z1053 u69 69),(R u70 Z1940 70),Z2780,Z3964⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4084 u115 115),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1383,Z2241,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,Z1570,Z2415,Z3512⟩,⟨Z858,Z1763,Z2651,Z3861⟩,⟨(R u7 Z1116 7),(R u71 Z1994 71),Z2813,(R Z4012 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4035,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,(R u121 Z2093 121),Z2887⟩,⟨⟨Z484,(R Z4107 u115 115),Z484,Z484⟩,Z1455,(R (R Z2299 u41 41) u61 61),Z3277⟩,⟨(R u7 Z703 7),Z1614,Z2460,Z3619⟩,⟨(R Z950 u115 115),Z1839,Z2693,(R Z3908 u90 90)⟩⟩,⟨⟨⟨Z190,(R Z4053 u90 90),Z190,Z190⟩,(R u121 Z1258 121),(R Z2164 u122 122),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z536,Z4123,Z536,Z536⟩,Z1485,Z2333,Z3317⟩,⟨Z751,(R u1 Z1647 1),(R u121 Z2519 121),Z3735⟩,⟨Z1019,Z1889,(R Z2748 u125 125),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4070,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,Z2224,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,Z1540,Z2387,Z3432⟩,⟨(R (R Z814 u25 25) u49 49),Z1733,(R Z2591 u122 122),Z3792⟩,⟨(R u6 Z1073 6),(R u70 Z1947 70),Z2786,Z3972⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4089,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1389,Z2252,Z3257⟩,⟨⟨Z633,(R (R Z4156 u115 115) u126 126),Z633,Z633⟩,Z1575,Z2420,Z3546⟩,⟨Z884,(R Z1795 u115 115),Z2655,Z3873⟩,⟨(R u7 Z1129 7),(R u71 Z2002 71),Z2836,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2016,(R Z2853 u115 115)⟩,⟨⟨Z451,Z4095,Z451,Z451⟩,Z1408,Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4161,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1582,Z2427,Z3575⟩,⟨Z902,Z1805,Z2664,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1190,(R u121 Z2104 121),Z2903⟩,⟨⟨Z507,Z4112,Z507,Z507⟩,Z1465,Z2311,Z3282⟩,⟨(R u71 Z721 71),Z1621,Z2467,Z3658⟩,⟨Z977,Z1849,Z2716,Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4058 u90 90),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1290 u25 25),Z2170,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,Z1496,Z2357,Z3335⟩,⟨Z771,(R u65 Z1681 65),(R Z2537 u115 115),Z3759⟩,⟨Z1037,(R Z1901 u69 69),Z2754,(R Z3948 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4076,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),Z2229,(R u58 Z3177 58)⟩,⟨⟨Z609,(R Z4145 u126 126),Z609,Z609⟩,Z1561,Z2395,Z3443⟩,⟨(R u65 Z830 65),Z1744,(R (R Z2616 u49 49) u59 59),Z3827⟩,⟨(R u70 Z1093 70),Z1958,(R Z2803 u126 126),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2034,Z2859⟩,⟨⟨(R Z471 u90 90),Z4099,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1420,Z2264,Z3267⟩,⟨⟨(R u70 Z674 70),(R Z4165 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1586,Z2432,Z3589⟩,⟨Z913,Z1823,Z2685,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2117,Z2910⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R Z1476 u125 125),(R Z2325 u125 125),Z3297⟩,⟨(R u71 Z729 71),Z1633,Z2481,Z3716⟩,⟨Z992,Z1860,Z2729,Z3924⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4062 u90 90),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1346 u25 25) u59 59),(R Z2195 u59 59),Z3052⟩,⟨⟨Z563,Z4132,Z563,Z563⟩,(R (R Z1529 u90 90) u126 126),Z2366,Z3353⟩,⟨Z781,Z1693,Z2577,Z3763⟩,⟨Z1045,(R u6 Z1920 6),Z2758,Z3956⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4081,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1378,Z2234,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z616,Z4149,Z616,Z616⟩,Z1565,Z2412,Z3508⟩,⟨(R u65 Z837 65),Z1752,Z2647,Z3831⟩,⟨(R u70 Z1102 70),(R u71 Z1988 71),Z2808,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4032 u90 90),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1170,Z2061,Z2884⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,Z1428,Z2269,Z3274⟩,⟨Z682,Z1610,Z2456,Z3616⟩,⟨Z935,Z1833,Z2689,Z3904⟩⟩,⟨⟨⟨Z162,(R Z4050 u90 90),Z162,Z162⟩,Z1214,Z2152,(R u121 Z2944 121)⟩,⟨⟨Z526,Z4120,Z526,Z526⟩,(R Z1480 u125 125),Z2329,Z3308⟩,⟨Z739,Z1637,Z2485,Z3722⟩,⟨Z1003,Z1883,Z2742,Z3932⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4067,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1353,(R Z2221 u123 123),Z3097⟩,⟨⟨Z577,Z4137,Z577,Z577⟩,Z1535,Z2382,Z3382⟩,⟨Z789,Z1724,Z2586,Z3787⟩,⟨(R Z1054 u69 69),(R u70 Z1941 70),Z2782,Z3966⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4085,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1386,Z2242,Z3245⟩,⟨⟨Z625,(R Z4153 u115 115),Z625,Z625⟩,Z1571,Z2416,Z3515⟩,⟨Z870,Z1774,Z2652,Z3862⟩,⟨(R u7 Z1118 7),(R u71 Z1997 71),Z2817,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4036,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1178,(R u121 Z2096 121),Z2889⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,Z1457,(R (R Z2302 u41 41) u61 61),Z3278⟩,⟨Z709,Z1616,Z2461,Z3620⟩,⟨Z951,Z1840,(R Z2696 u115 115),Z3910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4054 u90 90),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1260 121),(R Z2166 u122 122),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,Z1488,Z2335,Z3318⟩,⟨Z752,(R u65 Z1670 65),(R u121 Z2522 121),Z3737⟩,⟨(R Z1025 u5 5),Z1890,(R Z2750 u125 125),Z3938⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4071 u115 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1370 u123 123),Z2225,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z590,(R Z4141 u115 115),Z590,Z590⟩,Z1541,Z2388,Z3434⟩,⟨(R u65 Z821 65),Z1736,(R Z2592 u122 122),Z3803⟩,⟨(R u6 Z1076 6),(R u70 Z1949 70),Z2791,Z3974⟩⟩,⟨⟨⟨Z417,Z4090,Z417,Z417⟩,Z1390,Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z642 6),(R Z4157 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1576,Z2421,Z3550⟩,⟨(R Z892 u90 90),(R Z1796 u115 115),Z2657,Z3874⟩,⟨(R u7 Z1130 7),(R u71 Z2003 71),Z2840,Z4019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1836905 ok1836905)
