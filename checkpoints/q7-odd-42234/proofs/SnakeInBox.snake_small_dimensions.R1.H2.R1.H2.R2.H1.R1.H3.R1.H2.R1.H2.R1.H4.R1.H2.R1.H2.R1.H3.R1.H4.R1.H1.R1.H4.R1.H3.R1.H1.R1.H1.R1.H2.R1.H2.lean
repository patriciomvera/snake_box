import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419363537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (lf 17114325151) (lf 9150593986187708924056)) (node (node (lf 139273) (lf 208915598770268) (lf 139273) (lf 139273)) (node (lf 11068532859376786292772) (lf 10201653272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 7896026205551422750854) (lf 3293443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 57731139018789)) (node (node (lf 6375596055) (lf 3522881) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703145) (lf 116561655005256) (lf 106115288703145) (lf 106115288703145)) (lf 9002984002601856041108) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 1859763) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 3441021) (lf 11745419427) (lf 11745419427)) (lf 141300197744825) (lf 9224371956933029675210)) (node (node (lf 12013723795) (lf 8523735103) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 14630838362) (lf 4228243499) (lf 4228243499)) (lf 57729796874249) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62127843434569) (lf 9003074083391570215076)) (node (node (lf 53330676293663) (lf 3342667) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564827) (lf 136353669906516) (lf 1564827) (lf 1564827)) (lf 972895731106496662) (lf 139104396091565))) (node (node (node (lf 79791760605864921497911300) (lf 991287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 11275378728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161600707) (lf 53332555767837)) (node (node (lf 83418980840616371454885892) (lf 1153061708313116862) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 10201735192) (lf 1450033) (lf 1450033)) (lf 972888033719779464) (lf 12986944728738600517664)) (node (node (lf 10671595675) (lf 3244315) (lf 10671595675) (lf 10671595675)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (lf 1080987069898621072) (lf 57731139051561)) (node (node (lf 8264866511433774596240) (lf 3539287) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 2072757) (lf 138553095848026) (lf 2072757) (lf 2072757)) (lf 53332287332377) (lf 140203907735787))) (node (node (node (lf 253969) (lf 17114833147) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 15301640197) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926681079912863791333380) (lf 1008927827197329564)) (node (node (lf 47832447000599) (lf 141304224686273) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833321) (lf 14630920282) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3211569) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 128655075131446) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545656852) (lf 129207851638955)) (node (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 139653681234026) (lf 69823350956063) (lf 69823350956063)) (lf 119311441666201) (lf 1974385)))) (node (node (node (node (lf 1204359) (lf 1085498367919390896) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3375481) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 1558297154291458122)) (node (node (lf 1187977) (lf 141304224719085) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 12080701492) (lf 15906218155) (lf 15906218155)) (lf 14430052551) (lf 123710025195735)) (node (node (lf 31338296188937) (lf 3449251) (lf 31338296188937) (lf 31338296188937)) (node (lf 169328347742228) (lf 116558433779736) (lf 169328347742228) (lf 169328347742228)) (lf 14966989007) (lf 1603338648727093284)) (node (node (lf 12819112095) (lf 3195205) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 125357748158536) (lf 136901614280857) (lf 136901614280857)) (lf 5839052823) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 16712114405) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 17248559281) (lf 9224362949183415074970)) (node (node (lf 7748434236364146507923) (lf 141304358985967) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 15301927012) (lf 7449600047) (lf 7449600047)) (lf 99135754527523827993837576) (lf 8265145767599913156766)) (node (node (lf 101715631349897) (lf 3293455) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 119858042454056) (lf 101717107957911) (lf 101717107957911)) (lf 62128917192781) (lf 15235342503)) (node (node (lf 53330676293657) (lf 3342673) (lf 53330676293657) (lf 53330676293657)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (lf 53332287348821) (lf 1135039063399415980))) (node (node (node (lf 7379454313395251101828) (lf 2039929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 12214902838) (lf 101716168335497) (lf 101716168335497)) (lf 8338874188302428700867) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 141304359002337) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 12080783412) (lf 35737416605737) (lf 35737416605737)) (lf 58829979623499) (lf 123710025212121)) (node (node (lf 10671579283) (lf 3227943) (lf 10671579283) (lf 10671579283)) (node (lf 31339772813337) (lf 128654940913716) (lf 31339772813337) (lf 31339772813337)) (lf 14295916691) (lf 66527500509225)) (node (node (lf 2617548835) (lf 3490139) (lf 2617548835) (lf 2617548835)) (node (lf 12953493661) (lf 131956428636256) (lf 12953493661) (lf 12953493661)) (lf 66526963769417) (lf 16175194319))) (node (node (node (lf 9961593105864873607174) (lf 17114816747) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15772000427) (lf 16107044869) (lf 15772000427) (lf 15772000427)) (lf 125908377182403) (lf 1826911)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 15302008932) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 9445746396616225063072)) (node (node (lf 1319069) (lf 3473717) (lf 1319069) (lf 1319069)) (node (lf 66524816023577) (lf 139650191573046) (lf 66524816023577) (lf 66524816023577)) (lf 119311307530389) (lf 9224444023324234301610)) (node (node (lf 29140078370853) (lf 3539301) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 138555109113976) (lf 12953575607) (lf 12953575607)) (lf 123709622493337) (lf 62129856913489)))) (node (node (node (node (lf 1597587) (lf 2056437) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 3473785) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1441187619047669792) (lf 122610379350227)) (node (node (lf 1204243) (lf 17249050861) (lf 1204243) (lf 1204243)) (node (lf 1417381) (lf 12886007872) (lf 1417381) (lf 1417381)) (lf 14430101703) (lf 123710025162959)) (node (node (lf 84628054252200188107194376) (lf 3178761) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99517816152213) (lf 125354526933016) (lf 99517816152213) (lf 99517816152213)) (lf 16040714443) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (node (lf 136901614182553) (lf 138551887888456) (lf 136901614182553) (lf 136901614182553)) (lf 122610110881991) (lf 132507057873125))) (node (node (node (lf 581639) (lf 16980549845) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 1105925) (lf 57727649128485) (lf 57727649128485)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 29139004465171) (lf 141304358887615) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 16107233392) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3162391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 131952670539816) (lf 105015642841255) (lf 105015642841255)) (lf 101553901350691461298487312) (lf 15168225446)) (node (node (lf 123705863954589) (lf 3473749) (lf 123705863954589) (lf 123705863954589)) (node (lf 12013887643) (lf 136353804124246) (lf 12013887643) (lf 12013887643)) (lf 53332287348809) (lf 69826572574827))) (node (node (node (lf 630813) (lf 141303956283577) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 14227767301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 141304358969537) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 12886089792) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3457321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023607) (lf 139650057355316) (lf 66524816023607) (lf 66524816023607)) (lf 14698569923) (lf 1630363545496281162)) (node (node (lf 12013838499) (lf 3375457) (lf 12013838499) (lf 12013838499)) (node (lf 16980025517) (lf 128658162139236) (lf 16980025517) (lf 16980025517)) (lf 123709622509781) (lf 17114718443))) (node (node (node (lf 1302663) (lf 2056427) (lf 1302663) (lf 1302663)) (node (lf 15771984035) (lf 16912449541) (lf 15771984035) (lf 15771984035)) (lf 8412670170696942895236) (lf 53332690034719)) (node (node (lf 100615985488019) (lf 9482770506746634698944) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482931) (lf 16107315312) (lf 1482931) (lf 1482931)) (lf 1695823) (lf 15369789603)) (node (node (lf 1810589) (lf 3244351) (lf 1810589) (lf 1810589)) (node (lf 101717107974297) (lf 119859653066816) (lf 101717107974297) (lf 101717107974297)) (lf 121510599237781) (lf 62129722712165)) (node (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 136904298930377) (lf 13577312605488510992464)))) (node (node (node (node (lf 73733) (lf 2056419) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 3219847) (lf 100617059377319) (lf 100617059377319)) (lf 12953575601) (lf 121510733439179)) (node (node (lf 10403094675) (lf 16980549853) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 14228185172) (lf 3288719403) (lf 3288719403)) (lf 57730333745223) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297862) (lf 1099008066820260036)) (node (node (lf 8191210140627843104918) (lf 3490121) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405433495704) (lf 123159530176596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 118211661586583) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 16443416757) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 1089553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 140203773386943) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 16912539772) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 53332555800609)) (node (node (lf 50029859676187) (lf 3473689) (lf 50029859676187) (lf 50029859676187)) (node (lf 855785096552530086) (lf 100067638165556) (lf 855785096552530086) (lf 855785096552530086)) (lf 132506252353737) (lf 62129454227529)) (node (node (lf 106113677893785) (lf 3408215) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581213) (lf 125358956118106) (lf 1581213) (lf 1581213)) (lf 48934106505241) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 140754200461496) (lf 1286277) (lf 1286277)) (node (lf 828759099802173576) (lf 14630469637) (lf 828759099802173576) (lf 828759099802173576)) (lf 55530505183301) (lf 123709890928797)) (node (node (lf 7822230220957885309060) (lf 141304224751857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 14228267092) (lf 132503030849709) (lf 132503030849709)) (lf 129207314768067) (lf 141302345474265)) (node (node (lf 2214830101) (lf 3195179) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (lf 51132995510293) (lf 131407546245323)) (node (node (lf 15235080355) (lf 3490145) (lf 15235080355) (lf 15235080355)) (node (lf 35738356211759) (lf 139653278580836) (lf 35738356211759) (lf 35738356211759)) (lf 123709622509769) (lf 140203773485231))) (node (node (node (lf 1695903) (lf 25502392428) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 1187847) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 69825498701903)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 16912621692) (lf 12282388643) (lf 12282388643)) (lf 7449747535) (lf 15772442819)) (node (node (lf 6375612447) (lf 3408193) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 131954281152576) (lf 136902151184567) (lf 136902151184567)) (lf 121510330671253) (lf 68726792478821)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 12819292335) (lf 9150593986187843240136) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3506545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 1794139)) (node (node (lf 270353) (lf 141304224768237) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 11274616839) (lf 11879686315) (lf 11879686315)) (lf 13490512067) (lf 69825364451407)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 169328549208100) (lf 100065759117336) (lf 169328549208100) (lf 169328549208100)) (lf 7449862223) (lf 59930162274341)) (node (node (lf 6375858207) (lf 3547567) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 117661166649416) (lf 136902151184565) (lf 136902151184565)) (lf 9003002017000365523092) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 1728691) (lf 1220741) (lf 1220741)) (node (lf 12282290339) (lf 3473789) (lf 12282290339) (lf 12282290339)) (lf 106115691323553) (lf 8191345281055680184474)) (node (node (lf 14161207443) (lf 8523604031) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 15033171975) (lf 7449468971) (lf 7449468971)) (lf 99135754527527676485877828) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 109962437656616) (lf 1499191) (lf 1499191)) (lf 62128917192783) (lf 1099008066820014244)) (node (node (lf 35736342732825) (lf 3490125) (lf 35736342732825) (lf 35736342732825)) (node (lf 2056383) (lf 138552693194836) (lf 2056383) (lf 2056383)) (lf 999917878962077846) (lf 139104127590573))) (node (node (node (lf 110512261243017) (lf 1040471) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 12080021509) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 1148555359906676926) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 11274616849) (lf 35737416622121) (lf 35737416622121)) (lf 972891882211819656) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3277083) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 14430150867) (lf 66528037642313)) (node (node (lf 8265006124671624773776) (lf 3359067) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 2072749) (lf 139652607492186) (lf 2072749) (lf 2072749)) (lf 66526426865737) (lf 132507192090831))) (node (node (node (lf 385041) (lf 16980599019) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 15301910628) (lf 11745468587) (lf 11745468587)) (lf 97926681115943859833552900) (lf 1135030266232520860)) (node (node (lf 84023517546408279781031942) (lf 141304224555201) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 15033171985) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 1286299) (lf 3375413) (lf 1286299) (lf 1286299)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (lf 12544200349672429617172) (lf 9224444023324234498250)) (node (node (lf 29139809902627) (lf 3424613) (lf 29139809902627) (lf 29139809902627)) (node (lf 11732417495893667069982) (lf 136355548954736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 136903762043033) (lf 62129856946281)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 3408249) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35737953509409) (lf 1558297154291458074)) (node (node (lf 1319057) (lf 141304224719069) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 12214255623) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1387139475112755220) (lf 117657945423896) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 16040730831) (lf 1603340847750348836)) (node (node (lf 14966595743) (lf 3227973) (lf 14966595743) (lf 14966595743)) (node (lf 106115288604825) (lf 128656283091016) (lf 106115288604825) (lf 106115288604825)) (lf 12617996333166656798742) (lf 68726792429645))) (node (node (node (lf 73735) (lf 16712114389) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 3383707) (lf 26940786663461) (lf 26940786663461)) (lf 106115288670369) (lf 9224371956382669815962)) (node (node (lf 1220629) (lf 141304358985951) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 15704342535) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 9371954918371161129118)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 123156577386536) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192777) (lf 16040648871)) (node (node (lf 87045020344130017658339344) (lf 3375445) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819259547) (lf 125358687682646) (lf 12819259547) (lf 12819259547)) (lf 48934106603593) (lf 1135037413930598572))) (node (node (node (lf 237585) (lf 8121032793) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 12885426181) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 123709890978005)) (node (node (lf 117110136283283) (lf 141304359002305) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 12214255633) (lf 62125695672361) (lf 62125695672361)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3375401) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 131953475846196) (lf 66524279136309) (lf 66524279136309)) (lf 14698602707) (lf 13282196226605859799080)) (node (node (lf 2885984291) (lf 3277151) (lf 2885984291) (lf 2885984291)) (node (lf 16980123829) (lf 136354475212896) (lf 16980123829) (lf 16980123829)) (lf 53332287234073) (lf 16175194287))) (node (node (node (lf 1302673) (lf 17114816731) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 16107217008) (lf 11745452195) (lf 11745452195)) (lf 125908377215173) (lf 53332690034775)) (node (node (lf 100615985504407) (lf 141303419248833) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 15704342545) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755205) (lf 1876195)) (node (node (lf 14832378013) (lf 3506485) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 109964048269376) (lf 66524279021593) (lf 66524279021593)) (lf 121510330785989) (lf 9224435015574619766954)) (node (node (lf 55528357437477) (lf 3178857) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 139654620758136) (lf 12953575583) (lf 12953575583)) (lf 136903762026697) (lf 62129856913457)))) (node (node (node (node (lf 1597603) (lf 2007267) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 3506553) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238511067168) (lf 122610379350219)) (node (node (lf 1543675923) (lf 17249050845) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 13422362631) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 140202833862871)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622757) (lf 128653061865496) (lf 12416622757) (lf 12416622757)) (lf 14966972615) (lf 134706081079493)) (node (node (lf 12819095703) (lf 3408201) (lf 12819095703) (lf 12819095703)) (node (lf 7084382990303170461848) (lf 139651399532616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 122610110881943) (lf 139104396091627))) (node (node (node (lf 1122439) (lf 16980549813) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 1089543) (lf 57727112224777) (lf 57727112224777)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 46732801122323) (lf 141304358756543) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 16643981319) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 53332690051161)) (node (node (lf 7969822190145161576584) (lf 3375385) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642841239) (lf 136350717116456) (lf 105015642841239) (lf 105015642841239)) (lf 123709085573321) (lf 15973531814)) (node (node (lf 106113677910169) (lf 3490133) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126004372394033306) (lf 138552827412566) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 66526963769431) (lf 62129856929871))) (node (node (node (lf 9887797121271134814212) (lf 136905641107641) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 14228168788) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 141304358904033) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 13422362641) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 123710025113761)) (node (node (lf 1286173) (lf 3506473) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (lf 14698569875) (lf 1630363545496281130)) (node (node (lf 15235063971) (lf 3408225) (lf 15235063971) (lf 15235063971)) (node (lf 16980025501) (lf 131956697071716) (lf 16980025501) (lf 16980025501)) (lf 119311441764553) (lf 16040943823))) (node (node (node (lf 1433735) (lf 2056411) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 16912523388) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276495052932) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 9482770504547611443392) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 16643981329) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 1925347)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 123158187999296) (lf 136901614297269) (lf 136901614297269)) (lf 119311307415701) (lf 68727060930667)) (node (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117047) (lf 123709622395033) (lf 13577312605488510992432)))) (node (node (node (node (lf 172037) (lf 2056403) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 3375485) (lf 11745435815) (lf 11745435815)) (lf 17248559295) (lf 121510733439131)) (node (node (lf 12013707411) (lf 16980484317) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 14362001415) (lf 3288719399) (lf 3288719399)) (lf 48933703852101) (lf 122610245099727)) (node (node (lf 119307817394327) (lf 3260685) (lf 119307817394327) (lf 119307817394327)) (node (lf 134702591025317) (lf 139648178307096) (lf 134702591025317) (lf 134702591025317)) (lf 1712209) (lf 1099008066820260004)) (node (node (lf 1318945) (lf 3539273) (lf 1318945) (lf 1318945)) (node (lf 9150449853405299277976) (lf 125358553464916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 122609976533143) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 9298276040562678857908) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14161584323) (lf 68725718605853)) (node (node (lf 46732801187861) (lf 1153061709118554334) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 17046683655) (lf 16040452263) (lf 16040452263)) (lf 972891882211819716) (lf 53332555735073)) (node (node (lf 50029725442067) (lf 3490073) (lf 50029725442067) (lf 50029725442067)) (node (lf 855785096552530070) (lf 105565196386356) (lf 855785096552530070) (lf 855785096552530070)) (lf 1008921229322158224) (lf 62129454227497)) (node (node (lf 123705863938201) (lf 3424599) (lf 123705863938201) (lf 123705863938201)) (node (lf 2072769) (lf 128657491050586) (lf 2072769) (lf 2072769)) (lf 66526426882073) (lf 69826438324303))) (node (node (node (lf 1417349) (lf 1153058410180837560) (lf 1417349) (lf 1417349)) (node (lf 828759099802157192) (lf 14630821978) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 1237015) (lf 141304224751841) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 14362001425) (lf 106114751783081) (lf 106114751783081)) (lf 119860593516738) (lf 141302345474257)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 119858981978166) (lf 35737953542169) (lf 35737953542169)) (lf 1531274456747122756) (lf 131407546245291)) (node (node (lf 12013887651) (lf 3514795) (lf 12013887651) (lf 12013887651)) (node (lf 35738356211743) (lf 131957099724906) (lf 35738356211743) (lf 35738356211743)) (lf 136904298930391) (lf 17114718415))) (node (node (node (lf 1695919) (lf 25502392412) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 1105937) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 69825498701855)) (node (node (lf 7895918115861830975622) (lf 3195139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 17046683665) (lf 12282388627) (lf 12282388627)) (lf 6375989323) (lf 15772442787)) (node (node (lf 4228112411) (lf 3440961) (lf 4228112411) (lf 4228112411)) (node (lf 101717107875993) (lf 136352327729216) (lf 101717107875993) (lf 101717107875993)) (lf 9003002018649834406084) (lf 59930565189709)) (node (node (lf 125906229436579) (lf 3408241) (lf 125906229436579) (lf 125906229436579)) (lf 12819292319) (lf 8265118743802991411352) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 1335429) (lf 1153054011731837136) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3539313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 52233044189259)) (node (node (lf 401425) (lf 141304224768221) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 11275395112) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328549208084) (lf 105563317338136) (lf 169328549208084) (lf 169328549208084)) (lf 14027448523) (lf 1603340847951945796)) (node (node (lf 10805829787) (lf 3490115) (lf 10805829787) (lf 10805829787)) (node (lf 101716973658265) (lf 119860189937736) (lf 101716973658265) (lf 101716973658265)) (lf 9003002018649834291348) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 1126034062429536434) (lf 1351813) (lf 1351813)) (node (lf 12282355879) (lf 3506557) (lf 12282355879) (lf 12282355879)) (lf 141300197744817) (lf 9224371956933029675162)) (node (node (lf 12013756563) (lf 69826438225983) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 15033491552) (lf 4228243495) (lf 4228243495)) (lf 99135164195684672269221896) (lf 140202699579599)) (node (node (lf 101715094446217) (lf 3244303) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 116559507521576) (lf 34638307581975) (lf 34638307581975)) (lf 53331750395977) (lf 16040878279)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (lf 999917328870719638) (lf 1135039063399416036))) (node (node (node (lf 6198790635083801870468) (lf 1040439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 12080685108) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 141304359002361) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 11275477032) (lf 62125695688745) (lf 62125695688745)) (lf 972891882211803272) (lf 12986944728738332016672)) (node (node (lf 10537361555) (lf 3277089) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (lf 14698586323) (lf 66528037642281)) (node (node (lf 8265006124671490523280) (lf 3391835) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 2072733) (lf 125359358771296) (lf 2072733) (lf 2072733)) (lf 48933972287513) (lf 132507192090799))) (node (node (node (lf 647185) (lf 16980599003) (lf 647185) (lf 647185)) (node (lf 11611234467) (lf 15704342533) (lf 11611234467) (lf 11611234467)) (lf 117111478853827) (lf 1135028616763703452)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 15033573472) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 35737953443865) (lf 136351656640566) (lf 35737953443865) (lf 35737953443865)) (lf 121510599237843) (lf 9224444023324234498218)) (node (node (lf 55528088969251) (lf 3457381) (lf 55528088969251) (lf 55528088969251)) (node (lf 96114251527134608588390430) (lf 138554572243056) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622493385) (lf 62129856946257)))) (node (node (node (node (lf 1597575) (lf 1153054011731607728) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 12765570287955624935450)) (node (node (lf 1450129) (lf 17249050869) (lf 1450129) (lf 1450129)) (node (lf 1450157) (lf 12214919222) (lf 1450157) (lf 1450157)) (lf 13893165251) (lf 140202833862875)) (node (node (lf 84628054252196339615170568) (lf 3514795) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973740197) (lf 119856968712216) (lf 101716973740197) (lf 101716973740197)) (lf 13893198023) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184553) (lf 131954818023496) (lf 136902151184553) (lf 136902151184553)) (lf 119311441748167) (lf 68726792429613))) (node (node (node (lf 188423) (lf 16712114357) (lf 188423) (lf 188423)) (node (lf 57728185999399) (lf 3408255) (lf 57728185999399) (lf 57728185999399)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 29138736029715) (lf 141304358985919) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 15704580202) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 9371954918370892693662)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 125355600674856) (lf 105015777091735) (lf 105015777091735)) (lf 101553310987325458780586000) (lf 15973761222)) (node (node (lf 87046200935750735069642768) (lf 3391829) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819194011) (lf 128657222615126) (lf 12819194011) (lf 12819194011)) (lf 66526426882133) (lf 1135039063399366828))) (node (node (node (lf 368657) (lf 1693419987324829752) (lf 368657) (lf 368657)) (node (lf 101716168319113) (lf 12885991488) (lf 101716168319113) (lf 101716168319113)) (lf 46734143692867) (lf 139103322218715)) (node (node (lf 117108525703317) (lf 141304358969585) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 12215001142) (lf 62126769446957) (lf 62126769446957)) (lf 58829979607107) (lf 123710025179345)) (node (node (lf 14698143899) (lf 3408169) (lf 14698143899) (lf 14698143899)) (node (lf 35737953558569) (lf 136351522422836) (lf 35737953558569) (lf 35737953558569)) (lf 14430134467) (lf 1925227)) (node (node (lf 11208532131) (lf 3318163) (lf 11208532131) (lf 11208532131)) (node (lf 16980123821) (lf 138553498501216) (lf 16980123821) (lf 16980123821)) (lf 66526963769369) (lf 140203907735759))) (node (node (node (lf 1433745) (lf 2089211) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 954873085387358340) (lf 53332690034767)) (node (node (lf 118208171548823) (lf 9482770506747171700928) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 15704662122) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315628109) (lf 15772459235)) (node (node (lf 1286293) (lf 3522869) (lf 1286293) (lf 1286293)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (lf 121510599237829) (lf 9224444022773874507946)) (node (node (lf 55528894308389) (lf 3359083) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (lf 119311307448473) (lf 62129856716849)))) (node (node (node (node (lf 873787397950718084) (lf 2007251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 3539321) (lf 100616656707747) (lf 100616656707747)) (lf 1441187618644951072) (lf 138003676373211)) (node (node (lf 1812111379) (lf 139104664527069) (lf 1812111379) (lf 1812111379)) (node (lf 1941677) (lf 13422878792) (lf 1941677) (lf 1941677)) (lf 1646665) (lf 123710025162911)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622741) (lf 131951596797976) (lf 12416622741) (lf 12416622741)) (lf 16040714439) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3424585) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433594024) (lf 117661971955796) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 119311441649815) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 16443547861) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 1106053) (lf 57727649128457) (lf 57727649128457)) (lf 1450199766641705027) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 140204578824415) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 16644104312) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3408153) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (lf 132505178595529) (lf 130857051930790)) (node (node (lf 123705863954585) (lf 3539285) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581237) (lf 139652339056726) (lf 1581237) (lf 1581237)) (lf 53332287348761) (lf 62129856929839))) (node (node (node (lf 1286289) (lf 141303956054201) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 14362001413) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 7822122132367603810436) (lf 141304358904001) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191824) (lf 13422960712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509461699) (lf 141302345490593)) (node (node (lf 2214830107) (lf 3522857) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 109963377180726) (lf 66524279136297) (lf 66524279136297)) (lf 8043744303020015894674) (lf 1630362445917274154)) (node (node (lf 11476983971) (lf 3440993) (lf 11476983971) (lf 11476983971)) (node (lf 1135012671294636188) (lf 136354743648356) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 136903762043093) (lf 16040943791))) (node (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 17046683653) (lf 1417261) (lf 1417261)) (lf 1026937276696404100) (lf 69825498701911)) (node (node (lf 118209782145171) (lf 9482761497348356702400) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 16644186232) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 1859779)) (node (node (lf 2214846491) (lf 3309887) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 125357211287616) (lf 106115288719529) (lf 106115288719529)) (lf 134704738771093) (lf 62129722712141)) (node (node (lf 125905424130211) (lf 3309933) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 136904298930329) (lf 111225344864161882050265136)))) (node (node (node (node (lf 303109) (lf 2056371) (lf 303109) (lf 303109)) (node (lf 12282306727) (lf 3391869) (lf 12282306727) (lf 12282306727)) (lf 106115691389105) (lf 122610245066907)) (node (node (lf 14161191059) (lf 9445872513900345131228) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 140202699612375)) (node (node (lf 101715094462601) (lf 3293453) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148056213) (lf 98967321215016) (lf 12148056213) (lf 12148056213)) (lf 53331750412365) (lf 1062975421309026468)) (node (node (lf 35736342749209) (lf 3162443) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564851) (lf 128657088397396) (lf 1564851) (lf 1564851)) (lf 999917878962176198) (lf 139104396091621))) (node (node (node (lf 40134926082057) (lf 1040505) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 10200743941) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235326147) (lf 53332555767885)) (node (node (lf 83417800140907063963435012) (lf 1153061709118554302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 17046757502) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 12986944728738600517712)) (node (node (lf 1270031589472165906) (lf 3522841) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 828762948696850582) (lf 109963242962996) (lf 828762948696850582) (lf 828762948696850582)) (lf 1080978823360086160) (lf 66527500738633)) (node (node (lf 123708011454617) (lf 3473751) (lf 123708011454617) (lf 123708011454617)) (node (lf 1482925) (lf 131956025983066) (lf 1482925) (lf 1482925)) (lf 53332287332425) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 136905573990584) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15033171973) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 47830433718291) (lf 141304224751809) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 14362484822) (lf 132503030849705) (lf 132503030849705)) (lf 128656686538946) (lf 141302345474209)) (node (node (lf 6241361941) (lf 3457325) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023605) (lf 123157516910646) (lf 66524816023605) (lf 66524816023605)) (lf 1531274456747122708) (lf 131407411962027)) (node (node (lf 15235113123) (lf 3539297) (lf 15235113123) (lf 15235113123)) (node (lf 69823350956087) (lf 136355146301546) (lf 69823350956087) (lf 69823350956087)) (lf 123709622509721) (lf 17114718383))) (node (node (node (lf 927837191354318982) (lf 208915598770268) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 12027664488512300269574) (lf 52232909938767)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466531) (lf 17046839422) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 1876069)) (node (node (lf 6375596059) (lf 3473729) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 138551351017536) (lf 136901614297257) (lf 136901614297257)) (lf 8117540287063797563540) (lf 59930565189677)) (node (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (lf 17114325175) (lf 9150593986187843240088) (lf 141303419363565))))) (node (node (node (node (node (lf 1597573) (lf 1153054011731837104) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3252619) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371810785588483047582) (lf 52232909840411)) (node (node (lf 663569) (lf 17249050875) (lf 663569) (lf 663569)) (node (lf 1417387) (lf 12080021511) (lf 1417387) (lf 1417387)) (lf 13893181639) (lf 105785658223678075989245982)) (node (node (lf 48930482233365) (lf 3416479) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387139475112755220) (lf 109961363914776) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027448519) (lf 1603340847951945764)) (node (node (lf 10805829783) (lf 3178821) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280873) (lf 123158724870216) (lf 136901614280873) (lf 136901614280873)) (lf 1761367) (lf 62129722662957))) (node (node (node (lf 1613957) (lf 16980582645) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 3539325) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248559289) (lf 9224371956933029609626)) (node (node (lf 14161240211) (lf 1720444884026638398) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 15301640199) (lf 7449468967) (lf 7449468967)) (lf 99135754491495030974873608) (lf 140202699579551)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579666835849238) (lf 117659019165736) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62127843418185) (lf 16040878247)) (node (node (lf 53330676293661) (lf 3211601) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466523) (lf 119861129461846) (lf 1466523) (lf 1466523)) (lf 1777753) (lf 1080994218402152620))) (node (node (node (lf 7379382255801213173892) (lf 712759) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 12214255621) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 141304359002353) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446959) (lf 12080021521) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 14698127515) (lf 3162407) (lf 14698127515) (lf 14698127515)) (node (lf 31339772813353) (lf 125356405981236) (lf 31339772813353) (lf 31339772813353)) (lf 14295916739) (lf 62129453998121)) (node (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (node (lf 12953493677) (lf 128657893703776) (lf 12953493677) (lf 12953493677)) (lf 66526426865689) (lf 17114734831))) (node (node (node (lf 647199) (lf 2072827) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 15704563818) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 1135030266232471708)) (node (node (lf 100615582834835) (lf 141303956250817) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 15301640209) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241787981) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023593) (lf 138550679928886) (lf 66524816023593) (lf 66524816023593)) (lf 119311307530437) (lf 8781713157805590528170)) (node (node (lf 55528894275619) (lf 3506533) (lf 55528894275619) (lf 55528894275619)) (node (lf 11732696719070564040734) (lf 139654083887216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 136904298930389) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 1153054011597390000) (lf 1335443) (lf 1335443)) (node (lf 10846928735012546469894) (lf 3449251) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1441187619047669808) (lf 1558296054712582170)) (node (node (lf 1712273) (lf 141304224653533) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 12885426183) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 123710025195679)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12148170901) (lf 123155503644696) (lf 12148170901) (lf 12148170901)) (lf 14966972619) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 136352864600136) (lf 136902151184537) (lf 136902151184537)) (lf 119311441748119) (lf 110016824868412175078228012))) (node (node (node (lf 319495) (lf 16980549861) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 3441023) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 53332555817045)) (node (node (lf 46730922074131) (lf 141304358887647) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 16107044871) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 128654135607336) (lf 101717107859607) (lf 101717107859607)) (lf 101553901283135817486237712) (lf 15973761190)) (node (node (lf 88521357631641) (lf 3424597) (lf 88521357631641) (lf 88521357631641)) (node (lf 16845889691) (lf 131955757547606) (lf 16845889691) (lf 16845889691)) (lf 48934106603545) (lf 1957999))) (node (node (node (lf 630801) (lf 141303956283609) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 13422862408) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 123709890977949)) (node (node (lf 117110136316053) (lf 141304358969569) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 12885426193) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 141302345490649)) (node (node (lf 14698111123) (lf 3424553) (lf 14698111123) (lf 14698111123)) (node (lf 35737953558553) (lf 138550545711156) (lf 35737953558553) (lf 35737953558553)) (lf 14430134419) (lf 61030211084363)) (node (node (lf 11476967587) (lf 3342687) (lf 11476967587) (lf 11476967587)) (node (lf 16980123805) (lf 139653010145376) (lf 16980123805) (lf 16980123805)) (lf 66526426767385) (lf 140203907735727))) (node (node (node (lf 1695889) (lf 16846250203) (lf 1695889) (lf 1695889)) (node (lf 15772016811) (lf 16644087928) (lf 15772016811) (lf 15772016811)) (lf 1026930679425286276) (lf 69825498701915)) (node (node (lf 118209782161559) (lf 9482770506747171569856) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 16107044881) (lf 12282405043) (lf 12282405043)) (lf 100344827939109294114947140) (lf 15369789635)) (node (node (lf 14832345237) (lf 3424567) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974313) (lf 117660629778496) (lf 101717107974313) (lf 101717107974313)) (lf 134705007239381) (lf 1941613)) (node (node (lf 55528894341157) (lf 3391851) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 136903762026649) (lf 62129722695761)))) (node (node (node (node (lf 1089541) (lf 2007219) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 3187075) (lf 11342766243) (lf 11342766243)) (lf 12953575609) (lf 122610379350171)) (node (node (lf 10134659219) (lf 16980549869) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 57729796874311) (lf 140202833862863)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 16443187381) (lf 136349643374616) (lf 16443187381) (lf 16443187381)) (lf 16040845519) (lf 134705543946405)) (node (node (lf 14966841503) (lf 3457353) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405433594008) (lf 119860995244116) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 122609976631495) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 16443547829) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 1187845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 46731190542357) (lf 140204578693311) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 16912449543) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 53332689952801)) (node (node (lf 1269787) (lf 3424537) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 139649252048936) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353743) (lf 66528037642341)) (node (node (lf 123708011454623) (lf 3359063) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581229) (lf 123159932829786) (lf 1581229) (lf 1581229)) (lf 66526426882121) (lf 69826572574799))) (node (node (node (lf 1417361) (lf 140754200461528) (lf 1417361) (lf 1417361)) (node (lf 828755251310133384) (lf 14362386518) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412161093) (lf 139103322218709)) (node (node (lf 7822230220957683957892) (lf 141304358772929) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 14227767313) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 123709890961617)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136281) (lf 116560447045686) (lf 66524279136281) (lf 66524279136281)) (lf 1744981) (lf 138004750246123)) (node (node (lf 12013854883) (lf 3473761) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (lf 119311441764505) (lf 140203773485263))) (node (node (node (lf 1433759) (lf 208915598770268) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 17046741118) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499315) (lf 16912449553) (lf 1499315) (lf 1499315)) (lf 6376005711) (lf 1859747)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 128655746220096) (lf 106115288719513) (lf 106115288719513)) (lf 134705007206597) (lf 62129722712109)) (node (node (lf 99517413499043) (lf 3342701) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 136903761928345) (lf 13577312605488510795824)))) (node (node (node (node (lf 565253) (lf 1859795) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 3416479) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 14630469639) (lf 7449485359) (lf 7449485359)) (lf 48933703852041) (lf 122610245099679)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 16443154597) (lf 100066832859176) (lf 16443154597) (lf 16443154597)) (lf 53331750412361) (lf 1099004218327990436)) (node (node (lf 53328528793625) (lf 3293515) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564843) (lf 131955623329876) (lf 1564843) (lf 1564843)) (lf 999917878962176150) (lf 132507057823917))) (node (node (node (lf 79790579942186610048679940) (lf 991319) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 10201636888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 83418980732527781374738436) (lf 1153061709118423230) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 10200743953) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 106389051217826615441096736)) (node (node (lf 87421711769747) (lf 3162395) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552431766) (lf 116560312827956) (lf 855785096552431766) (lf 855785096552431766)) (lf 1080987069898670224) (lf 66527500738601)) (node (node (lf 7084274890716363292816) (lf 3490135) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1482909) (lf 136354072559706) (lf 1482909) (lf 1482909)) (lf 66526963769429) (lf 16175194347))) (node (node (node (lf 94568470151300) (lf 140754200232120) (lf 94568470151300) (lf 94568470151300)) (node (lf 58827026571307) (lf 15033475168) (lf 58827026571307) (lf 58827026571307)) (lf 97926090784102505085681668) (lf 1135030266232520916)) (node (node (lf 47830836387863) (lf 141304224686305) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 14630469649) (lf 106114751766697) (lf 106114751766697)) (lf 128657491869899) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3178801) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 1531272257522401300) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 3375461) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823350956079) (lf 138554169589866) (lf 69823350956079) (lf 69823350956079)) (lf 136903762043081) (lf 9372026984762365821102))) (node (node (node (lf 1187857) (lf 208915598770268) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 10200743943) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 7896026205551489900678) (lf 3227907) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466515) (lf 92369177608216) (lf 1466515) (lf 1466515)) (lf 6375989319) (lf 59930430971973)) (node (node (lf 4228112407) (lf 3506497) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 139650862661696) (lf 136901614297241) (lf 136901614297241)) (lf 9003002018649834406036) (lf 68726792478797)) (node (node (lf 125906229469349) (lf 3457393) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 9150593986187843141784) (lf 132507192107217))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b526efc56f15b2169c576808d0c5a209c414884f0cce2be45748dab0be21de45788ad50e72116c6eec705197a156a683c86f0a96341a6edc1ed1bb232c43834dd9817207b41af8306933b285c4ce4dd7887211ca6eac5450c49374e05080f89ba30dd46e7c21d04b1373611087309b97152c2a186649b931f2c6e3c2210e5d37161ba83389b872f5439c8489171d332e32d8cca9b8322ec45f83f71899362e2488d8a9b7f15342478dbd0e5a16943e587c901ee01f26dec013091e1cb439887cb044d36ee5e285db175536e66db8b870bb62e0a6dbc5df0be22ea23d1c7a31b6a2c8c39d8b889b6b1d1c39c8b2c9b671f2c4064db18116023c56e8ae50bb61b9a6d5c057011e1eac4074da597261d045ec47a39b4a2f4a1e6c3cd0f4636aa6d7c025004e293c3a08a631b5b1bac38f4dab879e017a1e6c89d079a368a6d4c35f007a04426d3cbb50baa2e926d2cb8d0e822cc26d1c65500bd36861fa87cf1181367e1f98861117d3676243872c9b37207c2c04d99946e28c43ee87db00f9365e3e3872c99b7175c66d4d9585e20c826c9c80f056220126c8c90713a61b026c7c2150679265e50089969b1b1a4424285a29b171f243964d898ede1c626c3c2230679361633586c09b0711dc39a4d81996a282a6bfc29100bd35f6106872e9af726cc385890d13cd35e6106823a9aef20b41c488589aeb28a450d4d738f82312a6b8c76f0fed35be51088769adb007400d83069ad732c418549bb941e26ea4dbca2b136d34ce1c48d329ad30b3c12043e380d20f8c49389f912e5340648389ad0abd24ae00f801b1a01241603489051255359e29586c49a53152c6944d3d9a7a158a6b2c9ad143e274a662ccc512d5358e510887a9ac321bc4124d5f86e621726aec14f076525564878954929f283c4a74d5b997e31c26acc46b0e31355e1f98cd29aab0de46864d53980a259a6a8cc05135d34361f48d0c9a9f08743974d4d9a4a25326a5c515101935263528d478fb622ea6a2c4890e59331e10e8cc69a870c2c6a0cd2b126934fe15c807c9a7b26bc69dc6c71a7324244ea4d37936621ec4868a249a6b0dcc699c82d10b534c669589789a5f0ee41db805e9a5b20b41c1885a9a57287c4b24d298d12167a693c9931a4b287c4f047a18f42017a691ca131a43276c49d4d1f88d61c7a68ec4890b45346e4848a0c927f285c49f4d198822345e5068a0f12f534561eb84109a271a743124d119036167a687c2f7084e0cea686c2f70675342e40d889c9a130bbc1b9833a92a3242c4a84d078d36135c3154d058f46017a681c38d10b1340631f856299ff0dd419f4cfd8f8e22f267dc48f0b4933e61e78cca99ef21ec67aca0b19e7287c50e4cf1941618cc677c907143a21ea676c5db19d723a442b4ce99056339e2ea885c99cb175442d4ce3905633862ea885699bf234466ec38310b1336e2a185a099b3177c42b4cd790ca189266ac6690b3d334e177836d06750f4e2a185d10d26167a1e8c3d107a6017a667c545199d32961be8ca499a313643154ccf8c9618924b6c90f12d933361c682e504b1332e1e6805e9993326c5054cc785de0dbc19e4cc58abe330e48689b29983237442d4cbf8abe32f64f28a01136132ee1838cb99366276c4b54cb7932632d650f89ac996720b41c3885c996330bc4b44a29945628a2657ca0d195b283c4fe4cab8d3a1692654c63310f5329e4cb8a011421329617b833c99470bec650c2f9002925265038948993f209c46e8c9d86f2216264dc90712ca0c2a645cc8b12a132663e38732992f232c44e4c9586f2216a649c48918fd324623584c4991f26644a94c8d942612a44ccc90d1331322e4858c8994222132643c5eb10ad32161c18c8391ce2162640c4890e61263e4928a07131d31fe2a185d30b4131f63e3880c987730ec4b24c7b85de0dcc19e4c798bb631de472885698eb12242ef8731103e1682639c57f02e2017a638c45b0e1131be0b8866298db233c2fa885a98d7032c2bf4c698a8617542cf4c6785320982632c99d142e261a631c71b18c31e7c02f4c5f88da1c7a626c515189931763ee851500f9316e138876c98b31dc43a94c578f7e1db262ac82d1049314e3bc875098a31de443c8751189f286c4f6ca2b13d9313615e807c9897233445d4c498dee0052623c26b076531165e68a5f15ca305a621c82f18831bc44124c3f8f9a231c45d4c3d93c230ee50f8a0a98732c3c05c8b449817302c0004c37880230d635388c28cbb197402f4c3381560c1a618c14f0c4930be48589e4985b1bcc4124c2b920e26b42ae4c19800207bc60c4c298aa6154400a4c17878a305a613c2fd05fe0052612c3c50f35308e3b2829500bd308615c81de983f07840ef49239246245e02988fd91fa245a47bc8f70001307637c84d90ed5306e0008c1980a623dc50b8914982f0f0c02f479b8f36017a60ac82117f5304e3c18878982312242ce4c0f88b62e1a23fc47f181b134c2244c0b80d223ec50c89229813248c0344c0790ee30164848a20980710f421c87629803085c3984bff81de16825fec48917f708743984bf985ee20925fbc1fb05ea0c4400a84690b012fd61ae8b528b6f16dc5d485c9170516de2d985b7170d2fce5f88b5306ba2ce25f8c34b06a22cea5f7cbef17e22e542d98b9897e316fc2d68ba897df2e845d885a91795) (ReplayFast.packedGroup 6 0x2bb44c0c76f0ef21dc44c08af89d1f2bb47498e8f1d331dbc3b889819cba2bc2487c90f13013a3e74981031d2e11e418f8e8f0e0e2794485896910b202ac1a1831506162b22747c6fd063e3a3c02a8a3b0e722b542f580d9062a216274bc8c51d2b210c57e4e93815611e457686fd0b4e2be43bc8e8915ca3a2c56c85eb15aa3824510890913c61c1c748c7391d1f39945784e8d87da10b2745c63f180e1572744c5a70be2179c56a8ad908b63a0665f870a9cb321b445e4e1d980a382223cce7915ea0784576808d01123a0423c8ad11c3a2b240f68ac5071a096a70ec3831c0e2b742ed85d51cbe2b9456c83cb15f21de431f8de2980b30144f14e07811a022c4238843159a2bf41f988d1085911e67408e7915ea387448389fb132625e449a81e115da396457887711c0e2b14167847915aa17c42fb8ae51582399e0d483650829381e2d3808d0112096c743838707222b345648ac1108e2b742ea8e5f1c0e2b622c4c52b0fe111e60f581e5059e169c7378ae50bb6179c2fa8add15b22b0422d803d095212b423c85890a4e399c1b2810c9cdf14ac3fd4e599cf22bd437e8e6515ba178c56085db15ca06a42ea8ad90bbe2b5472f8e811c3a241c4c9893503c20c7c2d38e59159a3a1c56281ed03d6079401e8365159212b408883730a4a39ba743c08d01120df412d4e819cf22bd40f086fd011a02247408af11cca2b742ef8ad50e822b1412d8e4906fa3a1657e8e83908a2b32740c08d01121cec39c8ac515aa096c2ef837d1cff39a456e4e798b4e38744838a0b1cf22b440f08e6d8dfa20f457e8e7d109a1cdc7364e7d90822b341a18367158a39ee0468089043a094273cc1e1107e2b7473c8ac503da1cfc564883d10822bf45668d5701de2b041b5884c9cf302340448841159a08741ba8250845708ac2074e7788b21c1223cc44f08f212a273ac8650d5d38f671e8aec9ce71c14738c62d0896160a737ca7d147602ac7338321085e39ae17982f500291dee3bd845d0e09387670e8ac503da2b2450e8e6a9bd3023c046876f0ee237a2736ce4915e139ae57683c11c7939a64238acc9ccf29e451b807f015e02dc60d4e659086392457e4e63876a2b4272ec08f011a23644074e5b918a2272656ccad126d38760f08aed011a022470e8af504aa096c10e838707222b345648ac11cb62bc43b88e5d1cbe39864238adc9cbf177c2ea8ad508b62b6272ec9e1135a169c382873915aa17ac71b8ad89cb71bf472cce491caf211457e4e55811e02343b78779101e238457c4e538ee21cdc3824e51834602d408548fb943223ea727c08f0112384a726c1a71247248c0344e4b819e0c145644e1d83c202340448e1d04a93926047808d00ae1f1c44b8e478f562022722c27b0829390e1dd8ad09c8322ec44e86510d5138fe0d083db082538f67048af89c770e1c12d4dfb811a022c1ae834b1bf62b4271cc0b5060938de05c855e9c6b0d441a58e3395a20f2c5644e3187822b22717c3fd1179225e047808d118e31f218fc31f10662b244138af51c622b441ae882f15d220c456c88170b4e223444b8e2f1c66282c4838965107a20fc420830506062bf456e8acd017207b41fe8ac1158a03bc10e83409c670d744264e3187760c7a48ac91500a538be047808d0e6e37a2716c1ed18e1388657e87b115e10c7e5768af9063e2b6441a8ae90ef2380441c8ac9106a2ba44158af50b4e386439e8ad51bbf174c6ff431f95f2377c572863f063e388456a882915ea20dc5648e2515820d8c715c0b91c5321ec713ca211212259c1824e258bc237fa710c5a719ee20dc564882915ea38643a1874915e22b147108df29c47096410e8acc9c4320a457a88130f8e387e3978e1d843a386e4208acc9c33205c426835d06960d8441e8ad1159a2b1457e83f31c2f08746e2431f9bbe2b9457c863f15da023c046805715d21eac3bc831f15ea20b44278ac9101e2bc443b8a21121226bc4f18e1515aa1ce47064e158b4e17dc5608df98172157218fcaf915da2ba43bc80570f56377c572863f0aae023c0468089109220ec43b8a211212278c7088ad51c2a37e439f8737158a2bc440487c711de0e0418f825a9c2b2ba404780890e0a20fc2258add1c27122425f4e118e7a383622d87049bbf2be42d38aed1bbe213c57a8e0d15ba17642ee85d115aa2b0456c8e1115d21de439e845b0e0a27844838a0b109a20f41b48afd11ae2b42708c83715920d8c05c8e11109a20f43a18afd11a62bc2708c8371592383e505890712ca0c12706cddf109e382e41f8af49c131de443c4ddf95f2169c576808d1bbe2bd4415882d105217c42fa8ad9159236ac5748ad515822bc43bc845b0e72381e05c8e05997e1c12701cad90ba237fa700ca0b11f3241c50e887891ef23e447b4ddf9bbe023c04586e5107e2b746f7c6931be5377e57c80550c5a15bc56c86670db2377c57a8def15aa17646ffc83f15b937f64838a1d10fd37ee6f88acc980f301c4d74df9811a2ba46d58df78e6e2bc26f7c08f011a37bc3a18af1101a37d63e38df3907a2bf26f7caed1bde37946f98ae89bbf01546ef4df38b4e20a441b8af5159221fc5108909135e20fc2ae8add017217745604df187e610b26f7caed011e02346f6c76f1bd71dcc6f4c80f15e1379e05c83049bcb1de422d8de38e0a301c4f14de1897e)) (q (ReplayFast.packedGroup 6 0x3c36045808906860d441b48acd158203bc2eb81329e170154349869d0cc63c2c02a86930d3a226c3314f0b918e023c04687c710153c1e225858093cb07b43834899889612f2308c0550c222264349869d0cc1226644c861115b227947838af09e131d741d94d338bc634ca783cafd1e0b023c046883d108a2bd4566882711b23bec42b8859101e3a9456a85e306e61dbc3ce8ac515822b2457487411bb53c0e047808d101a223c4044efd811e023446c880c93cb01544f286610c2a18442a58ae515fa226456c86690c5a395c5668efd15aa3bec780c83d15e93bfe3798bf89dfb16f477889d3120e26b441e8af5104e156c225845b15d21bac4128ea51b5a0bbc76f498f931e01a277dc08f01123be624485df09853bde2ef885c9deb170475d4ef381720c1a778c5bd1ddf14ac35e49e591321b243658df31d8e2bd24b7ca0f12dd2786138876a921707b41818cb118e1127e22d870d13c22794483890b129a27ec4d882410ff6127c2ad4eed81de0ddc0994ed5811602241a183631da93b9637987629dc703bc5604ed5958203bc0994e7f80aa28ec07780f501a9226630880550cce1a24332461180de01ac56e86111cfe1ab2308c0550c22199c34686648c2322647718add1daa1844705862d1c2a3b5e46288589c2b2b7476b8e14921b39bc4868a029dbf015c51d81d10405385656c8ac10bf638541788ac89c2b0d0c70a80b91d9518463088edf00d601bc77186a90c2e3b9476a4eeb824e04840544e8d811a022c7464ee987da22f2773c5f310b202e41c78ac09dcb209456e8ad900d629f46ff8af5118a30b43758c4915d20c742f980a910b2048456080ff01720dcc5644d919b2226b2624ca7d14761bd46244ee395ba39fe3648e7e9dc31bac4124edf80de01ac02a86150cca21843574edd811602241a1836902662b0276dc3e908593b6644d880e9dab2b7473fce7f1c1534e669c8a0c9cff01bc03580551cfe1b2c35688c50ccd39fe56e8e7f00aa216c41386670cca1a3474a4e7f95ba2b643168e7f0d963b545608ed786fe39a276acec515920d0c2d780b90aba26cc486896b108e2b341be8ac510ae3b4e4148ae903da0c2a768c03d03da35a2767c1ed0e113a66167823e9cff39fc56e86690c5a2b9474c8ec515913a6656c85a90686022c0448e99158204b40558ecd8aba3b2e4d9890d1d9325ac1824e998b5202e42ae89ad120e24d44e98e9901c22b341bc8ad11d7706a43604e998686042c42381a91d3139fe56e8ad90c5a01bc0358a7d00aa036c7648ae50d5a199c2d48dff15ea23144138ebb10b62b2473f8343158203fc05c83790aba2b444d681a9120e24d40854ec995ba382c3658add00aa210c57e868d0cca3b1e41388569cff022c0448055147639fc073837f01ae04d275dc08b011201ac53e8ebb1bfe2bd469a80ff071204d2760c4c515a93afe045808900d629f407d810106e204d275dcadd00d629f404b81011a6a382a308c61100aa1984364866500d601bc35788c9102a2b6456e862d1d762b047608ebf1c613b1641f884715ea0dcc5664ebf8b5e02e42ae8cb91d7d3b0e0358055014e0542760c85b1c153afe1a183049d7b01ac53e80a301f53aee56e808b011201ac53e8ebb1d6e04b409a80a302020dfc7054ebb95ba34cc7054eb99d6a2b7275bc0551476027406b4eb587fa39a2759c869104e22f445d889d073e01bc3b487650c26111c26d4eb1811e02343e0879310153abe17888249d5b0b3c3f94eab8b4e023c04588cf0be21b9456a862d1cc93aa65728ea78c7e21da74fc68d0dc938763bc8e1c9d232b64732c45b0ab537a633586bc8be73a445768e950be6231457c87791d3d17ce74a8e910be617ac56c85f115ca11e457686fd063e169c02b8de90e0e279448589b10aba18b431f8af910c2227473287a69d4b02340448e409d231bf40468089108e39945668af10e762b14720c37d1b9d17ce56a8aed0b4e11e42f98ad90bce2b9437e80571d223a7457887a70ee214ac38389e1120e27ec74a8aed0ee2179c2c3831f00de01ac74f87f11d2e21843d78e409d332b441bc8acc9d231bf47484d5b86fa0cf22f9c45b0abe26c448589e513021c2a18ec47915da169c055831d158217cc57c8e8f15b2356c2fb8ad508b6157c4d8890b13ca3a643854d5b95ea11e418e8ac11d1e2b6405585a71c162b742f08ad50e7a116c6ad4ea387962b422f9c7790be62b64747c5ef0bae35ee6ff8af48be7169c6bd8af51d462b942f98e8f15a93a8e2d38e8a9d1324244d7855c9af7169c74485f715ca2b5431f845b1af61572750c38710b13a7e576847915f2387670e87069d3b1bf47324e23811a02241a183571c453a6e39b884d187b30f43834e9384461cd2740c2230e61378604780890e823782736c1a91acd38f626e862a863b2bb418e877915f20f0471e4e5590c2231c44e4e3d863a3a0457a8103015611e437e85a700ae015451d8ac901a60d8c007830b041225944838a0b1c79393e430889c9c7b2bb43b88af11caa39b218ece8115ea040c05584790b4e015451d831d159203641b18573061625a448589e50e0e1cf456a8e4f1bfd0c7618e83151d261c1c4f089e3120e24245058a211c7a0f2c736ce6d15a13a4e04680890e7e096c5624e8f9c22116c65f4e81815611e42d38e8f15ba175472f8ad91d02) (ReplayFast.packedGroup 6 0x198c3738f7595ba3dce41f884315ea233c57e4f718ebe2bf2084c893021115ae04780890912130a084c56b15ea04242b28f709923023c0448c909ee320f457e8bf790c222ea442ca0113fd15ae084882f1a76015c02a8a3b14fa217442b8885111e236c3308f710ad61bac397871b104a09140eb8bf704053dc64178f6f8dd61c6275ace9515b9367e29584a2821320bc69d8055147629f475a86eb02122bd46cf8f6f10c61c6442b88db0cc211a42b58f1a9edf20bc036806f0fbe231442b4d9f905e223c42b41099d6a1bac57887af1a762b842b2808f01160224036805500de18b47b7876f111e1e5c37387df15ca19840848ec11b3e172429587f113fa27fc5078a01141a275c4268f191e5619ac56e410981160224316844b08d615e456a8d9f0b9214ac3f889fd13fe283c5008995141a275c256884d0d8e04241a1813515813dbe7b78df29b0336042ad4f6f905e1c6469d882f10c20154045808f0aca3dbc3308a3b14fa11a42b588251bfe167c050871b03a2005275fcebf15913dbe46486e69cbb1e7472e4eb58f3a023c04687c7101e2bf446c8f009c67150c2ce4d3b8aca015469d86b10db23ad456e8db10ba22bd4332862d1c653db637581ff0e3d3dae505884c9c6717745608e330ba22b642d383c115923da605c8ecc9ecf112c2ad4f658f8e1f445788aed08f21ce47a04eb59d2a34ec36c8055107e2bd42f3866510c2159475a88be8aab003c00985549cf32bb43b88e790e0d249649280689ec7055c09e4ed9811e023476c4e3386d20d8c7194f6195820da45684e8f87fa22fa69dcae100aa19843318e8f1a753ae62eb8dfe9a77159469d8af50baa2b7474a8861118a22fc2ea8eb89ebb0fb445f4f53908227645664d3b907a2bf45608ae50aca18b47af8af11eba21842d38a0d1ea6283c56e89d50ba62b54795852b1a761b1c45f81a907da2b427afc83d15fa21842b288c70f8e22ea7a9ca0d141e275433588470d822b340d48f529ebb377c42485a715aa17fc6cf8f2b10993d6e4218adc9eb337cc57a4f5790ce209269dcd9f118e232c4268af115a2283429581a91a7534e60d486c11a722132795cf2b1e1a2b347a9c9d915a1388e1b58e231589367e3a1889715e127664658d9e920f276c4ec475f8ebe0ff45668055120e3d4c3314f558a863042483c75f07fa2b344838f53919e1d727a7c90915da1bb45748f4d8f062202484c77310ed241e57c875f07fa2b341f68ad107ae21b42b2862d14fa015451d8ae50cce15147a68825184e0bc41d58ac90c560d1421c887b143a2884483890912f2259c2088305035202ac56085810bde1d727a6c75f07fa2b341f688b107ae21b42b28f4d18961d727a6c0550cce2b9457c8ad10c5a015c57888f51e9a1bb4574878307aa22047938a1d1582241c1a781a912f210427a6c5450aca01bc7a5cc491e8700440a78e3c9e831dc43834f37989e1d4a79ac82309b230741d8862a8ebf015c02a88930ebe0bdc1788acd07aa23443ae475f912621b42b2806f00ae01543af83d511ae3cd23afc8931e6e1b6446788d315ea21b42b2806f00aa230c7a086650ebe01547a14f4195f22bd4316805510f6288448489e31e823d0e6e58dfe9e832bc457a88251892032c2c0844b0fa22bb47298f3f8dd62ba279dc7830e093cde449886d0aca01bc02a8f358cce198c2a288c30ebf20946248011029e18ac1d9875f09b93286566875d90822bd2308c7c711e9159631686690c22328456e8f3f15e23d0c57a8f4d15a23cdc7938ac10aca1b2c57285b51e9e274c4838a1d1e95159679d8acd1e6e0bbc7a18af506e63cd4308882b194201bc036806b00ae34d42f385710aca1aa4190886b0c2e20941fe8e5903a60ecc3ae82729e6f3d3479b8f409ea307b45624f27811602241c485ef1e4d3d3e04580890d7a1b0429581a915aa2b042f583891e4d3d366508add1e6a3d0c57a8f471cd13d2e79b8af90c5a21ea7a4c3a50ed53d1e468808d01160fcc7a2c37908593d0e6508dfe9d7f0d441b48edd159a2b0407380cf1d7d3cfe79a8ca115ba3cfc4668e0a9e83015c02a83d49e7f31f479a4f3d90d21f047174c7d811e023463e4f3b9942398279ccaed0f82202a79bcca10c2201bc03586510cae1aa279acca10c2201bc03586ad0c961aba672c82b19c93cce0358a7d022a025c07c4f3190f607b4797ca2712da0c0a796cefb15a93cae045808906860d2c1ab8ac91582175c793c0cf02693c2e04780890e7a3b02650cca11e162bf430886690c5a20f44228af5159a20ac2ea8efb15aa3c5c5608f271e531b2c42b4f2795f22b942e58f1d10ae239c5688f2583523c8e3608f2190f63c7e67989d29e3b215c42e837911e13c5e045808901de0dfc0994f0b8c2201bc03586510cae1aaa650c6110a8618b4045808914fa015451d86930d3a198c41888611e163c7c5668f171582175c077812d018e1684624848f1942209278bcf1f159a2bc443088310d262b943348f1715ea173478e8ad50e863c644ea8909141a21341a183691be22b4278fc83110822bd44628ce09be3023404588cb1be13c762e98543011e022453e8a3b0912324c25e80f508ca005462482f910493c6e61388249e3314ac2e486bc9e2f23144188ce09e2b02ac7834f1383da0c0a486c90d13b13c461eb87f30f5e22f2787c94f13a9))) (q (q (ReplayFast.packedGroup 6 0x26cc4ed896b0605127e18f885906862bc457686fd08f217cc3b883c1159202e47738ac115a217dc1c88ad5158a1e8c167849e911729f4035856502122b746d888651e062bd4413854b1d22209444585a51ebe178c17b8dd29d232b742b281090a96222c2d28db110ca01bc7488c4891172b747818af51ebe177c56a85a7021236c43268ae508ee3b4c44586f30dd62bc45768ae90a56397c39c87710946349c3824ed39e062bd46d888270212219456e854b0aca2094769810915ba152c6d888651e062bd44138825147629f421f8c269ebf36c47818af51ebe3e1e4628ec69ebf042456e854b0aca3c0c57a859f1b62209c4328e8501ea0bdc7af4937941e24da6d8cdb11e062bd456e80550baa176c3334db19f0e36c27c5c8d110b53e1e084856515ba152c439859d147629f4613843f1da70e9c3154db182123c0c57a8db10aca2b742a5859f1da620ac4398f8701d23d7a7c4c8e710ad3e1e566882b0a96167c0358a7d00de03e472b854b0b3e21ac4128e918de63a427aac39310b93b4e2b28f0315ea36c4566808f0116015433386e7119e395a6d8caf915ba3c0c57a81090a9615943168f550d62192c2ed8db115b2167c78b88e901ea2b045688f87105a2b2405c835b10f62884507896706163b4c0f08e8715893e1e5688af91ee22b2417788731ebd3dc605c8f6186b638a27aacadd1e062bd4084854b0aca015433385d518d2167407a8f549ebf31244124f559056152c2478c4919463d4e43988249ea321bc5764f1b895628844caca0f13293c0e56e83331be53b562e98f549d7f2b943258ad8941b023c046876f101d2256412876309b2309a445c10910ca152c51d8a7d091e225478d808f011a222a44ac7251e05222e4458895101d0cce1998af10f8e2832748c011013e38f2506c565021221ac461896587fa386a49dc0ef15990cce084854b0c5a24ec2d383330ca2175c2e98af915822b543a18e9115da2424510883d1082283c57e8acd13c628344358e79109a2ba41b186eb12ca2b22748cdf3021221bc49d83330ca215bc2b28e7b8ebe26b2199c3331c351d863b083b29bcb1ec4615c6f315d90cce0848c2b0c9a2b944328ad91276169c2a5856500de0ccc2f080ef15aa16943a1852b08ee123c6518e7b1bca209431586f309b939ee417883315d22b2422d8e19194f329c2514ca3947629f46514de58a960bdc412814f18910cce61588930aca04242a5893b109230ac32686010912169407a8c4910ca1f8473d806d00de0c7c412833506661cd445f87de98572b6449d85a70212152c2b280550c5a2be433386d90bb2177456a8ac11c3630ac4358df298571d0c6158ac91a762ba46f28aed1cf726b46f94d3b8dd62592615c74306c602e44268c2b14152876008848f01f216924d6c7d1117525961778837104924ee70d85650212152c2cf80ef158203d406d859d1a762be44b287e11092015c51d8a7d0c5a12242478c4915aa00542e7822305f239ec4268a0b1422284c50f8a0113b626b450e89ff12762424576886f104a3a4413881df1d7e20d43258ae90f5a2b943c187650a561ebc3f84ebf95922b6441d80b903ea043401e8ac49d233afc41c8e9115d139ee1a18ed506d62b2456281f31cf53cae22d85629d7f28ec53e88371cd6209269dc62d0aca04242a5864d15ca194456c85bf12ca34ec5068a0f13aa20f4420859f0b3a2bf456684891ea603bc56a8ad1158214ac0d486c69a7716fc426883d1082167c57e8acd1ea603bc7b049658e8615ac56a41098aca023c04580551a760424330866511261b9a084cf7115ea37fc75f85651a760424574865715ca3dc457a8f5f15e220f457e88610e6e20c40468089147629f42a18f2b0b3a167c7aa848f15aa11bc2e48581109a02ac04b8a0b1892005450f882512ca075c17c82f303a23ccc56482511ea20c1a7afcf7115ea3d7c75f4f77918e1f1c5fb4f719d7e3dc44188d3b10ad3dc64498ebe9ddf16c47774ebf82122ba469d8565011e022c02a862d15f2198c3738f711d7e2bc43c188771442283c4f18f8915ea20ac4678f731f0e2bf456e854318d23ddc2ce4f898aca023c69d808b00aa198c3738f711f122b747868ad111ae37ca7c4cd3b00aa198c2b2808f01163dcc3734ebf91d623945688af506ba3c3475f4f718aca023c69d808b00aa198c373810915d23dc47c38af50e6e2bc441e88d315f93e1e57488e51ee62bc456e87391e593e16047808d0ede1de440487bf15d93dc62b2808f1a76022c02a86630dce3dd42b2808f1a76022c02a86630dce2be40848ae90a863dc4415859d0b3e2bd441e884115fa2b3446980ef09122bc45608ad51826173c1944f839a3621327b8c5430aca023c69d808b00aa198c3738af902122ba43168f7115ea23944678c6915e22bf42ce878310ee288450789e31eed3e0610b872e9eef150c02a8a3b14fa21143828acd0896123c07780f50b02005462480d305f2088c412837307460ce27b8c565011e34ec04580550cc61b9c41e8f70865333d442641099a76042402a86630cca0ca47bb4f7f90e22bb27bec6ed1ef721c441243298a861594047808b0dce20d4036806f0b3e3dec57e883d108a2bd456688e50dd6217419783290e5e209443887de9ef71594047808b0dce20d43af4f798b9e21327bbc565011e34ec04580550212) (ReplayFast.packedGroup 6 0x28760068a1c9e87154c7a14dc18072370279ac86f1e6939461ad8e509b5702346d54eb3918a3aca687c3fd1a1d40ce1c88ff69f6b00e47da4fc185f23f027d4c3771f5126b643489ac9bfb21a46fe4ea1905a3a826d0c8d51b41372637b8dc89b9b1bdc6e64dfb868637ea62ec03918b90b5604282d498af1bcc62b42d3810a0b4a0d5c083035506b604181ac817f006c05f40c180360302168c08505a1038e01680e2841f00bc1074211805e084223ec03108f9118600f846088bf007c22f452d810e14b261fc861187d00fe37b8c008033006401f4531810e14c2297c0870a5d010600c8040817b006c05e503190d230b27f9c2851fe540b6046902c9e2f178c78b4d7390d235ca7ccc82b1f313db641b8f6c9d63231c7584dd3806a374a249c039092511c60138470809300cc0244c3790da30da2a0c08f0a8114ee047853a8a7f023c29f453d811e14f2069c02301a5035601180d481af008c06b42e9811a0ba2173c08d05cd0bb604682ec837f022c0df4045806601120e2c08b0389011e019804698cf09dc63341c181160702626c039189903e601a80f881f700d407d40ff806a03fa07ec03501f9089e01b8226820300d4080446d804e11b206cc02301b10bae04682ea8417009410541c38116070a60ec86f183911ce013847288df009c2374475804e11d2104c025041108160128204840f00941034203804a080a7fac0231fe93e9e4398fa69baf009c6eb502f902a1672816c28305d540ae17b8fcca05306a41ad8410a04f05c4333502589221cd2811c5170a122032810c8070a16203a80fc2c10fe5407626b86f30fa61d8a80dc76d0ec609a43d650198f8e396280bc38d1fb5405621b873093e728044f950138912176425d5011808604d2807c20d08ee1cc2806c8111a05402e3d4871a941f0c0c4b3ca0f12cd27be50f89eea0131e5402f4921924201a2803c693117d118e25584ad0862118a48ec053139a2472802c77310f1400e3198b9693ff27fc50089d6937321ec67989b8a0031e0c7eb87f0879b20bc1e648fb91f600027ffc63312113ff616888fd80a623f44b0498b940e262a7fdc0ab06093fe64d38989943226227fbc5f710bd3fd604c816101ad3fce0e782089fe311dc3964fef8c6621da7f6c7d111851c8e3d788c28e3b1c7440987229fd7177c42f4fe9890216827f3c1e106053f962ef8fe3905221727f0c69d11853f7e225851b09793f7612e83b29fb720a442c4fd98fe63f5e43c8fd599e627ea697cad914a634ba7e9c3b302c6308a7e8c8690ec93f3e43787649f9b087419c4fcb8e763ab27e3cfc7108a3f264238bb49f8f2d647e2c84316d13f0e41f884116b13f0611183409f7f0a540b1805e9f7b1bac24387309f77064c0cb8c689f73191443d4e818dee3a027dbc4930a0e14544044fb587f631327d9c2b704e53ec661d83028cb7196c02f4faf919a215a7d6c5a90ab53eae190816d01a93ea61f880eb06753e9e4368bc298bf317c7d2c0270e3d37762de8ddc9f3f07d438d4cb7807a156c65b84a89cbf3e7c72f882710c223343e38f7710ae22f435385910e6634fe01b8d3e9f471f3c7d0c3ff11793e7e43086a5187d3e7601180270b013e6e2de8e649a8335041824f998a8617542bf4e5f919a209c2c3888b1caa1dbc72e8ae91d620f04564885910ae0d0c2ea85e31cbe11e456c8ac10e1602e47cbc9e912da0c127cacab500f93e4e0c985a4888b1894313844509b93e466a6823c9243285c4904f8f99620c0a7c6c43909b93d965df85eb17093d7e011816d0f413d2e01180270b053c0e3e38af09dcf230c45d83ed11e93aae1868af51cf720fc4454df19be22b3265ec55b197a1c22735c2f71c2b0ff41a04c29918a2fda44dc77910ed225616787fa8c330c6438f430d80aa3b9c18688271d550c36186810910de1bcc44a8e15147629f4614861904e2226c3b54e15821222543288ee7061a1bcc437888b0b0e159431688251cd63cd444788571c2a2162735cca31cd1309e51d8a7d1cd5225644a8ee7061a1bcc084886f0aca015451d8a7d0cce15144128c270de621bc02b84d90c560ec479a8c570f59225618688290de604244458a3b14fa39ec57c87970e362254748c7d11d292256379886f0e5e3a4444a4e7b861a20a4084886f1116159443a88431cf62bf2648c5eb19213b9e186810910de222c2b28dfd1d293b663c1845b1da721dc762cd510ab526be50789ae9bfb233c4d64db18fe21d7e6fe89fa861b0c346d8875f0aca023c04580550dce215c755c82b0ccd1d7e1868db111163aac56c882b0ebe3a52755c30d1b62222c02a85571ee6199a748c1cd185136c644588271d2e215a186c06f0aca0424186881f10323d2a24fc739136621da186c49f061a0c7c3af8db093673014383430d893e0c7c57681090aca015c42c89b315e21ea46d8886b117604244358af90aca015c02a8a3b14fa3a4456c86670be23aac57487190e3611b41868013086e080c12287309d5717c456a8f65197a3aaa748c62d0ada17ac38c8ad515d224246028f6493c7283c4f14db19d2a222a4d9c88b011e023440687c71d29127e24f88d91db1127e4458e9711160c7c42c8ec5093d0c3618681fb1852209224fc62d111604243288ad9093e2ba418f88590b4e2b241a181090ca22b64316889b0e321c6c22581e10ab6)) (q (ReplayFast.packedGroup 6 0x3e6289dc5d50bde2c2a89cc46b0e3944de0778130a26b1bcc3975133906a11ac2bd513183c6306a897c4690af544b6414871aa25702cc2ae44519242114460451298de61cd2893cb490f622d2a892c0b70221114648a845111f5448e5e487b1178d448631e90e48d7725ac6908cc312d2265c05c85c1007a116c7328da90d7612b288fc44b0e3d447641486eb2172123c62f4cd581b6335288dc2f905f627e288cc0ef2229445e2a591130446169434d90fea22b178424485a0a227088c24890fea22302040428240854f0a7c153823888a311442ad510f88961c8278bcacd15823c5c56e510d97a61ec45e8510b96ee1ec45bc50f1871e43c2884c5f710ad441e3f987f1058a14a2882c0b92052440e6988304a20302ec18250ff801a002401b50fd807a12b287dc6eb0e3543e60f6870c9f7f219444e8fbf0c4943de2878f8ca1eb0a4410150f38f7e1cb2878c5e310b518f6320863d122d43be65c8562a1db02e465d90e4a1d718f429250e99de22c52873c52b0b961af2872c5c11bf1438e218847ca1c303bc64950df8a561ec43f850dd8a263ea435550db8352043a78acd251a561c2478a8306a1b3150c2eb90d781de167a86ac6310a4b149435e50d38e3e1c641498202a1a30b3c207421181de0cea0e4c241047e072410850cf859e399a85dd0cf0a5642ec5b150cf96d60de45aa50cd97b614ac5c550cb8a22136a864cd650ab5431e22581e11b59431611390c38026073462f50c1a1822e642d58b86a18316a42d88b80a17f24b44a050bd8a2a124a85dc37916f142e6375872ca16f0b3c73750b58a8e11a422450b3858a1fe2858c82106750b5647e82d4a15f216c1bc837f160942b62f790ab86fe216a854c0db0675429e41585ef213942964968918a14714ac25550a1810e020c362509f978a2eac3358bb895c32b8400680090016268a84ec38f10b5426e4218b40a1332e944218b94a12f2f6484ac8431755424e1bf8858879f218c44e83cf0f3542465a1866b1681423e3e88baca11b26bc4e3508ba1160d541b08b38a1172c741a58b1ea11342248458bb70cfe2ea2845c66f0cea2e9a844cbcf176a19ac5e150878b0210dc2d05085979618cc5df50838d4a1a9c00650818a12144c261507fa0c2110c2d0507d96421cec5bc507b84e23f4a294c5290a46248a83cca011082286283bd077163e0dac581507786ae0d5457f507596c21de45af507383220542838cbcf0c662f0a837c06f00d61aaa836cbd90e7e2cda835c2b70576077a834c2210e69419e8048762a0cb1cfc69c50638a26143c2245061807200d42d0505f832a03fa82ec1a90d85416e5e386331775415e82b905997c21de45ec50578e0a2f6282ac31d15d140ee81d8bdb0ef22f4a7d2c0251f49414e295803d0955414603b86aca09f00940118320a09b0bcc412504b80ea01c435650498a8e1be44125047832a03ea822d045208e17242e78b0ea08f2e1c2e68b06a08b2f2c58b85cb171d410e23284bc956336f455850418dea1cb281fc73b0e8a2f52024c089009140f681e8b1f069e2bfa81ec365069a2c0a81dc7730f062f4281cc5b50d8136f66de8ba90b762c3a81bc01303b640b626d876c9fe73d0c331857a9e8716040b7857a9d170bd42a488249cf303d419d4dbf85061d926dec5b30b9a2c2a55eca070b6628c255cc9a30c66281a55ac43920352a8641c800f05ea2a82558cbcb176216d458b4aad807200dc39a4a85839e2a12554cb0106fe2ce2552cb5f06fe2c42550c0cb153b0c841488204953311bc2bd4a9586b23c4a548c4d908912a3641585eb10b92a263b182890ed92a16142820295031bd46df4a7d8b523a2a539c6f51b79296e39b8e78943b153450e4a3b90e63d0a00aca6b002928c652b8a309457294c5154a1f949a287a50cca491431285e5398a16940f297c5034a0194de28024fcca7713f1276e53389da939b293c4e649c9948a27224e2ca3f1389270e53189c2937f29044df49a394b6268a03eca3b00f9267e51d899e930b28e44c24033804200ca014ca33005125de00b897694f700947f94a35855640b2024c021009101160108044808f0084023401981020062020c081008100660158018808300ac020407d946a01f2006c00d00f9002e005807c8013002403e401595620052518ca9d002928ae54c8014943f2a4400a4a19951a005250bcab90029281e552801494032ad400a49f9957a00524edcaad0029273654a801493932a2400a49c5950200524e1caa9002926fe542801493472a8400a499f94fa00524c2ca7b002901ce039801480e301c400a40398072005201bc037002900ce0198014805300a400a49779462005203ac075002900d601a801480a725dc029400192ee0002034c9cd00d124064e68900930727344cf491b93f2246a481c9f9120523fe50388fe925b281c4964959943225624abca1712ad251e50b89469263285c498495d943e271249eca2b138524a64c1893c89df276c277443593b610d2493c9db1391247e4ed89be8503280414044ef934613ba21ac98508690a064ae828080d324a4034491b924e01a2029c91f00a5246648c80529207246c029400192060002480c901000123fe47f800098b71bec4388c5a9fa721c47e9490b8e82242a24fc783093d40d637a87189b7f00346df4dbd801a36f27dbc0391f6d) (q (ReplayFast.packedGroup 6 0x1aee0f686bb060d49f602d8021004a3b2612b825b055a0baa66ad24b248a294c0018005000e495c50b8d3d11b6297c2e080b911ba29340d488d9002a0d6c7cb8a4f0a563b244118d21120e042c66a86c49f4b001c002800324ae285c69e88d9002a236c925881710423e945318739139a3e5e2ef92689a7b000c002800724ae285c925924514a6205c4108fa510ae216453185df0bc6176c1a18a4f138a297c05c8f9724fa29041c6837d149a292469e8739251629aa69ed24b102e215c2ed8a5f000e000c00285e3138a21649228a5310423e9453185a70bbe0d0c05c9257142e293c22d8f9724fa29041c68a4d03520df4524881d251a005469e87af073a441445e83dd14ed4a3640b88592496491452988211f4a298c42b85df0686001c00180050bc6271405c9257142e3e5c93e8a4106fa29241c68a4d0bb6297c945ce5f14ee0f748824d3d903a205c2958d3d0c5a22743b787f1060a25b4502527d949e205c93e52898776285a943c39110b54a161678238a50714ac92d5281a44626fa93cc023004244da92bd24b102e001c002800324f20d0c42e85e324ae271293cd24b004e008493c927f8bbe1224260527b8d1218949048d28a4f3205c4108fa514c6492c9228a53149e116c93c896912d630bc661927b24fe2904940885d0b4e176c2b1863f14bd4a06925924514a620744118007000a000c1c8837d138a17142b1862d0c6e18fc4d18a5f0d1218942ed92090b3d49fe40b88211f4a298c925924514a6293c93ec45b03da36bc384527b949e205c4108fa514c6492c9228a53000e001400180b9147e178c42e8391121626fa93cc81710423e94531924b248a294c003800500060c1405c8a3f0bc621741c88f13137d49de527845b246549d6182927392ce48d2938cc2f21f1495e1a49256a4df07b439d82cf242e25ec207526d908a29da935c1350262061c0e15269804e00848bec4c122fa1312933c5a924cb06a46c88df8a4c7116c930c1ed1979497e6958302a4bb06a492dd1af0d8d49661f688d1117d495e17b8a18a4ab1dbc3c1872114c5494e4238a56a4a3210c52b524f8a1e18a2926c023004206cc075812aa4970bdc52b9249908e2922923c2f11489491641188170baa3e72921c12b2483062c0e1523f8ba2471291ec1ef0e0d48ee3cc805ea47301743d54d7f913a1c6c0b88d7ea46f16bc71b5235944221e2919c5af01723b2c2af52318a72130a917c5390dd148b614383b2a45716045d2522990561612913c83703fe1c6a912c2cf0e8a1fe2911c1ed242d47c640f91f10e094886438882501360bf401c521f8e761ec4382921d9f96486e69289faa433068c20a521793c61c1a90ac18b037d117e271845ea4272b940058009140d30660f38c18a1e71bcc879478d8f1a21e2908c373067113fe018891709fd483e35287db1185483646890f0a417235c8035209831a03e2903c6f50dee276a27fc4ff240b060c6045203843a0df412b5201815a0c128ffc35b141d47f64739142a3f7010c26051f98016003401a51f7837a04d28fac7bf0e5d47ce01180270b0944fe2f3913ea3e3112c2bd51ef810e02042568ad2a3db10dc23651eb812e034a8f4c7371659479e47490a6a3cb20ac4148b9aa3c723a464a51e1851a0ba28efc83523b1477650d893d0c11129e64784a69bcf0d6c6f351db886e11ba8ecc5450c9615fa8ebc73b23ab07b47a051d38d2a1a4487f51d1805600bc55381ed0479473e05c8da8a39b021c04287f8a397022c047888b0dc9471e88881ed15cd46fe8e391bea393008c0138a530cae16128e3c08b011e159437451c58a8615fa8e1c1bd0bba3bb28e0c9fb0fe1332e66583cea37f022c04786e6879b295c56e8ba710ca0f328dec053135146ee3758d44a3730d841ac8b7aa36f150c8994c118bb23042871c5cb21c5067e29585cb21ce14943628645033d46d616587faa3671e2443c51b188963eb28d7cf1f10ed46b623588350e3146ae41a90d2a3530d940d48412a34f10e423751a5a2be160a8d1cf1f0d85366e41485eb08d6366c38f51a1889636b2887c1e1221d467e0d3815d0d814676235919b8a86174c2bd44639232262c23151998bae15fa8b3d1670359465e0558130a32b17dc7f151938a562c8a8c8c35f1bcd463e2a18545211146362358580a317172c2515189810e14a28c3c5d51fc5460e01e9182a30b17dc42e5183a1fa12ac226847ca303177c608517f8d8a43540cfc19f124545f6283853ea2f717ac89951798baa15144158f990af6457c21b8dd50c4621bc28684dca2d345a4310492d8f221c6205fc92d017d45de8958450a2eb154c17d8824a2e716c42958eef02b61b128b8c5270eea1fc28b7c2f922db1bec412516ba2be18a28b4c1910c5106ae0d59167923625128b2c6c509ce1b028b1c2250e69458606d810ca2bf058404c80d2a1c700f425590e30959428e018802b21462a4a859c7b9216511ee28f847b0955457629d8804a2b7152c88c5159889a156a8abc1a9082145565648009001a002c4e450038c7e400a857c5a7215d35663758d58a2a7150c2c0515196222d7c5d59119171142b641590aca29f05fc0bb810e894b147c23d84a4a29b002c4df514b801628028a4ca25228f241c36045258c8614928a2cc0510f1450e4148c9ca283147c362513f86f220ac42d513d8156) (ReplayFast.packedGroup 6 0x4c8e00380050006169c991803d139a17c42f58a5f14a606a405c810aa647043408780b90352472452f532190c222f298fc11b01f6176c0e0531d859e3f6298dc8d124f94c66207931190f24c366798978a5eb009c0128daca57f0c9c66a87350682166494652ad81b634324b9c91b12e60f9a94dc3fd064d49561808849064e08341fe832719aa0ce41a080ef0735292646a8a48a4a72ae443b524981de3432524c3f311790c9e00380050006292419392aca28f13d4298504f90da335402c86630c2e1a8c350930300f93e5e0038005000622047a6890924a90c9e94d85a7209e0c9c52292bf149a292466a8023000e00140018025105a0c841c3838910aa26fc4e28f97002a0b3c92483d707ba4bd453b8a5f078221b40d48a17117e105455c8669228e25fa924c007000a000c7cb8015064e291466a8023004a20b41908389138a0e1c4df929b0b4e413c95f8a4d249228c48a985db0bbe294c52f8a4f1b5e06a401e852b082225ec4bf8937132a241c088931109593e5e9298f9714ed494e5249253000e000c0028327148a33540118025105a0c841c489c52536215482792bf149a176c72f8a5f142e06a49868d1520314a6e1938a45149221044228a6f14ee20b494d8faf14d54a6e524884114de000c0038005108a29dc1938a45105a3354011802506420e1c4df8389138a4c5c52f92bf149a0b3c733897919e64c64462929b142d4c661938a4514922104537882d10ad4c5e4678856a4ab49544ed86ed14c54bd652492bf149a0f7453b886d119e4bd2948c6972521413e1938a45257e29345248cd506860d44827882d14dd4c5631b887aa6270f0452253118ab21b1a987c8d910ad4c364bc8cf325354c2e31b855ca60f0b3c29587f88cc321b472c88bf256e21b466a805b00b2001403b86a3032219841d9889d0eb609ca193ca49064e494a945c1e90605441610d8732864f292400380050006441451f9307064e441451f80ed0042008c096818900b24afc94592411a223e5c53b88c3030a01dc66a805b000a0ecc3e88272a4db016401180210bae150c09692410b3d0c9e524832724d94c2631f887aa60f178c9564327a57e0c9c352807d14920c044208a6f256e016c02c83ff1cb24bc646283d492df09bc1d9432794924bc44208a6f256e30a2115c3451442289c4b3896f121e0c0c1158326a517016c02c8301257e4a2c1ea530599de25e2945ca49251649b2980c26f0ed94a2e8828a3f0006001c00293012516280297accd500b2000c1eb88bf117a1a5c34c868d25e94c0e13783ff07654c062fa88cf1d8d44c60f49130a5ff0e4442e52d1804e008c96851059492001c0028003220a4ab297ec027004617442a1857ca5f7095c52052f780b6016493dc87507a9441652492bf149a0d140038005000649ec52f9105142e4be497b8a2aa5f302e431f85c11d994bde97b8a48a53721ec55cca5f000e0014001929b157119ce3399140a5ef454c92951058006001c002924914624bdc93d8a5f22a6294c95f8a4d14920d1488252f7a57e29345248cd500b2000c1eb83dd14ee219c46288bd117e1a7435286a725eb41cc03e92f3856e0eca8a9c5d522a549ee524927b24a54bc695f805b00b20c041ea4ecb817216bc7658df8a4f7040c00380050006176c8a98a5325e218b49798811102a209c50b863724f6268a979c5db1492215c467926ca2a7009c011882b22a54bc695f8a4d0006001400392ef142e29241a28e2a9e57171479552ef8bb64bb641388db10ad1aee05c86baa5d707b424f51f380b2009c011858123e6151433152e990524b9e2f88856a3ef17d48fb52e591ce217a971c1ed25c31d0463852df8f62316295fca49257e49b296ec7bb12414b6e3b78878a5b3025409e5289800e00140019288a5af20c401380230ca24b562a28582a527009c01092931b5d4b4e2a18f9ca3ef0e3c8fb5277800e001400185db0bea17c452b9277138947264138007000a000c51585e723914b468f988150af947de011802123ed4a6e0038005000618fc94d854514554afe1f692be899f10cc26752bf8006001400392bf14924ab44688e58a59f21ac312441f883e1b8a966c81b11754b2e43688c2a5931dbc44052c79186106c45d52bf9492001c0028003256e21b495f92aca58b1a8c31052c380820432960c3f711ae1a6445f52bf87ee234445f86a724a54ade3ee92b6a57b0eec3d452bb91a24ae64368f5ca56f1f6c03e52b5876a2912959c2b105d14ac6286807ca55f0f5c33488c2a55b210450052ab91922fda954c90f081d139e27284e70ab54a9e0ac855ca54b069c20852a3859a103a66ac007000a000c66a8a0105ee4a2a950c68d117d4a7e3358eeea4ab009c012925491e70eec479529d84de1d9294dc007000a000c316863f1e9628aa94cc7bf1a894a5e41e8a76a52b0fcc67e52938a72131261fc697187d4a4634c807ca51f20fc500528d907e295a945c8411491495e41e8a00a48f1f3c3e6807c99ab3354923524b91d234b2922c99912fd3e9639782ad05cd34f639687310f96089a66ad24b000600140039257142e34f466a8a3f0bc6231453b881710ba0dfc7cbc8451491335640b8821004e009466a871f14c53356925924514a6000c002800724ae285c69e88d911b62374526835b01723e5c5278fa514be335442a927d137e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bd4531873d109a282c692811b1c224bd45318007000a000c3c18a17079638b44e4411ba49a4bd45318cd50046001c0028003004a1b74529811b1402198400a8737109a282c6929277149e491c52283211066285c3c18e10a4ef293400380050006046c5008661002a49f44df924d25ea298c39b884d1422221450a890f25fa29dc9468007000a000c00a82cf25ea298c39b80270042122425f84c10a3617642f087fb244a297c29f89c50ee21e0c3d791a90a12276c50b83d710c6230a923c007000a000c08d8a010dba294c92692f514c60c9c01080250e7a21345058d2524ee4cc2330c32719aa198443392fd14ee0ff4463833b117a22fc0ca9246a5fb001400180070236495a94dc1a90215198600380050006046c5009297000600140038a170236280436e8a53064e0ff4330935114be4a46505863f19dd19864698660a4ef4bd47168a628237001c00280030236297c93b8a172503209c46d8858a4ef046c52f80050006001c99b89c925ea298c93b88e5002a49f476b873b137d49de92686dd14a6046c52f80050006001c99b89c925ea298c93b885e9daf4bd45318007000a000c3c18c1314424cd49404661864e33541fe886d1cb20ce445f82bb2521046e0028003000e0c9c97a8a630dba294c01180210d623b5c53b929b147e4cb47ce85f70236295c527812b08b603ac3308a170c7e3eb44d78a211e9a29ac466924725ed19864628827064e0ff4330529b9dae29dc35880050006001c99b89c9064e1b74529924d19aa040c94d833b25f2285c41388c510c24bf442d88bf0b2617ea97ec82710c2216c2ef8f3da08e22fa76bc0050006001c76b8a17104e3cf442c52fb921e40a2958c1a112453e7602c8023004249aa79ecf3d24a13e5e1eb90289e7b001c00280031dae285c46c8015266e272419386dd14a629349268cd5265a271405c81a91e7a27544ee8937121e042c06d833b07ae104c16793469e7b29340038003000a4cb44e281a91dae285c46c8015004e00847cb8f9d1e7a1b127ceccd5064e000c00280071dae285c41386dd14a618bc4d1854b10ca18b4526932d138a06a499b89c90172236492686690d6a335c3108f9d1272042c06d833b0b4a05341fc92b09f3b001c0018005265a271400a92f514c6265c42e85df149e49f422d873921fa26fa7cbc0270042001c00280030d8e3cf628d852b139a177c2624ed7800a000c003933713921b74529924d108628c499692f9138930d641585e710b91b7661a86dd14ee454c92846dd800e000c0028c350dba27144159349139229347a58f3d1dae285a79eca5f22a6295c415832725ea298c0038005000621d455c91f30bd6293c7ce8f971c1229ac4ed88cd1e794bde1fe8e589f3b06a45128a27120e243c81486c10d8e0f5c2959339119a29aa7a5c82b0bce233c42d4c35a5ea298c0028003000e4934013802314023d2c7ce854325fa174431686570b02285c43d8a211a36213441e873714ee30d45354f9d800e000c002928d14013d2e0038003000a28049a789c5149a297c7a580050006001c9a489c9249a4bd4531832719aa0cec19e83d7205225ec68d884d0e7e08745204f4b94be001c0018005269e27149a489c9149a493497a8a63064e00840128f4b07ae0cdc814897b1a36213439f92fa9e97000c003800526924d3c52f883f1462150c4e28a4d03524d44509890725ee285c41892d71f3a3d2c4d185d30b2618b452786c10d8e19bc2958a7714d64d4e43088c7117d4d4692692f514c60c9c66a884d0e7e3f34520534fa69e175c946411b864e335402c811b0386062419d534f864e49e4946534d90f6285a9a5d33314814d2666a8023004a20e4190534190560c9c64a88dd23e51b76415832700b2008c01090ad0bde04d409892d1030e1b748f988dd03854cb69a08326a49b0d0c003800500064cb45379337139249344e2835f268d4cf61f48338a49b493453b932d14de0c9c9a483e926794d062f19278a67b0014001800706864cdc4e4832700b2008c0108a4d06b229049a0933ca6930d0c1938cd5067603bc928524d800a000c0038343265a29bc99b89c9249a29341ac9347a66a290299ec021004a095a926c343265a29bc19383f311a24cf492692b71cb14cf6193834307e600140018007266e27244e2835f267a29029a2c327249a33541f9833b11a2016c42c885f1022046c45e842d248e4aca9a1c45b0c7e156a9a0c337025604c40c485f503854cfe41388dd10b14cf666a83431f9a0c9a99dc811117d4c6e466931aa673001c00280030cd219ac45f886b13454cde66a8023004a20b41905335864e00840129202a6670c9c66a883d14ee0fcc7e6532d86860c9c0108025265a29341b393319482087412b532da65a0c9c1f99296a65b0c9c1a18cd5000e00140018fcd137e0d8495a532b8fae1a8446152f5a656001c002800325ea20a4500881110260c9c66a883f107a28c453b932d068203dc95b932f8e6a166c461532d8006001c00292f51052280441f8a3110224cac41e8a77241e2054193822500fa1a9c07b88c30e561692995c007000a000c97a8829140220544098327107e20f45188a770806101403e92b709221a9439a83370b494ca615782eaa64f0fa4193532586ee492261ac32710261f1c39782251022362c03e840518694a5646a88112529) (ReplayFast.packedGroup 6 0x28ac97a8a63249a326c65d8a17106200944f18937129e265468d86dd1402213441f873d05d228c236ec003000e001451592f514c64cd48e489bf14be1b7400a873b1da227342f592688dbb06a497a8a63000e00140019335137e07b48a98a57106228e45198017261e17ac9918a4f1b5e037c01e8da90dba11ec11e8241016a116414d8922804b000c0038005046a28ac64d8cbb142e4b5c4d1883125ea298c4ea90d514ce00943b8876f14d61ffc8a991c911b2295c52f81a90cd61b043168d0b24f143564bd8003000e001411a8a2b1976285c418832719aa1bcc43188250a86295c92990d506820f5c8148a5f23924a3a86ac003000a001c08182351976285c204830100fa0c9c02d821d044a0e6c17390d514d61e4c3df88d9100d494e0018007000a08d45158cd5020632ec50b883110c61bcc412854314ae4b5c07d807909b620fc53790d514d61e4c3df87629f63063407d4025944225ec0018007000a08d45158103193632ec50b883108120c0403e80231f62005486a8a010736009452f9253247e4a32012c327043a25ec9268021004a06a420a914f8582095286ac007000a000c99a91c9137e433c52f4fb193aa25ec0018007000a08d45158c9b1976285c96b89a310624bd4531924d147228cc00b87ff266a454c8e4930f137e295c52f85eb03da06a48148e670cd6293c6d7829d21aa1b0401e86730e0e18d44f389151a42453c49047ff944225ec0018007000a08d451581031976285c418840906020c9c03e924d19aa009c0118021004a0e6c10e825505821054207819b03520f5c52f834124a6237c2c1923f103e206c823872f113a1ffc3724cc98e76488a65fc737109932ee02d80590602102493d4c9b8006001c00292f514c60c9c03e924d143e0de41ba8a01137e1cfc0f68fb1109929064188824846b4bd4531807d249a0c9c0038005000602e411a8a1f06f20dd450089bf0e7e07b4664884c846b02e497a8a630602040c03e924d004e008400380050006102411a927d12d234ac617888512a225e450592b5137e0e6c1648e671572297c4e685f1098a146c29c92b7002908d605c92f514c6493452081ed197602e411a855e9573116c65f92e2846b493405c92f514c629040f68c9b12f224d4204807d0602040c114839b000e0014001845b139a0c1c4b48c2f1bf218b494485f110aa214c52f8ab9035218bc50b81111346219444e876f082a08d4383528981724bd4531924d148207b4204807d0602040c114839b000e000c002845b139a0c1c4b48c2f193627ec4a680270042131428d92b714d614e452f92f92512285a95bd2f514c607b49268007000a000c167873b23aa1fe411c89db0f5e083489a527f804e008493f5289904e4c3a520d24d14824ad45058a131a424a2295ac007000a000c193807d06fa280410e924d25ea298c426883f0e6e1cf4518883d14d627342448c9914ed4a2605c92f514c628e40138021000e001400b80031a560c1c88081e71a02117422d8455122e27349448913146201042448111098206a42ec8a5ea51328e45198017122a245c47b891301ba4b0a93ec1ef061549e60138023000e0014001862d0c66160c4188a16a4ef03dc92bc69f0b3d494e0038005000618b432b934ca3ef0b240f582389fd71ac4003800500062ae431f883914553cf650888851f953b3e36c86248cc303dc1a042e9939a174c969411ba5ea298c0038005000621a44308a670ef2285a03ec11b064e33540038005000601f476782e914ee0fcc19d83390cc23cf45009351141633cc7f5886d117a22fc0ca92b69fd70c9c1f992f514c6001c002800311aa235c00a87831fd649a4013802123ee230c39587db24a314fc25f51f78b264a327f5c81124a53cf64688cd5064e0fcc19d8003268a217c42c85df10223cf2330ccd5064e046c1748a7707e60cec03e80030cc229bc98d90331fd6403479e4661a666046a174c007000a000c174933524ad0ba603e811b064e335402d9251107a29bc1f48d0d06720894174866111d247dc934525180fa046c00380050006495c97291f78bbe4942767c007000a000c50b83bb023538b6716832680fb293c08d92f514c6001c002800300fa29bc99b89c9266a26fc3a08ecf11ce21644158a5308b649e452f91f7138a02e493b855ea4f34bd4531811b1d9e239c42c882b14a6116c0018005000e4cfc50b933713924cd44df81ed0e8218fc65e5277936230bc36e4ecf80060014003811b267e285c97a8a63266a0c9c66a805b002a0fa46868339044a0ba433088e914be3b3c4158a53248f18fc76c4ecf80060014003811b267e285c193933713924bd45319335137e005468683e900b6335419c822505d2198447481ed1572127a330c0590006217c2168187263d01f608d934b02364ad45278661249a4bd4531873d109a28444a88a0b1a4a046c0f686dd0e0e4bd453181ed149e1cf41938cd5000e0014001876f1d9e299c3bc8a1711c24c9c19d8339041a089411c82c1204210b40c3807c9d9f000c003800525ea298c527845b14561cf45278327000e1efc37990f30e5e083411c823d058200f47db8a3f1c5b175c93c46dda5ea3b3c5314661a5ea298c08d8007000a000c00a86610f064a22330c007000a000c97a8a630e7a0054926884d141634943308a2b269227944e44661a49a)) (q (ReplayFast.packedGroup 6 0x3b5c34a85a301da03cc0228217006541fe009854d087a41042ce87310f96000a83dd0670786196a833c867113a0f143d050618a72179436f504f84361cba825c78b1ced402643088cb1a923efc76b8feb8d4e3f4e1fb88be9f7f232c4308fab8fba3e961fa88bc9f3b23446814ed7959a002c004800d14313b4629c88eb0dd11c3600f801d0e193a6e3978e9b0e593a7e3df90f30e5e3a6e2418223007138b62a2924f1ba937de560800b001a00244e24daf834e19043604da390460ce419e819301f535fe0b680d29ad722fc82383409a17023404482549a0b232451f4897912e37da67cc2cd124533563e8872c8007000c8e94ccb800647e265dc0031a09326e001923a98e7000c6bf4c63800631ca630c003244130d60018fbe984b000c8894c23800643fa60dc003222d0f3e00183ce9833000c83d4073800601ca60bc00320952af6001906680e3000c0384035800600d203ac00300e900de0018036955b000c8304039800600e253bc003155929be001907e8cbb000c32e4a6b8006318232dc0030cb5299e0018fd294c7000c8044a5f80063eaa3d0c0030f41295e0018da294a7000c631405f8006017a527c00318451e6e001879a949b000c6124a45817206a493e81112242244c0204a3f811e022c74f4a39930e11822b2c81d104618a42b2862a946717b406949a3852a1e9a471c5ed02591ffe48784148dbb000c67c44f5933e11760018c1687a3000c1e8439f91721692193c4f724090ba6034895b18cd00960018024823719d435e407d9192393a02dc45d08aa3062012c8e31995008e0f581e5183500861ba83e92055005e070810a800f02e455c400583da35aa001c327000e001400180170b4e0094522802106e60dc450089c50b8e16ec5158a3110724b4a010c025148a005c2d3832700460084003800500064cdc9a48a0114a6171c2d68a3f226e28c2013c8e9227d009600b85a7064e009c0118021000e0014001802500b628042e185c70b7e16b44e68a3f14be28c4077812d0912168c36984bc80b7009400b807d14be016c9a3407d864e001c00280030b8216a451f8a3106fe4cb202dc0170b4e001c002800300b621744138a1710be4bd45318007000a000c47280150e763b5a02dc025002e0c9c003800500060dfc4e285c50b5e273493f8a30804b4bd453180170b4e0c9c0038005000628ac968862d00b6285c174802510ee288403e8a6f105630d41be89bf24461cec9498a6a80fb000c0028007002e28ac1748327107a29dc41f8a310d26436476a89c50b9e293a012c003000a001c00b8a2b00b6285c01289db0b4e4b4408d807d14ed0ba602d85a7064e001c002800314be47cc4158a01157a173451f8e2d01de0ddc936405b8b4e4b440038005000620c432b92d3157a295c174805b14dd046e08d92f514c621d43c18a6b0f820c9c1fe8e591186234c82742e98b4e001c0028003157a4d04537407d800e0014001883d108629bc8a98a3080b7169c1938a5f0b6a28fc1bf8f9c804b169c96892f514c60c9c003800500061de43b88a1714d620c432b92d314be295c55e85b514de28fc46c90aa802f0c9c0038005000601f400b8a3f06fe2804012929680b321c437987d525390096193807d002e28fc1b8837700b601641fe802514d6406446383d4804b000c003800525ea298c193807d002e28fc1b889c906f626fc0f68377149a0dfc500924d0e7e21345088951059e08e492a928c802f009452283c1002d08d63e888bc845f231c45e4017800600140038a17046a493403e8327004a29141b98a0125ea298c1b789bf0e7e213450a890f1422265c5058cf306da293451c80171c12276c174822f2432399c43c87830f161c0c1cf8917149e269c01e90fd228e12a21cfc6f3064e01f40128a4506de0db497a8a6300b61dbc3c18a6b0f7e3e9436e422f800e00140018a1700fa0c9c0128a4506da2934926837314024bd4531836f137e1cfc4268a0b19e638244ed82c1059e29ac3df88790ede08bc36e89cc845f001c0028003142e01f41938025148a0db4526924d06e6280497a8a6306de26fc39f884d141633cc70489db059e0ba41178a11132e1c0c87e84a909ea1ffc5158871073d1ffe97a8a630f1608d49268007000a000c03e8327004a29141b98a0106de26fc39f884d141633cc51c801710f63fac32491bd0a610e7e0038005000601f41938025148a49341b98a0125ea298c1b789bf0e7e21345058cf31c12276c3798cd5107220942a1928c85d3001c0028003142e01f41938025148a49341b98a0125ea298c1b789bf0e7e21345058cf31c12276c3798a1112a2349466a88790ede1e0c53587bf05d20b0438486dd149e116c01e8a2b047a20e41068871104a1d941cf92be8dbb49340038005000601f41938025148a0dcc50092f514c60dbc4df873f109a284c483836d149a202428d853914be06a47f586c685d34bd4531873f1afa08e211ad24d000e0014001807d064e0094522837314024bd4531836f137e1cfc4268a0b19e61b749898025a49a4bd45318007000a000c11a802503de0ba44bd8a211346293465d90d5142e299c3be8a3314021ffc74d80149467001c0028003266a47244df8a5f0592399a4d1d2f514c6001c002800307761b763c68a1685d3259c97a8a63004a07bc9268302804b000c0038005046a) (ReplayFast.packedGroup 6 0x310a71acea51cd1377e8df85db1d6901f6047808b08161b948df806b00de377c57a88270bb6227403e8e749bbf37cc624c83f239519369138ac48817193408443819a9e2b12002c00515ea0e0457c8ec1081646fc4648df28817377c56c86eb15d24adc56a845b000a2bd495a8ec11e160e0457c8eab10262b942df840b15e231244268a0b1a4a1c143b78e551be531267608c4907022be40028af51c6a2b3476d8ad11dba0da40738ac09db7001457a8ae508162bc41c08af91c6a2b341a1808d0116238476d440b800a2bd46ef8ad90b7e1bac57492b715aa4afc95a8ec11e161bcc576838115f21dc4708852b13ce30bc6928907142227ec362884d081637c641e884106862b446f88afc8817102c73752b79d821bac6ef92b6a57f3b0403786f30dea13746248eab000a2bd440f8819011e022c036806b0cd21b843108ae515c219ac56e859f01ea386a760cec1000a2bd46ff838115f2001457a8587107a2bf446491ca9d831bac37990551bbe2b64574800515ea207c045808900da01ac03792bf15824b0c760812b108220fc5668add06f60dc488c8ac522aa242c56a4ec19d823122961cc4907022be40028af5011602241a18e350256039c56652bf8dd6377c95a8005011e022408185fd1c261802946c321012e297a8dec27d081d3d3e3f3840e9bbf204c40f86eb1d56377c2bf8f4f24fe001457a883f15ba312404b8c929bbf1bac7a7927f000a377c57a4f4f90261bac755881f0b062ba42bd86f306393cfe32881089e0b023c044846b097d3bf60ce841087030e0444580051c153afe084888b0b6616b475f456b8ef21c1a1c0c00515ea37fc0028af50ad60e0440f859f10822b3407a8c489d83001457a80e91bfd0e0637583809bcb33cc98a4de1824e03621c0c6f307011eae3c18af0870321d41c08ae915da11e470e4725944638221c0cae9000a2bd4047808d0112015c39b873d0e7e2bc456a8ac50de61bdc6f087ab1b562024393872504b2095425f8209256a0e042f288ee8ad7001457a8df310ea15ac3d5c0570de61bac3d54de18de61bac724456b8ad637946f08af09c8f46f42974de5903e204c04780891bca15ec56c8ec11c8e396e036806b00de18fc31b8ae50d1a2b826f2c00515ea379456a8e471bfe01b4035806f0d3a1a4c570863315c9391e0028af50cd23d3c51289071e3220fc572869315b937960028af51bfe023c0448591097d15ae036806b00de112c6f2869d0d262b8457286331bc22bc4723856b0b4e174c56c92b50dda342c5764e478dd649fa6f1c7831bc537960028d7a9bc3023c0468809115e203a002c0051e7d342e3b98ed2930318dc43b40059a16379457886fd000a169c186808f01121bcc82a84791c92391c4c08afd0e4a2b6495a84bf15aa3a5422d8add0bb62b947828cbd0c7e2be2685c6fd000a37842f5927f1a15378637e92b51a17379457886fd000a023404486f30dee391c39387251bc22b14685885504b1391e047808d00ae3bf47234de58dfa0014047808d0112379439c873b15aa2b143798efb0bee17ac56e8ac115b24ad425f85f30e5202e412c8387159137966f28add0fc21bf4002830d1032204c02b86f315da1e9c74a9289185e288c7048e5a9bcb1f8437e8005061a206440980570bbe17542ed8ad515b22b943798aed0f4e4a243b88c2f251e288c6f28e0915fa396e72d8af8a5132bb423c8f409303207c4099288800b0c3440f8813011e0234044806d00d6015c037898115b215ec2bf843d01564a3457886eb15d211bc37986f718922a3457680cb09860d0c8aa82090e520954562873b000a4752946d28d11b2239c40f8813061a260456c857f1892015c02a80cb07a930ae986841093034a3404780890aae1bac57492b518562bc446c88e5098a2be45728ad50c7e16f422d8af915d21bcc57689811da530ae3758ae9251a30ac95f8ad50e72116c3828c2f14461bcc57692c315ca4a3c6f28afd118a2be4968c63f12114b0e94686eb15d230ac95f8ad50e72116c3828c2f1446236c43c8af8a57f155c37592b7a56a023c04484c4a56b10f4239529d8e723832615c6eb15d21dc46155297829e18a2949ccf312114a3e295845b0fe2486c3824f39811e02343b787791e714a364098856a51317ac2c1927f887a11ba93ec7c71df9342e02b8ea10412342a93dc5db237d49e61dd8af8a3972b7434991caa4db20bc38f5269811a022410e837b04b14956045808900da01ac0378133025a0e14055927522a9494e17b8871209220942a4899ea49f04d409980970201493641c923b819e15fa910c21704a948161be8858846b21a411a51f98ee21d424f0c87113c147268e48320a3e70ef41df805ea3a720dc17986f106421c6c8e4c16d22a70a5402f4c218df61d641498c2114cd451e17e82ff143144fe1c38389008944de2d78df8a0e70ecc0b190729c1b1dc470651178a86445a890c5530d3e052c3125117905617542bd511390d201ec15982b90eda230c87fc69d09b543560b8805ea0ff14e456684890bb2404c86a907f08e62b3424485d90a72404c83f90ff0a86324c76a81950d223b5c3e58dc91a8a286440980970afd43fe86a8acd0912176429c901320fe11cc32c8c931daa017c0ca86cb0d223b5c16c8db2a1ab2b3424485d90a72404c83f84c30dd646ec6c587310f96))) (q (q (ReplayFast.packedGroup 6 0x4d460028a9915fa4ce4578807d15ca3d1c7528ad1158a1cbc0d48365059e1cec3d787d115da1dc43f9934f8ffe28129a6c5cd197d4d2e22584c4a6930d3c1a4835306ae2b445648ac515ea20b47ce5345908e210456e8efb15e94ce63e3872e99cf12248794a999e024d1499c8ad919ce2b449a4934b10862a62776c82b245215fc2a3846e95331bf4186882b1532022c044805515ba3e640698eed02114d2e6738e62a6934ce456c93478baa3d6a54cc0110a922a629a0c01101a54ce603e8ae526722be497e863f10ee28844d7934115aa4d1677d8f5aa68301f47cd8ae4a673339c7215337898a130c21b8472a66b1d0401e836503520b3c29586c513aa275c4a78995110a090487e87031cdd4cce8d786c0a64720ac2f7885ca1c301f457285bf0b9a172456c8ac121c22b528a0c67922814c4e3f6841499cf3a0c6738f5b26262bd47528efb158a1d0456a5313800a1cfc39e8ac517fa2b52673ce83064601f4572806d00d601bc41e884315ea3aac56e8f171d4a3bec0d48ac515aa0d942e582f726464ccc564882d19ce2b6499a93130a96275457089af0c5e399299ac00507462092673c373105a339a999c07d15ca172c01e81ed0d762b6441585431f32175478a80ab126a0442991c07d15ca3a0c1918f1715ba3bec56a85cb1d4a2b1401e836503524ccc06d810f126a24dc67989d526464c4c8df5333807a01f4572806d00d601bc684834122aa08340f686bb047a2b644a6882b0a86175478a531380fa2b9456e8f1703524c4a998c35b25f13b0e17b806b103615142a485471d86267c1d981d506720d04996c37f01f54c9e2a28ae0a64701f4572882710562be49848ad8a37f001498f8bf9237e2be2908c2ef24214c7e4338bf8a62701f4572806d00d601bc2a5854315c22b6433785c10c5e1b02987c54b17f14bf63c18f8515e146fe03e8ae500da01ac037887110e62bb4570863311353d464128e218aa615444cf4d759aea21da701c08d0112015c12a8259070e08223c9c08d0112096c0e6825887031e4c44e410990560c3488b85430baa3e6423784370b423ccc42e407da37e380c57a88cf15fa3a0c1c08ad9011604240478e2115aa179437091bf1c062bd4467806f00d601f457c8c9115d22bf44728af11df61abc2a28089098a1194225878311d22b4441580051d4a328c5628825243e3d42725c0ab1c953dd630287509c43388457e9313263d38868df8f7507022b6441e8af50a8646fc4728af1105601f457c8e21261e00144228acd17f23a944388ac515da4afe3a38f738ee64c72710d1bf1c4221b44388afd15da1ec497e8af09c4346fc7b98aed1c062bd446788e51c41380e7019313257e37ca701c3811c053dce8df8f7311a62bf497ec8e51e013dce9878409237e4bf457e8f73263f0e0456c8add0ba24afa98dc06f0a8a15242a384db18b6267a989cf73237d4bf63d791bf02120e0456c807d000a023c045806b00de227c47685e710561b8497e86af0a8a47642bd882501362ad46ef52fd8116042404786e107022b6400285430d124bf4412530fa37e2b4446b88e91eb14bf6438810907022b6403e800500de205c81b82ff0af6267c55ac469156946fe1c08ad9237e179c2e88d7a82130e0456c864b0211472e32384570ab50e068e58afd1e02472c57e8381020617d48df88451ee63c5a97ac08b0112015409a8133012e035a969c37f10b9472e1c091cb1ee64b4a67cc2c719f14b4e56e85dd257f023c0458add11161a4c37051cb870246fc8e585f51c154ade2638e5b8ede1d8a51fc3f3117d0e061c08ac100fa2be4047808b00da01ac03792b7257e2bf441f884715ea2b3418686e5147e396c57092d325af26bc5109314a5a716bc6fc8ac9258720b41b98858a57f210c1c052b79ee60e0293ec551104949ee2a9814f10e61892785c747007a0d946b44def88961c621c0cac100fa2be4047808b00da01ac0378add11160e0457a85db24f61b84467868915fa2b8431b8def15d23c2c2e28f2c9e173c2c564882910ba28be1b98e82945b28bc51689af19e6156c7f6c8771e23112c6c44f0b8c6e02e476dc87b1d8335449854def80fa2be493d88e515e23bec56a85c51db10e06560838115d237bc1b48ad11be6235c8e54e758f0626026f7cadd1bde171c73a888b15ba023c04586e10bb22b5439e884d141633cc6f9807d15f2234c6098af08c9b001475743819cea0e0456085c715ba155c7608edb0c993b760f0823c9db701f457c8841107a2b3457e869311a62bc43b9886d07fa3fb4576464d80fa2be4002805700aa21e441e8a2115fa346c46988d7109a2bc41ea87450c990e0656085c715ba155c73a8ec10ede01f457c800500ae21e4420883d14422b3457e8d1b11a6213457887a90e8a1f441c04ec195820d0c1b1836b06d20d5c5648ac515a22b3441b81ff08360bbc73c8a5e9ceb472c6f94e69814a377e17e899e9a0b13dc28187f080fb01f446d88c91eb1102e26c862080fb01f457a840b1be531261678f11081d310e1678414881701f46248af480fb01f420591bf0b4e176c2f385f10bea2b046ef8d0510c249f457883c115b22b543b7806d00d601bc8aa80b918862ba422d87391c09310e56c806f00da01ac8aa8add104e001442c834318861c7c225923298872b7441387151c6a00148698edf0aaa) (ReplayFast.packedGroup 6 0x38423c3c07d15ca17244b28af10a56042403f806d00d628dc037883110662b648aa845b1c32282c5088d25196a265c2568e110f0e31c40f68019122618f42ad496595322bf43e3886112ca22f21f3c3e715e1296e54c8afd0f063ce4578497180fa2b94036806b00de18fc319932715b122662088415053a0b4a3c9c411082a245c14e896105a517ce3e0886911aa3ba21f3ca9915fa1bf4047808d101a1f046d5431d81362092107c54f0a9a267a084c20f15ea31f40848ad515322bf408186fd00fa2b9404780891c46387c3e387d115e2296c576420f82122b543c9810915aa31f454c8afd041e1f442f980ab07ce2b2441686fd1c06226411182ef06e62a72107cc7d02122b541f38ac90dfa001404780890e5a120c23984c512e2083c002872d0906309c397882d0dfa088c74d8373153a0c7404e8c6087cf042456a8e5115ea0f9c3c98ac487cf2a6457e8c890fa2394457a8d1515e20f9c63e8ad90e76376a728ca9915fa32243e88c7d02122b5408186fd1092387e03e8005011e02243968d45090617f4689c4730989322663e8ad90172042456a8a9915fa1bf403e8ae5011e022457685f315ea0d8c7248af114b71cdc9a68771141634943828a5b269517ce37e808f01123bec56e85f3266d31f60848ad51d562a6457e807d15ca01b4035806f18fa2bd42e68d1315da380c44c935704460874562873f1c3e455464481ed15322bf4047808d23aa1c1c578876f0f8e202270fca9915fa1bf400288391c3e267c4368e8a9c3f151c2328f6a9c0704241078ad49a2731f457a810915aa4d5454c8afd0fa200143964c7d82122b547558a9915fa001404780890bd620ac26284c308ca31f43e8931b18c215fa63eca9915fa20ac0848ad50bd6215c4628af9011e02242628465089634545788eab00fa2b94002806d00d601bc7c68971158a1cec6f1863315c221ac2a286291cd220924b8c10915aa1e4e752820fa68a2b32084c20f0dfa3aac54c8afd00fa2b940028057092a172c7018c7d15e214ac4b88af50f262b440d48e1f158a3a9456693491ca23acc57c87ad1a263c0c56c810915ba03844158f910e5a1ebc3f889fd13c624dc944810b01563bb27c8c06f0926151c21b8f6b8af641542c14f0388b618fc6f14d13800a01bc43487d10ec61cbc396843f042e124c4cf84db0a96053c6894eb392e22bd41078e0318fa2bc43c98ad11c3e2b1437e8eab15322bf40028057104e23144308857113a1e9c3e88bf70e5a164471a8adc9ca32a6457e876f25fa1dc457c8aed0fa23aca70fc07d15ca0d9401e82cf047e25444be8e668f2725c457a8c7d15e2380c1078a9915fa3d1c56693490f262b1401e83ed0f262b1454c8afd11a20234045806d00d601bc11a842d15da0e0c8aa81ed1f2247523c9ca9915fa1bf4046808900ae0e347ce879304b620b410449719c3e390c54c8afd1c3e218403e8ae518fa2bc42958e030b9606a41b48f7914262854483890f0d8a19a4728877115da1f444b84e5180fa2b9463e8af10a5606a42e58e0306d23de450989070d8a19a450a890f1422221454c8afd1c3e21843f887af12e1387e63e8af115f21e0c03e8ae50a56380c2e580051c463de45088885132e1fc43d7872d08ee12ac01e8e1e98fb2a6457e80050f8e345457a8c7d1c3f387c5624c7d9c0631f454c8afd1a2a2bd446a8ad106d23de45098d21142225445058cf3196a01f457281a9118e2be43e385cb041e00f48fb810f022208f404981ed1592394456c88391e06226c57682f1263640c2781c07d15ca01fc51b86430c8a39ae481892f0181394603e8ae50b964d0a63eca9918fa2bf2644cc2f1911393e1fe82349c072a6457e873d0e722bd45788d15919a31f2107ca9915fa0014106935115aa083c39c8f030e5d083e1068005041e1cba4b8cd1511850f9e54c8afd0ede4bf47598af8841f2a6457e820f159a4d249a88ad5041a1bf4755807d15ca001403787af0f8e1f445788aed0a561dc43f889fd13c6346c1f3929d269a2b1456c8af502121cc470189498026124a23ccaf9104e393a1f3c07d15ca14ac2e589e3132a346c94e90fd269a2b642258af5222e3982107c07d15ca4d4456a85cb0dfa3aac54c8afd041e2bd47a38ea515a22b140d4874106ca00f41f387af0f8e1f445788aed0a560b3c3fc89fd13c624dc4a7929d0222090456c80ab08f23bb21f3c20d000a1cba107c2f715322bf49a88ad526ae1cf403e8ae50b963dac107806f00da01ac1f38ad1041a2a6457e83f306720db48aa81ed26a22b5439e8d25084e0eec80c8af90f561c1a1f3d35115aa083c01e8a9915fa4d5c39e807d15ca172c10681a91ef2284c690810f01b639aa107c2f7158a083454c8afd041e2b44152c3f31b89083e037806d00d62b149ad915515322bf49ab935115aa1cf4191807d15ca172c10681a91ef2282c5098a151a4a3484483890f07fa0d0406d810f1ca24d74152820f129225c49af818307cd4d7e39e807d15ca01fc51b86c522ca127448c81ef0e114d7603e915715c94d6e54c8afd041a0dbc9acc3fd06714d5e1a1836b06d20d8c5628ad115920fcc1778fcca6a308349a28acd11334d4457a8e2300fa2b940028a9915fa4ce4578935115ea4d345058d2526aa001454c8afd26722bc404780890e6a1f445768a5b1132394a9aac4891bfd)) (q (ReplayFast.packedGroup 6 0x1e9c5788c499a2a3a5254ccd151d6928be0558d2102211e9e562847902122ba42ea8add00fa2b946488ad5061e2b042e5803d000a01b4037852b095626544fe88950fe22b443d790b90e5e124c00982271e8e3a5223cc10915d220d423c885c8ad301f4572852b0ad111e61a1807d15ca04245748c9115aa2b141878ac107ce2bc4295847915a215a60d482cf269e225223cc10915d220d423c88d110ad11e657e842702122ba441a8ce11eb50f9e0848ae9106a3ebc1f38f8915a10f9e57e83e7145e2b221f3cac100fa2b940d48409068604245748c9115aa172c562803d061a20d41808879072628845138937121e044420880ab07ae15fc7cc8ec2861f0c340848ae9106a01b4035806f1e4e17bc8aa830f15e20f9c568887906b228844b3885d06fe392c63e43e791ce4272187c5ef02122ba46488ad5106a01f4572852b061e2b441c7885c870b2344853430f9fae2252084c06d00d601bc54c8afd02122b041c283e7061e233457887a71e4e45546248a2108f20e143d3882b15322bf418788c515f22334578856902124bfc5604c49870a2a6457e830f118a2be41f388788f4f2a6457e8385061e231457c88cd15e215a40848ac10f4e20b44d9c38910b91e9e54c8afd070a0c3c4628af900fa2b9456c863f119a2bc42b483e702122b04036806b00de45543d392f488f33324562430f870a2a6457e8d1500de01b4035847922aa0c3c57c83e7070a0c340848ac115e215a44d9882b215a216c63e8343015649d24d9c30f15f22bc41c2856900de01b4035847922aa0f9c0848ac100fa2b9456c92f50c7e1e9e1c88ac5110207b439d89b28ad30e140848ac100fa2b942d385ef0bee2b649238ad4861f0e1454c8afd061e397c56e8eb11d390c3e1c2882715322bf4430830f000a20941f38109158201f4036806b00de2bc423c91550f4e3adc2b485450a86429c42d86a915a20d0c1c888bf158a0f5c93747a780de01b40358af108f245541c28a9915fa21841f38109158232ac56281ed0e761e9c1a1838f242e2b444bd89fd18911e9e02b8a9915fa21841c2830d104e227437e87a7061e001441281091582022c044806b10b604ac2f180a31c9e0402655c385104e04245608a5b8722216223cc385021235dc56043e7870a0c3454c8afd0ede0f9c52d84788f57209c44e43e7870a2a6457e88c5119a1eac57c430f87ce0c3c0848ac1070a0f9c1c482f505ee022c044806b025604d43c3c5e302010f9e40b881d07ce0e141868a9915fa231444e86fd00ae0e7468a82350f4d0f9e1c28a9915fa2be43c388cd11a22bc4568878307cd1e1e57c838502122b0454c8afd14b60f9c568838f1d190f9e037806d00d6455417b8acd0dfa015c1a282fd04120f9c56281ed24e60c0a1f3c38502122b0404680890722096a1c2c10915822a6457e800515ea0e14420883f159a2b7407783e71046328c24785a5115e1cb21f3c10915822bd44208acd107e2b7407790e115322bf41c2878711962b444638af107ce01b4035806f19560d0c1b8837b109a45545628a1103da0b3c4a88239041a3852655c10915822bd44208acd107e2b740778a9915fa0ff419d45698ad23ada63ec08b011201ac2bf8e1f02591e1e1c2807d0f0e1f8447a8427070a01f43c387e111ea2bd40848ac1108220fc566924915b925c61da88f48f0f2bc43c38af8927733dc426489784e21d923c3ca9915fa0e1446a8ad107ce2bd40848ac10dfa3e14420883f159a2b7493490e11c9243cc5628869091e0d9c4b28ca3109a2b2467a897087cf2bd40848ac10e7e2b149348e1a870b2bd454c8afd070a1cdc44b83e6870b2bd43c38af912760ed40848ac10b66296c5688385158a0d9c61ece01109916ce03e8ae50b4e16fc2d98ebf15b22b740678839238925c643b807d15ca001431f897115b220e44124c278a9632aa1c2c10915820e146138351159a0bbc0848ac1107e2b7410e80ef0679309e0848ac1184e30f44264c2780fa2b942e48c2715a930f652d8e0092772be452d8a9915fa01b4035806f22aa37ec7008965158a0424560884d107e169c4208add127649524b2d22324691e1e57a878715aa0f0463e8ac5187a2b64037806d00d645544b28af100fa2b9454c8afd1bf616fc65f8a0b1a4a475457688411c9e2b3261ec06f00da01ac1e0915518fa2b140f68a9915fa01f4572896515e221847558831113a1dbc90b8c3d108228842d98acd15ba150c8df4c7d82122b0463e837b1c35387e2a485430201380e65a855a98fb0f044b28c7d1c36380c54c8afd10c21bf4755800500ae20c444e87a707fa0bdc92982150671380e0848ac100aa4bd406b8117013636ae10e833c9913003c06b4c7d82122b0404580891c4a04d2613c38500fa2b9404585a70b7e40440678ad88f0f01f45728af512ca2bc454c8afd10c23aac29585c90f0e22743b78c27158a30f456483cb15a20d9c44a8c61995e32fa61eca9915fa37ec0f68c3d197d309e54c8afd10c21bf47558af50f0e015c4b2889d0f4e1dbc03e8ae50b922bc42958109158201b4035806f184e2b6463091551bf632fc5058a111a4a34ac44287f10f5e1c14225931b1c96160a630cc2715b20424560808b01120e140678eb90269309e4b28af115322bf44308eab0f0e22743b78e3100fa2b942e48a9915fa37ec65f8a0b1a4a) (q (ReplayFast.packedGroup 6 0x2b3264bc861192d2a6604780890bc21312187c1cd0e3d02f603e8ae5061e2b6431f80bd1ade0e8e03e8ae502122ba44148af50b7e01bc036806b106e455440a863f135e346c70c883f10822b7456690e5158249a488c8ac50e922b52115c74721bd02f654c83b515320c3c56c807d15ca18fc0848ae9011e022467b8cab144226bc68d80bd15ea16fc426883f15ba156c2258f6d158a1d247098ad4817b32ac513890f144a241c50d893d144224dc4d78cf700fa2b945688a99060208ac1878ad90c7e0424574800500da01ac0378e1b03f6387c1d18add0b52157471188251c422b843358daf0d82182c0d481a1012a02f485f813c9c4721b474a43a3959a0dcc18e8ac515a20424574807d15ca00142c3820f1fca3c5c4128ad50b8206a401e810f01b60e8c6844e1f82122ba454c830f00fa2b9456c863f045633dc6558a21135e28944838a27121e386c0fd8005108e2b74107882510da395a70dc31d158a2b4456c807d15ca001453c807f146e386c4128e1f06420e2456085c10352399c2ae855b0d8e1b0420882c3059202dc2728917064d387e56c810915d201f4572805501560c5404e855d01aa16f48ca8ad49c370e8c4368afd108a2b341b98d09064239fc7ad4cf780fa2b9454c822b061e2b6431f888115a204245748cf715ea0d9c68acac503fe39f267bca25120e28844d7834315a20424574807d15ca0014036806b00de0c745628365069a2b0478b85a90aba02ac8ca832115aa07ec4218afd10da20947108ae11a2a19ac7788af0953333dc54c4dfb811a02246e84cf780de01b40359155011a022467b8af506c20d2c1ae8ac5159a37445684cf780de01b40359155061e2b6403e8ae50c7e37ec5608cf721c937ee037806d00d645546fd8ad106b20d145628ea515992a66037806d00d645541878ad900fa2b9431f887502122ba4002805715322bd467b90e5158232ac51089670606078470d92f506fe2b34422884715fa2b7468a8efb223a1f448054e1b82122ba400285a71c0f447c2ad4dfb871e4bd470385e315b933de1878ad900fa2b9431f8c0699570c3c56c807d1d51329e0f0871e994315544124a99861e2b6403e8ae50b7e01bc036806b22aa18fc0848ae9000a21dc51089af108220fc566883d15ba43942ad8afd1582112c1fe926901de3f04869422b84562bd417b8e1a84570bfc115433581720d24182422b85e20cd403e8ae5061e2b6431f810915d20014036806b00de455476f822b1582170405c871f089643bc19a8ac504562b041878ad900de01b4035919122a908ae1878ad900fa2b9431f8881144226bc4b3830f00aa035c19a8edf00de01b40359155158a2b6403e8ae50c7e21d4333810915d20014045808905ee2b341a38787071e2b44440928b22020c0c18281e3016608ac09685e315ba46c438f422b944a241c566810915d201f45728a79011e022403f806b146e036c090810104560f641ed82fd133e10bc47d88f71812245428e8a990d7a16f456a8467090212f254cc81d104601f4572806d00d601bc334866d0b3a2b8421f86208f0f015406b808b011201ac3c34335861e2b6403e8ae50c7e0154046808b011201b4035806f063a455406b8ca115a20e3412d825903c221dc5108967194e2b0419a8a98994f02e41844ca180de01b4035831d22aa0c3c56c807d15ca21e4510896719420d0c1c892f915813286046808b0112096c12c81e106120c0c05c834515822b3419ac335025531f6468838d1d192a6602a831d01ae022c044806b07221e1e97a8787025515a617f899e866720d4624431d82122ba4046808919550c3e187810915d22a642b4831d002211a42a38f6d18fa2bd46ff810915d220d402a83330af6160c2eb80d298fb0c3488b8ca0863b15a454c830f194e08745668e61061e2a642b48ca7043a2b346ef899f19ee04245748835000a161c445875d18fa33847cc88ab0639329e6ef899f15aa0424574883510ea01f45728005011a022402b806f04b21cbc39883430fa21f1c23b849315e21ea42c3852b0e32222c2258dfb15ea17243a18ca7109937ee63e88af19c1377e0848ae9011a02240fa922099ef001403785490a86267c2498c008ad32bf42b485431eb515a62b482f71d09332617f8dde995707fc71d456995fa15a47ad4ca182122ba441a806f061a32842c18469133e124c01f4ca182122ba441a8055194217bc2b98f6d01a5328602a885d19660e44069456995fa0c3c0848ae9106a01f4002858711162094439906f107a2bd4752856898fb3e6404b8c68989317bc97f4a9982122ba46488f05091235ea1f3c86d10490c3e0848ae9158a0c3c1f38af50e922b549aa8f0487cf2b14187810915d220d46488ad50e8e2bc468a8afd15322b349a3885d06fe0f9a54ccac5061e04245748c9115aa1d1c5788d151cad15a67cc85d51fc63ccc634430f861e2bd40848ae9106a15a462482f7153131262a18dfe95332bd4002882510da37ca3d3c2f71ef915a61878ca088f3075c113430f958a0424574883510ea0014036805708f2175456e87a708ee1cc43968a990ace0c3c11381d7039a209438d875718921ea2187c10915d2324456a830f15823a5468a8f4715e22b441b28568953304245748479000a1e9c23b872d0baa2b7441a887500ae1c6454c8e910f511e9e23c85d515ba) (ReplayFast.packedGroup 6 0x397457a8ac915fa39ec72a4ac982122ba41868e5d1e01221e21d854308d90c36186888710ce2be2443caf1061a267c7bf4713910e23c2186c10915d2022c1868469106a1c4c24a80050e362b2472b88249593150c718456585fa2092186c30d15fa01f45728af10a56022c0848ae915b216f4564856510523c02564c44b00fa2b94036806b00de32ac57c899f15da21bc5644cab80fa2b94036806b00de2194564cac915c11596045849508da10e421d807d15ca2b642de830d15fa2bc4295844b000a01b4035806f15922b8441283a70ac92b26337862f21921af22b4cec526290c36389830d15da21a4045849502122ba4002806f0fa239443b1876508da136c41a85450ad240c2186caf10e26267c57c830d15ea1d0c66487750eee01f457285c900aa14ac6ff899f15f201f45728ad114f201fc51b8ac914222854442890f19562b14167922506ce10543da87b303423932655cddf041e32aa186c86102122ba418688c519ed3326578899f15f23324578899f15f237fc2a18caa8e2701f4572805515a22bc4295808b0896001402b8d6f0f521c4c57a85c90e8637ac6ff8ac91e1a284471289970f5e3fc42514deb95ea1dbc664c08b092a11b421b874300fa2b942958df1142222143f88a0d8f5e4102389cd6f00ae1ea4045849502122ba4036806f141a23143ef8deb1ade015c3d48a0d118a1c4c2a18eb48e27015c6b787a9141a231457e888302122ba404584690e2600144128ca31d05283618680571ade1ea40848ae901161c4c5788005141a218442b85a71c9211a42b38cc910493926045806f1ade3e340848ae90e2601f4572844b092a0014036806b15b211b421d8825074e0e7431488bf15c219a43178e3ba1923bc2506cd6f011612540848ae900da01bc3ef8a0d1bd711b421b90b8941b0424574808b0e26392202ac08b092a04245748057141a20a46f58e3b08da01543ce8d6f0f522374724cce11d690156506808f011a0154473880e80ab2bc402a8aed24f2267e3b980bc8ad3076c2b440558116125471d846d02122ba45068829000a1c6c02a85491cae3df202ac10915d20c3402a899f03f639242ea8f991fc60e3c0694e5783a215a271dca0d0116001421c8e3b1cae397c47388dd103a2bc457c80bd0ee63d245764e3b811610dc6f5810915d201b4037879d1ade38ea72fc07d15ca0424574808b08d22b642de843b1bd62bf4506882908960014036806b00de395c47388dd15e22be429580bd0c7e1dcc576882510de2b848648e349caf004c0848ae9141a20a4002805710b21c6c1c18d03040539464388c029c771f7c85c4ded811e02344074deb82122ba4506882901160014047808d11a238ec21d84391bda015c40e83a51bd61e746b792bc9bd723440848ae910520c34002808f011a325c3b58af915da37ac05e4e3b941a042457488d1202e3d1c0368e5108f2022c24a846d02122ba4414800500de338471d4e51811612542368a0d11a204245748829000a023c04688570ace37b6412886110d22be45768ded0179392e2a188249c6b19bc31986bc941b283493c4e2580fa2b942e4876f0f3a2bc429587f11a2b32bc4264a0d95ea02f47ac8d1515e223545064d15817a1dbc04587731a2a2bb26fac3a520613456434800500de210441f8acd15ba0fcc3e888c30ec6300c87f40a18efe248a045c10915d2023c046808b105e20a457c8af5017a1dbc050874315e20c466fa8808814301f4572810915d2022c4148af5105e2be42e4806f00da01ac41b91551c3220d49488ad881170c4456e810915d2001402b87190ede1e746b78af10f5238d457a874301163db468a8ac514222214712408b86222b74002810915d21c643ce8af11c6a2bd43a1807d15ca14ac02b8d6f0f522bb43b7871f03c2222c045808900da01ac03791551be2282c5088d2b110a1fc43d787b10e5a1cbc57e848f039a21844cf820f21a620946a782450142026c566812b0b060d2c5608ef315b137c63a1807d15ca17245648df1109938d61888add00ae00140848ae90e321e746b787a90e3e38d47288ea51bbe392c566820f091e267c72b800510c20bfc4124e5180ae00140848ae90e321e746b787a90e3e01b403790d31dbe0734398872f0fbe218446288251c9f163442b4e3580ae00140848ae90e321e746b787a915e21dbc38f81e106222b7403e8ae51eda0f2c5628ad10e8e0b3c73789fd129e382c5608e218bc626ca705c03d06ca0902188c49502122ba403e800500ae161c71087190f3a35bc3d48e0b1c6a3a54462831110ae35dc2fd4e35892a161c002810915d2388438f8e0b1c9238d48694e4b82122ba4002806d00de1cc485c82450fbe23147ed4e49800a01bc00981cd1c77124c398431180ae00140848ae90e321e746b787a910c20c3438f8e310af6160c2f7882501360c446bf4e31800a01bc2a485470926267c0e687309c43042457488291c15193603e8ae500da01ac037866b15c221ac710864c9c4b01f4572852b112a3a8a6b7c10915d21dbc3cb8d6e9c470bdc9ac4e1f89be112270dc2ef01de0dc419e4c8b991608f2709c00f01a51e760848ae90ede1e746b7c0bd15f1345603e8ae50b922b24568884d107a210457e8acd26ae3b8c6ab4ac9909a0424574835d06ce34545644cf7905e2272655c10915d220bc0028841263e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b645aa43a39022204c62583118a261cb2047c005001600240068a1e811b211c41f8089011a023c1fe8005104e20b45a7882b174620a45eb881706760ce47e6822504462cd418887db0fa21f1c6118bdf17ca03ac3b8873b1bb62c62188c0051022204c46181950e5a144c61142339b3a0422047c83f108e02241fe808e82ff1f443b2408f907e211c044808d17d2023c4198b4d102e0ce403f91b902fd083e04f8fb0811f001440b88111f7e0fcc46589d906760ce445e819504461f6c611408d907e211c044808f17d20d0c04683fd02ff20fc4178833169a22345ea81ed102222f411a87c717ba2f8c81f8f8f23a90236002883f102601fc398872f18ba1014446808c82130014004800d001629da047c005107e211c0448813105220ac413837310a20df4429837f17ae2e8c5a78b35163201142d78dd9017225ac55c8cc31722157c22584c1011a10141958c5d0e5d02360028817102222fc45e8c5d0e5606541a0408996ce209c5b2407f843a2cca03ec37f06f62c9c41f8b3280df001469f406d8016308a035cd811099015e5f6805590862eca002c07d15ca04245748005105e20d457c8ad90c7e0e8c6b1400580ae01bc036806b062245543ae800506ba0d6c57a888b1581001602a8ad5000a2bd403f8efb15b901fe74a800515ea022457c88c500fa2b9402b810915d2022457c800515ea3974578806f00da01ac188915500aa2b546488ad90eba222c56080b900fe21641be8ac506160b3c695820e800b001438b8ad8800b022457c808f011a0014578879d101e231c6f9400580fa2b942df806f00da01ac188915500fe1d7402a8ad5000a0c0c6958a0b107e213456e874517fa2b1203fc1e102fe01fa107c9791ccd05fe037806d00d60c448aa810915d2015456a80050e3e11ac56c875d089601f4572896b198605fc57a888b1582170471b417f82122ba402a8ad5000a1c7c3ae8467194602240bf8af880ff1d740848ae900aa2b5400281e10e3e119c651846b15b21c6c6b78aed0f3a2bc4225876f01122be403f8af502ff20fc1078adc80ff01bc036806b0622455402b910100fa2b940f08a7900fe28dc4458e8715822b142e081a901724a2c1678d01126a25e44fd810b022246a40bf8233220e22543da8528863b24a44da40bd92ce0c32044c75d017a1dbc18e8ad901122b044458af515c249a4562488b80aa2b540848ae90f0f0dfc8ca408980ae01bc036806b0622455403e933115c9015e568808915ea01bc036806b0622455402b878715820d245668f4715fa0424574805515aa0d0c7f28f5a8f0f015c1a1810915d2015456a8089232a2bd202bc06f00da01ac188915502122ba402a8ad501122bd46488ad910522b4403e8ae5000a015c1c78ac10b8202e47218af9017a18fc3b7871b0e32078422590ef1de5015e445808915ea2b444cf927900de01b4035831122aa0424574805515aa3f9456e8c9115b220a40028057017a2b243b789b50e3625b40f082031de6003c3c38ac0933f2b440448af502122ba402a8ad51fca20a48fe8c9d15e223748ca8af9133e0bdc6868aed1d7a3df2445c10915d2015456a808915ea2b441c68fe515ba222c74a4a998c7e43b2445c08915ea31f45684717911637fa044cad101122b144208dfb15990226037806d00d60c448aa8ad100fa2b94047808d06c2390c57c80bd0ede0c7456c85bf15c2022470c8745107a2bc457e88d5101d022603e8ae5017a1dbc18e8ad90c7e08a40848ae9141632d4044831f9ece1c72044c0bd0ede0c7456c88110622015456a810915d20014047808903c21c5c54284c5063e1d9467b8ac115323a4456e4cf79a5601bc036806b06223bcc8aa4ae1817a1dbc188822902122ba400280570e36080c0e6883f15c22b7218ec05515aa0424574800523590c46188831d15ea33dc56283b506ce2b4267bc31106860424574808d011207fc12d431d82122ba402a8ad506220d0c18e8ac5106e461456083651cc50c461888e629117161c445805515aa04248ce8ae895c3015456a800519011d765668055268a2b522d9c63f1f590c461888acd0b661d72564c0bd0ede015456a810915d2001438c8ac908d62b622d9c311159a398402a8f2c8623042457483110b4e16cc57a83731fc516ce03e8ae50b9a16cc560431182122ba441b805515aa00141888ae108d633dc57c8d89017933de57a810915d220dc02a8ad508d63cfc8cd8dfe95c30f0457c80bd0ede2b641888af502122ba441b805515aa00145708719244e112c5628cf71416213441e874515fa2bc43e391ba99ef01f45728cc98c7e380a570c3111af5083e02a8ad5000a20f457e886109122094740820e86230bbc0848ae9106e015456a807d15ca32441b98ad910b23f948ca8add158206a4326831113aa26bc5648e9715f12b260848ae900fa2b9400280bd0c7e1dbc6f78fac8c9b20dc00781fb14bd0c460848ae9106e01f4572800500da01ac03783110d8218fc3178af915c221947a8431182122ba441b807d15ca19d43268afc861b0d14181408ba02a11b202acac915f20c4457a830d0f3a37b44668afd02122ba4002882900fa2b9402a8ad101161254036806b00de210c4228add159a3c5c44385cb03520bdc412887315c219bc655c6331e450c46186879d011e02341884ac9861a1e740848ae9105e) (ReplayFast.packedGroup 6 0x2cf47818b45105a2d4484d882d0e4a2d2c4728829168e20ac59f845b1d563a544138b4f102a204c6c585db22aa167c0c380ed0dc62c0431685c51d8a226a781c82d10522d1c4158b3f167a116c4138b4f0ef218fc43b85bd1d893aae416872516961f2c7554f018bb61672755c82d1dc62d4274ac005105a1c945a5874d104e20a44098e950e5e1cb47618eab00ee372415982ad1e022394403923922a53c06289882d102e204435686ab091e35744e44eab905a204c74a872d1d3a209c5a78829168e1de44158b3f13be2d1443b8a21144a26bc483891f1a8a3e6c59e49df905a3aac4ef8b410d224552771c82d1026211459c8edf844a1cba74ac82d0e4a2d2c3d785171d2a1f2c8aa4d399d3a19a440b88111a713a764168827169e20ac59f863f1dbd3a564168827169e20a45a3877910562cfc40b8811032e06444ef8b450c7e226c51189f31fba1d4a4efc82d1d561a545a047258e9a20b440987e10e4a277c28b8e950fbe01dc15d8ee30e622cf42448b411d561ab274ac72513be145c3d7882d104e2d3c4158b3f10522d1c40b881111723afc5a2863f11361f74511915513e606447ee8c5893bf20b44088e9513be37b44678e9d16813bee15e882d104e2d3c4158b3f102a204431686371d722d0c2888625031e45524efc7250f5e20a44168b47104e2d3c4158b3f1df62cf422d929d0e72277c6f189ed1d72131c6294efb905a2d4474a85f11d22426a74ac829105a2d1c4138b4f10562cfc40a8b4518462cf474a8b51108646045a04e95905a209c5a78b4510522d1c4158b3f0c7e226c5128907144226bc6118b3d1dda2d0448f91b11d293bb62ef8e9085d318fc44d8a2313e631644428a2113c61de438387f10fe6072c291829905d13afe4168ded1d562d02392c82d0e4a3afc5a847258e4a20b44098ee3167a351484d4ee3905220b45a38827169e20ac59f845b18461ce46f18edf968a18dc7558b430d122d0275fc72510223afc45e8ec3832e204c397872d0a2601ba75fc829105a2d1c4138b4f10562cfc40988cf168a1cb431f8c2311363af659e8a251a8a241c48f4725905a209c5a78829168e20ac59f881110261c945a888bb1186233c5a2872d18463a3459e4725905a209c5a7882b167e20a45a388130f621c9462984c71d72226c5118c2f253a2cf46a2882d21353ae64168827169e20ac59f8815102218b431b862116851c964168827169e20a43928b46984300140a78147029a205c40984d709b2455402f89c904da30847e7829120d51c964f987249d6f33cc7044c21800a13640a3814f00be30840394eab905a2044755884316a2233c34b8699117a0ffc8aa4eb5908a2ce2755c82d1d563ace4218b509d6340ec43c4eab8a2e1a643ee91549d530a541044ea5800a14e42f892e5071e0e3402293369d4717c425d4e9f8cd220b4413882b1052205440886b10cea19ac5a88b431cc63a56415882d167e16a44138b4f0c7e20a45a388131d2e2d2c74a8e9f109e12ec59e845b1a1633545a44e9f90223a7618888be9d2f20b440888cd189622fc3e787cd0802455248fc82d10522d1c4158b3f104e2d3c31f8b4119863eb422d8b3d0b52157448f84771d3a1b042c58e97020a17dc5804e9d905a210c5a88669105a205c4088311108e22fc4618b3910a21cac19c4e9781561b042c5819b020a211c06d8b01155204ba74ac82d104e2d3c5a5882b167e18fc3588829168e1e0c40a88110a3639e45a18fef1e3e37a2748c489205d37a62d48de89d1b204c745c72f090e0ae4200806c8ccf01743334e87800a22fc6f588ba9d0b143421f84da9b3f1ce422d85bd1b3d3a0e0028009199539fe0f6830c9cfb400c5cc8637176d39ee1ff88c29cf33984734c5050a7d398e6eb8e618c5618840b286669cbf03b42cf4e5d8b82499272bc1690385395610c83389ca302e41ad929a9c9b001440b881304de299a724c16d07a9390e0ca8d889c63100c6ff4e258d4a38663eb88ba9bff1f6445e4dfb890a40ba6f9c005001600340048a169be311cc2604ded919e20446f690069bdf1dbc3b1903a9bdb001440a88110bb61a4c2cf88bb205e37ae0c98c4c9bbf233c45d4d89857601b26c0c0f70b3d35ee9988b0280db00140364d6f8ef21e0c5d687c1175d356600286a72106002c0048ed7006e00d41a04d3fa00621da69cc93d1a03182c09b83b28d770d7c35d4cf78ee2487a57ec36715f92bd640e8af495db1734576477d8efa48f2651c2fb1cf10586002816100bd32462e29182990b1ce49474c7d8f063f62611c7391e051aee3a086ba80470074011405b803a016a57ec5cd20c906ae04181aa95f346ec88e4ab5887a2ad257ac821206d2bc62a3908695db0da469c46738b6219ca574c35925152b962de90ea88f716c423d44a58b621292537c81f14dd2b864168c8495bb1bcc74f4ad98f96413a56ac86f26552b464389302864f021c1934acd90524422564c6f720d12b1641c8e8a958321b47d149e18df6278253cc86f203928de3e89128933f20d46ac488d9052215a22fc43308bd222e37790b48e1f1c3c93f4853813e48223cec6f3240d1d76260850709890c4642383fd06221f6c3ee84011dad0c461fe88130622100438bc06f0e5d0c46415884716ae20a45af808d1022204c1d18b63062222ec4678b5d0e5a18fc2d484870a53)) (q (ReplayFast.packedGroup 6 0x151c518882321be0cf419c8da307d2033c5b7900306ce2c9a86fc215076a2c9c1b38b6ea1ab0d4485fc3b516dd42d61e18f26a10f22f445f82b70a2e0022841cbcb0c5e2efa002c00521a941ee002913ea0df001483d5067800a419a834c00523a500960028024800700140014ccb800a332a65dc0051975326e0028c9a98e700146394c63800a318a61ac005186930960028c249837001460d43cf800a0f3a60cc00518312af60028abc801700140054009800a0022006c0050019419600290828cbb001432e4a6b800a29aa7dac0051f69196e002865a94cf00145334a63800a298a7afc0051ebd2a060028a808f4300143d04dc1800a370252bc00514ad31760028c5c94a700145294045800a0112023c005008d31360028c4c949f0014527479b800a1e6a526c0051499415682a8bd7104e2f5282ac82f10522fa281bc3a3169a20dc5ea501d8f9240662438732a02b00140368009001a002c01c8732a0231f1c99c872d090e01ba32fc6cb0cbd017e002865300bd402e2a185d70b01400e41c88230a8e152419081f300693fc614882089fbb0d6c9004fd7800a00348a54fb190de1d8a7cac0050d421a8c7ca4fa38cd222fa7c8cae9122d3e1645e8d8906813dfe002865d0f513dae00281ff106e47249134f5b8a7a1b9a7acc54f01f13d4600291f29c8f1af48cf8e469e8f18fc44d4f3f8dea1bdc4df4f39800a12fc25d85f700893cce002879b0ec93cb62ce85a50bc203e2793c00500bd1176002845c9e2f0014006914c9bd7001419e87311bd61cba786c77312123f543f84f05812e03e2781c8210e62410477dc2bb044d3bb6002865900bd0f4600283d09dc7001423587190e3e3d0c149805e9da70e349724ec581ea0d0275fc1f520d53af603b807b09263ae600880fa9d671f744614ddf87462d346ef88171022204c420883f107a2ce45a08b51043a0d0490780f722aa1f749974e9f8dc6200c3704e9d8ee62d2274bc2690ec9377e1d18b4d1bbe20f45a84e8d890a16726efc3fd07462d344208b3882fb183c304817d25b135d63e688ba996f11dc51b46dd800a1b724efc0f300e11c5e0c980a8874720b438b8b4b07462d243df88131aea2d046c58d4513be176c427915d105a209c5a7871716960e8c5a487bf1aea2d046ef89df0bb62d144158b3f0c7e20a45a388131a8a2cf422d876f1da5277e0028cb7105a35d45a0871716960e8c5a487bf102643cc24789df102e20542cf80f3032630645564cb7905a1c5c5a588131aea2d046c583a316921efc397806f196d377e416871716960e8c5a487bf1026351459e90f3091e362c39789df10562cfc40a85a70b8a167c58080e901da2ab411091549aeb20b41d18b4913be1c5c5a58d731d65093e002824f008934e61c890109843201448fc5050a751c960c6819307651c5e41687171682277c48f8e911a721c9459e491f905a209c5a78717168220ac59f85db0bbe2d1459e863f0e4b20a44168b470e7220ac59f845b104e378c5a74717905a209c5a789df07462d244158b3f102a2044610882d1d6620b438b8827169e20a45a3878310ee289448f8b4513be20443928dde923f241c2c3891f1d3d1c9641683a30fa22d2238bc82d104e2d3c4148b4713be20ac59f8811102635d438b88c316a234e43924dfd8b563b62072c0e500e134e64168827169e20444ef83a3169220ac59f8815184318b431b8eb91686308431247179aea277c41683a31692209c5a7882b167e205440888131a7218b431b8eb91686135c312818f0e2d34e64168827169e34e45a88d7510522d1c4158b3f10261c964218b411a8a2cf422d87249a7335d44168827169e20a45a389df07462d244158b3f102637f45a2872d0c7e3a3469c4e95880222fa6bac82d07462d2474b882d104e2d3c74a8b3b10522d1c1d18b490faa1ebc3c189df0fa645544228b391d3a0f5c77d8d75114d3a764168827169e20a45a38783102e3a7443b8a23110a3f2c58e837d1f993a764ef882d07462d244138b4f10562cfc40a88110c5a18dc75c8b430c4a13640c6814b1f8201c274ac82d07462d243ea8e9516a21f4c8aa8e9d1d7a0de475a4ebd905a3ad44168817067603dc84d4e9d905a3a545a883f11d693a5641683a316921f544ef88110fae23447e9915493bf20b41d18b4913be145c3ea91551d2a3a741bc8eaa9d2b20b41d18b4913be3a5474ecb39108a3a5e3e88b509d2b20b459d89df0a2e1ebc74e8827169e20a45a388171d2a2d2c3c18e97144622147e58b1d06fa3aac6c49155057a0ce2755c817032a065c19d4e9796963d345a34e9593be20b41d187bf1691393614182e69c7721145a84d39967a116c2de8e3a996f39348aa49df9d3a20b44138b4f10562cfc4148b471022204c76189df16a23afc45e8b45119a2d2c396878318463af443b49df9d863a74416882b167e20a45a388171026210c4228b411672351459e845b1dc61cb46a789df08ee166c58e8b4506761d042de8cb715511c9639c8de2874720b474b8e9d104e2d3c4148b470ef20e8c43f882d1d2e3a5428b872516961f3c8aa86a3168622e43d78827169e20a45a387791446286c4f98d3904ba1d4a1d1c82d1d2a3a5c3928b4b119a204445e81971d5620b474a872507462d2a755cac122a93a5e416872516963a5c74ac82d16a2426c74a8eed105a) (ReplayFast.packedGroup 6 0x17445d2420585de0814202834b01ee0d04353886d11864bd635380f7080a01dc7e0872b1c3616942a78070a17f1f1c90a434b907e0d2c41f92f5217d4c0e3e388d511814bd641f8205080a4b7459383711616212497a92150cd21a643518ab117522e9c97ec1a919554bd641f87af0f8e423c5d787451ee54aa69548a26a5bb0bbc1b78fcc840b0ff41025025891e1244004803895fb088c37b800b0fb640923ffc00d0012002c518420585de08141a087ff044a01b43ed869724291ffe177820506760dbc1a183411aae0dc441f92dd0cd22124112806d0fb61a94350851316162dbc5938ab117522e9c0d492fd117a2bf44638baf0e8a0b3c42687ff14292bf65d48b6f109223d45d9863315da2bf497a86eb17554bf640c872ca5bb0bbc10283411aae4b7297cc225184a169297ac7491b1608cc5c152dd90920f0443688bf118623d43e68d889fc321ac7f04d178b9a1d1468b90eea5b3096412b828b05d50f2e177836f1ca908161e580f524aa08147c192bd8e6a4a6e2cd9214a517059c945529182d205c4945c53d0dc14a2673e887a9f071bdc37a8034840b0f2c07a8337044a332c436920e81ab297c06a805d0409348e1b5803d109a348c0864c8b9252289a49dc36b007a322a1e5c83f24aa0f2c9488b8312762eac375872f044a08ca49dd29117060bbc39f8737164e2ebc1b7821d203a499474143cba51649541e58403066e3a0c2acc5130e650f2e1b8883f16160f2c5b78369251619a407d80a3013e025c008925501b60bbc49d836f065e2c9c2ac8bb325362ea4944886d117a34ec36788d30d962eac5d78de30f06112c43b857d1f054a263468ba70d2e18b431b8b95107215fc2f286cf09264a2445e529b8cd22bb431686330c7e2e9c5ca886b0d4218a441c858320623e322accb0b06d20bbc424883310c240c445e8d3b175a231c4648bab175e2ac45d48afd269a06a43168a0b142634946908e530216112c2ac8583172924ee33480a305de49947e68e830d2e1a845d48ba715da18cc3178bb3172a218469d8aa087974a2c1b8883f16160bbc42483f31c2e0db41e58b2724ca2ecc1b58e830d2e1a845588ba9174e18cc49d4cf5909a33d4802529185de1cf43a48bab164e1bac1b78f6a9f072e5451085c71f054a3e11284031d662064397528ba4aa4852944c8190e6949e62838492a4df0b9c7db45e98bd23bb42bf5269906e07ec1905265844a100c19c52558fb61f74741524982e2160a921c8f51175386e832854d0b49345e68b884c86e30dc4177883d107e49545da82111c3603bc112821d04460fec0378c1b184a492459b8bc319b62e9492189f90dea153488c85a10b4a2e4c2d385dd20c61d245e7844b00d718bc03552439c360dc4177821107f6089461283e9043a03bc2a780c5223216842d280a9009217740a29242a4ab0dc417783fd1c460cec07580e7044a088c036803524a712343ed9040a4930d0c5da8b3704220d9c91ec3e916fd488659b8b511eda2f6290fcb5d0ba23f0a90ac3fd2595482641a8ee2a40f075c0e882548f7b1ef496e51f786ee34328f9c3f71179475656088bd0f9a3a0a1e3c3c9078e3c9a8e9cf99239305b479351bfa37e18928e2cdd5237f051c79351b1881e34c66988302a33b239c66c518386fe0df4022515d8baa38ca8a9c8611192401a8a6c82b0bd6452e1be885c86a30d5c582835116050d5e1b4835716a544fe37492150dbd44a62f58faea19318bc22d90c91bd13d5e4138f56a23b07d438f50ffa1721cbc74281d50ed943be16791a8a17b1cbc85e8730a0071dbc2c44d6f84da002a68fd0cf16150f163ee88bc842b150c68f8543042a0ff47e142158a8635bc5d59003042a282c67985490a8e28c4411881b102a207c87783c502c62ecc1d98879039e1dbc38d50ef946243ae5358f2721bf07e487d50038a8608545058cf308ba2ecc96d881b0a8a15242a18547146208545058cf3175e437c22e8bb3103e400c8028baca00709c480143b787720edc79350e1878a32ea86fc5431a3d435626489229adf150c6b78d1ea0e70a543d6506f87861972801c76513c21f5c26d4d6f8a8635bc22e8bb29adf400c10a8a0b19e6150c2a48547146215146b78c13175d35be8378d6f10f141be5d3881b103e38245d6876518b61dbc26d850f1fde4b344698ba8a00708545058cf30a8615242a38a3104e22eb48018e091765400e2a1883d176a15242a38a3104e22eb40ea826504ba085450589ef1a4a208c40d88150cba41cc5d78c590f5e3f0c1fe906f20062c9a839c8c720cd41be1fe8e2311860d041bd9046a0071ebc72c88c7175e475c1e08b4091bf237c83742158a8608547e14da39c121de479b434b87822eca10ac5430a92151c518881f04463a043978fb5042a150c1a58d1f907a2ed21a5c5430a92151c51888231036205440f8fc104463a04397900309261f1c62e8baf031a1cdc1d98bab039e347a10ac2151092150c2a4854714621514411881b109a20f47e18bb507fa3f041118da320063a0c075834aa007206c40f87db1186144c39a4da387fa09ac8398eb286970ff45588d6b208e03ec46488d3118606345d98baf0f5e423c1d9877304ba3cdc43c42158a8608545ac834b21aa2d0210ac3430a8615242a38a311046368c5a0836106ba2c9c5b782152679368e1a185430a92))) (q (q (ReplayFast.packedGroup 6 0x1b1435e81a509d60c0c231c1e903da118a0d1d04300ce20f45a8883f176a455c1bb8b1b06c62f9c55d8afb14ea036c07b916113f210bc915820d044a08740368b37008a13c40d187451726173c6918f79007a24ec05a80ad1422078c0f488f711f6265c48a898d0a4e11f4255522b9f061cc28b0ce812087019c41e8b51107e2ed48ab837716360d8c5f384770922123c24489f91726088c37b85cf0e8621345058a1119e6265c8218dc506822cdc06d8595007a348c25480ab089616042be8835106218b45ec8f4d17d9410e1f883ef189a04221bbc0ef19b60ddc8215157907a2f9c5d2915705ee20f441f8bb522c203bc7c18b1b24562cdc91ec21d06ea0812915c7451a75458641e8947166e1d1469d91f7163534ee033883d16a20d8469d5157907a019c5a8883f176a03d417d8947166e0d843a29157163634ee2e38d3aa2af03d48fb51259c1e2132821c48f2236361c4fc4f3d891e1cd269dc84d141634ac8c84c1b85f608941f78ec4945f1ba4348853c928f0dd46d54531a2c20d021b8cc93063703d47c142059bd6385a0d1ced50ba614248214067907a20fc1b8820516362ed4033831b034614c40cb893187f24092298c59b198e2cdc1b58489172600f43a485cf091e35a42c88aad05de0d04669822500062dfc6128bcf035206447bc80a9145e284a0d1c83d040a20fc5da831b1ad2019c334837116360bbc180893125ba2cdc0d189f901ea3b142d08cd3041a089400185a716fe2f3c0d4853119262e944a3800903221a7c0548bc3015618bc6c8855c928f19a434d8517178646ec317906d15d9068e102883d1262019c1b88b1b10821bd460d81951a762e4c0d18e830393145c82041a3a5ba2cdc01e87490b9e036c1b58afb14ea0bbc14b822506721cd41b687af265e4cf45bf8be717c20b3c7bc8a11142622144a88d2122e21fcc0e4810f0eee251c0d189149cd727bc72991f90896131c2244d3b80ce081460d81950dea34ec00682250e6134ee41e86f5107e2ed428b8d44983720f410286f5107e2ed418d8d6912624b7459b80670cd20dc458d82ef06020d042d08cd3041a08942d38b7f00062f3c0d490410a2e003434f8bc30a62324c5d2862f15da1b0483689d308ce257422484c70c1114c658d8bcf0352169c1b58b930e9200f47bc893b14262854690890f0222043c72280930a6124c641e8371040a2c6c41f8bb500ce065c498806f0d222f3c19b822518362f0c10e832b06360ebc33490410e5a27e43758aa120da2e943178aed247924c641e820500ce0c6c1d787328a632e4c58d8f791426241c69085a715f629d44248bcf0c0206a45768557022245940ae8e6a875f065c28b82bd0697002400689f88637019c41e8205107e2ed411186f70636331c96e859b06d21cd218dc83d040a1bdc1118067107e2ed41b88b1b05de2cdc1a583af1726173c01e8e8108ee12442c8859b0b2e0d0419e819700160ad40ef81e103f60c6c18c8bd90a62279c4cc84a90896116c91545318e1231c4225922a875f20f4102883f176a122474043698a2e065c15e800a86971d2474084891725019e9a1834b00ce088c1fd86f7059331343974067907a0dc41028b1b069620fc5da934309223cf45bf836909122e4c2e7848f08ee0f5c57d8a7505de210442489f9012203d42a78cc70b3e2cdc3a4803d109a28445098a15132e348448784a9095613948ab8ba50c02116c3588bd91a76038c0338d2301560ebc05440e383464492033c40f059e0b2448a8053126226a407180670a61455e2e89157179d4d0e1a5883d040a20fc5da932b1d0227e437a854d0b4a0cdc39853378896394a995c0f50a9e169279ec3f100de0bbc1b683ef1d060cf26f7c00b204932367c18734869720f4102883f176a0dc458d82ef25ba2cdc1b5834b191a4cac06d80f701ea3e0c99b8d3b104a167483688391066169c5d28bed1e7a083411282231d0627e421785a7040a20f45ec837116360dac55d8afb107e2ed44268a0b19e64d0c5c985d9179e3d1c31f8be110ee2b743e984d51bdd4d0e1b5884d14163494691893b209602dc05780229e7b2fb496e906d17b22cdc17783390e6a0db43d7932f267a2dfc5f3903b1e7a213299bc0f50a9a3a044fc532b9f8216946b4c54f0a9a27e2646d2dd166e0dac1778477091e12245c985cf0e9200f46b483411f821ca44fc854f158a34ec5d28c8d17b135a696e8b3709122e4c01e87490b9e11dc1b582ef01ea16647c18d3b104a2f6441c8ba5191b116c6468f78869720f41b8820516364b7459b836b107e2ed417788191022206c1a5932b266e124424784890e562e4c1a08ec506721d2401e8f79265e3a0c4fc836d14222f9c8358b7f12a207846b453378b4a167407a85a7266e0cbc398533d8faa1f4c741533796364b7459b836b265e2f9c3a2884d141634941778339041a362411180750fa614445f084490896394c5ec846711162e4c94681e112754cbe3e487cb1d054cae41e820506e220fc5da88190e5e2c6c1a58819044a3094396434b90364b7459b82ef01ee334c1a08d110b4a083423b84890e560d2c5c95327901a201414782e6a63725444cb823f09560b0428d880c869700f43a485a716fe20441b5884912763de40f08a1112a2265c11f84ab09520b04167851b08962f9c4068dad10122f64441845b11de) (ReplayFast.packedGroup 6 0x3bae69d883f17060bdc2e1821d0452068c70783410672495403e8b0b01f602e40088eeb1e832ebc3a191249dd74ce439988190926387e28988c29c1f0ff40d14def880a3786075833e9ad302e493a4d3b83462fec10e82f903922bf420186f70fba1cd494d834097f72fec17d8cdb982a32362478038987703dc92a4bfb843a155c0d1884903922384201902515ca27d43984ae5a6561a9400449f58dea207c10e81c911c2100c8128f83155a0cf42d2837b0d261802498c3fd11c307241a08ec524aa3e0c79e8034860f171c2e18b068393101433041a3907a20fc5da81a3104635a411181c90682149c41e883f176a068c6b48223103e1cc20e4c83d107e2ed40d18d690446207c2cc8730834720f441f8bb5060e238407b80f5034608941118c2500da27e40e4859c8347238441e883f176a03d47c181a319022e4a1d7c2f70671068e470883d107e2ed407a8f8301de2c6c07b830700ce2d440d18b7f06ba21242e783af126212442478e83223627e419c839b15b22f9c3a1884d14163494397933d20d63afc5f081e11e822f62498c83d107e2ed447080f524550ebe07a8f8301ee24c42ce83af0e6924c6248848f127627e2470c83f107a2ed4183859f0b42123c88d88e10682065c248893112770fe400548e1907a20fc5da83070b4212245c9848f2236167c0338b5103462dfc1ae8225043a088c6128003166e27e40c88bcf0e9202a42e4884d0156383a183c067107a068c41f8bb510920c1c2478595223624ec4708225044630944fc852706760e6c0a48eea91c3123c88d859511c124ee41e883f176a0c1c247911b0b2a0874470c3410a4f12447da83f907f64052183c067107a2d440d18b7f107e2ed418380db01de03d42c98b1b1f06149c5fd8b368a4f169c1ae883f107a2ed42938b930e9200f44268d23142602e46908ba5021e17440d48bce8a4f169c1ae883d107e2ed476a85d9174a2f3c05c93311ca22fb449a8cb51a56157c6ec8ef308962f640f0926c860f169c033883d16a2068c5bf835d107e2ed42d2830717b2149c5c985e119262c6c5d288e1166e41b46ec8c3b1099149e41e85a7060e2f642938b37107e2ed447085a4875f0da41d748e1843a3a043998c15075e0d02293c067107a2d440d18b7f06ba1cf44268a0b1a4a20fc5da8849045207b449d8c71041a2e9417b8cdb07360cf2183c83f107a2ed42d286690b4e019c5a881a316fe0d7455d8afb14ea1bf43758575166e0c1c88c8cdb0bba2e4c5d28bcf0e9221345058a11142632d4695895d110a241c574910115ca245448e89f50a4e2f9c6c5872d11c2306e6c4873091c329d457d8915127e19a40b9869f178618bc895813d0c15149e5728749059e14ac78c8e6f244a1b1431f878f0f661ed40d08920860f20f42ba8b370dd620fc5da85a50b4e019c5a881a316fe0d744248b1b060e2f9c1cd8745109a282c5088cb51a5625442938b93192635145d287310a2e02e42af8ef31b12112c0f08eab0e3d15d63758bfa8a4f2c6c5bf8b3707360b3c01e823f041a0cf439a833f05f20eba183c6eb1b161cc4740872d044a08740018d89075e0e6c6518eab13f2434c23384690c01068e033883d107e2ed442481a3060e149c1068225043a088c17b88e11b1615d40368fa901ee0fc458d85a10b4a0cec2d380030322306c8698c8d0c0211a42b980a913f13236649846713f226364c680a89837019c41e8b51166e0d8441f8bb517b241b449d884d1726282c6498d2b1bb22e9249dc067107a2d440f68361107e2ed4426893b14162c6c69280ef19b631c45d2457591c20bdc033883d16a2149c10e8b370446089410681a3060e20fc5da88491b1643cc0368fa901ee0fc458d85a10b4a0cec2d3800303221a7c2ba80a913f2306c5ec906d03da34ec49d8ba519262e4a60dc8350c02119c70f45758aea26360b68de091c3019c41e8b510a4e087459b8361044608340d18307107e2ed437986f50dd61c9c5f089f917b241b407a81ed0b42169c4268a0b142234944a887070ad608e43b78bed05822384403452783460c1c293894790421cc2293c307107a20fc5da8527128e26341a583ef0f96306c6468340931b0c1c3e48732928f1bdc39a87c90f96002a293c0f707e20d02183c83d107e2ed4248848f2236118c70b8b37060e0d0476280f7199637244fc446389220fc41f78dee860f20f441f8bb509122e4c3a4806716a20d84247911b08ee2aec57d8a75041a08941118c250e521cac4fc8fa901222c6c2e78f79007a24ec5058a11263607840f181e903da33cc4cb88e111d62f6425484ab17da2f3c22584e51f721c7c48a883511ee11345d241a380ce20f45a8883f176a2f9c8ab81a3001e03d417d8c1b1926251c5c98b370e860d841838477204a3ea41f88b1b0682173c7bc803d041a1ca4508893b132e07b42548bd9089646aa183c067107a2d4459b836117ce20fc5da80f519262e4c3a182fb001e155c57d8a752656336c2d086691636169c2e88f79007a2f3c5058a11142614ac6958997120e12b436286bd0896069431684eb08c624ec183820d01563b142c183af06ef204c39741a385ee019c41e8b51107e2ed48ab837716360d8c2ab8be715f629d482181a3192616842d289471726169c2e88669166e1d0c7bc803d179e282c5088a130a5634ac4cb890721fa)) (q (ReplayFast.packedGroup 6 0xd8489a884d141634944f28bab0dd63b7c245883f00ce2d0403e8b27175e1d141b081a30cd245845d99135109a282c69289e517561bac27c89fd13aa041c5d489d9112208545ca83cd170608cc351855500d52246245883f00ce2d0403e8b27175e1d141b081a320a619a48b08bb3226a21345058d2513ca2eac27c89fd13aa041c5d489d911222e5466d8b83079b14ac77888950c5e2dbc46583cc99b71bac417882505f63a6a448c83f00fa122c593806716820d840d19053175e1d148b08bb3226a21345058d2513b222443838bab0dd60bdc520489190622c9c5a081e103da2eac3758a4105f60be427a846920c61c8466d88911179458627c9234a26b20fc033848b168201f459385a7020e21245f785b7042a3b8c5d581ed06c22ebc3a28f8f0e0d13e6083883f00fa122c5938baf0e8a019c5a083611092278c68d884d0b4e16dc5f782151dc627945d5410793b220fc03e848b164e2ebc3a281a320a6019c5a0836115362b6c358908f242a1a5c3ff8297044a100c45e88c911ae2ecc5b782cf220e21e498e92751442288c5138d1b110a243c4268895081e105427c8159020e05dc8b351078ee644d45d6508f880a1a6446149d9907e01f42458b27175e1d1482981a30f5e1f6c3ee908f0ffe10148b088bf13b2232446b8bb31ee62dba4ecc48b107e2ebc8b081a30fba1f6c3ff8173211e1ebc03e8b270e8a019c5a0836115362b6c52a8ba9235627645d98773220e21346de82f71f513b8e41a86eb1dc5441e5058a1119e622147dc91b3220d46ae82981a3107e122c3ee87db0ffe10145d79161117e423c3d7807d164e1d140338b4106c221245b788f5195e45945d5806b05f2088c7e0833901d60e6a035c82f0dd6414c245807d00ce20fc03590d3174e119c8ba8070a2cb475c3b8921c80d71bac0355161834620fc24587dd0fb61ffc20287d120a606547e09156995f2ea43a28b830b6e14ac4268caf2449455e0c882f7224b0ecc1438272a0db1d4c12e82f7076501ae41f848b175201f4593806716820d84424882f21a6112c2358b9517de01aa829c86d0345122e0d1884110da122a823cb35128f2c645f290531799122e24586a70d4a251c45988af203235644108108a0331a9c3528f07044a406441082f9191a1cd280cc225068223842cd8ac89e0f0bec00482251d89251e717848b0d4a1a9c3ee88b918ba36244a38d5889173c1c2458e8e9e0f003c9958f07080610148124f07a6560bec461872b1d89122e24588c31d6630ec7e08c8d0b4a386c4118afd806e0d02245c403080a22c457e9025202a01d437a848b066e1cd2746c2f900e1383e3fe871a9bdf18bc8724ddf8e8a0d844268a0b142634ac4ae890715d2182c36086bd02aa05d48c4422f90c21f3c1174dc58ba63a326b5c1a91826226269dc2190681336e201840500192b962c08f4301a501f617b807c822f160c08b857a8f271b3c3c949f589063052498c37b1bdd1e4e365857a873f1a5c955407d93ea068c1cf8931107e08741528b6f04522e5403e881310321bcc5d68ae50dea28c43758bab07fa068c7a0835d107e0854424834101ce025c92a8b0b118622f43348793176623244638ab117522ebc39b8cbf15da282c3168d25266e160a3c9c35d107e2b6c52a8e090ef228845128a2724ea278c4b38d1b120e243c05a830303de307c4258737175e234c5d481a922ca1e4a60fc83f042a213438285a71e0d01f60d1839f13ea24c441f8b95042a29045d9821d26722ebc572822906ba383c7e6807d16161cc46a7908f18ba40147a080711442120c68d8b830e863de2572c1a3043a38540d183fd1d02003c0d1839f126208a47e6807d01f601e4823883f1c2e2e5410a86f71482087499c8baf002621242498d4f0f5e423c57288f510da3a1a520c86114812b96007883f042a068c2f2920917561cdc5728bb310c223246b54ae58ee2304c6d18a2104ba307c90b4931843a2b940e489310dee2bf420187dd257a3f025fdceed0afe4a2c0694931843a24c4572c2fb05f2336a4fac21d0346019c41f8b4113ea208417d82f91392123c39a87dd1876386a4fac067034620fc5a0839f167e08546ef821d07ce072437b86f511c22724201902515c90e7e0d18067107e21242ab8d3b16820e7c10e8dc517f61bdc4fa88e097f7068c41f80671a762d046e2821d03920e7c5fd8afd0fba353a6e2c0671a7620fc5a082fb05f227242478c149a77068c69d8343043a388a572d32b0d4e2b92245c00d0916386a69dc1a3107e087469d839f1dd641b43ee87ff080a37141a08fc105f630542418a309b8b068c41f8d3b073e0874775906d0fba1ffc20287c7175e423c06d819501d603c45858f8301721cc42418a3105f237145b79043176640644308e86a03302e42e3883f11922ea47289019126a2eac65a81f5105e447c2af506d8346087469d8eeb107e0e7c11487330e5e120c40c88210dee1bcc3758a31175a2eac7a087ff080649946e28341117a01f45b780db161602e480c8ba911a623245d78bb320871dcc93a50198b8e39449988d211766284c4638cbf175d3d0620280f106813bae3ed9018873f08742448c811d023054399881f11c230ec1cf49f5880a100c57e902515ca20844fa4d3b843a068c41f8d3b1706170c17b8eeb080a0d0407580f116163e0c05c93391e81) (q (ReplayFast.packedGroup 6 0x1f433486930d4e1a9434e826d16ba01bc5ad821b056608bc58f8b67091635144258b5506523fba245c63300ce21045af86f311222d8483a889b12ca286c59c893d091501f6089883d1082019c5b487c70f1e01f440c86f7118627de15c822680fb1e3c4208067107a2da408987c700fa089c15c92ca86531724194407d9082019c7e1883d16d21f1c6a28b5500fa1e3c58f8f7716ce1d2408981a300d62d7c11081d703aa002c425849112ca2ce44ec8a2110ee21b445d88d316ba18fc5ab88391c9527660338fc31082278c68d8e11109a2d5c2d38e3290971dbc7e890748f1f2104033883d16d23f0c3e38c370226019c10b821b108220f45b48f7716ce1d240d1806b1f8601b48128d8b21e6207c83a859d0b4e30f23a4c1130346019c420806b16be3f0c41e8b690f8e212c39f873d163e2d5410d84891a8a41fc879881f11222d745b083cd16ae09b47bb85a516ce036c07480f31e8e2c0c0368a21035214d449b810f0a3200ec276cdd7097d09b6353826c879b3b5464986a70d4a3a0a089c84100ce20f45b483cd10321f1c0898b67118e22f44488fc31eee1a9435383ff0011044e03383cd0de6204c42081131672068c0358b5f1f8620f45b487c720ea21e493a8a210156278c68d873309122d5439e8e11183e2d5a1e6c84100ce20f499c8b68822720f4420806716d21f1c7e183cd0e9218b42768b5d0d26234c7bb88bb11822d9c408886b16b618dc5ab921f07a648fc371819302263c123a4c0671f860f3441e884116d21f1c0d1806b0e922d7434988d310da22ea3a4c0671082224439a8b5f0e921e3c5ad48918dee1bd450c478f80ce21045af883d16d23f0c41f8489191a2d5437b82f30e7a17244268a0b196a33cc7328b57042a20e4520903116ce41d47f74749907a21040338b691f8621ac2a584f9091232345aa86f705e61cf42e48825109a20e45058b57196a3992276c7c709da2d6c435869d1eee2d9c31f8b57107213e464686f705e6392a27cc7351f06309a1e6c84100ce20f45b487c7079a1cca276c63309c30f445b3448b85ea019c7e1854f10822bb43058b03026e031407480a8879b0bd40338fc30a9e068c420806b16be20f45b4848916aa1cf41e686690d261a742cd859116ba2d6c2e4884d141625742458aed0c162c0c09b80c50151122e316862f16ae20e463543cd80ce21040358b5f0e7a068c41e8b691eee2d9c1e68b030b9e3de45058d25196a33cc2458b5708b638442ad9075135a18fc4698b5c89170bd40338fc30a9e21045af883d16d220e4065903116c241d4739889a879b1cf40338fc30a9e2104074859f0b4e175c2ee884d16ae2d74505845b1991068e204883d1082019c5b487c71f860d0c1ae83511672068c39787331032207c41086f7191a031407480a902c60f341d088c2879b1a4c3538591038604ba0d1c06710820d9c58f835d167210241a8883d16d23f0c10d82170346207c41086f50e52286406280e9015216940c8826d8d4a01b20d1c06710820d9c58f821704363f0c41e8b690f8e056e3968c37204901ae42080671f8620f45b487c70dd61cbc396848f00d60d0c1ae836716722c7c7b5821705ea2862035c0671f861bac6c5883d10822da43e3872f23762d54035815b0d261a9c34e8b5d021201bc5ad85c9045e21346788b6682b7019c7e186eb1b1620f44208b690f8e1cbc03e806f259501f64208067107a2da43e38c371f8501ae0338fc3107a21045b487c70dd6362c8dd8b550e922c7c56c8c371dad019e41f8067034601f42458b4114aa2b6c593836120a601ac3f087c702b619a45248b6f04da0ff445e88c711a62ecc5d483cd17561cbc39682250a261ffc3518ba70c6621ec5108a1b144a259c68d893d120e2ba4182860909da213435e874909c213cc72344ed9092169c2db8bef042a48221e6c83f00ce122c5a081a320a601ac3e38a4916de01f459383fd117a231c5d988d306c2212439f81ed152a25944b48d2b12ce1de46178a0b14422eb4384884d10f6112c2d385b71b7a2fbc3168add042a031c2be426d907e019c2458b4100fa2c9c3758bab03da1cfc3798bad02b6068c03587c720a60d8413689651766231c717426d8ede1de45d988c7117a0f5c201840523621ffc16085091015056e0d190bf00d7068c4ec806b2429041e375823280d7041c4ec848b107e2ebc829807d0346019c42483cd0ede01ac5d587830ee22ecc5d686f30eca1d8c287815b0d521ffc26c822508063efc136807305f60d0419c82a981ce0e6a0adc48b107e0f345d7806b17561dc45d686f313b2414c3b787630f062ecc0338b4100fa2c9c0f6874506c2068c2028195117a3f044658b6f059e056c11c820d0e6a0d0421f82fb14ed056e245883f00d62eac0338b4100fa2c9c0f6836124be2532035c3cd0ede20fc245810713b22ebc0d1905310921bac0358bb30ee62eb43b1850f220e08940368405032a22f468788f480d71bac37e810713b220fc03e848b164e2ebc3a2882f02b61cbc112822300d608ca0adc875079a1dbc334883f0916041c5d4807d164e2ebc3a281a300ce2d041b08a9b15b629545c185b70a5621345058a13142a34ac483890f1e321b14316815b09da325c5b782cf195e2ba40d0840f122a014c15489f712421ecc3c743cd907e122c4ec807d164e2ebc3a280671682) (ReplayFast.packedGroup 6 0x245c5b38cd7181219b45ad41a38dd61f6c396418180ce21045a9818300d62d8c41e8b691f8620fc0c0835d06ce0d440d18b39163e06e431683e516ae308c3178b6716b62184419854b0d3a189431084e10b4a03b4741809f24aa134c27c8217143113862a58491091e3b5c8908891209a28621f2c2150bae49320dcc067108201ac5b187431bc613820c0c5c91082019c0358b630a561d0c5a98183107a3f0c41f884d141628445098cf3110a348448381b90896116c22c8b57042a060478c86c70cd206a458185d706d716742cf849101da3a0a0c0c52b16d20dac73782cd058e0604418887916cd06063168a8b1596291c2bd85830bae02ac58181a902161b140c08d051242241448a89cf0c6a1a1a1b5c76f0f061dc45b38b6110c220c437987d11bea1d920dcc84100ce01ac5b187430b922134508899714163494295883d16d2394c2518b6108ee1bcc66a41839082019c0358b63107a2da47e1883f10921f743a48fe116b6060c10d832916be1cdc0898b5503722d4c3c78b5d0a561724128866906d62d9c1f2884d1422284c4cb89070d7a1b14316862f03522d5c58182151062175c2bf857b018e112c4488d8309450f962e4852b16a60d741a881a3167220cc1f289d50d7a18b43178b57042a175c91d43e58e6e278c4ca8e53094632dc5b0436b9082019c7e1883d16d21f740c1821b02262d543c78b5d0b9201ac5b181b906522d7c39b87491fc22d6c41f8633183e378c0d1884c84a32304461886111e906e63a4883d1082019c5b487dd1f8606e41b58b5c8373019c0c1821b107a21045b487dd0372206439a847700d62d8c1948b5f1f8640245b3878305b6044c5aa87370e923f845ad86331fde14ac2e48c1f093e288442681e1132a0d0c255803b04a106e6420806700d62d8c41e8b690fba060c10d832916be3f0c8048b670f06044c5aa87491fc22d6c461920b0cd22d743198fef1e3e3c620c1c83d1082019c5b487dd00d62d8c7e1878f16ba1dd45a9900916ce060c3c1877316be2d8437591bb10d230f45aa418380ce210441e8b691f861f743a48fe116b61e3c5ae877516a640245b3863300d62d8c0dc8b1f0e8a0a5c5458acb1fde288c50d8a25110a24f448381830c123c6442584c716aa2d8424488690de628dc159876c8307060c68283e49097019c420883d16d23f0c3ee87491fc22d6c3c78b5d0eea2d4c8048b670c6606e414b8a8b1596182430584cb02f60f96034897507c91dd642080670e9220f45b487dd1cb22104033806b16c62c7c167836708121e3c5ae8745107a2da47e187dd0e923f845ad884911ea218446186690eea2d8437980590ede22244478a5516aa122451b82b322261db421c84c723362d5c2df862f109a182449e8a088eeb20f4420806716d21f743a48861118619a40358b63163e0b3c1b3878f16ba1d147e18fe116b60a5c5458acb148e212c5af91bb16aa14ac2e48a55109a1dd43bb8a111426221448392251e321b143d986352561212e41e884100ce01ac5b18b1f059e0d9c3c78b5d03721d1414b8a8b15961dc4425897b13fa225452481a108292926291897290972104033806b16c61dc43a28fc313c6346c38291d7109a4d342258b390b7e2c0c5248b568f1f21040338749107a2da43ee884b1f8506e63a4883d1082019c5b487dd1f861e3c5a981b906d71a4c46b88c083732104033806b16c63f0c41e8b690f1e2d4c8048b67163e1d143ee87491fc22d6c14b8a8b107e2d743198add0dd646ec5aa80490a56172460f884d06860dac83b908b03722d5c61e886916c21dcc4848a21144628944d78885120e4c2c3f88f190d8e1ecc0bc8c6182b206aa61ec067108220f45b48fc30fba1d247f08b5b0c6601ac5b188c30cd23c644e98cf312ba242443b8609256e2d820dcc215106a175c06781350afe06e43314c1f80ce210441e8b691f861f743a48fe116b618cc0358b631416284c679890712123c645b0866915db21a44614add9082019c7e1883d16d240245b3806b16c62c7c3a28b5f0f063fbc51089e313ca0ed459c4a499072307a3c7c84100ce01ac5b18b1f107a2da47e187dd0e923f845ad82971516291c41f8add0f1e2d7c52488611192230c5ae866915da30f45ab85bf0c5e377c1e08b38987b1d141b382cf14aa2d542448ac91a2e2c0c2f0807b042a20c403e889114321cd423282b31e86112479984de983f033c8054aed96be2d8c3b7877100b22d82524ca4915bb21040338749107a2da43ee8e588f1f21040338fc3107a2da43ee91bb16aa01ac5b182cf06ce1d143a4878f149223245ae8a558b9234547374a499082019c03584090e9220f45b487dd1f86212447a884b8d264b2a3c7c40916c621243c788f516ce1a4c3b988c310d22d823c7c3670e8a23245ae852b0b9221345088a15110a243c7a792248e9320f4420806707fe2da2245c0e90b49068e5a9835d06a2068c59c43298dd61cba0d1c44b08b62d5c10a80cf0bae20e42c0411389121cca03ec73706ce0b3c68b8b0301d244545aa85c918c239ba035c83d1082019c5b48fc30f8e01ac5a988d500fa20646a488bd23e60fd476b407d9082019c7e1883d16d201ac5a9807d260636841fb8d8b1dad01f642080671f8620f45b4806b16a6235435386a515823b5a035c83d1082019c5b487c71f8601ac0d181130e92))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c61385a516b62054411854f0c6e21dc51089e31a363a24383884d017207841a18a5f16710ba62ee85e116ba308c5aa42a79f86163c0358b63107a2da40dc900916ce06045af87830e6e169c5458acb1606214c0f98ed910ee2d5451085d913c6346c7448b5d0e0e213405580b903c20d0c59c817f16c20a9c39687af24aa05cc17442a79026208419041f38c5a18dc9678b5a8303169c0358b631f8620f45b481b920122d9c2ab884903e6163c1ae8853061e06041fb8399073e2c7c83b8745109a282c67989ef07ca46ec15388c087cb1ebc3e88b610ee624243a8862d0c6e131c3118b5a873f1bac6004399907a2da47e1900916ce0d7418783f70b1e1bac2d3806b16c6155c424803521721ebc3e88b610ee60e641cf920b16ba180431f84671212112451184c713e61d421cfcb6116ce2d8c408886b16b618dc685844b0e3e1c640fe87a8873301ac5b18fc3107a2da48048b6721721f445b085a7163e41dc3a28cf4861f1bac187435d8dd620f45b48fc301da0c3e92a872c83e701ac5b18fc3107a2da40dc900916ce060c4248c270b4a2d6c40d863703e617742f08b5d16aa1d0c295830f1dae0fdc46187af0fa23c345b0430f9f86169441e8b69103606e4804806b10921f6c77341f3a0122d9c6138b5b0c6e16942a78e1b1432206c40a855703e60fdc76b87db1a9246ec153c8d70c0107ce37585a720122d9c46187d116c2342c398844b061d06e62ab883d16d201ac5b18fc30306212403e81b916ba0a9c2ec85dd16aa2c0c1a8874303e63de45af8a0b1a560d742d28e1b102a208c50c81a3163e0e64326919116710d760358b6300fa2d747e185d916aa1d0c2ee835116063de45058cf3107a2da42c780f910a6064c8a98b67262a2d6c4358ecf117d0a9e0dc8891107a2da47e181830b3a40bc2d188230a9a152c01a8b5b054e0d745af839f01da4954119439f80fa2d740358b63107a2da47e18b0306a203e42e38cbf0326282c8a98cf31cea2d9a1aec1b9112201f45ae806b16c620f45b48fc323761cc40bf9255039a2d840c980ed0e3e454c581844b16ce171c193c6371a150a9e0dc803501b601ac5b185571f8621245aa87430b8607cc5af81a3163e0a9c0768b030732348c32680b916710a9e0358b6316aa1d0c5a985c3163e0d9c4268a0b19e601f45ae81b9107a2da40c18ccb24aa0e7c98a8b6683e72104033807d04a22d5c2e1806b16c61d0c0dc8fc3107a2da45ae869316a6116c0f289e7185e330c508855f109a02ac1a1835d06ce0d4459c8b1f0bba40bc2ce88230a9a0c840f98a1884a3019c7e1883d10822da45ae8693243e38ca0f2c0671f8620f44208b690d2601ac5b1929d1c222d843c187d125562d9a0dcc0671f8620f44208b6900fa2d74349806b16c6153c0c085a50b3a495407485d9243e2c0c1a88b5516ae1d0c7bc8a0b1a4a1cb4085c84100ce01ac5b187430de61bac5b08e0d16bd01f6420806700d62d8c5a98183107a2da47e188490d62042c5aa848900fa1ccc8dd8d4504da2d7c40f889104a216941eb80e916060d440d48d19269901f60338fc31082042c5aa8489030620f45b487db1dae1a9c0c0889100ce3f0c420810b16aa12240c1883d16d21f6c76b86a703021ebc03e817f16c22d4c0358b631902085c50c854d1c3603b4581835103722d7c9a68a0b1a4a39aa0dcc83d1082019c5b481831f86122470d80db0a9a01ac5b181b902fe2d841e68b570b7e119c7b684491672131c728875113da24ca0dcc17f16c212243b787710ee62d7c5b386eb237620bc64087db1b121c64136821708ce28640c0c54f01e616920bfc6f30fa2351203ec84100ce3f0c41e8b690306042c5aa83cd16ae16fc244806b16c62d4c58f874506ce0b3c4268a11110a06045af807d044e075437b81b90ede1e0c3b88b6716c221840bf41b99082019c0358b63163e1d145a98fc3107a2da40c1810b16aa0f345ab85bf06ce21345088951059e1224442818116be01f4106823f007609b45058d250d62212444a87f30e0a146c3d7844b04a212f41eb85e11a2e2c0a03ec84100ce01ac5b187450b7e0d9c4268a13120e28444428a0b1a4a0b3c5458acb148e20f45b48fc3146e2d843b88e530ef61c1c44a87f308aa07943d787b50e6a207c448809100fa008c47d83271b5d060624486eb23761ebc3e887310fe62d84113876f0ee607345b3882f0e35042e358884100ce01ac5b18b5315162b2c523883d16d23f0c42484950e8614ac2e4818116be1bac08588150a86153c2a5854d16ae28645ad81c70c5e068c58f836707ca21343b78a0b1422284c50a8cb5110a2544483890f0ab6157491286c71e32112c0ac87af034219a4281872104a207840fd83d7054e2ce48de917683471bac0fa8c5e8217019c420818116be17240358b630e8612543588b53030620f45b48fc31092042c248848f1dae1a9c0dc8b6711ea26b45b087731c0221341ae835116720dac41b81a287cb1d0c1b382cf14a906e624786eb10c220bc8a3882483471bac5a9835d06ce0d4459c8b1f0bae07fc62f415d910a265c3f88f110945042e2e48b630a561d0c3588b5315162b2c523884903463b5c0b986a70b4a036c076818d03262c0c1a88251035221343d787d11422284c5b088851a42241c8b887f90fe2042c36386c5059a0b1c3b9815d0c5a) (ReplayFast.packedGroup 6 0x22ea73acbb31ce7211c5b34e6b873a0f9a3a4c69d0e91394e0c98e829c5f11748134e1196c21dcc5b14e0d8786295a700c76b050e3c9a6facbcf174a2d445bf8e5d1635377e3278f269ba72d2c4848b4886df0dbc65745ad8b8e16b45854dbd96662f8c7b98b7a86db0bbc1b64d9780ce3e526c1c039146d349e518884313f1348e4228b6298d7152c6354d1b831e01c42a98624996f21cc0c08cb70c413466004850f1a2f21cc2a992969a2b21cc9874d118b4a16742f188529a1f019c67bc8f317d515062a0851899eb1f7c0844cf199ae2e92210d12716a1107e210841e99b710e42364cd7972616ac5da4cd5a08e2e42665cbe10ee62f9a1a5c067069533260798cbf90861ffa65bcf8d087201d2657c2ef0641325e69390fc86db0db454e4c9591ce3252635c69b001a00245564c3d8d9a1b3c4054c31886e124a60fcaad182d2fd6004801497e316f45d44aed8a963f1a56ec00900ce3f5a52ac54b1415292642387fe943328645b2834516f528665f88bf4942b1a843108a138aa2154c03a4a1197b22e945c98bed17ce308c5e74a0b80ce28265f5884317610d2e1a58be893db15442a9807293b3415c5f649cf96c6211c5d749ad8b22124a4bac2cf16e91e3e40c878e909740ec4258bd691e7019c447c84516c9222613581de909b0ffc200800a90972f7c3b88be4908333dc5bd4833857a0ad43b24627921e43ba311c6231036189a3c7c81d03bd1dd62028403001516de2db8b8f176216c45e54769a2f2457206bc1310266059c06b476787e6490a3a4c54b0b390d761ae8b9a8e47019c5f5439987322eaa2e4cbe7175e19d45e445c38dee209227ccbcf174a16a45da440b88162ed2270c2231f8d0d2e1a58be288172f3c2d98ba486972f745d0834b17950f965d8867517950e7e479889c873319d45e2435d8c7e2f121abd1d716490d461a88357161216d45cc43578b5216bc587435197522e542e08b0a869718fc685430f80ce2d944238bb085d3019c5a642a78572101a10ac18d013e04020f9c8191b2d07963b488190ecd06ce0f683590479060e4378551081506062a98c3082bb1a5434880f380160d2a03ec5451c5a01ae7c6862880cf019c420883d16d221b40358b6303e62d9c41e8b6903063f0c0ae8181054e01f41fb825116c21dcc0798b571daa2d5441f821503ca06cc4618fef121227ec3d78b5b0c5a27bc3a884c725890a9e0c18fc3107a2da40ae80f316ae01ac5b181f316ce060403c8ed516aa1d0c41f821516ba487c1e9836b0326061c5818f5b0b9e235c1a8884d141633cc43c877316c209463e88aec83e706040c18fc3107a2da40ae80f316ae40240f9807d03260f4c5ae41e5830201ac5b18fc3030620f45b4815d01e62d5c76a8b550e8620fc10a8a211446346c44281b316ba487c12883d306d63a1c58188d706ae3de20d9c74300fa14ac1fb87230fe106060358b631f86060c41e8b6902ba03cc5ab8ed516aa1d0c41f82151dae12441288e330b4a01f42eb90091606214c1878b6716be1e0c0c088110ade20e46ea8b3916b60d8c7f789d9144106060358b631f8620f45b4818302ba03cc5ab8ed70922094403e900916ce20fc10a85a51c66175c1878b5f0f06374c429903116c20604510889b1fde18b45ad886b1c5906060358b631f8620f45b4818302ba03cc5ab8ed70922094403e900916ce20fc10a85a51c66175c1878b5f0f063c146e98b031daa2d543a189e313b21c1c1a1836303c20c8459c415d8d4a1a9c76b40f3907a2da47e181830302124476b840101e5042e41b882505e60bd401c40f381e63f0c0c0848916aa170c0358b630e86060c2488ed708ee155c41e8b69109207cc5b3810b02ba167c0f2886910d62d845ad87730c6e21dc5108a23135e265468d88852616213405583430366235c0db88c1085a1ebc80f41b396aa2d74300852b036604ac01d84aa83cb230c90587af0fa22d745b0863f0a563c320aec48916aa11dc2ab881f102a206c2a588c3241639f43d787d116ba3b645b0852b16be24240ae8a22821701ac5b181f316ce03cc7e1818109122d542e18743091e155c41e8b6916a601f45ae810b0bba34a42cf8d1116b620542a788c30c6e32343d787d11db22d845af877303464c7458f410b80fa2d740358b6303e62d9c7e1818109122d542e187430306124476b848f107a2da45818351109a282c6928cf3021607945af82e901720a9c59c8039106e153c17a9315104a21ac5ad42e993de32d42ae930b0c5a2d6c2a58fe110d64b143d787d1098e2d843b9875083e720f45b481f31f8503ce0c18fc30302124476b883d16d2064c0798b6703e7454c804807d16b903ce0c18fc30302124476b80ed160603cc448848f0b2a1664556818d01b612245aa85c300d62d8c3a1883d16d207cc76c8b5f054e348c2ae8b1f135626bc10b89ed14420f9419442a79606155c05c8b39106e06e60fd8c5e830320f45b48fc3037206042ce85a310360a9c0769255258d0a9e7e1883d16d206e48048b67030216742a58b5b0c6e153c2d1854d006a071c40d806b16c62a2c5658a47160603e42e3817307ee230c3d787d116c21dcc4848a21144626bc4f9855d0ea61d4405780b70996132426688fb11ee302412f8914830301ac5b18fc3107a2da40dc900916ce155c2d3818116be1cdc3c182e91606)) (q (ReplayFast.packedGroup 6 0x217a66ec82d19b95046172825904b607347f8540f868a0d24582540d8cee3022a05cb7f16a250269988b1aa80f2dac582940581723caaa01cbab16822dbc5939165175950065a38b1d1f962cea9ffc0110aa64f7c31553fd96a22e4c59b86bb16354fee1a3835f160549165f282cf179a2c644a392451ccd4fe6741800901ad06f647485f5037a0e3c7ad8079249d4fde84584aaa7eb116c5c653f3905a0e0c7c553b5807201d49da53f18a8a192c2f3857a97eb002c5fa464d85e619329f7c0ff01514fb68238a9ca7d7116c5c953e9975e2e7c53e8bc8a78300249e050ab8bea42aa9f3c1cd006d4f9622d8caf1e8d4f8e00880f8986b151432888311869016e05d805aa7c30fd41fb8fd6a7bf144426e53dd978e06a4589436f83fe0dba9edcbc9173e2de45a58e5116294f665ae8b571672439458153d78a2a14442248074947f235c51f53d58bba03e29e9cc9b0eb2193c0a18622a7a3135c54447678ece230a9e7c189032604ca9e6c3f507ee37ca9bec86b26f94f2e4358401274601c29e4c79f14d6051c9c14fb18dda3ec29e3c20100be4d729d9c4d727654f165318fb0a3ab0bdc8ea53c387da39628eac3fd23aa3e129e0c00b001a270a9b3c61726cd07de41c92d5153a0c840fb805ea35746ac5ef53bf880622f29dec3ff183201ca9ddc86b0d3a22ea548c55115214ee6200884d001a002451545cd81d200d202dc0b300b5171e2e685c717314ede0a78074a76b14fc25e53b395121c5a7afc27103bd2196695830c850f0bf4143438190ca19444188381113a1e847af8163276301f496a5213801a484a9cfc545273d4ebe5c18675170d4eb604380830d8d4e7e418857aa6bb20e49ae477da73e1df29d5c07509b94ea637d8fb12751471637c84d915111c5e43791c483030bfc0c0871700114ea637d937100154e9e0a6922d27054e96437814f05fe060468383b30d3e09bc0044c198df60bf460c53a385fe06029d0c3fb07f23f5a9cfcc050f19471602f91c4a73b020c04284129e2f002478b539b851a0b9a9ccc3c7169d4e5e7a88b4e95231be4548539584d23c9a9c9c085010610529c8c54b07864e3e4378a57237d4db62a285e526d9133e27d84ce82bf06140af81bea0c3192c830537983da15aa2e7c9ef19e6226c9bc8c52860f0c1c58485cf17014e365ed8bc7219a1fc29c5c0e700694e269c1805f23494e1e14a87a8a70b017c716538380be37529bfd37f17214e0626e8d16a6ff2e0431f8b86a6c74d8c50a537d8d4235d2269c3ab09a618aa49dc3fb12754dee2a891bea6f318b426386208303053c0c0922d00be377c813537782c63c9a23fc47f00e94dd640a88170c4a48b40024fd780123f5a1dfc3bf1e4d4dce41183b2a28f0bdc8a353718f8a09bc7e7536f829a409c3124fb189ae1f0c7d8536d8c9615ea9b5cf5116a14da60f0830aa6bb15ec2c180cf0bfd4cae995935ca6cf48b402f53658522017a9b1c4d300e94d861488f26a6bf134c006535da6ae16929adc2011e4d4d6614883d4a6af1bbc3788034a6ab1544006814d0c55418e0249062a6a321cc411861b24594d3e5cc852b17014d3601c80350b4545865968b8922c22f129a5cb25173a2e6c5b69165167d4d265d59347908e2d7a950c68d25414d169118a20a6870bf413283b2a0ff0dfc83f530fa61e2d3a99bc5170fbd4c6e345868f00194c3e5c88ba3166a2f5c5e686bb163146ae8d58bc6a59f2fe47e352cb985e288c75852c797162cbc5d68b49173a2c4c00385ab0b5e2c1a962cb891736171458852bd87360cea95bc7710f623212958cb3f03da2c92955cb49173a2ddc5e38e5116251d863b08bd4a5431a24505529b908a2d7a94bc84516c149b64668ac0a4bf1e0c3b0d1450e09187e41088730c3e1d828dec2fd237949360d38898a48705341d9523b90e60f0c8df522b8a26145c39a517785fa1bdc8bb92258442002a90fc2fd24393cde3b98f3720093c467888b34a43b01cc03a807119e9482e89a8b9e8427208c40f821298872f6c5bb8c43165d46f613883b2a3632dd43bc8b768427002c1099176a35718fc5ce519b93da09ca8bcc7b116c545de444800aa2c308ac5e8507fa0fe03ea828c07b20a1454e4228b66a183089419c4caf980a1c120e9c2ef06e632bc41281d3153931f61678c7c97e343045c18bf1172944d65f2863f1791449e43588cf254144860758e82a2270ce408a8340a20f1dcc3f9421f8aa6087a85fc09f00693a7674e8b4aa1172664501507f832a41fa143c28703bd0f961f28beaa0ff0634311507790de135c3458620843f208c1a0806d043e00da13ec7f904fa1fc22ddcb09164a433c5b645ad8b5a2ec45d085af162d16b62d68b950b762c22831c3950255087e411821f0681415e411906b13d9414e8508ae292eb25d4596504d82122b2453b5047812e00d280fc763056e1daa804c21303bd238e0f881de8717238c098838b03853f460a580709d1b0bec74645778aee11ca7e1c8171ed53efe4618ed10c410d2e5f7834a9ef31a247194ed18a223e32420cbd510822cca0dbc1b71da13dde2d0809715593dce4228ed685530d0419c82a900693dae11283409e9f2f2c58b85c1174127665ec8be117da2764602889a9e3317446944f1183da2d3a786cef116d53b3e134876a9d13209417f82fd15591d2634e8749189a) (q (ReplayFast.packedGroup 6 0x4b1c5e8442b91ca0b8c6ef86e508562162a08c8e52822447c02354f180224e02a77c20f076553b691c948ea9d72e8c5eb8b91169e2cd40038b18a9d337dc78b93c1287250d40039154a6e7377c9bd426390e6098c9b98624a9cf01dc03d8873056e36241d98255028e4d62a72c8471765538e00990d29ad32d046b48b0aa6e31e44376937084c749ec135826326f601caa70d35914a5537ea2187fe843f21cc9478afd01f6087aa6ec2f706fa3294037833aa9b7536479351bf9bbe46fa9abcf51291d2bf62b282f717f21bbc9ab8afca9b31c7c1498718a9af0d1471454d5a9a6053494791bd00e1534e03b807928bd53461c88fe2a99f217408e84c4a99b01743d654cb90ae5326213885c931b0bfc0a7898ca98f29945558aeb124553165308aa715ce248a60fc039006a16924dfcc1f0bc628ac4df89cd1386281c4e286bb1391530e1a48ef2a9830e34641548b81de0dfca458210a0cf0b7410c82588acb1bc42b24e0d901e201415882e68f4321145aa465591b2383483386550f4152fe5b58b0516422dd435d8b3aa97b21145ae54bb8ef22d22a5cc0f71d053fa655680f91fd135ee6bd8b3886bb21ec43c91ab0ef20d72a5bc54b1a2218aaa03d40716e945b617e916ca96b2c449988b46a947209c46c9204a92b152c2ce859f292a1214a5154b3a9662e042e08b06a96716f42e58b08a9630e44a1254af8a7e130a710c82d1c414f769ee8b76a95b2f145e48b87253a2f1aa55cc7b00de3422a54c06d25b1529e5e48bcd200a2f1aa52c37d1fb5528e4298e3ca9432f7c5a78b7d17ca459459a53dd978e4f7486686c4948b1704522534ba6962e7aa4fc4c1087a37c2635c69b0d3e002c6354e5585ee0fe472a549d868a0d3458e549b96722d845a98b6322ca2c7aa4cc1fd0e3932ee32a8a571976525e0fe871aa92b152c2ce859f087e214c3155493a04e49eaa04d40916fd52461588258a91f0a541ea4d8f81de363aa46c2910415522e037833ca91300d401b833c838305a40e0548790ae52161c785faa90726bc89b5481871e4652a36c87328d951fe167947da61a399a621cb7727ba310a9f4d3e917c929f65e28a7d17ad51ee8a98beca8f301743d4514780ba08045294e1580da00347418ed7228e3852a04d40917d9104e1ec82c7082551de38d8719089607842d98cb9061951ce2959472a8eb2d9c3c38b90a8e733e43fc547197261e1c5b4492d905224b2a37c147076551b63518e94a8d7211c5ab54698c8a190c67c46b5882a25e44be8cf3110a220435a87f6a8cf46240d38414a8cb0b1c3f94e0d90e6383444e53bd88025192568d3bd05fe053c5685465829a46f403b86a328be4f2aa31c3ff0802023aa30c5f725fd517e26c9354a77b21cc3ec826f277a1be4a2ec4d90ed9516e43986a115aa135c3eb8c5b1426285431586670f5a0eb40f253b987fe4ee2a2cc6670f5938ee71d8b38a8af0bfc9168e49015149f637c927ca8ab409c314536f90e64dbaa29c4d904e201c2a28c5f11fc53fb631f8cb519e63fb42d9492d8dda24b2a27cf1f1de145260d49148a89b0e3442f544b97b21e5c5f0522f8be248baa08c38d282151265bf8de71635364e47285391b25511e5ba8de71621511629d880c9bff0fd46ff5443908e3b5a972c38f0bee4b92a20d137163550fe4238b68a87b0fd4a1d543580120034a1a543b919a1f3c45e54398012003400589cca86f0e447ed5435801628aaa19c6ed0f2220ca405c28d10154eee46c882714b5140e2fb8fae89ef140c27b87f68c8302ec320855c9c8f006c723418190e606021c5c043071543262d490c8a66b172c99a521f85fe487a635c69f18d540662019018a2af065c8ab537b90e64dea947c8732745474e3ee928e9e830bec7a050a1a856474a718c8691c613b1617d8ec4856b1f449dd86f310d208d46a488bb0d4e01bc39a8109056a3a143b64a4586b62912723d0a11c8d35ae1ad8d6aa78f15149e34181829e06021c5c5ed071543fe37b90fea76b00cc9da41d3905a074a1cfc867073d3b9e4368ee6a3e3204c8f8521f9042487a80cc7dd2031455e03b9156a51705bc9454d598d4a3562639c82f18e54f4e34793d2a3ab21b48ea53678c2a4d9a23fca1308fd4d5643993549a37065c68d474990d61d2210fc551043d001e2e28006a863004c0d151bf90e246fa728c5c11ca13c0e0098f029bd318bc6f44c63906a318a9e8c86f27a14ef63ec93bca6eb20449ba4ecf90e23b3a9b1c86b26c54cae40f932a942b21ac50a4f798ba23de268ccd1924f5474e14a91d29d271bdc749542f8a86371275fc6f11d7d38964348e249e67218c7994ea38a723a8a612c22518495076204941c9d0f1a24743539f8ca24e7a9f8c82b27e1133e27184cea37b21c48de4a198602286282bc81f20ad26b628989ac82bb1a4c0ae526985e649a2894c82b225150b621c84daa8570a54002542983421b027d8c7911f61509e40f855118bd50962f1885ca7fb4ff45ec4c858ee23212810c80f204214ea821c0b9208541a60fd9068a847234442c4d398bee34e288fc5f5283d38de05c85af135e259c71b911f06154b4e2fa92d2a8430784186541f8722217aa0ed40f069e2c02a0dc955140950661c49194a82f4624363511f83c2447aa0ac39123293a1e2a585db0b3e3c0443588cf1d0d504e47485f5071e) (ReplayFast.packedGroup 6 0x4d4641494d8a0af08947e34e2f971a1ec45c54d11a21a2f6230dd4a120a9106641490d284271174109861b0832152c1648aed87f63f1a30dd4d52a351066109827105fa071422e8873237e017420c82c907f6293c14881df0e563c047e34419a9aa415c14991768427071422e887325e646fc131805d083201dca69946f00e206040c983eb01b2084c2f18d28883321cc164928f20ae487c3cc84d9001a1f5480d4213838a1174979887304c646fc02e8fc704260b24a47905684270feca3741c5842619540e29493103e0a1c92341c58426071430d80131b924d4403c87c91b165454119872d044649e420388e708322032222c873204e111230dc21310e64bcc30d87c92a321cb4315848d276d186e1098655038a4dbc16442138c36084c37a86f700ea38bc93d4213838a084c1f48aed1a214d861c791849cc3135c7304d11838a084c1f4861b10e654643158fc709223442109c2130c3601ec03c81c5080e088ca8a4e618fa6316a269c5110a1a3a4a109c61b2a32071430d8a13042621cc7304213942621cc1098f5709a601d230dc87308ba4d443798a3b0c354d460e29351127611741648aed26dd43465bf90d1166d4d4622e81c505924dbc979c5510aa6487a164cf0300de0b228bcc2bd0fbd39e68bc949a8427154c17f8f56838b21cc1098655251e07142a582871b1639e417e8dc90b86002c0a69374838b084c32a928f248e07143e495150e5a12342708074a56f2fc453e855d0abe116c9bf4a7d94fa2eaa923c6f50dee349a0e2c3b70caa4a3c4398e7900260bf46e4924300161efc0a69375245a0ecc0e781d50e62124c0e28171088907161ea9211248e0e2407ec0fd038a0662923d18514bd39e632a928f243e154473c921ca43f00dc01c8730a43b21cc3108625029a3c0c21f80389cf3409c32ac8270ca9311e5e38bdb296e2f42606c4871e71295e2468c0c8c37207c37a86f70dd6186a131c2f118a9084e1db821308ba409c1314541801a002c60f42638a9621cc93d86210c4a098c248921d0a2234447498c1e84c721cc2a5927b0c4a0a1c131882d104e051c0a6854126b245dc64695208a83152c4398625028e053493d8183183e11fe9ac9176850f1bd437b8c1e84c720945fc82fd191a3442109c87304c6084c41086f50dee01d40a793a324f648b452b421384c601ec03c821310e60a1c24382330a161174947847f0026150223fca131cc611fa2a0c03f08e63ce2143c541104e409c2a0882d104e0a1a2a0c2630426311c8138e7900f601e44398a5708ea4d4441282fd05fe487c9eb848d26be150273cca7908ba5162623c45d1ea20a1e1318c4710e6487493d8075243e39e42868623028e3c9c9ac84e1050d39e673c8fc6a43b01ec03c855126be188283fcba517262d4459b8b1b000e2f6273cc2231d263f0419c851120fd311e93d87d30306306403a426384c6209c8138263104e2054416936f26ea051c947881310e65474310935922ee487421f952084c7084c439845d251e098c40f86f50dee186e95b8e631cf200e401984be84c71174947821310e6098ca2c8c4720ae5484241921f243a2094921861b25e61f7a82bd28f29aa0164006800b0072545a623c21308ba098ca2c928f10e6415c623951f0925311e439951f10e6487c90e88252a1e186c62387dea0af4a3c10994d500b20034923426388ba4a3c47888732a3a4d8442c95210906487c90e882524861f7c82b8263028e0c4c9ac55218e621cb415d87dea6c321cc9b08493087e1544310536188ba5474947887326c2547e2a892cea6c321cc90f921d104a543c3ef826320ae051c9b0551da51e53540c195170072546e60c87d50015545e60d904ca48f2fc4249904d0faa002ca1a9439242637cc9e092470029544e3d88b9ca247448c5e7524390e61cbc11081d524864052a87c8730e6a41340ea9242a97f52fc5b954f390e649ec3108cb7007200cc73484bea0570df481552b78dee1bd43ce89f9002a281c51589c3256e2732a5bcd9f17153c0e3988d890e59087e249803f2a1d084e43988290dd6084c2a58d150aca209417f8c1f191a1cc439694b71e06086c28884d90fbd084e375882908ba23c4947885904265454a8c821f090e2b34a79803f044653e210fc829204e545a109c82908ba23c442c928f10e6544c5668213043e53e67a88392843f4a3c3758829043e3a6c03b94d50fbd084e22e88f110524814813928f0dd620a443994f9088a0534a6f8213043615943108731087e01caa7cd28f29aa060ca6f94f900e5544e4148859111a1bac2fd8389286e424ca8d80130aa2434ca898824aa371bac249951118bd5466288850d0e59545e439927b0c4215449f39426aa2b1cbc28a8730aa2711b46188f02aa234f9c398550f892600dc39854f793fa28847568909165d31b61c48c6c875718ac0a783ab29ee2092a86c40107fe542e5248e14aa1305340c99374a9bb395474194dcaa0f239488f4e5586fa3952a82ca211825540e28684ba9abb21cc6ae421380ee01ec4f681f50425540637786f100e553fe38c94d90f5153f65b794fb908e2d4aa7cc2fd1d7e3062a7bc6ef0de201d2a7ad479291d53ce23f846700e951be34794d4a337377c26e919a9abb0bfc6ae4423a8de4d62171c5370d16203417184231bbe1b928cdc87304d60ea48cd8628a58f)))) (q (q (ReplayFast.packedGroup 6 0xc5432a86cd0dee1bd4410815f0cce1a6ca45898d00120fe4783498d8dee1bd47c18a07006e28ac0398a1f142e271463d933122a9199e3569051182e144c28485171a321ccc333821d05ce1b26a1588088b270c5436686f7103e204c0af86c91bae239ca608ae110b2215c1c789bf1cf2164c4c64e798d5a41442fd8227203926fe37586f70dea207c7c18c17006e31d44df4dd78d920c5432a86cd0de61bdc37a882110e6375c0a78e7900f6466e8139380a2f31bac40f88130912177ca4f85a110ba3ca608e80449baf1bdc37a8891108a27e218ac6cd0de61bdc37a882110e60c546eb83e906f24304a44814f2249375e18a86cd0de61bdc37a881302be375c34d8f290b22532a6ebcdd7062a1b3437986f70dea2084409815f10e61ab48288c170a26145c0a78733224a089c20d8d02a0af308c5af4e79880e4492345c6cd0de61bd4410815f0d121a2c364924710e6053c00483f91aba48b48cd43158d9a1bac37986f70dea208440f881302be375c82b851300721ab40a784890b361644054885d062a05b41a180d929160e4473c8ba516a22e4c59b890b17b1415e6eb86cd0de61bdc37a88211026057c4398f2900f6145c03a8733029e346489284070656216444988f09baf1b3437986f70dea057c344868b1bae124c794cf2900de45e43994f299e524054399807305663572794d337056e35740394dd782be1b3440982e304261a2c37586f30dee1bd42f88dd7270200e26ebc4c3097600cc6eb8d169a4f01dc03882ff224933d6a428858988f372400546cd876e07160af81c5037a1b346e4800b0d3e065c0ca8fc11f8d1b360af81c5037a195443992f304c61b343df90f3049a3c9c0a38c470d1e415a623c2c91a4e4052366c87302be0714794887325e6098c0de865505921b3490f8009043e3572366c1bd1e060044006843719ea2b643e5842b11ca1064a768806838b11740e2461d988e2e72211cbe717b21ce45c941c5838a057c439842310461874366931b00ee065c1d991bd03aa1f7c397531b801609ac16483b28d9b4bcc211c1c502be21cc13186cd05fa108c03b814d032e46f43ef924288470bf443982c9001645dc13584229cf3211494b8e79253533d63568c8d1e051b3636681c502be33d498d86ad1e060b249d28c8ca63733d4366887304c6057c0a69057a0ae487c26c902722d1415e0ca819728ad33d636681c502be548467a807720a2087c1648d5d191933d643981c502be33d4794c69f194b455c7e346cd838a057c3478f03059232943668d2790e61f54137876d1aba136401c4ca58d1e4c6c004921e8d9b07140af868f05921a244398cf5043e357436482f717f243049968fc28d93057c3448fc688570ac4156872e85c71b343688856843f0acc15b872e84271b2479441c582be06f628985170e59057e0e2845d02be204c37a86f70de61bac0de88e510ae17c42fa821329822b8410f8a3b00e601c4a74421f90e601d43e482e32745084e472881310ae176c42c86f30dee1bd41098a3b1a4d084e472845d10e601e403d80750f9214dc9d19327080e0cac1968ca4837b07140af86f30dd61bdc37a8821103e204c10988e91a0606f451d828700e601c465f89f8837b1174439807926de01d40a793a324f60fa43278473076a415c02481bd01b24fba109c15f0de61bdc37a8213147601cc03887df2029084e0e2845d02be1bdc37a881f102621cc03c807b00ea053c9d1927b0c56101c288850d0e660cac42c86d910b9057e0e288730426087c47287c90a6e54644068805051e377c31086e50dbe188c40a85f50856057aa37d43f17695106a208b4aa8b3210c5f65373a9422f5a270d403175d087e9b9854b043e13841095447a9ea1c6aa20cb9f27af2f4c58a8b31000e2e329bac9e3135e4dd438253d1aa262e7a9bac45b170644dc5835373838a084c9b7821f09c31384a8a536f89223c0282bc5331819087e1db821e8c37504c47485f109865134022421f838a117443982131426087ca8a95190c4218ac316814f00ea415c24684490e5a1ebc225826310920e9c41283a31052212c75e861b10f6288451189e312ce22149b7937317ce2cdc7e58bd8a6e7210c84b8a95164d4dbe5ba907d0e093af610e8fc695db2e94a208bb4882f511c5cd421f90e6398426b87d327a2284c6ef862084270714439821311ca3af4576800f00260bf46e4800b029a38f440a854b10b2215c2f885f5043e124c3988e8103aa0ecc20b94f895db084c97981c51d7a28ec90e921f26e6415c472828d2856201c40787cb0dae003442b814d15da4dd275ec8e510e61efc879824d237e4dcc40a854b27ad093613487950ec9084e0e282131d7a004c9b788150a960934474952127af215c2f88492849b4dbc40a81c50a963af400982132a42124c2f8885d08ba4f5c7a880132a42124c007824d291a45dc03b87df1d363f1a126c2fd042e1cbc3ef82b120d645e412694e6a7af07142f8845d1ea253d438d871903f24d642578ddf02d21b829b7cebd038a084c43980131c7a0534005822122ee0bf42e1882904c61174a9082c924860ac49b7829111d2504c105838d04b2217c25c8046a6df004c43984dd0c4218ac327814d08fd415e6468f009d7b084c43992f32a4228ec6468039087e120c9aa862b00ee0b2482b83a71f8e0d0419c837f1d79) (ReplayFast.packedGroup 6 0xffc1e28073118a1bd46eb90410e5e11dc1068ae122d6160a570c84b0f4618b457088811442288c51289e3129e221448393dd265a2de45e48ebb16294cb679f8705265a2dcc5b590e716094cb681e932d112a0b3c8eb823f093a2cf279fcbc51712439c5884cad8d461a8433492c7278237dc04792131e2e4fa4a1c48919056151442d857b11664d9c17f82f115c907de42e8859119a22bca54821b0e5e1ccc37a89ac806f21ac01b80fd8f8e312a01bceff2646011c9f780370b4e21ac2a2882b1cd63d2c20f87a301fa098c55082f10dea1e7479f889103ee281c00a89cd1462271450f89c3059e0d34055852b007a03843b887fb195a043207ec86b0a8a20ac7358eff083e4bcca13805d118a4f2c06980fd0c5a4b52735c2fd0b8503f6462805d10d60eac07e8401116239ac80a86f500e903f6425886b0756230c3d787db26e603f4006808f0ebe0052a13c86b0756107c893946d117e22ec4268a3b278200340478f1722aa1ebc4ed9165002900de43583ab1e96107c415854510b2231446692d9042e4f2c01b94270dea1954329921ca797151400882ff029e4f2c07f927b0ae202a2a13c86b006e1bd434593f5880203f60a680fca7df20ac42e5265a56e2de28c9cb6b16764bac590475f8f4653dc4f1875f23253bfe415854510d63bfc435854510564e24932837d06e64fbc3759175248a487a9f7d26527de21ac2a2882b24fe2fe29f7c37306fe0c8c415886b07fa0bdc9f78855224e51b49d28e14a7df15149cf857b15ca4d9c947526590d61514415932324c94fa699a8014a74b100c1e2538985f2170a8c9c7a3271a1fc43f9940112ea475c8c98b2aa703087496c526587fa2fe417b86f7067649949bac20f22494d265a08eef16794cb65958b271dde2c8a98dc35915fd4bce2a2938898830be462052c78d421a8c00652b796c6535c5a54e2791020d1471352598a8a21ac92c51f19a4a33cc8f8862d1135496635087d709ae4ecc31586f9276d49460e1816702d615fa923ce271101490e29589d313f619cc36286c71cde19dca3451c18e76378a843d4a91b1252424d9c5ef105626ca7f8c5eb19651c3e8d381e5234e1c3c3b64d839fe2095220fc86b11a2421c7d59127001a0024036800b1b06107a893c86b0d42351a20fc86b11a23eac4158f9d0776107c921908724263c5c77480090016003400a8df313b61dcc90f87af00160024006882b0dd64f0466e88570e7627242f591d72872349429591c0990f20ac643441f8c96179c3469127083e3d2a922c4690831490e84388d110d64df4a1e8592a10f234443586a31fa5413e3ea904ea04f124c7814f5588da10626afc82d1abd3a1e10e837d1cf337ac7e64e618f622eb46fe8b8a9baf546421f8f0281ab035454e4a7d8ede1c6442546cd8faa1db230ec039006e01cc90f87330de61f7a095c31502561a8c200946d04a2449c4628445829a1a8c03c844482570c5409588cd24da4df42c9c7c7202904ae18a887314fa164c095832307fa375c36680110c3a357435090871c2a2314568919a9baf0ff437b8fc10446495439746cd94fa04ac19183150d9a1a8470a87dd00e60894564c6f50e5d29f618a887311a20fb492c83c50d3a1a84a854a5f96fa2cd45c88bcd266a2c621abc0130016124c3ee8ac882570c541ab86a10b2621cc4c6812b002200241ff8ad1078a23148cd49bf871246124c6c6f705fa002c42687dd248504ae18a83570d4221cc09586eb243e4bcc7818263001a317421b872f04361062095c31506ae1a842c9887314be04ac4628a7d082f0ffc1e2412b8b260c541ab869d14be0404350887314fa1f741ff8ad113da01cc8208e590dea10fc3978263043601244c6812b082e51ac5ca498d90e65152095c1471fea26fc920812a882f1e8c42589cf131a53ac96383a310f228844f18967082e4dd494e937e94fb00349099435202a4f04a1c8015243e1ebc642879c94bf0c541ab86a10d3a542c313c7dd00e6120c82043578b260c5443983ab06ae18764398315075649ec00487db1852409a1d5c3ff1d650d5e36686f7062a21cc00587db2a2a54644618233039a0d5c414942707550d5e2c986cd00161bdc18a87db0e5a12441198bf108ee21cc46183d72a2a073410b8c291cc2546417e884b06ae20b41d086230c5a189c1c483210156187453e8b9a8c3b212c9f487a30c3a2db4592934f17463d347ea88948c3b212c9f492b7136226bc617899714421874440929d1721189e3d1884b14be0d0c57088811442289c4d7890f182e156c3138b7517a625d42074c17973216ec5cf46278c4e4fd2570cb7d166a49145c8462790ee3b645138b8716d62c8c3138b0686af1b3400586f7062a1f6c39684910202545410b8233009221cc6148e612a32351c2c98357131a2b840a38ff5137e070c095c85502552b868138622937f051c7fa81c3025926362fd8f5486af1e8c4258049102a0e8c42788510c42035c31694eb28824b1c43b8a2113c64d249ba83568d9b164c18a88730d161bd4375879d002a281c01c8037006628ac039807527821ccc3d78c85139a11cc928468ba43e19541648eb3001919563ed848d0e59164e18a912710e61a344678d471d0e543218ac87302be1b3437a86f70de60c540a681971a4d0c563668813062a164c32a866791ce327232ac68b0b26)) (q (ReplayFast.packedGroup 6 0x13d61ff88be877b523c404429385c2096c1498808831f033485a4037806e063c3e886f30d3a21ac1d593b3186e40520c7c0370d3a15141de86eb09ea1f1c7f08d8b031e0b2227ac3bd006e17fc3ed87dd10d61bac2a28835104a30d434e856505fe307c27a8651140d17fe01b8c350d3a00a4773865109e90ef61de80370f8e1a742a2886b075617fc61b9015092216942ce85d7143a214c07c9383001e19523cec14b1c790ef601b8c350d3a00a42a2886b07560ef43ce87db14760a1c4c68651139a1f6c50b8c5d2a2d26364358625243a05344c6479d8d3a21ac1d580290a8a30dc77390150ca21e7261ac69d10d63c646678f79013e0634248848f18ba00e44268fe089eb1514435869d0c4a188401483ab24f605349af8c1f09ea002c3ed8ee695c31baca8c8f8d29fd1d0e3a18b88831f01e40c74ac98e722f52550c6f50dee01c252bc8d51f550e06463838094631f7450fc21b0e5e04265508732806f21ac01b86f30fa22b4450f93b304a210040844a1f8d421a8c08440d380ce034a50bc6f514ae003250ac3ff142a01ca503c029001a2736047946c93931f6c56e44f5906213d41f386f7275513d617e84f4938b00a46cb80290d1a21ac1ff83c508ba023a4c2cb45169639bc59e408f876e23d201bc54510d600dc0fb808f077907de41a86eb08d215940fb8824877b21ac1d5846f234e0ef201bc029006e17fc187479d90d6188493d80a481a72e3c5ee8bd517d22ccc345889b0e82034c510465580ea053c31585050a1a1ccc11382e1052a20222ffc86b07560c8c90a83fd05ee1f6c9d38e1485b3151441a86eb0aca1c64a6c88251efe4dec0fbc2ff243d0296a8c86f726c500de014854510d61a84351868d131a07dc01b87c7014a405446a88c711660b649ae875f25aa15ec32a85ff05ee0894889475f9026205c10f842b0766051ca47853b101119562a2935d25aa15ec05585ff018e01cc37a8ad90caa1b26033868b97ba2f543bc8be88cab19540338b7a8cab019c5b28be9169a527493a42d980be0b6429d86c883ef1a3435186a1005220d437594d90e3e07dc78193c704064b1c62e85cf84360ca201bc3b7006d14fe2a286511062160a01bc02908ba00da20fc06717c503fe0338bca81a7278c383806703da2d3201bc6a10d461a3443588f5014a1f747ca883f0ffd00a601480370d3a3b5201bc82b005217ac42b88cf22522a342a2886b1cd600dc06983ab083e01e43ed84871dd608cc90a9041044e2084a79807525fe09240a780ff098215e4054441f9476107c2328033007252ba20fd3b50a7e120c25d40d3806e21ac2a2882b1cd600a42f588570d421a8c45988af202a189c17f814f26ce01f42bd402980521a748ae848f09221754415854510d639ac01b8a3b155900a601480379056151481887d10de621ac8b68ad105fe496453b92c728bd00a601b80d3005107de35086a3204d034e435882b0a8a1bac4128e6b08ba098c17f921f08d24d4438f87190832017c12283330b064ce4a3c80d2805300a48d3886b03ee0eac23783bd8dea19549aa41f78052023e35086a3186249fc781402990d600a4466937d0f8e51b4052402990d615144158e6b27e200dc1a18eff083e07dc1d5808f273e15ec2c0884b0c5a02ac01489b30722031c3d18227077a2f945be8bcd17222cd45eb8b4f1e2214ac44a8f1513f50ef61de8b7923262dd21ded2b70ebe491c3d78ac9139100a62a2882b27e207dc047857b00be09d42c080ab0c5a107c9cf884b006e0d0c77f886b00520e1c572915f05fe4a3c31583e707ae131c73a926529fa0ef42e7879d12ee1ce43454977a48e2d123ced247168d1a2e2958db10f6a226c8f88de3093e288c4bc801f08b227cc9ce8755039609844ad92a51239173e9238b48877b491c59e4029905639ac1c987a304c6032c37a879d138a270c00a898512ee00a450f8a07139a28c450b889b035216d46799242811f21ac1d58545105639ac01b841f0b4e17bc42a912728da30d445d8a3b0d164f0400687ff011e484ca1c8df7109637cc3d78d990f3a00544c280290352173c39c924283ef151441593f1006e3bfc0fb939f0af6160405583bd13660e443d1862d109619a401b83431056151457094a711022f945d98b9117ae2d3c7888eef1e2a274a570ca21144a259c4838305168a4d245a543bd8a8a20ac2bd805f083e0ef41c3885715ca22cc50ac2ff26cd0ef61de839283ef1a8c350886b0a8a20ac73593f1083e17bc42a80a50fba22e462e80091e0620846569367224a0e1c8d240a59f42405201bc82b0a8a21ac01b81f70dd63f8c23488250ada01f4052921f03ae5454618873083ef151401b91a710d620ac448885d0ada45a42f780471e96107c7358cb7142a07dc618886b0a8a20ac73591a7083e15b468b8cad0fba4104039418f90d6230c0c78e3d0c5610fc8204aa18dea124a448c8cd10b100de20f882b0a8a21ac73580370dd63f8c412826326a221642f782ff0832017c97988cd115e011c19493630d46086ca544037806e1a84351889124da164a448d323006e2244415841f008e1a8435181f710d615147358f4b15c2098c55086f500e632b2570ceff20be1a8c350841f0a8a21ac57082ff029e002405487dd07fe032445e922d25e12b864358545105639ac2d386a30cd23bfc20f8cad0fba) (q (ReplayFast.packedGroup 6 0x85c99c4743888a00dc9c889c88a8300242a044459392152c2ff8037002e28ec5188743088a1502308c9c9006e17fc2a58a3b146221ac1db861094631004426800d183d1d0e01b85ff13923f84518814d10d622fc2a5874294633a0c62e8c26942b07541134a0786460ff456a94d51c2927261db89c893db0ff418746119186184445f49c9806e27243e38a7686df20dc1b749db90261bdc54e49cd9ea22cfa4e4c86b08ba23d401b88bb0bfe51b44e44285850a09ca498c575043a27144988c5c938b087419446278c4e2dda4c6c75f17c627145e9475fa07e47a4599474391261892351c65517c62f4c39e8b8c8cab19545648b8e8d432e3c22d8bd48d3b2e646078bc4802b50d4909800d001650e49e089db190a005232ac7370e85189e5b5929d16e9185e52981fd1e4d184e8b8947289db39a427645ff806e13ae43583aa806f005c095803688ab1bac78140379b2e2b4401b43578de6413a01bc3b7006d03fe22a873b004615aa069c7dd09d6189a01bc6a110d600dc3e780d32876233415c82af1d86215c3999445096a36ca069c0370d42372407f803701a61bac6e489ed10d60d5c2fcc8371d5d0d5e350869d0d4600dc06986eb1e0630c43e782c9045e372456c886b0ebe434a069cf5101a50aa66a885b281a700dc35080d31b9203fe3138011002e0ffc117919a81a7005c34e80370d461a84435835713da28c41ff822f1076034c17b822517f21bd415440d38bfe0e542fc94eb01fe18fc06945f9809217e472b924e8bff019c5d04037802e04ac01b453f97561cec59344bfa0fa2dd225ed21b1cdd0dde97f821b06ed0ef622e8be487032f1c5e28b4523ae2caa080d34f173d00de3ee83ff1cb2117447a4029a95a2e6200bc037002e00a434688d320c100a60148101002e1f041c08a07277a40521c5c07700f6094437982c882474944096410195a200a2052c0c90b05023e145880880533d441db8037011e119409180170052151443580a51da21f3c3e686210c5628ec02f814d131a17fa052c037011e00a40919215014a194c02f85790c2604041c58617061d040690a8017070200dc2a2886b077a0ffc7418dc50202523c4e643bda42a21ac9d18fe102010296091808f0a8a21ac310927b014a3e3216cc21d1dd504be16c862a811f048c00b886b025e1954047412f802e00dc4358835279214fc9b2871c811f12f40918029002e04bc519865300be263430b808f077a1f349fa8a56877b00a401b8017024628cc02f898d011e04bc25e83810c260ef2047c017070200dc2a2886b011e28521dec05f0ca6295c29a83bd008a121c25f43bd85c20ef2519c4bd0246151443586210c4a05349af93df006e21ac00b8029024612f451985d314ef4854187412f824600dc00b854510d617b450a812f029a1004309862b117e0b6440084ba942b28ec0a78a150c5504be091801710d600dc01484bd0bda28cc02f898d0ca618b41c08545025d184e4358401118504be2f681c314ae14d426280430c2637141ca80ab020204ba309c0670c25295e00685fe946715143108625029a4d7c26e8a158a6a540a30bc03710d6174ca4a438b838617b41c54613969a2fa43458a19248d12f609180170f9e21ac73d41238d421a8c0918009097a003c0088a14897b1a84a78812288ff100c25e41239ea200a46cb803702461194435807308fe017c30b83ff268511fe00b886b14ae048c01b846500e621ac03e80170d461a841c0814708fd048e0148d97002e00dc2a281230c2628ca1c5c38b072a04ba519cc3514ed12f625e92bc8247151401b80171466204c3e781230e5a10fc53bccad267208840394a339b3200da4e2c73f166125d65e98bc516222cb44ba8e6716e9005e00b8a07002e27149de8029002e2b4456e49c58a8a2714328923a934728645f98b4c897b100c69d4123996e29da00bc54510d6005c325868d199e048c1d08fbe8247005c435868d199e053401b85e50c9615142be936d1072457c31083ab142e137429984870dc2048c25e48cb8dd6536216cc50d087e38f2047c0370ba617b400793ca802f005c047803708d621ac16c408f802e00a40338bdd17aa1174047453f8a8a189493d81471465023e0148be917c6151443583ab1dce1ebc3ed8fd7029a1894315862d098e24246278c52802f3d4401480671f2a0ffc00b808f26ce0bfc29f408f802e20d42a2808f05fe0b5a047c545011d14fe02f803708d620d4a8094d885af1bac1f3408f906a00dc89985ed08d635fc96a40179ea200a40338bdd17aa2f8c3b88f95006e005c225808f0c5a017c3288be910ee47045108b330fba278c16b821b0e161ccc0f084b304a9023e00b90f7006e1194014806710d601f435186a11a2e051c5008f27052245da00bc02900ce2f2c7ca80170fba00a47ca83ff011d005e0148f9507fe2d3434e8bb1006e21ac9cf89a30a7e169c2f688cb01562c5c5bd835b035235fc6ae82ff012e0acc1a08b651a82005a6ccc5450af64b542f68d7e9347194441889a3113913ae61a8dc689cb13ac27286bc996f204c6e34cad8906112261ac6f50dee01ca519c5450af628cc96a408f811e396250ed3bd1fad281e3eb84d718b649624c6c3fd131927360a78a3b27fe18ac282828d10112636435832305ee485491687cf0f9a053470a465591aa3d722ffc00b20f1) (ReplayFast.packedGroup 6 0x43f27bcc84517d93d765cc869d1a76156a7a5d07516cd3d1e82c8bec9e772ee45e0877917753cb6985855f1e332e4422d8bd69c0b116c7024f1396b60f745b84eff99c6336462f4ee7a856160a763cb0b17523aec5b74e7f885636ca73dc07b05cd39a685c87c908a9398e34a85db0b3d392618e81109ad704ac844421984320a92578d22d1c9123f60b4818503851e2e4398dd48a4b2d743378b5a8a3f17542a1882b0a3e16042378011086e2bc407c81950b39147e2ea85431056147c334915d18d2025c8ed8ae48a3f1754415885d071a0d0c22e8e630a3e2fb45e68b1916ce39a45be451f9cfe259c510896b120e1754415885d06860e34731878b14ea2aec57d8b7f179e2f645c98b1b16a22da42e581a92052149436286c107b60f6428f864512421e3448a478ba2be1754415885d071a0d0c1148e7b25363b1c3c6884510f221ec5238acb16062d743c5864511fa35aa763cb7310f6150c3168633222e2dc48d38eaf90e618a273fc5d5105621741a1838d0156398c72b83051cf72cec5808b45167239a60d483dd0821398e055897b12ce395c75a80ab2205395e1828b509227150c2d0859d032a244a4ecc62d222d244e07c801108dd00ee58d834912ce3c4c59b40258e4600945ec896707220e3c1bf8e68804b4c8c00cc723092a1a345d28bd9135e276400c8025179e244c0f6803a922726bc5ec8ba5092a1a344ec8019004a2f3c4f18c711b4a00ee01d8b368c7b04ac5e1403b8abe156c05c863f16364eec5f64025803212541808e6316fe5044a09907e8033276424a868d17b2278c5f3842300322f3c0128f3b17d900664f18ba5132a14ac2568c71007607840f681ef166e480c5b48967135e2bec53a855b0c7a244c19a8018804b278c5d28bd9253a2f8441388db004a395c2fa885693b312544f18e7f1cf6108c4ec8bec9cf72e942e28b1b0b7a2f3c24a8cf10b4e2f644b38e7a9cff2e942e28b1b0b7a2f3c731941316fd27665d285c5163616f45e785a7092a1a345ec8be70f0643e459b831513b139ee41388db215643c49438e6996d22dfc73f8b369cc712545d28bd90812278c72b9507166e07b46d28c709caf259ca244df3817217142af40d781de035a6ebc5e725d9371e40c80131b8b073485e4dbf8b02131440f854910023a6a6ccc46b0bd620ac8bd8585103e02ac9b4871e9b2f07b439d8783242d35fe4b38de7174935768418ba09a8339f45e08bcd0c5e2e8a69dd4b3170e17145874d23902a205c86b833d06761a54348806e9a2f219c41388db113a196e1e1865a99af0f1c4784ccf902e204c7434cad81562a72627c6f31d0d309e258846d092615cc91f4c1faa321372607c1950d512fd612c825705be08225f9c6eb1a9e15d41f88c4c8d5b2e8c5d98bc10c5e3612354c6a9002e1ab216dc21b05b6096256ac81d10323f3410e8dea95a32f645d2868d19ae38124fcc5470a9227e2564c633266528ce06883890bde05a409a49d997b22f9c5e1839125da21745f688150c6e37f44ec8bb506ae05749b785418b3e03b42a048d9862a0e1c5a88ba506fa2da41c88b1b01720e345bf8343178623645e792ed17da18dca6b48d9974a2d445bf8b1b266223647638bec91b32d445bf8b1b174a2aec53a86b103524cc43178def0b822fb46fa90ed136a32d446c867112da243c4e98be72202104c7229416943b0b3c982840e94270d6c31b8eca940322bc458819890d709843aa477b876a2d42350cd2317cd1a365d293eb17b113ae3508ba0806f343c00bc017025613ac3bd8067140221ac01b868d09d622ec45f87d908023f5a500c0371192019c2758ad11439214e3ca8dbf100d1dee26b87d7006e1a344358c5b142646fc31591c5276d1d260068bf489d713ac4298079006e1a34435877b0a96401c3a488ba93db0edc5bd48538ef628042758079029e214a3bdc03709d61a3443587db13da230a0aac17502aa459a07fc7730ef603fc38244eb80ce13ac7eb946d09d6019c7eb8a33029a2802519c06717ba00dc4648be911a62f8c3b984eb1fae1a34435814d0802401451189f311860c3c3d7906c940f193c6ef89c983fa294a429c86b0922483c1fe89c88e9331342888749184e18ac2ee83fd10a528062a580370d1a21ac312812f0db21672085c6eb021527262a580370d1a309c9ea859c8e87288480244eb806e1a3427546118f9e4efa2ffc5a710ad00de00b812b006d02f605e8a20888b10fc24943ad908e2d5201bc01700ce2e845e589c90bfe00dc43583ad07fa485445f845d17d2281c31f8bdd088a1f3428a8be311ea309c96880ef14422c5c4d783b521ca2d322e3d2f503910eb603385ff006e11741d685c7146628722e3c3ad00ce11744e485ff006e21ac2e386110f9a2b2485c45c788ba00dc77387db0c210eb622e8067139217fc00b85c7143a1f5c26b8d0715aa516c62d8147029e0eb43a18a008b8f21ac01b85ff1392019c00b845d17aa2f745f9861100f2152c7318a170b8e1bdc6c54bf3802e019c5d0845d17d22f2c7a38a2313e627242a585ff006e21ac5f18ee718461ebc5c78c53098e18ac0a6814f1fae14547964ac98a9612442478fd714ef053471e4a578f3e2022519c7d71f623b9a3a1ca631839171e01b8017292601d2222c9c90a9617fc01b8541088a1d0c9de45bf8b8e2c242df8b0e9463))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca2c2c0030b4915f62be88150b091cde68384d710de1a6c2a5862102ca1f4c3798a7915124f143cd87ac8b5b1bcc8fa453f96162c9c5c18b95000e2eaa25fc8d11939034e5d98fd716162c9ca3f887a812f027c6a780970f463a6c6a2823305f6034c20280f1067634241bc837f1cb212fc00b88cf118a086416c86550e6e14fc39e86330b6a16b239ecb110e762bfa39bcbc50e762caa32acbb90e762ca22d6c66b10f628845118a2512ce221448386bd0d821fa43f781a928022c4454a8afe85b32f5c39d8b3484332ef45d78b1517922f942da866b25f9027e04b881310421bd455086eb01a6086404f8f9d043a0b641be885d27020cf423fc11f008d027e10c80970dea2a8437580d30dee1bcc410881910261e8c1fe88c3117a0f2c42a833b013e44921e5c85d2306420210cc0970dea2a8437580d310422064079908f1e821014078821d0e5222f419d87a310aa460ca5740d381a619543af821d05b23d0407940d397c62f4c39f80d3166203cc10e8f4081a71cfc39e8b3105b22e3204bc07b00ee474c80c8403044a3b7c3548819104230d437588bd0682233c0738097107e2eac39b8bae812f1a5c34c80f301a62f8c3ee8edf0ebe025c410821881a7234c3e793bf10323b7a04bc69317622f5434b869901e6100c33486550ebe034c10d83cb0fba0bec397873308fe204c40c881f08ee036c04b88bd11921b3c3658be90afe304c2d68a211376162a996c8d71f554bce35286a7091244140794e5f9036397a068c0d11e4d4bc640c8d8b103638cc2cf80e901da311c64652c7837a45c295ec7c71a894a960088ae4a50f0734113526596fe005c5b852598806101416c80f2a48f24f450d523b938a3afc10e8575189a064c19e848f1d1948d635386a501e548c637582f71d0d484e5b7884316fd4756411881708d22b928aac8292845443e29586331b61386607986971c31403e3a38951132e3a6480784a88c3323a442f456d90562a342358c8720f6131436d917b0b0a207c30c408b8e361c64122856d01153f7e597837d16c13dce43488bc9e2f2afc5618af320662b4a76bcde7066a2d4a70ac40501e537de22d8b069bcb211c5b04d1787ae229a664c043098932fe2ea84891daa31d684094ae95bb18bc8738d651f352ae685e84410e612ab65b0929d16bd29be3c18fee9493382c88790fc938720aca5848df8352172c3634749905e237a30ec28f05d503ce0048adc80db0a0c12a40398c5e43b2019c6eb0e6100565268d16801b1e5c68b400b9b623f7c6f140098012002c07940099c2a0024524400b997e00264e185db0bbe0024005800d0e9200cc01c806d0c3a115439987d10f5e0052515cde513a5270e005800d001200e4741806d14dd00ce2c9803324763b5a3ffc82b0bd63e22019caad0012002c006803319921d262ea92348067491c1be8e8300da31ec3a48f730ffe3c5c8aa8df7001600340048a2b017200cc01c8e8300da39a463a89c3157250e27b9caad108603ca636c5f124612ab646691d48e930dfc9234033801a002c0048add006637dc3a4837f1ee51d26004800b001a169c556923529bd00ce63687490012002c00685a7155a48d43ff8039006616e42da94392462484a923c00d001600247b9c2f7291131b67b98aad15ba31b4a1c8009001600342d392350ffe16e46fb882b0b62484c85594429ee731b4a1c8aad0b4e00340058009246a1ffc2d8921315ba233c005800d0fc2002430e4c6d8fc22b742d3800b001a002401c803318da52bc467861c98db2ab456e85a71056215a556cadd0b4e002c006800900663a0c5158aad0ffe16a42d792131bee3dcc9fc94ab105a3b5c636923b908a03ca7b9cadd001600340048a2b155a1ffc2d78df706fe3b5c01980390b4e16a490985ab287237c442280f3119e4ba2556cadd1d0601b455692130b7a31d4a1c4aad801a169c004800b15ba2ab49a6815d104648eca1c85c51bee522c7b9523b95ba3a0c0368c74a46b150c5564a6f94de1cc274bc7991d2d487e7d7947aa43b21cc5e04d1d8bb234728f8c1710cc947a62448df1293e004c21d90410e62304415d8002a37f2e9431f8beca36b3c642ad51a58a764c9a245c0ed01d2311c01a42878e5a207c2458286a3372cf42ab86b1160e3efc00b88c5170a2e449bf8d371bdd464e29d8e7ea2e3166c0ca8f02a2d7177c2448cd9205e204c40a81bd1e0606542d04fbf97262cf45b58557160e0c545c2862f0cde39723bbc7772369334e1778383105a484466982231f7d325e22d87410b8214ac64b929c998f2e5c5db8c2317810c6e1778cc706363a1a8b3c4891df235142859520a25f1bac85c8efb9df61cc2893c0450989444e88a8d4501da4cba75fc575091e08743759515138a3b1490f82f91f823afca5c41bf8dbe1b9c0b581bea2070df47f14cc1904e3302880c8e90be25132700d42b02e21be421c8e008e43151c41a84690b0650ac39050f9906a44ba87bcadf002e2bea85ac6750cd62da400b8b5aa107198c7cc507d8dba2d9a83cc877180a43e283ad217246941b685c848f23761bac57c81cd048a3d52830c5e723b13b964348ee4a0bf0174331505997da19bc5e050079d0a1d8a550c6f7154230d403a90149fc341c45f64fd797522ecc3198ba69f7f2a7404b80d49f43143c6074d3d8dea10dc69e4f95932a) (ReplayFast.packedGroup 6 0x6547f44d659aca4dfaa07d41d281e2ceaa65cbbd162a00e45a554b796262eec6f78b48a95b085c64054ab90ce23149cf533784da4cda17ac2ef05ea323477d46278dd61bcc31354a990e23a2286ac4cb21a9529e4218b6ea94724dc0874df395fe116c6f954a18aae116c6fb8b851bde2cf297ed2fd172d244e2d08913032a3c142c0549b96722c7c5ab8b03000e2d5261fcb5b17722e145948b43161a2a245cb453f8a7e2d02308c1ed007108be61f822f0c2238529a9cb051676001c5b64bf790862c9a054c0a900e108be117869726a503c645e819717ed00d60788034a7fb2f3c9fe8ba4a92b0aec15688069d772d1475d8b3aa927177c24491812923145c9b2548d8bbe336424488f1115e21742d18c3b24aa03b41c94985859e1f8459e874713093ba643688d11dd1260e59e929d167d133e27d826112b6260c0348685099d0c9e5988b23165a2bfc5928b29166a2cbc22d85c5064d52267d58d49078a0fdc0794d618a963582214c80908522012a42d443117937de6fb8b089df73bec396490d921a4dfa848cb41212219d400b8b50a8e7075c9d94ec99d42011c2fd88e903ff1bac1c381ff244e096c1478ec8a8db176c98b546b9fc621642ed88f0a8d330649f44ec983fe3b227accc75295e16742d180791eb1517e2ef8ef9091246ec28594aea8b7176c42d545785ce2022a2ac2f305ea01c234cc4af08d91a5e34b8698a8a71bac20c8859072644248978f55091a30c2a26c5550ac9512e10693e683731bac9f4854d0372177c8dd84890fb652ba983c747260d510e28b86a88c0b4dfc0d486050d89510646e9016a74723a466e532f8dda1e4438d4f95950a1d9234cc69901e53e367ca89d485ff0bfc0384d4b892649e46a546238af63e34311530d8a260654079511b87f203ca6f0cf511bc2446c129837d0e45094e10e8fcd1b56064c6f5932f1f061bdc39980f501ce094c93c80470526082412b4253843a1ccc80e80f305ba419c12984b71d5220226f0c21d0dea1cbc39f83fb20561c8a68cc37b1bc12bf600986f721791c4641585e718ed0d8e41583630206528c902914d06fa2fb447388e5008e2dfc5e781a90e222f645508dcf17c20b0470489f9a61a1052388c82b240a23944738b7f29460df442e85d50b4e040c8a6804720ce0d8c9018bcf03522fb40fe81f513f22f3c43d8a21144a259c48386c12112017c38849f993f22f3c5f6882b0c5a41c43888d2b12f240a41eb887305ee2bf49d193eb22ae3462388c1e10a8a20ac185887301562fe4388858286c70d8c1a4835b17d62da45bf882b11ce4812a1ecbed179e2f0c7f08fef28773c7c94f51d586021d345ec882923aa509c2a289f90a2250e4a258beca87320a418094270a8a27e42888343076e4342288c2710dda1c64288942d13c143463b7879119362f9c43c8a27121e43441eb816323794756438830117b2155c414833306fa2da4a1c916d1efa0bfc03891d5108e369aa1cc5431f8d509e43886ed22da3df486982ff08d201c2060c1f721a5024e0878111012603029f3d5150e6242f461894e28f8b004c00793e70e351f0e3e187c501e533d667a888ca82f4fa477041898312061c1a05401a3ba21da9ffc37d199e216442e85f111e123ee4228b5a88a723ec22989168a23206c40f87650a221daa9fcc81f0a9a152c81653f5800e2e629f5c8291ef94fa62a7854d00e14f7e45d88bd1582065c079496f90e20fe44b74239859e1cec11c53d5892206f48ae53cba62a2f0a9e4c38f198129261678747112a1dbc52453c78c5e2f0a60acc151b554f1642a88d8a1e343c45cc4ad197ce2f645f0877115a14f065158ef0a77f0ed459e53bd977a331e6638bb8a7770f5c8154d91971a3e6c5e94563817206a46c885629e1b439465a89d31cba3c329dbc847168239745b753b585fa4ece2aa85c2a757211c5d453a796862dc45db8e5d16194e7e6a483c5273b10041ff80f2878b352445f83c50d4e03ca4ffc9ff0d794bee97d89dca7232d2c5808b4516764dfc59e538f979e2dfc5f3937f8a56237a9bec90721cd181e2f38f270afe43e4064c0c900e10f8e30388a702f60a841f1527b830649ec038537b9afe28829b8cff515e144765d28b99172e040471a4fb19d822602668c55119a1060643986ed1f621e449b8824d0ec61d940798f2728a6154c93d938f02de0602843c63323ba3fba7e7cfcf1d0a0792471d2d900ee421a0f8c5490a8e01c440a881f08d64472036c1f100da238a6b7c48308ca12ea15fc0f3044235bc3ea82be91131bdc1108888a6db1bd424793698b3a1a449b2c5a122e216729b1c1870dc14d7e28784dea6bb20e4a15857ea6b720e49ad871a8a2b41ac99b87df0a2a16727a7cb1b0f622c4a2dfc5bf1e9d4d363759349837a3c0a183c307162e2e842e28b8e99631bcc7428cb0a68721dc5f6533393fe1fda97ec66f173147d65c3866f172529863868a60a1e3040435e50dd8faa03ca847cc8d0e6a341c0374f938e5e54543ef4f418aa615440384d07832e3e4a03ac8dd19b901ce3d88be280e301c403a807301e532c63ac872c986b1a34205414390de050c3144aa1843a16b2544c1ed068e3bcc65892e294f30e3c2f1885e91930d1c485483fa1e2178c0778815102e168486e859e8fdf17d463b47cb8c6e2f0a3cdcba10c6e2efa39fc7cb0f92)) (q (ReplayFast.packedGroup 6 0x2c745a7834d0fde2d2c1679317167e18dc59d8b3916a221ec1ee92a88a9f000402480d70a9e2c7c4c88845166d153e000804901ae150c2a5854d27d2208c40d8815103e26842a789d116ae2d4c5ad8b670c6e0d641e78a1d16be0f5c62f9359039e058c1d949d18002012406b89a10a9e21144e841a38e8e116c0d149d18a86152c2a68815103e26445d28bc316fe2fb431b83cf10f62f645108c5f12ce50824d0c8150fdd153e5b18991108a2f9a06bc5e30a86153c1bf80d6932320542f193168c830eec00085e30a86152c2a68815103e2d145958b730c820dfc5ae845d1a822f344c88bc910ae23344228bce93230d641e7887b178a28844b38fe718bd1906000858d8bc6205442e43cf9826365c51043bb8002205413ec38f2849068e3c190788003165c0008543173234ec5a28b0f017231142a583bb1a822f34029cd370ab90006193854300022e9440a93e90a9a152c1ae81a317862c6c6f789af14422e4c5f38fe9188a165c40f827d00a62f844848c8517da2f64a208b3718be0d7c0f08d5484fb1ebc193854300022e9440a93e90a9a152c1ae81a317862c6c6f789af144226c46178fe917ce2e4c622805317c2242494e8bed17b22374446858d2171014e2a194b3064e00045d2881527d215342a5835d03462f0c58d8def196a274c7f48b9317ce14ac35e89af1442117482c93431db21dbc2888bd8800320549f4854b0a860d74a598c450b2e208c00080530f5e4f4413e862d1a8223741e7427d972e4bf487889d312ba18242638c5a80a74bf4a59827d21e2274451488a7108a0f5c5ab837904460ce2000c81527d215342a58543064e0d740d194b3188a165c0008b0d00a609f636e8d4080a7152c5c28bbd0b0e014c7608b2880a714ac8728cb513a61b1c0d286bd0cf219ec4d88997110a2b7c54f8a590e8e43f422b805313223242029c053120a1ee413e4001902a4fa42a6854b0a860c9c1ae81a3188a10242cb8823103e3b04337862f2966071c76d8f3f14fe2afc51e8b1515fe3bc429589d513a6275c4d7895d110a19042ad912b0c12113422b800111ee268475d89149e7f19bc31780b91bde26d465a892913a61af47788b3106be00f408680db108a2d8c85d8d869db718bc3378edb160e2c8c1af90ed1dff078462f4edb8b3226d465a896d13a64f5c7788f3f160e37645914ec1871a2b769f48815007e290e2c6885c834752cc0e38ac7150e290c5a58b0116862cfc59e8b510a5618bc33790e715ba27544e989d7168e26bc4ae88850ab61574304844d08ae02dc057800111ee268448a8ebb03462c7275dc7470eee09f43db84d0988b165c19385430a96311422e8eba988b152c2a183270b2e0d746228fbf08ba3b04a048ba49d833504a598ec11db619bc77f90589db7413476d8b051e1a2de276dce5d10f6513c58a4ec19a824bf45d18f2121e131162a18597173234ec58780b90a962edc622892b9cfa3b6a1aec597064e150c9f4854b08ba35041ae8ebb12562c3c5cc8bb7179a21ec05c8d3b1d8124ae22e8d41296624ac5b68b09174a4bf47928ba29257117475d8d41281224ac5be8b192523416472e492b88ba3aec495866f1dff2dc49988b0c925711747df94b3038e3aec6a093a71dfe52dc6f7912b0ab61904495887b14fe113450d8a2511fe24f448389410c161b040d0813c9dff11746a08d369d7735045808b43168a2cfc5a88b4f0b8219bc7908eba86bb153c2a68815103e239c948858d06ba544477f4d55979e2e945e1803916350d76948858f1aaa150c2cb845d102a5304987854b1a820d745a28b3f167a2d1c9facd371f350d762a588152982150c61f859708ba4c3c193907f252216346a0854f0a9a4fa4411881b103e362c87995170e620fac0ea83b3026e4fd4337835d248f491c30553f5961e2e1c59593f517894a4640a8f888b3352cc872855b1bee2c422cbc81519da207c2cc85970d2a4d223efd4f5225916662cc85db064e153c9f48823102a207ca6a8c7925de21741c982170e5e537c3ef92911111537e9f48599102a176c42e8393042e207c411804700da4bbc63c854f29aa0d5c175825525234a449ac54d580f253522ccd3e91d0216642938fc0a9a7208c40f8e86a63735d4582931b160135d66ba835f06b62c826bacb3b06ca2c72352c6a51ae952fe58c8bcd21ca2e8aa5bcb6d16e64394582548997ca2df458c8bcd26fe2e429e3d3c7178d4d2e3b9910ea09b2f9458c8b4f179a3c345d147d98fae1f640794327a7d2208c40d94b7078a483c8268eb301e60c9c11181c8864f206ca5b83c5241e4134a6988cf119a2314a4485430a96153c2a68815103e0e4c1938fe318be1634a88504d8a9e153440f85970d4e22bc8264327a61e1e8c6a088c304a21ebc193884b269621dca5f8a211446278c4d7888500523ab46c854d3903652dc1e28543119a522402393e91046205440f9431007e085c03685970e5e3acc62e82eb04aa29ec793814182820ecaa5bd3e9296e22c4a6987758eea124474954d3a96e22c4a6988b30a9e4fa4426840129ab124407c85a2a9a7207c2c6872ca96f206c9cf4e4fa7d22054727803ea913206c468948893072d2c4c18b46a83b18bc6f78d9116224a7458353c7a96e2e727f4d3c7174928be51786e29f7f3efc5c044818a9a004c0088ef70bbe12041be859d0b42) (ReplayFast.packedGroup 6 0x2f8c4098815199e41e44e743bd80ce2f8c00b8bbd16620ef44098815102e209c414882b074641e45f28bd3173e2ebc4e786370622284c58a8dd9197244da509c37f0676039c07592551d350ef60338be3077a17ac54693171b0a32fc7948c92877b2cc40338be3002e2ef45cf83bd175e273c25f8b791b0a17dc2f88b1517920d946ee92c31696532c50981ed10da2f946228bd29bbb2ebc00b8bbd179219ac5cf862f162a06a42d3806717c623143608be513a633cc9444d8580ce2f8c4e784bf16f2005c42b931710ba23141bf8218877b019c5f185df077a35bc0bf916b28da45e442e8b4b118a41e483d81b91095360e0338be3108a2fd47f38b629adf0c040338be3173e0ef46b788c511a2233c5f28b7917924cc458a817f207620a4a0a948d237535be033916b17c50ef60338be322d6005c5de806717c6231446888cf1ade2f949058b791792288450d8a25135e259c49e89071b062cc46c283bd06020d6454a830317a60784414948d15f10ef60338be3002e2ef44628be5119e482c4688b79179235bc51089af12ce286c49e8a25120e360c5988d850bbe2d2c1de837320f60e242448f58877b005c5de806717c63f941de4d85892a019c5f18b9f175e273c3358fad0b5237a430486c109ca4c2c27981a91c8e2c54574837f074646126c1c495002e2ef40338be3035e0e8c5a59461070e32cc58a8ef70b4e06a46c28bae9adf019c5f188c5119e2f94905887697eb019c5f18843108a2ebc5b18a3d891245e474093e920f10ef651e8b3117a60e8c5cf83bd1792291477b8b8c948b18bc22d87411bb928f65a583a3173e0e1c77b83bd179218bc6c889af14423a844628fef17c90ef6467945a862b0c541c883bd0d433bdc30ec813102a41e21decb9f17ce178ca6894b1199e209c51e43158c3a2e7c58a83bd267e2f94350831517791a8696b8dee877b2e7c58a8b7926620ef230ec37d0d4113b622e8552835f2e345778aaf14d208a41808017177a18cc7f78a211446289c4d7896713e6243c2768bdb035e0d0c1c8838d06fa2c545bc8b63256e37bc0d4830d015602d45cf8411082a078472283db07b20b4c6cd90d512be2f4c4ab81e718ce1d520d7c017177a2e347f78a21135e2fd44b389370c662bbc53486b104520c0442e885f1fc6204c41588d117a62e7c5bc8a45162a010c6678b63256e02ac423926b026a04c45d781af24aa3512276c017177a2e347f78a21135e2fd44b3893715de29a4358822910d235bc42e885f1fc6204c41588d117a62e7c5bc8a45162a010c15681e1061a333c5b142ad84b6095c51a82ad0c3a1dac74284ec9adf005c358887507220e345bc817f04312fd62fb85eb162a37bc5cf41618a8a017c2bd857f02c201f253bc0cf24d528ee2ea8cb28297457c0a547698c96179c4158689296232cc3b445538baa20ac671885d084b0e3447840a59ea20292175cbe117b22fb42118e1c8497373c21292dc814b04ac624806b0bd6011c2ea80a5071a154c084cafd17e902960958c4900d617ac02385e70baa20ac22e80170aa62bf451d88550212092c052810885c31cfc39940a5808e0954170805f0a8a3c9c052872f217a1cc439f843f10e645a2052cd4724fe0292125c24b05633aa4810410995fa011c6c1828d05d601ec1588109085528ee42c820911e1287e1be904c8aa701ac095821d0aa5188ea078b0316720d6c5a9420984b2095c57e82e1041118562ea8fc68aa71754124440796ba42d45ac406b825620ac42e837d00d6101c124c0171f8d044e7a3887880d704ac035882b10ae117400b885d071a044c47888011ade151439f87c904920a9e4398a76849304ac035882b10ae117400b885d071a23c44008d6f0e7e15140cb8191049218547358d26849315142bd814b90e601f2089c06b025620ac6598c490a8a41849f8864b22be3b44757406b825620ac42e838d08ba32cc42b8545002e0a9c035824901e6044c397872d042e091c24180710296154c325868f0c45154e00b882b10ae11744788553095e53b4404455380e215142c0809b1ea5092624387330492130c299853511e1044e2a980f280d70a9c0958cb31892005c03d821b02261cbc40c8d4700d6414451d406b8a8a20ac83093f10c96457c03542a78256101c153807b143d101e415885d06fa32cc62480170a3e1a243258768854f04ac415885d06fa0e3422e8cb31892151400b82a71032208437a8553080e11bc2c090e1a2be2bc22a9cd470dee208440c814b0aa6065c89242a78a8a1cbc3968217054e01e42498c3125490a9e00b80f3054e06f4246928f00e131264158c48a177152c2f180ed24ad41e6a498d44a0af0df46678ad51dee4e24023904da406373c14582088f3b1cbc123880c8aa7154c00880790f393f9e1be8ccf10b93efe2f8804685eb0bcc17a4f3f98be07447aa4c97974a2f845f38bcf16362e4c5ec8c97166d23265a28bc5170e23245ae4edb908a526c5af4ebb885609526a3c6f50dee01c2648c48f2081316e45f8d4709ea10040794c45918a1bac8708c72897b1d1c1678771097a475a51ec84516aa2d8c82b8b6693a32f9c5f68b9317b216f476c49a181e603b42d140d780024fa4411837f01ae363c0244991803254145ec454f80022054a58845d0002012406b86410776178c2a1854b102a153c59c8b3b1686))) (q (q (ReplayFast.packedGroup 6 0x3bca826c0e7162940f65838b0f1c3e43a2804c55717ce179ca1e8da69f07057c5e1879717da1dbc7bd943915193dee3c38b1b17da2e9431b8f7b16fe4dec43b4f7b8f0e0de47f28c0715d93d5e05c85c5261534eea598d3b173125de5a28b0f017225da6a8cd51296d0aa65be8b6f05523fba05ecb4317822d6c5b880bd11013d4e58f90b716a93cc6832859c9c4b48d474a80089bff21a44688dff1e5e389435380089e5f21a44688dff117622fc3eb83f700113ca606b8c8c9e0f066c20a4ed19faa39ba762cbcd16fa06a458c4eaf8b123ab45b5421984322de2754c0cd0bde04b270cc8691c62101470c4e9b905219643034e83a07a2c14590835316a5391e4238b5c83bf07ec0ef4ac5958a412403846e58dc221543724e1f961e19bc5864e1da37e2f3a6f6c86f22ea45bc0384ddd8c7e4392212c82910ba10944464dd9a2124d844784d87a09e35da6c1c1f5201131064148c4082bf057c6c1812a82bf057c9508791002e057c3348f510ede361c6c1806717c62f2c5a68ba11d4e18fc51289071de22e3c01b83b716f64cc458b915b1415360e64d814710de1e6441a8d829b0f1e5c6c2c06717d1360e2a2805f0c52136452ac2ff1ef9057e64d814710de005c3cc938302be05c452a862485ff0bf417f4d7781e61f4c1194ca38b0e1ac43358ca30b9135be3d78ee89aa74b5c9854d2381de348a6a3c2f11ef5331606686530afd32f605594d69947005c5de4c8d90e22fe2626cab508dd1eae1a68f308cbb219c1e18a4d0cba1eaa5ffc63f1a6e16ca073c0e701a92bd68498471911a50dc41486eb159a17bc6bb945321864f9a073c47106fe039a238c471139d039e4368e2305ee0ff4112833b01ce03ac92a8e831f06387c39649c390da4e7a238c0d50bc63e1c2388a2b01aa2e342f18be51386217c44682b510ae338c1c88bd30f462f6c4258ded173e4f945e449c397ca11c451580d5002e2ef42f188cf179218cc43d8a21135e2bd41c88fe3138636445cf4af59c422d2c0d78b6317ca11c451580d5002e2ef44688b79068a233c5e486330b1e0784a6b80ab17fe178c598804903da2f4c414858d0e36317c9ea8f99210605aca3c812d20621f4457a85cc97ff38845a580d5002e2ef42f188130dd652c442e8857262e2f4c5988343118a2f240f68be517f718cc2c74a2ba22a41e4074c0e91f05220e2f1838f27dd07160e2887327aa3a2424793648e2718b489e458d8026123c89744718bc6207c40a85430a9a52c42c6834307120e3c23880d5111a2d2c5cf8315118a233c62f8be5226a16560f0858f9e5e21ea238cb4b1662150c5cf854b177a205440f8bd303da035418a8b8d0a9e1e8c22d862f0b7a32f218ad16b1a8a4c5c462948c81ab019c5f18be7108621145d78b6301aa06be1bf80ef035e208c6c393e8835f0dfc2f190d717fe124418a8197035e2084a45431599462fea0d7c5e317fe124486b81972916313417c82fb211d03565f3884516c6210c5d781af00ce2f8c06a83150002323437583fb06d30b24a8a81bd06d1118e23183f10e624d241b4431581aa2f9c4228b6300ce2f8c18a841b25850da619b92f8862b0c545f3884516c6210c5d7806717c6176c6af4315962a2de40d78b8d06d22e7c2e28bc903522f245f3806717c60da45cf812b07822ef45f2920b0cde28ac36040d586d22f9c4228b6310862ebc0338be30b2a176c18a882d06e60bbc18d8d092422328c946858f0446351c06a8c5504024b0c79383c90e250c565f38843175e019c5f185950bb62f242388369173e06bc5c68b150b8a21145b18b4b191a02e418a86eb16623a0420c844b0abe26d44b691908b2b11c45f3884516c6210c5d781af00ce2f8c6af8001191a16742d086eb258d11c65f3884516c6019c5f185951abe165458a847106d22e7c5f38843175e06bc0338be31696000405c8883191b019c5f18be710862ebc0d7800116960da45cf884516c6415c9eb4883969621145b18843175e019c5f188290dd63afc7f1888d21a61c641a193890ede220c93a8be48b2b2f9c4218baf091e0da45cf884516c606bc0338be30bb616545e48fc11a1232345a58ec5062a1ca47aa93d688e32f9c4218baf091e0da44228b63035e019c5f1844b08e220a43758ebf18be078466285951f8234247aa4cc586d22e7c0d78b8d0b8a2f9c4228b6300ce2f8c7f18d5f06862d2c05c8cc51de531fe0f6835f1e2a253411e4bfb991a166c7e0436997ce210c5d7854300ce2f8c2ea884516c60da407a8c690b42144c5fd87291d8a065c88d4bfb97ce210c5d7854300ce2f8c2ea884516c60da407a85a118d2144c17d882b10ba0de442b8ae51e0e1a5463f4ae5832e0b221b4cbe710862ebc2a1806717c617544228b631a8e4f549b28c8d04461cbc5728c6906d23f02572cbe71a8e21145b18843175e150c0338be30baa4f549b28c8d04461cbc17c848f105621741bf8d5f15ca06bc1bc885701ee166c99e851508de07e45fd8c7f9eae23c20d7c06717c606bc5f38843108a2ebc5b185df0912360c63f854301ea351c83c4cb98c66284a622d1171e86198a509c87b077b354c54a41af892a019c5f183bd142631142ef848902fe51b422e8cb3007e2f245f28b4b27d206bc6b78ee3109531161de806717c6284c7ce8b7928c2273c6c2914d240a17c46ee4a1380ce) (ReplayFast.packedGroup 6 0x1e043bc94c4a7db1de45e353e5975a1de45d553c9973a1de45cd53c397161de45c4529591ce4a5442c53a7802e2fb21f7c3ef07e203ca9cfd4bb168d4dee589877916214db629a8804a6bf23543e393c2a6b74d6c0c6800ea6b742fc0c68010a6b31744248859c9bd737ac19c4e9190263514244881529223a420bdc489102a204c0bd48eb902614e44758e7f0e7e08ca91ec817102648f2990c8db25cd4c3e1bf9184a5bf02e449552c79fda274a954c31b20ad48ee1be923a8c330de430c455f999e3a1c2af92d305f20bbc0238a1e95bb177c8b5848911d23d64022838d15ba21744099078a54b3f94a2f838d00894a863758feca51f17d4976528d9fda274c08d4cf59052239c67a5289a0da1cba942c82b10ae11ac4cf8803098949ae4658eeca4af4dfc8f4c0dd13ad44fe0f892089bdb1bcc6f650c78bd611ac8be500f9056179c6754ff98156163c0f08d9a9a3b179c18c82010e2a3bb49144cf790561c6c9ad820103f63a6a517c37305de088c5174c6786ca3a62627c2ef10564e2441286f500e128be19c8c7b1453064c07d4a09984a0d024f6c5b901b926a62f7934093171d1c44a492590de37b40c184d9037a45a43544905839a080a480c54b20f1157e17d8c4e81bb0d9401e86eb12a2403c8638f0a815f0374057831d8abe0c7408648ed83c2530a453c82918ed223e377807090cf29bc78f937e9083233490247618bee4f22260c5df1966011466c8ef90912357c2608f5923d21b442a18f008a5f11847fc852e8ebf1a540768d1c845f2184117475397e6385a342c1d50ec9148634b88be899f1c1c38281e708a50f8e37a86f7208d09de40d8819091205ee2ec9368827700d405bc13f0151002e005886d1411002e05b8873177e21c45ee886d17d6219c5f48be302f604ec00585d30ba22e3c1b78bca82772f8c13b8b8f0d461d1c1f1400b97c6219c5f4886d17d621c45ee800b171e05ec3b987b115662bcc09d868517aa21dc6d88de31442288c50d852113c622144f98a290ad61fcc96f8c53039609e414c8c67099e256c45383b700d20f845bd468597c6219c5f4887117ba1dcc4368beb0f620f8c98e89ec87c721c44368819166601fc75f83f91f250dbe3b987b1221d04ee005817b016e219c5f4887310e221b45f1881b102218b4842857f06de04ec1db88ed145e0f8c36f913f0d22031c07793a11f810f8e29e85070d2238ca1b7c811103618b42bd844b10ce2fa44388bdd0ee61d82005c17b016e2f8c4338be910e22f743b9886d17d61ec440d881110320dbc5ea848917fa4464022800b0c5a15ec22583b710810dbe40d8ee284ef174c40d881924121d7a0bdc86d19ed04ee2e8848f11164d7c71940b797c604ec05b887117ba21cc5df886d17d6219c5f4884317622e843b9881b1a1e05ec334866f1796304448e8b8f162e0c1c3a38fb1166602ac05c836f169905ee4398bbf10e22f744368beb0f62219c5f487730f36242451189f30ea2133426584c90ea6343c42280b70dfa286c5148843176224f44428a21135e2e845598af31036182c453817b07c60f5c1508ebf124a2414599898b13521d1c1678b8f08c21fdc88c855b0a5a1ac42df40b790e22f744398bbf10da2fac4338be90f36242450d8a2910862ec449e8a2313e622143b987b115662bcc6d88901171e148405b860b0c1221144538d0f07ae1d4c75f888e816f219c5f4887117ba21b45f587b10ee621cc3cd8db112022e3c2958bcb1212288c44287f3177e210c5d889f3174229b45598af3103619a43428d0f0ea61d4413b829921aa247458b8307016e3ec248ec5dd21ad24064398bbf10da2fac4218bb110362404334866f18222f2a480c87117ba21cc5df886d17d6219c5f4879b1212286c5148843176224f451189f3110a1dcc3d88ab315e620643058609108a132c687875317fa223e1f18ead166504ee4388bdd17c621cc5df886d17d6219c5f4879b1212286c4218bb1127a288c4f988851442278c5d087730f6229b45598af317aa4b7c94e8c53171e1324266875f0e0e1c143f981cb04f2319c14c895b099e2474480813b0c151d7e4368be317d620643af8bfd111d490e4629320a41705444124e499c9215728c8cbcd0a562f928bac5b12485158e2e085628b0b4fa42c2460782a2181a50ec359143934f60098d3ca2b751549f64f318a9a3cc274dc1511d3543e61ad8ef28bff17fc5f74d8f85f2363a693c1491a4d3dde9f48f7683bf0bcc0ef4cc58a8a331250bc54d26d915462a88a169e6b3cd417f496f85ee25ba772c7d11dc927d62a390f88a930654a8442fb93ea032a0a8c54705f5032e17c815080e3032c0384145828a01c209fc13f00e105260a4807081eb03d403840c3818601c2063c0c700e103160628070829f053c038409b813601c2053c0a700e1027604e807085f715240384099813201c20a8c2fb00e1028e051807081230244038401180220542007c00f02a103e600780f881f7003c07d4ec1835e0c6c76083792476415a89ec365250944d624285e10b4544ae7f280d6a23718bca1450f188d22952517c659247e059c51750eda85615f2874c0cd0cb211ac2be50c397862da45d28b7f0c6e0d142c750b796822e9c58580b91f6142d65e08bcd0cd62eca847c0e70431419681e8b1aa0a319ac295929f0d8a18cc762504f83c2)) (q (ReplayFast.packedGroup 6 0x1b542ed8f5119c6397c365865918d245748f591db0b01397e88b91db1cbd3f767298b509cbf1b547a8923f0bb605b45524e5397da2f64176c2ed17cd2a969a08e131eed1b5671082ea8cbf1e0c4b242ed879e2cda175c41725de4b4ca3d84170bb6040c358854f057e4bbc42e92d32962197c36a87a305d6211481d42eb96a22cdc0f682ed05d51b565ec88451549197e42582ed90e2285c3798e88857f1ac42a785db10ae1bac9b48a17092214f415f865f0d963bb42cf80ed05da173232fc5db10ba1bac50b86b10a9e4da42488f990cbe033406386951e4e0bb60fc9176857f176c42e94d10dd6285c358854f26d2124429e8fdd10ae4bbc67680491eaa317c0fc81cd05da1cbc15f865f0daa166c096816d1911197e2ed859f02321b9215fc6eb18be074441281f90cbe11b42cf8e5f0e32394c15f87a89fbb176c3448d290232045437291df1bbe11b49a84e53857a394a7a5d35316d50bce41682f32765337637588290f8e4ce485c8245186236b2628d3fb16020d4c59c49eba7ce278403d80770442409c22a843721a5278686293e6919f2c3405c8b96882f233c4368c5b082e1a5a4ecc5db23c5134e379882b05ee3234438805902a2278413884d3127603cc3928fc092af1bd407a42099ea20df410e820890d701ac4158666875f0fa41d7406b806a2d7c03588e71056340c6438cdd163e2d547128b38894334949bc406b877a128403594f88f7b19a48ae474b9a4a33cc382887708962762035c4a1068601ac5a983bd16062a2c5238b6116be1f8401a8229070e2ce43a5871116b91d2e0d4877d10f228845118a2713c6259c90b89f3121e1c147ee81e72052226420a895f053a255c47b843310d518564218b5880d701ac250c82b10b22174466861480d72d4c1de8b03006a0d0ca7c806b16aa1c440528b5d16b6172c0d486331fde496c5108a25094224dc483810f0d82036c3348c69080d01ae1de94f9105644a42f58b6910ae00d41c38b3916a621e4513890f092a2c0c3f088e516ba40a41ef83e104522a2c5658b6116be21243a5806b13d62d6c3de8921099631421dec035020636745af8f4b25ca2d4c991839107122c7c55483bd10f140ee081839107122c7c4b28aa89e9736745af8103006a2d54991839107122c7c5548e258e8225926cec37f264536065c48b2312ca2cf26acc0a3013a04c268ac691285d344e34a8d80985730ac43d46c9919a49b443686a51c49147e4158a3b2962147a01ac875006a3d2c81d86c90f8e50e2364c875006a3d2c3649438987b20ac2f788568d9340ec43a80670d161dbc46688050b2723344368c5b0a124f7a136c7c711a621b45608697117500d613693e510ea00d4a2d435d8a261434310403586ba00d424a903b0ede1b246898593119a07cc40288071032204428982e30856353c9d246c986ba4852136c35d10ea09b424780cb0d9230f47a39215064640646ac4c3d84da123c06586c9187a03dc1a0821d0e523f049f4833b00ee12441ae8035092a40ec43a8d9d035e0de4731937b23624fb48d281a90b96214442a8d150b3e3cec3348caa9b3b21d46ce4c3d8d9209b424780cb20763094a1083408d93149c136c35d0e661dbc81d835d1d264fa483393c3187a4fb42d085a51a0e1b248d88875044a01bc1368509100a23bc0d78f510baa4dec9cf933127914f0e74980f5066e1bd439a4c3d9a0e16942d08691187a0abc079536d8d221a5407945859d26324407a8584a0cf40ec1ae883d0d923a4c9f4876f10ea019c3458c910e5a1ccc07a90b1044a16849cd8855100d20f610e87328d930d74749942906ba3a4c9f4903b0ede21d42d286c907de0fcc2848f47107a1a2c47388048d9321d417b833b06f21b226cec83d0d150d7643a86c920761cfc6ce93e501ee00d424a81af1ea20d749bd939f1cc64fb417b83fb06760d041bc872b2362168499885d52791407666788589b3b21d4a46903a8b0b1ccc1128584806b344c81d80350f924f0c6ce88130a6a121c3b7936d203a3d44a1b88e7261e4e7c9f691b126f6011499884c30bd64f2201ad3c320ce4f9481d8875006a120c820948d8f8e516aa1bcc6d286e01124dcc73f00de1cca01ac0cb278600d44dc546da7362022a1bc8e506fe3fda01ac0351a264c3c1bf881306760fec1644d1390ea1b224dcd3c310ea4dec4dc86c920ce4f949f6903b10ea3d449cf8d132252516a689d3c90c7e34dc6ee49b9a076407402288751a261b2201ad06710ea407481d803508ee121c241943726f6011410780670d1626e4689c5f10a721c4468949b981b64f9443a93ed181e16d4a368f3b0cd618cc4dc858aa8db04ac43985451c7950de0758c47271500d6833903b1d0250dc01a90410f8e4f9443a945b90863d1aa1bd03b1d021cfc3968733208220644108225066e42fc8925067a0761224740906701ee50da833c87509123a049f485a10bbe1b2280ed03b10ea1dbc80e837d0d91407610e901d05f63f346d5819301e61cfc1579067220a12dc4044661903a1982a29c69f0d3603ca9d2c6672349164e46693a50f8e03f467e8805080a14242c9544181723922a1cc8451e8d50de39f9429992203d2a10c48f092203dc62380f4a69330042d040e9980216842ce80ed01d24d22600c81f18024fa2245c48f0922122aa07c48f01954fb69f68bc4a7df) (q (ReplayFast.packedGroup 6 0x2bfc59381af201632f47a9445983d6126c22c86b39b0218cc5dc84bd1685126e5b8863316f907ae0f58b7516fa2dac9758b3a83d70b3c0f5845997ae2e4425e8b4e83d736040ceced11211024e01e8365059e470444d845908b628845118a2713c624dc442890f0ad6225490c81eb0936240c48b892f1812067404944ff809213fc59a8b2916462cb45908633184629bc5928a251466241c9bf8afe89ff212c024878d14e22bdc5e08bd717222df4522852b13162e8c4fe8a03140a28cc4a78995120e243c52f8b191e16522487786b303d618d431884ff19a91e361808049121a39f431986450c8618fc5198adf14b22dc45c28bb9161a14ac4c58365035200f42e589fd13f624dc679878d214a024a486c049121a2dd45b88b6b159e2a3c5228a6f0a562db45108a25146626544838b05253e439c871898f8ce2263a486c2cf14c229dc4868b85171251f45374a7796222c345838a6f0a563f544c54a61859e20b40248389146634fc5108a23144e278c4d78885121e298444a8e6f269e2e145c4856b03c207ac53b8f2d0156365253bc2cf1cde2a4c44a8bf1035e3d4c1a68e3f28cd28ce1c485ef146629da433cbd120b62eec4338b768bf321b42fc4cad8ce21b0a632ce530745313e31b863c95a3313c83f8ad105de0dcc5178cac989f179c7298d5f0841271e32186450a56279c692890713f61ddc48b940d033d074e62781d28a9b21bc41582f724fa20ac2a2886f191a45bc93d814f12de18a471680f31a36187a1e4c5db0a9a3c042d0869527c5040682b85d502022e5c5de89c712120f245dd89d51e51271e2ef8101170a2f0c5de85d5172e2ca46dc8a23144a22144838f2917761dcc11543c98b4e04045de85df170a2ca43a38db90a56178c586803d132a12b422585db10ea17549de882920ae21dc484876f17761bb438c41019b72415c2ea85db0bc6177c2d389c702022c6c70f8b1516123c84778410181aa169c2ea85df0bc6176c82b8db9138e04042258c650d1a3e343348d6310522cdc3a3803d0baa2e9429585a7135e253c4ca8def261612ac5a880ab08ee0bbc1b9932b064207847858b7f0792536a7c6cf2121cd31962958f211c69271e5c691f517262e045838f8d1e421b040d48b6b138e26bc6f793be938f271c510890914de31927c6c101218a2e02080d0c5161204045cf8b25223a1d1c7c650c59a6e156a794cdb920ae178c2ed85df20ca2ef45c2937f16e221d42ea93bd0dda20a479483790dda20a42ea85e30c9938ee9c78b9298cb19bc3048e3521ce139421984f308c231942684dbb944228944d789070aba44726dcc5db179236e43b98bc70b0e1e0c6dd86ed1052177c79485d50bb62f246dc8773178e161c3c18dbb0dda20a42f183730c9b19349f48c8c9b73176c2ea8b9920ae21d42f185df0b4e36e4891812b176e3ec471d8c3911e24b0a71dc877144226bc5cc8fb10ab63d7461c844b10521bb438c83c9193536e62ed8bc90baa415c43b8a23110a161c6dc8b2b0e8e3ab45b985e31732169c71d8bb71f620ed461c50578baa176c0958e7c924b1efc3b242dba4764aa2125cccf06fa2b54a69938910b2087447882db0496287c37589251f253d2e40b88230af5148646b8fab0a413bf609b860e98ff0f8477e4a4b8e1607b48a58b30842717542a1882910ea084c52589f5208e15fa109c5d50a8620a42cf85a10a2631fc2358469008e1bac4468ae5042615fc064809b1e4e3b8445588f11cc603cc7b590c4842720a4109866311e20174a3c9235115e1c6c2e7820298ff150c2ea859f105215ec7a182130cc5292e2a18829149616047a19341208d292e43a8a4b18dd318e5898bc717163c849bf4a4b88d211ac4148eed042645dc8ae47218e4208046314721906a1c8419042d58fe21fec13d829f1ff90a6e335867524c90906180889f242621145a99057164207b40d7804526362c145258acf0fc211745be8f4b11ca2dcc54c8b6d1056175442e923116d61d0401e8f1518fe253410682410b5a0a6c5bb858f0efa191432182d4a463324c24484c3065e20043994f4ba2d6338c7a55057835e48c4a699056a87321cc0958545105620924dfc82d137d50de6a2881f1455393610f8e4d101150be869871f0e3207343fe872ea8532dcc00b8b7116f214ac41486eb0b962c8401e8103092a012485c84770956265c4eb905116de3244a1482f505ae06e64148543037150a6414832727cb0bfc16b472190421c84a2a488f8de2223a9e4cb1f16aa4c1c5a953a590da0eca9cfc87307654d366a0887aa22b44542f080ed269a16729bdc2ff07cd4906098816724814d4e4368e88824728ac9a885e3111a3f8c375859f0d4e48d445788ab0e5e3b8483682210136048a9a8c5e318ee0afa875d0eb018d4ce653982fea42f22ec45e83ff246938ee2ea812a864b2cec1c98b39163a52749778b411c762c0459d9217167a00f41d18017082e22445a18b45169606a42e582cf0e8e4ce42ea8b3f0c5e4e444ea89dd126e253c487810f1d320c948775339874622445a58417168a005c5a18fe310b62d1c4628b4f0f0618cc48652ef908e2ce290bc3a310ba177c8efc847168146c65de904d1bde2d2a036c1f90de2011c7f1871b07260a3c903821700d945de02389df01ea43163758fe3204a10ac1c9821b20cf07f412a4e5f8a86) (ReplayFast.packedGroup 6 0x241c1ff8bdf20b629bc9bf8bd123762e2a1ffc11b17c2105c3d788c51852215c8b586690b4e4f72143c87b200a416a098c7ed0c6621ec51089af13c6190c3d78c3719222614098873321720ffc91a828723024574589941d16110ffe17f8a1b127a21b41d583ff056619a468041318f5e30dc4c28c91082e18cc43d8a25120e288c442864310da485c00b87b90922122407983ab07fe406433485910b3604c440986eb0dee1ca442e884b14ca52c402487a31b0229143c68ef1173929965888b07008e0e4c24f87391cde07848a741318f5e324417f87b91d121cbc415882910a2086c9b8884b0f460124098878d1625261640f93e90e5a1cbc24892248fdb105c3218633002e1ee43d783a316022cec5a48e9d192252c4a1b82ff163a2cf44c2874713f607ac67982d70a8634fa321c63310da1ee43d781030fda292c3218b3b03522994534d29313a5299620b93910d82177c2448d450cd2207c2ce46438f7221b43198a4b0f5e24245108a25144e26bc483890f1bde1b0c5b685d50a86190c87386691186167424894628d870d6c3614a4b96922ddc43d835b14951fb643687b90b4e17042e587ed19d2190c1a18b7710f6292e5128a27120e243c36147ed8f5e2e046a28489103e45e4979859c8c8733a41a187b9020621b43d78909144a289c483890f0c860e4c3618b6b25e63b52361c7af0352104420a83d70fda230c33486c28c8720ac43687af07fa190a3dcc11b0f5e41345f38017082e2ef45e487b917ca18cc7a88b4b14ca29a45248b79035221ec5108a2513c6241c9988b9f105633a42ea9183242a19a4360905d0b96146c5c684c5218e112c4258a4b17a529a65ed811b17ce3d443d787b917ca2d2c00b8bbd082e2f24319904d15de29a45578b6306923ba45bc92b7035221ec43680b50b1e30ac50d8a2707ae0f641ed893d121e230c722866921aa1822532c7af0f72005c20b80e71dd20862524c8d107e612fc40888bc83730bc4436882d082e06e477047e581b604dc05447e3905a337a3dcd243197a0ff44e747b7a2f23512321c2f7192217542a185c301ea349c50485a084974de4598411b8236227c06a411b8f62129c3d8811b035e4a5a09ec9d310524a8208dc7b102362f1c09e824b1abe176c253c8431759092e3d89296827b04f49e887b108ba2f7c25386370495129e09e93d1113e3d3c21080b90f6211745ef84a706be38a2253c13d27a2227c7a787b102362f1c22e8bdf165e129c7b8910b11d244047ed885f1a22176c73044a78f62346a09ec7b102362f1c41585e710ba346c3db87b90f622aac575845d17be227c7a7811b178e403c885882b0bce21741a186430842129c43d8a27121e31fc48d89431442259c9008a1b127a08a416783cf143a0e4c90c910d114a04f437582f72872182c66a46438f62046c5e3882b0bce190c42e44a790561ec408d8bc70bce2174253864386e64a5a253c62d10561ec408d8bc70bce21741a1900f2216227c7a7845d17be2bac5328aab0f6e1ee421084a71442289c4b3890f0c86335431c8c7f0c76531c60492a307ba3e447ef464390564fc40a59060894f1ec422e8bdf10561ebc43c8eb10ede1f943f190b90dd6267c7b784770e5e1c6c717844b048a07845978f0b007a129a08dc89f1e9e1ec422e8bdf0d62365408d89d513a626bc4ca8cf30c8621e441587b108ba2f7c3d7876f006a1f943f18f6f2172267c2258477231638ba321c12b278d046e3d8845d17be227c6ca84211e9e292488586b102364f448d580b910862eb43218ec116c21f9e1a48e288c871ebc3d8845d17be227c7a7811b27a217046ca84210d62210c5d68c91017229248858643006a1bac9528af90e5e07347aa46439f62092e0958bba8237227c6ca84211e9e1ec422e8bdf02362cbc022824b1096344439d89648497227c21087b1165e0d7c22e8bdf0d622bac5328aab0f6e1ee43d790b90dd6431c23b872f1c5e433410685cb0e8e00f42558993133633cc4aa8fb9236608fc0cf87e70cf621dc32194c6823720ac44f8f4f1492442c35887b108ba2f7c1c684ed10ba2a345d685a7008e433408d862d20b6092c6f24d95913e3d3c52483b5221536463a382cb0f1239ba524c6b10f62117444f840911e2292421092c3252d29263d88d91165e227c22e86b1081223c45ef83cf219e4cc488691e512f625f49e8888d190e1bac4a78995110a169c71790cd1491364644f845d0d62102447887b117be08a4750842126624f4441588591a3721147ef4cd5977a1ec45dd4cbd918a218490b4c61910a262a53bc62f1b2129861d68b82948b17bc92880c7025928161fe9242931f18cc43b866f26fa2892497c5cb0cd645cc8bf447d870a20ac59a8bd713c6475c5a793f30baa2ecc23e8e72921b2434204852b0c6624bc5538b11070a34fc5cd8a21144a16f44d789070d7a1b1c796867118c124be31988d114de291424f8a2503da241c94f892f070a44ec9f98b00925f2cfc5848d331729243620b8bb717722c346118385172d11f61c188d1121910c601e852b0c6624245108a25132a241c25590fd21464a7c87393ad0862263c23e490d87e6355c51788c1032a3ae48ad489b9056226a481c5e72495226e72f8fc68f1b116459a8b2916462cb45908b1d0c663fbc6118de314462894592844b110a241c415937f253e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b408d87af1726292453040938f461ee408d87af007a024c0d28d6f17c2448c5a8852b0b9601d41c18bed04fa1cb423b84ab1d6e264a13ec8210dee1bd403889da834b2f643f18b468127046c3d780931dd22f62049c7af034a327c524809322450696036810b08ba024a085ce471751024e0f687a300da1ee408d8093021618cc24f410b8f5e3ba45f64093a1ee024c9d38bc0812707b43d78ee917c22aec53a8bb50f6a1ecc8eb89c7093d01b6036810b0126064e2138ce28127064c036810b071e0de456e8093071a046c3d78ee9192d064e036810b071e0de456e838d0706024c08d8417201e34445c98b1b174a2da45a88a89166d042e03686a1021623a42ed885e821733a4036933f01261ebc648811b14222344a11885f1026204439689ad1b81024e036882904fa1ebc0368093105233b48dd86eb19221ee408d810b19c633a4468838d17c22e4c8918bed16362cdc3da87b30b961d1c2188bc302f30bfca1c410b8f5e01b404986eb0e5e20a467691bb0dfa161c3dc811b1a76042ca118be1157629d457d8b9322462fb470e8b1b174a1ed43d9852b121228845118a25135e22144838ef10d8e05e40d289211236272c3438def1a16472c22589151b224882085c38320d9024e375872f11ba4cfc03a8ce320d901b622e806d02163f8c2ed88290f5e3f6c0498c9127ca23c2091cb7717162f1c9bf8b12821701b467481231026509442c885d0bb6177c0858017118a3504425819313ce30bc4838a230d65064e0368ce90246204ca12885910ba176c2ef810b002e23144258d410f6e1ee40c982d70b4e00a41908b9d17a22e2c6118bde864335041908ba316122db45cd8b811d6e274c9bf43218f6e1bdc41088130c4e46d42ae8877015628945138a9d0642241c487831b03c20c9c5aa8b0717120d3c0d4856b0fd61052193cc2326fe2c4216bc84b05ae260c9e34193909635043db830105ae1fb2085c06d0246204c42e85df0215048e0368ce90f72046c3d78d450246217441383a303262f845c98bed00321d0a0c9c06d024621741d18827105a20443d7872d09223514397809319d21ee400b841703261a9c91a9171184a086c0248327248204ca193cd4110960b5c3db8c3f00524f1ca0e864283271cb4248859f1186064c16441238f5e3514396806d19d2324408d85db135a048c4088827109e22ec50841238f5e3514036809319224dec085c5db00da33a408d809788ba2842049c81f102a290c396406d8f721ebc1ff87b50f66048c22e806d002e105c0498d41012e207c9f4872f1a8a085c0e6832715f2212c3d184ff0f6e3d7204bc0930f5e042c04b88678dd64a2204bc10b00da105c22e80170126350409183ff0f721ebc42582d7012e166c4c187b70fdb00a42cc86428f6f32d44d789d314421ace43b94888c8734ec5d18b0916da4d3c92e459ba5e6460204bc12308ba01b400b84170126042c42582d707fe1ee43d780450726025c1c0878d0912177c63a918085af35044f38c2f1986288c43b8bc1179a2d3c58c8def1745042e036841708ba005c0498d4102461ee41ff87b30f6a1ebc416838705ae212c260810b0f4630bc27f8a2310ee2f3216bcc9128aa20b416b410b870e20b4049806d082e005c22e81230f720ffc3d987b5098200a43d184fe8127117403681230f5e324467180931032208437586f702161ccc244815d0132411c0388c6911662bc20aec5430baa20ac93f858082171bdc37585430baa20ac20b87290b3a3ddc91a85810436011465f846e812720ac2ea806d0a861ebc648935280db117409183ff0f5e32443dc811b17da2c6c2cd85db012620ac67185430216397c37590b90e5e4f5429e815d18d20cbc32191d9247e3bb4036821326ba33da036c82b21be4d740364643865e20ac8238f05039a061c6d685790dc90576365869502ba48fc612821b044201c41c9410b9a8a324c76a83e30d9648fa049c11b0f720ffc22e81231636166c2ed87af11b21edc08d845d0f720ffc0918b1b0b36176c46c864110a22cdc5d28bed19962dfc3d78c911726171404986eb21722be406e872f039a288c83693e910ee042c31b8fa681271ee408d83ff08ba048c58d859b0bb6236459b8b930e8e2e945f68ccb16fe2bec53a8abb0f661ed46888e53189e024a320c857111a31922cdcbed11e245ac6718e1d12123c7c71d4459817238120f5c4ab191e3a62091c45d0bc60e241c887af286e046c0918b511ca620a49a8813191e22232091c7af286e0e44024838907fe32443dc8017082e04c45be8b7316d62c843b9874708b220a40914131882e1ebca1b839100920e241ff8c910f7221240988bcd17222d3c59a84bd17ae4154091c6eb21721cbc248906d0a86048c07692250b9904c620b85e307120e443d7943719221ee40988641168a2cac1e78bc510521bac9a9413187fe1ee43b9801707120e443d79437192221b44e18c3705fe04c44288985170a2ca477087470d6607aa1ffc11b17c2005c20b8bbb178e0ffc1c485e31f0e04c45ef43ff8f72046c5f0841707fe166ca558bde8b372c4c5e3801716ee1ebc82d8c63149620646a243ff96261ee408d8be1082e2f1c00b8b770f5e20b41c3907b165e0b3c1ff91a907ae490c0dc8bdf0982219c5c543ff9626046c5f08417178e005c5dd8b770f721ebc4bc897f19e6) (ReplayFast.packedGroup 6 0x1ec03693748c4f20841a090b10e52215463a44058f5e1cbc76f82330446455a1e5c813102210c476f823310a2101475588c2864f025c03687b902361ebc31383270cee28145ef83cb10262044396872f1dbe08cc2418223080a349a1e5ca49140a2df49878ec50d0e2a342f5914d06860dcc8c18b35169e431c5eb91d703da27a44aa921505ee0ff411c83cb041a303c1a04687979a4c3c58c85b5216a2e8c6a086ad24ce27745a7890f219e2cd492c92dc8cef046c2dc4627802e16e622e8bec864f1174739413d98522b94921409f8bd63b8c2358151039a36b204bc06d0f721ebc0498097002e027c193813d105620a45f88d41109613fc7398877144228944f18907005212742acd29f075913fe5c18bb3172a3b645d5413d81261ebc3dc806d012e027c19380170ab22eb45d38b8317522d645d98fd716de1dcc29584ff168204f40238b0b26fe274c4eb8cf3110a29bc4c58bab03fe2c9a27fcba9170614ac5b78fd717662eb41438345144a163c27f890703c22fc45ca86bd1a163b648d0909e827b3f5c5d98ba917062eb41c4932317e204f45ca8d0b1db2112c7b68baa8ab3024c3d787b900da025c04f83271ce6156404f806d0215156604f83ad0f5e1ee40498097002e027c036832729f616e42d88627177615643b98d41027a2e5c6858ed908962ee46d68f6d03c202f2313c0170c664a7c4e98cf3050d16e63dc8093012e005c04f806d0f5e0c9c73983ad050e005c5128907093a391c2d890508ab32eec3b98bb7170a14ac6248b2913163f5414344ff975a2e0c5d48bb31fae2dbc29587731212288c5128885120e262c9bf8b2718922c2a193c82718523e1c92188c50cd20f5c0cb86a900f6144c0de87330dee0f041138a5b0216169c1938b8316162d045b7852b03524bec36243278b4e0c9c198449d908e2d6a198c84716050c9e977832713ba211c5a98e6d16a90c9e487884720522d4a04fc0970f5e28143d7806d0126027c0ce8bf1012e005c3dc8d41027a2f345e38b73170e2e6459587731212342c16787471442288c225869d129e221441486eb13161c7c397849d03c235e209ecd41027a2ddc5b78b6b16fa0a6c5348eee833b3f9c6a7821d035617ec410811f1ab504f66a08bf1064e06745ce8bbb17be2eb476c929f027a2f420cecd41033a2c945938b29166a50ec968419d8a560b3c3a3819d17662f0485a929f13a6275c4ae88850c121d3c4c5419d8ee60672193cb8b15262b4c5c08b8316462e145c887b50f66342c335877325a250045108a1b144a133426489e3135e24f4483855d0c1637a46d7911b012a1fa407fc92101fe28e204fc097002e024c03687b90f5e20ac6ce8327013e2e1c5c58b6b160e2e0c5c28b910b6a06a433587731591027e04987af012e20ac1938d9d008e06ac03687b9013e2f345e38ba916e62c3c59585b9066203741f3ca2320090cc6595882b178a0f3c5a2837305de28bc13e815107cd027e04987af012e20ac1938d9d008e06ac00b806d0f7214ac198809f16262bfc5858b0d163216c4828877318c2275a198c093160a1ee40498b210e8e2ddc3d987b5012e005c3d7942909fe212c3c643279852490c4628403032e2164079832b0ab1027e2e587b90a561ebc6ce80470356005c03681a9064e2cbc5938b290cd61b144e98cf30662206440f86eb013e2cb40e98771140a1e32198c01716521cbc11181511ffe2cd4921833114810c9e3dc85cb0a5620ac3d782cf007a0d9419381eb103e1084501897f131646a442583d7248510861b2803d0e8e06a42e5852b1a422664483811121fa4dfc0558e7083d71d1c0f5872c864f1d1c37590b903d707ac39740978126046c5bf8b932246025c4158327166e189c6ce8b1b007a0d942108643258510863dc811b17262cdc3a3806d176a16c42958be10f5e108425e8bd90dd642e49f381eb88ee08340f5462782362e4c1938b37012e20ac0498b7f16d2189c58d85ef10ae190e22e88f08c4f0d343dc8747059e448c036811b176a16c40d4803d01c2043c22e893917da22146658e6e864f025c08d806d01261ebc624804728de06ae9018d4f043a0df46e7882106720a2c994409788ba025c049806d0236284421288f110522bd42fd4097a246046c5c9809300da1ee459b845d142220a45da85b116fe46fc478925715ea2c6a049c06d0f72046c3d7840901262fc4193849f17c22aec8918ba5166e2ed43da87b3012e2e4c29587470dba20a437590b9237e2fb47f684771212264c4e98a2109563bc436389af007a19dc95381aa812f046c3d7806d0126025c24fc8d10862521ca114431902210c2193c09302361ebc1c6933f064e28444689423201a10c645e8ec311750c9e1c6806d0f5e27148aa8fc68127046c41580931f3a0e345c9933f064d0ffe3759226864f046c5f68ccb0f7201b45da87af287a02944e28fc6812701b404983791ade3f1a190c71f039a106216bc5131851024e3d781a5012642e423b882b00da1ee408d933f1fc6508c5708bed0b4e2f8455d8a7515f62e4c8918b1b166e2ed466587b50f6614ac3a3803d0956264c4cb899519e6275c4fe8777125e067c5e18669231e21dc3168fa70c4106961c79322812706943dc811b01262c6c5878b1316222bfc00b845d0f6a1ecc3b8890d1631024e0d2811b0f5e024c7748b36834b)) (q (ReplayFast.packedGroup 6 0x2c6a202d481254a2bb21e5cc8707965204478407588b2288c4428be117ce034c2028b3700ea2f643b8873b076a117a03ac0d317c211645118885080a2cdc03a8b9308ba2f9c3a38bed0ee6117c9d1856d97ce16245e7445f97ce3ab45bf4075a83201d42f5856d08ba0f2a03acba5080a50640228b1b08b228944838a21137626bc375812b22ce2ed42d7845f00ea4e8c5f68fe1179e4224205943f0896126a22fcfc71abe4b0c2f88642880b117c20286b308ba19da359c5e70be217d42ed8ec88cef335c750445f870e20b422c8a2113c62f845f380d317b202943b88bc308be3bdc5c98423253a2e9422e8e5f17da443c5e7445f814a2f8422c8bd91442278c2dc8cb317ce1dc443a845f17264a748048ba488bf32cc416838710b22ed42f888f1004250fa22cc45d17c22f9c8028bec880b0e1c7f143cb990e2a34478838d008a431a092c82b08d6461c092900a85e7108450140ff88963dba078c5c508b1034e036811b012e105c5da8847012e105c08d8b6901a60de4a09900f11d24e8c42f88591fb617c491e907e81a7025c20b811b16d2034c43a8be100da1ee43d78b7f01e20e8c5a892d31abe2c6c2d385e70be22e945c9804703562cdc3a38ad101ba288c627890881e3105c5bf8b6910ea40145108a2301e212549ff8e5328e21ddc6bf8b1a81e3105c5bf8bb5172603c441585e71b3a3f9c58d8e5313da2cda078c417172633c400c8829138a4b4c59b80dd1635034e036811b012e105c3d78bed104e4a3c46d8dd72642011c36e80d316d24b0c0d5907f0dd642e49f38321044610dc7aa40d38236025c20b806d1f91025e036811b0f5e025c07f8bb51752005c5d380d31766209c61488611f0e231450291090cd203c42f58b5916161aa45ca807b037a3bac31786f7044e085475093b681a703fc036811b176a005c5d480970f721ebc43a8ee916de0bcc5ac83cb261e0aa406942f380da03fc5d4811b176a1ee45d687b30f6a025c3d784050cee21b435682f30e5e3bac37b86f501e6100469342f38646089c17986f70e590bce2419455090e2c9c1918017174e18cc5d68a9b15b6125411380f303aa05cc604898905e6155c3bb8bab1ffe470450d845f127a21b44268efd07650bce00b886d05e519de03680ff16de1014593834d0f722ea408d8bb5002e2e9c319887516820f3c5d5858f0c4f1bac0f087de880b01b407f8b6f1752046c5da8017174e18cc3dc80970f5e10142fb92ff0722010c1bb881307464b64396823329ae085c24180e5232d10165b78ba9176a005c5d38633175a1dcc58581a9069e10147f88d3f06a228945138907121e4c4c36344059752005c5d3863316820a1c5128a27120e243c43686c281ff101408d87af012e0c9c43a80ff287e4ffc10e82fb1c2e1ccc24383ee880b101407f8327012e01b43dc87af002e085415486270722211c5a98b5b160618cc33b4627812e03fc202832700da1ee4313809701fe0aa43d7821529f5189e00b8a8d1cfa0aa431383a328c21aca313c017151a39f41548301050e288451289af120e211c5ad8b5727b216a42ad8de90bee13e6021844b0a361312202c0ff012e448c72382a9a4b20df417d8fcc842b23442188f9c81ff0c9c04b87af042a0aa407f91231dd22dca154c8750f72046c3d7876f19961dcc4258b77105242e47b788d10962215a07fc11b0f7201b404b8327042a10143d7872901fe2f845248b7681ff21d43d78743055238749a18ba509f2288450d8a2513c626bc49e89070aba04ac07f449b86f21af428d8f39181a11dc24183ef0b16032c85440ff9a162bec55d87b30f6a12543d786272112421c6f484e50c161b0426687e9012a055c0ba80fe855321d400b83cb1492189c24d8d3f261e0a6c5b68a21144a2c141a882a9135e26ec483844b0aba37a4360851b020a3ce423b858a8e8721d44158a8d0bd61ddc1bc83731e3a2dd459d801723ae189c6178a231fdd1ca610a811b0f5e211c5b48ee916a5189e5e18ee916e110163d78b37164229244238b1e842b0c9c04b87b902361ebc10a8b2f166e2cac3b98017165219ac3198847163e0f2c9878aff0b6a06a436089d319e629bc69f87771659085619387b9012e01b43d784050c4e005c39489bf042a2d141e78bc510520ca43bb886d0d5a51341134215812e1ca44df8405064e21d43dc874f042a1dbc3b9884b1c223a745ce88290dd651da10ac06d080a1ca43a78097137e17dc19387b908121ebc3a193470f1a20a437590b906520c8410a8ff5096623f4096478d864e189c00b8d3f144226bc73e809700da1ebc9a388290dd642e41948321090e120c2258fad277221b4356944d05fe44923a1c3cf0e760e8c3a191848e9f0c9c3dc8875012e1ebc546877710964d1c39d8743908e40ea394c4050c4e005c1938875012e1ee43d787290eee212c3c6874f0e851e362028e468eef20ac04f83288e9f18cc586947f10f11d0e3dc832700da391c4238b030cef16d433b4729880a189c19387b900da391c00b8e7d0d670d4442386768d5b21b403d80770d520eaa33bcb61080e2c0c8a489088c4f046ca1f440588120c9c43a8097080a005c4788c8702551016193840910ea025c036811b080a422483888f1190e190496185f71be910161fe886d012e1ebc1e5930f008a01b445e88c3080a208437b8627181e) (ReplayFast.packedGroup 6 0x44c487d8647259100360948b93166e1f8401d801517b220a437682bf11d22dfc00685a70bb6179c2fa8ba5163603744d88f5108bf2ed44148b5127ce48dc2258320801b0afc4748b7f0fc200ec00a8bd9001a2fb4376882902522e4c59b87470cee004c7a886e908be1dbc2368321263a1ebc397445f8dd219dc00987e1007600545ec86ed10e204ac22f46e98fc200ec00a86dd9ea21b0e5a88bd923aa3f8a33bcf51166e0afc4748b7f059e1f8401d801517b200345f686ed02522e4c3a386770ede326c3cc8e9b1eaa10647ec8437141919de3f0803b002a2f64376882921ea1c6a320cba5025602e42e28d53178511d64388c8d05ee41240a8845f84e2116215fc01517b20afc2f3888c85db3a6c79342bf802a2f6415f85db11190afe09482bf002a2f641768b7f1f8e2ed45c98ba5163617143f0803b0dda20a459b92c327ce03745a883211362112c91b42ed802a2f644148c9d28dd0afe00a8bd90bea223200ac7e100760afc00a8bec857f04a43f08b93007611d437982bf176a18f4176803b10e221d437e882b27e21904178845f158a412402e82710f5a1162320c8750dfa3f72176c12917260afc5da82ed0c7b2e9409587cb1bf90bb63d787e102522e4c59b87470bce0bb45a8924b18fa2dfa15fc6fd0fc22e4c15f861b9056397a15fc7830fc22e940958bc30c6e21dc76c8a210b8a0afc7108b1a88eb04a437e861b08e9189e0768e628c371f8443a812900761bf443886f308de151c1318fdc8aef21c437e826f0faa1c3a239ce5326d5117e1788ac5037709c452741298be206ec094888c837706dc2f892ed1ca606dc2f883a316a226fc2608d5f1f8d04a69b5882911d22dfc0db803b0de617c49768bed02521e1c7c18b1b1ede46b438d8d7f08962e940f08a2121f24c544b58bc31986240491b8bb4825306dc01d86f30be24bb45f68b3716d20d1c180812911d22dfc72986fd10523f8c8ea8393174a04ac5e190c30c6e0784a6b871b0e3e02ac8688c9b08ce44bc0dd8a550966028c09641298be24bb45f68b3725d245ac643812917b22e94095941303da2f0c58d94c30c6e25ac6618aec836f17c447284230a724b9442b88a70c3601144758483098a15dc0db44598eca432c3b541298be2215c22c81290a3617c421184171026204440b882710523a44a1c864108be0354421909717662c9c39d900088bf1ebc08d90070e5911662f888570846209c4149072825317c442f8459008a04a43748c87251e04ac64391f088b317c426284c3086e4b9c415882908e5108e22f8459084617c4472885f0a72189c91786df025206d40dd908118da03cc21b8d9314d611ca313c5f118ee117c2f888e510be108c1bf88291a7a15da22fc459084617c4472885f0a72117475184c502521ba4373851308be204c4148e7f264e03cc3df868f0cca017491c8e0c88bf2394973445991ca20ac97344238a7217c40228c6d098a10dc211871108e5108e2f888a6880b17dc45392e50bee20a47d78b7f0f0e4dac4148faf10ae0d145e7845d1052084c8df858f03c23f1c8dd87fd21f5084e109862d1fc215148bd4213868a3fe4a6b40758f0e17dc3758fe31f8e12248b39521023a06f489a403b88ba01d45a88459144622145108967135e2f845f380d317da1dcc2028213176a00ec5d2845f003220a4375842309f22dfc31393c51fc617d458d835b1c6d189e88f944889f323a480b44238dd620a424a8bb516a22cdc9f384230642504c22592371635117e202807516a2116451089e317c22f9c5c9845f220223a459b92e923ae2f6222fcb930076084c5da807516a211645108b7f1afe2c6c22f8e53108e51c222fc03b08b2288403a8b5116fe35fc58d821328c2333c7e3403b8426101403a8b5108b228844b3882b0bce00ec5c9845f1056179c6758b7f166e394c1ac846b24d6366201dc4050bce20ac03a8b5108b2288427c88e923ce478c4468d0316d200ec5ec44f984262f9c5f08459080a179c4158bed0ee6288c44280d308462cdc22fd14b1f8d108e22f8be6842710145f08be717da1dcc03a845914462214510896701a6108c41584f91726397c17580470c4e084c59b845f8e8e117a109c6eb0ed2084c10b81f51d763e4a313c5db11d2223227cc82b09f215b647492e689f32d4427c8b1b16fe0d6c6438e5701563e643658ed489f3150c5154423880a2f845f38bed0ee601d45a884591442278c0958bc3057e2e4c21184f917b23deca408627218513e62ed8be723ae2cdc74892fe88472f9c5f6877316a226bc4f18b1b08462f648eb8b37220235fc5bf4423974a2fb431b8b5125d251447bd867711d20e4a15fc12b17862e945a889af092a006441482bf1eae2c6a202cbe117ce2fb43b9807516a2116451289071446221451089af01a62f3c2028b930ada108c3a38b37084a13e45d28e1d1de235ac2f18b1b1bde18f227cc40501a61164511888517c22f9c5f68773172615b43a38b37179e14ac3fb82c109da31240238e411f8d10162028b3709f213b48a68fc689f3101459b8bcf00ea2d445f68459144a241c51089af174a387433b80a5178637bc58d94610bee1acc5da840b09f237a2359c5f71d2119de414941515da3bdc9e28cd8880b01d45a88be117ce116451089af13c6475c5ec83cb1c3a2e945e78bed080a2dfc4789331159a))) (q (q (ReplayFast.packedGroup 6 0x4b943b081a517ce2fb470e873b0f064d1443b40a1966e2f647a88b5103da00940068bcf16360d7c050845d0ffe2fb454c8ba481432c6c22e8be7166e3d445a88bd9004a2fb405080ff951a109c64340df89060bfa050c7830e76376c5d24025a6d62cdc5c98129163600f40068bcf004a2ed42d8830106be02845d2907f0172037c5bf81a90c8e392206fccf50dd1028659b812916360d7c07f8be108ba2fb40508bd91b4a07b47c79378814303fc01d845d02522c6c5c9800d004a2ed406f80a10ede29ac1dc8bed166e0d7c01e8bcf0b622bec55d8b7f035221e45108a25144e24dc483890f0ce61044733829d0e51037e07f803b08ba2fb45f08b3702522c6c1af8b93007a00345e78025176a16c457d8a75157625344a9895119e63484483897d0e4247f45bf81a910f210bc7dc86730822399c3bf878101be0a7449140a181fe00ec22e8bed17c220ac59b812916360d7c1808b93007a00345e78025176a2bec53a8abb02f2289c4cd86eb1ede4f9c87d844b08d208340e681e1094a080c11b8275051640847db88e71cd23ee45bf817310f20b0c050417981fe00ec4158b3702522c6c5c9800d179e00945da8afb157624a4487872123fa2dfc0bc835f03521044733829d007a16c47b7844b094a1ca20bcc99308ba2fb4415800d0dd63dbc23482ff28723f8467740ff8b7205e4376882b166e04a458d835f06022e4c01e80250f321dbc07f899b12aa1d3c5f3874727ce1c6c1068edc81ff20ac0948b1b001a2f3c5c98025176a16c459b87b317ce1d1c29580ff21f91ece376882b0f951e6643a81790dda20ac1808b37172604a458d800d004a2ed43cc89990f661e443e5d32f150a1ee63df8fcf21e51ece5e785b117ce1d1c295943d21fa057c07f479990ea05e4376882b060200945da8b93001a2f3c59b8a030e9e2f9c3a3943d0b1221bc0af87af1f2a1c6a3a7c1790dda20ac18080250f224cbc4968a8508d221c422c8545191a51ba0bccb3702522c6c1af8b93007a00945da800d17b236940f6845d02f21d3c4a9823d0f1b08342d6474f972600945da8b37001a04a458d8bd91b4a11740bc874f007a2f3c2d889990956146c3c6876f004a2ed4415884716d21bcc3df866721e639347e7478d966e00345ec8da508ba2fb45e7878d17864d147f7478d9056151443780250ed31bcc967474f88ee43ca0bccbed007a2f3c2d88be70a561e0ca1e874f133212b4255844b08ee1bcc54881788e9f1e0c0f689e70e0d1d0e4a9918f08411ca6217902901be03844b9412982521c860128fc6831f151c0c7857e8dd32e945da8b93179e2f9c01d86f308ba2fb470e89d110523fb44e98d6b1de104a66ce8ba508ba2fb47a886e9144204a2374cb51004a2e4c00689af0032102c41486eb0d87112c2cac32127cd02be0678720804b02bc0d785b9015e16545d28025034a2dfa012c40910ea2da402480af0b2a2e944d98b510a8620ac2f18b93001a009444686eb0b1a23c49ea81c51d124d947f092f10916535c35580ab031604b2012c8750bc62f647298025144229cc7048be10c9b1bcca54459588ba155c3618b7f166e02bc00681af16d20d3432688291c3a2fb4375858d1c42317c2ca8b508d87193405785e30cef0e3c7f1464d966e36942ab800d08ba38743468bd9179e2e4c2de8f5124c22d42323c12b1fd102be22e80af26d60c04006864716d24ff44148ba516362cdc1a98e1d17da2f3c0958bc31aaa37bc0f089af144221dc3b790fa8c8f02bc32383790cee1a3441491fd00761bb4361864d16a11b0e1808001191919de057800d1c3a191c5d28b3717262c6c01e8bcf0b96380c49a936b06f20d7c05c92ad0219191e0578b1b16fe003459b8365179e06a45d28b93007a172c3238935022202e49b5464788ba2fb45d28cf3025304ac9e540af966e2e4c58d803d001a2f3c2e585d50a8602bc09485a122ba036c07b86690c8e2dfc0d4842f126a24dc67989d50cee11745f68e6921e6044a33bcbcf1ace2f9a323c5430baa20ac64a803b08bf1bcc646442f83520d940874129815e10bc21b80cb089611dc2a185d510562cdc5c98b1b001a2f3c2e58491025211747c48b7f284206a4237859f0cd22fb45e786eb15ca0d041128c6b1fc23c8a094c0cb172600f45e785cb17ce00ec3a38ded185a12a45e18863132e2fb47f089d7025238ec5ec83791fc510be05785430baa20ac00691171e86123c065842f007637b461688630cc510be41585430baa160405591170c5a2cdc5c98b1b007a00345e785cb08ba0afc7a88bed16fe4c6c0d48111191621ea057c0af0dfa1754415800d111a3f8c00a803b08ba1b0c1c188f0802b3f8c7a88014857f17544158f88825314ac78d8a6e815f038c057862d23b6445a071c5430baa20ac489915c815f2cdc6d28b1b16d20d4c2a185d510562e4c01e800d179e172c23b80af17ce14ac255899b132e24a44eb848f08de1604055810d01b6167c33490e6815f17544158f5119d200567c48392801b00345f38711166e00345f388e5002a215c1d1888d17b2217c1a18129174a242c5c94015966e04a45c985f5163600f42ed8bb50b4e2e940068be708ba2fb457d8a7515763d445a8907f01720d7c41486eb27ce117c19089b5135e112c494896d144202bc18e80e116d2199c1118b7f1eaa038c87c842f03c2) (ReplayFast.packedGroup 6 0x23645f6887b1442052ca128fe300321acc5c9414b944a241c51089af05620034045812b178623645d2845d17da2f3c5da840b1bd2112c28d8cc91fc630d2045c00d056220ac97f800d056232cc15883c710562d44169808b0a8a15ec0a5857e85a7003458d836316d211745f682b11da62dfc1ad8bcf03520f1c5f0882b0fc208a453a8abb15f62f0c7f086e90c3e14644238c2b0b1e02d45128a27176a0f641ed890f0a861054722858105a64354225895f12c2248448b851d0efe13ba1e3c82b001a0ac42a686e90e422c6c2dc8b5106c62da44238bb50a860f1c2c047219056003415892fe8dd320ac00682b101564bfc30fc45d1fc200341588ed316fe2fb458d85b916a20d8ca6b8b688b7300341588a3b1abe51ba2a6c82b056200342a692ff16351536045854d10560ac42a2857f16d200341588ed316fe0d3c08180ab10de022c5e78cb322da2d448af927b0c52395c26c8d2b04ea25e47cb861e878f1bcc879843704e90ac600682b10aae17bc6d38b1b1ea22d441e38363287d0f1e15885d5001a0f1c1be946e878f003401d8357056217ac2f783c7008e17549c08fc6878f4dac006838d056217ac2f780470baa0c041e38ebd02110f1e1e382b110561d8401d86f3001a2f9c1c6933f0bd62e4c2ab8da70baa16e47b7871b08d2090c85e45b98ede057ca1e43c7856200341c685eb0bde011c2ea8dcf1f8d0ac65e78ba50b7217dc22e82b128124daa158c5b908ba38745f685f71636177c5d28bcf05622f641e38b511bba26bc51086e91e9a2f9a374c00d11ce340c667946e8563003422e8bed0dd21dea12dc38d11ce0b946668ea104b6073415845b9a6d616e4510845d0e422fb22dccb93001a00642dc86e991d6169c43a8829174a387447e8b690e9e1ba45bf887b068a28842c786eb121b26bc0f08e068dd31d84374474f96d221d470e8ba5179e0c0441494b11636502c05c8349298200ec3a786ed1786355498581e1135e1c6c510876f268523f643a8ba511d62f3c180882906fa23f4a12912b281247f43d3803a91fb0df4a52882911fa23c4375857515aa2714a69821312171ff421b903491fb47f437448eb90ea17ac2ef85f71c3a2bb44d7812b1442146244ec6ed106a1c6a431cb9b0c6e2ee2430cab314da302a3f6c949044d1fae45e88bb07ea1a5a3f4c8690dda1f043b247df91b2217a3e5c1bd15c91ece1c68fe28f570c046288b1f06922bfa3ccc82b10ba15fc1a18ffa8f2f21bc37989248abf1bcc2af4653802e2a7a328c05d0cc90b7e9f491188117005c006812b1892005c58d879717ce022c5ec812b0ca22fb43c1864b179e003431684ed176a16d416f8b7f11e206a4643928317250b7e00b800d0256017c1c682df151a194a3cbc12b002e0034045805f014a1c8e3df886f0de60932339c46526821602329c0470522096a212c5cd1a51022e00b83b70e461bac00b8829001a022c6ef8a0703fa19cc01d408b802e003441486eb011604ac02f86531391022e00b8bcf1ea2003441486eb19762fb4478803b084a3f6c52d815f0116502c2f58ba48ec35304006474f802e1d3a3abc55702551d3e0958beb1092005c39145238a4619b435e47299daa324c0ca80f88e43387443d467382be1c6a323c671223514ce8378871149a227228ccfe110f62fb20a1cf4102e205b40a184d901511296436823522ae3a3a239c0ef06823f04112847301e5126e8609121067511ce2ee93e91a2511560638580880b004c37d845885870a448e4421381962092072c3ef19a502de2f8924a813b0edc04e8f51016e3f941c980e50dda044e83c84891d024fa2072c0b7013a011407240b7813a3d4422e800d016e4c6c4218bf521322ecc5a08bad20862c2a05bc12b08ba02747a8931b1052003443880b70ede210c84c8d69176502de376871b016e1c62072c6eb22cd02767a8845d00ea1bb44148dd9013a14cc0de9519090e1f4c28c409d90521e1c22e81131bb201d4376821309060274397832114aa206c376882902565134a169301044d02763c3845d00ea044c4148dd90426120c37685f70faa03cc0da812b14aa155404e90d301ca12cc09642138dda20a48978731217211540eb87c50eae4f4c9d9411380ea1bb405088f1286e12243af87d3183502de542846708b102864148cd8804b277c05b400d81420094414811300761bb4109871b0e32119c00681791ea22a14095887108b1084e00680250142044c01d8179174a20a45e7876f0f2e057c6ec8bed1c3a011458d8d3f28be17045108a25176a42244d789bb120e3774205943f16a2112c961849b11e105e637683cb0f2e46b2089d36b08ba02844148025001a2cdc0898b7f1f1247f497285a70bd64fec58d8ba51c3a3da2089c45d17da02840128495001a044c70e887b144235fc58d840528e1044e22e8bed0226084c5b44113951a17ac8c1928481432cdc5ec8f5116a200340508b7f08ba2fb40898e1d1425044e7a88b5101422dfc0bc845d17da2cdc1ac802517b207b441585eb151a321c1618f47022628844f189670e160c34185844b16d202ac8c18dbe858720ac00680a102f211745f68b7f1ea22d445ec8b370b5a0b0c2a281511fc2088c3d58b68858700940bc90f309060a76379827590e20bfc412417988ba11ca094c54320f102860128b3717b23d445a8800d0142)) (q (ReplayFast.packedGroup 6 0xf1c3f7871118f22b3c55f8ad715b638dc4bd9392813f019c579823709a207842a6808f0dd60aec04f42379ea22b1c1a183591fb6239c567409f813e3d44563845d15ee2b4c3758229010a02040418237041a4f9c2dc85a705aa17542f189d515ae2afc49b91ce8b733d445638f89159e34c49c942bb95c6117457b894d19e650e46548ade813f117457b86eb010a02040418087113e105c3e388911f5e43dc571872f0686169c319820d0c3e1b1a047c08f0452134404f803b0dd639a485c873100ee16e4943811315b5027e2a686eb03c208a40428081010e183457990b90e620aec106809f250e2b5c04e8113097e1e1c44f841715b62b3c55f90f715c60d946f4861f9e1e08da306caef0dd61d1404280810e621cb410687af04760c66a0d91cc811f153415882290912023c18c803b06cf2b5c5778adb010a020c043809d01a6227c20b90f715c618bc33585a90d7e27544eb89af110a156c2258d711edd0c660478aef09a2153437582b1010a021c235899f29b21dbc7bf836715e6034c54685eb068648a43fb831913fa2b1c4b38d9886cf267c3b7808f15de121c26881e1010a021c3a28367129e27f43fd4367810a0204888823b06860d541b3820d15962b3c1f78338811f122456d848309a21534375822900ce2bcc7a885770b721cbc19081cd0e2a1a6404782028b731f1c2064577990e1ddc3fe899e8abf036c054454d905200ea268c4d100751476032806300c2013c025804d298a471c6a691d689a3134428cc45d15ed13461588f51158e0134032804f00c6012c03094c70102020c1b183b9159e10a42688ae3034a14644738a7919c645ac55f8ad71a7602e431f8111191621da28cc2b1009a0194027806300960184a638085010e2bbc06987f713fa27ec4f18cf323ae3ffc5738adf0dd650e20d2c2b1158e0134032804f00c6012c03094c706c60ee456784d115c62b6c2058ad70852021404381a5157e16d428c94c509422bbc06987f72436475a250c04d009e0184031806500965314a638081010621ac3ff80e115a6043c3a084a11269146656d8ac709a22b8c158804d00ca013c031804b00c2531c1b183b9159e102c56b882b1b5a11ac56985190cce211c565451995de034c4218747221e43da268c04d00ca013c031804b00c20ac4a63836308520ee45678229010a021c1e38aef01a61fdc4fe89e3135e475c57388291b5a504c8078ced08962afc56b923715b510a61dc8acf068e0d7c5658abf035e2b6c214941315c510a62058ad7070a10364218afa881716a431f91af27590f1e0408083282606dc3888abf15a62b5c05c85c5022224d465a930b02562b7a1dcc35926224e4a1b1c06500c60184027804b0ede4fbc375912c85ab169c5718afb20a64eb433a905715b505e63bb87d102f10ac67a8845d15ee0214032806300c2013c0258087009a0ac457782d5298a1e0c39d87fb08ba2bdc56382b115de0134027806100c6019402582d5298a1cec3c1922313f90b5616a845d15ee2b1c37980850106019c57988290e361dbc64d83b9159e21e41ac89f885630ac416a8ac7045201940318061009e012c02683c7298a0e941b143c78f7e1bcc3c8871d21f6204441a90f318061a642148e4c86c71bcc11485ad043e0754113845d15ee16b410682ed129a33cc379806715e650e456f8879262a1dbc2698ad685631efc56386f300ca018c030804f0096013415894c506c60f1c3c682ec878f0214041895112fa21c45338a4f07ae0ee4567835908190d8e40e90f318ae10fc17f42ed83da0214040823704760d641b0835f0e822b3c5798abf25ca2b4a16ac1e1158e021404183b7159e0d64698841485631e4437987b882bf3d44563414b81ee4cf201dc06715e500664218ada801b00640af85f1056200348808b7f08ba2fb40a582d5174a04ac5e19315144235fc58d92ff10262364a28863700760d5c2af8d7716d206d4a6b80ab1a710ac6006815f0562453401d86f302523f1a0a5c00d02be00642f8814a82bf4dac1b1801905da057c00693c510520f1c58d85f510b90f1e22e8bed02be19045c942ed86c60034a52801902be0bb42ed8fc686c7057c5d28019001a1a341b18343070e0e4446c8b511636176c1e34363801a057c3468ba500324a041b18be711ca541c75082d51bc22c6c5a885db16d20d241e3d23317690d8e1e3836316a10f1e5f6815f17b200640068b931966176c31e8bb486c7057c5c9899117d90bb63ef800c85ab006400688e50fbd0b4e415871b03ea07f4176415f82be0ac6388801882bf057c37e882b0032397c2f3800d04f73f9c7e3415f8032179c5ec815f0dba00ea0afc0190bce229a045c0190bce022c5ec827b02be0ac213dc00d0032192c13d85e7113a0ac6453803a84f720ac0fa81fd0c0d022e00c93f10a8a192c00686fd014a469c83b886f22d215dc0044019801a0ac400c808b1056217442b838d0c8504e613d82d505a2257c4ce892109a204e4338860c811700340458391056204ac5e78fe9174a006401d8fe710ba3f8c3798815104e274483c8fc681172c6c0458ba500322f9c1588bcf001a04ac46c8bc31fc621746f78bd9104e26bc5f68a2114dd022e158814b001900661588bcf001a1174769808b174a0064a04814a80330ac40068019029732cc5a8401981160ac4006845d1c3a) (q (ReplayFast.packedGroup 6 0x41548c890c8827b2fc400b8d4109fe005c6a08111908e2d5c06fc52916bd013e37980431aee013c9e78a7b14cd023e46684311121020e37987d100ca0d5c6a7872f042e018c73a87d10de6353c3978357042e018c00b8083010f12745d340859ea22d0a041c083082e1f4410a86f31a9e1cbc1ab821700c602142038b5316ba2d6431981a90b6a1b044e98cf312ba18242638fef0ede3b92042c6f30fa20d5c10a872f042e018c042884716dd021604283570fa21bcc397821700c6105c9d540858106105c3e882150de61cbc1ab821700c621a43198847010a021c763866904a203f45d7937f170610046bb40878c663c82042c72f042e1cb42e583511706037c02640838fa21bcc6a7872f06ae085c031808186622c2a032c72d05ae04f2031c6f30fa2056a030d23506d5013e02182ac809b20ac905404b85fe211400687d119224eaa01dc845001900660408019010200ec561806715e6012c57185db1fce2114565404b8102117457b889f00762b0c0338af30d62020c567838d1d8233a45658ad70c7e021416a85e30bbe27544e98abf15a626bc4b38cf31d4e1dbc02594c115de308c57386eb07fe1c6c4768ac68097019c579806500c60184027804b009a20a41d194052989021622e8af700ce2bcc01d8ac301062b3c1c68ce915ae01940318061009e012c02687b31da62174a628aef1d22308c56940838102117457b803b1586019c5798083010a3f9c6598acb158e0f741a2939312f60444615896715be18b431f854b0f322b5a042caf700ce2bcc2f185d5157e2b5c7a89331158d020601d8ac300ce2bcc57d90f7082e2b8c0428af7104e231452d8ea110b22afc563834306fa02045658ce3011d021611d8acf15f6019c579841715c643dc3198087010a0ac6466885903571f1c218408786864c149c9408580ce2bcc57d803b1586021456982a90d42023c5654085a1ee019c5798afb082e2b8c3198aef010a06ac56b8083010e16f479086c6835708ec0338af300762b0c6248a8d19d2011c56d884703562b2a042c06715e6105c5718017010a01940318061009e012c043804d0f5e1f44a6387730fee27ec5018cf3120e34fc9d6882b0b4e217211dcafb00ce2bcc20b801700762b0c032806300c2013c025804d071a2344a119017267e085442f823b1056531457b8d410f8e1f442d38ad315ae116c5778d0b298d08ee0338af300762b0c7508ac715f6105c57190f7092a0aa46438f1715960d240404237a7d2122488a422d903e2ae2103c1f11dc506960f8913282bf0bec73c41118106021c3378633234621ea070c2fb0ea5031606584651e950206040808315ae18bc2e09440813f231432e408f908e2b6a01dc06500c60184027804b009a0ac4a63809f02222b1c01d8acf00ce2bcc22e8af707724e4c1b1897b03c2283a01dc03b02222b1c04f808f103a208c40b8821009a019402780630096018415894c7010a021c0af8abf040e069457780d30a3a031456d8ced20f22b8c56983190b9644440f08dad0e36112c3b791ef21161fd2062c0c511a21032062c0850102020c043888d018a32742d387f5159627f407094a2834b057c55f8111158e027c0478817056208a422e88e710ae199c1168af70b4e0f1c11b8adb0bf606942504237902e199c99c42078222023c40b88210452081c4738667045a2b4c3a08ae7034a338c5398f3e834b117457b8111011e205c410822927ce069419084790e2a5252116c229013e0444563845d15ee0f1c57188e702be2afc047881719b21ffc0d28ad703c22a62103c22902be0114047881705622bbc3a3873b15a62b9c2b692a5218e0d9a0afc08f102e0ac41c7936115a6320c57780d30e8e0444563809f011e205c410804d00ca013c031804b00c20ac4a638229010a020428e8fe30632178ca25823e82230bc404740e5891e0f22062c76f0ee21dcc5738c7315ed027e0af808f013e2bcc0268065009e018c02580610562531c1ac8acf018a23744738af715de1dcc21440c5811e027c5798343102e216204fc36106aa2b1c1778aca811f00ec026804f00c2018c032804b011e531426881e10562531c114809f1026205441383a310562bdc56b93ef0852031439d874115de2b4c0db907915c6102c56d409f85620134027806100c60194025808f298a13440f094c70102020c04f80c50e761d045778ad308ba2bdc9f780e5126a081c42b9109190e169c55f8ad7022202e40af420788ba2bdc4738f51159e0ee456340e588ba23e457b40c5809a0194027806300960184a639111046e253204fc343009a013c030806300ca012c04794c509a2078415894c710b203144a68d25013e0d0c114873b0e822bbc5698f5111ce461498d40c5809a013c030806300ca012c04794c5018a1cec1168aef05da057a062c343011e13440f08229010a020411d820d01ca1bdc37a8207153a456c0628c7b157e0d4c56540e5868621742d3804d009e018403180650096023ca6284d103c20ac4a6382290102021c398951508ee0aec2558ad3151a461455f835f06a60d945638acb01ca2b3a15dc993046f349404fc56b0a31023e26881e10562021404080870dd615340478ad300ce2bcc04f8aef01a61d1c18c911104760d0c106885d0e62169c23b93f72399027e0338af30a9a1bac114845d1ea22bdc5638237013e) (ReplayFast.packedGroup 6 0x11c54982ad154e08ac7508d03071a0364413804f10be2abc55b8035014a01b42ed8739153e443c551422b810629fc01f916b15260ab45538a830456176c2ea8aa3152e1aec157422b807e45ac54982ad154e1d040418a7f1a5a2a1c000835f23a22534692822b15160de467292e3152d08ae156803f22d62a4c5538741010629fc1af91d1129a07b45448a9710563c52041c03f22d62a4c1568aa7035e178c6998a8b150e507c5418083068e1d048e881ed151e25348538d2518e22a5a041c03f1a662a1c0d78a8b068a45ac54982ad154e2a0c3a091d103da21944a6403f88ba0d5455182ad154e00fc2ea85e30bbe29fc5498ab7152e308c55788e71ea22a3c9988a86807f2adc01f8aaf119a2aec04182d51505020e4668abb11ce2a3c1568aa71ea22a1c1158a9f0a9608a40418741152612247488ef7120228ac2d086f50dee03d41c94083919a2aec4738a8f055a2a9c7a88a8704562a7c2a58355005e00ac0d98965129a00d43df86f310de32440418e8884570d5455182ad154e00bc01586330cde21ec4228a21144a2a2c4a78907035e3f9c53f8045150641740d9851b0e823be4549403f86aa0ab43f0822b15060d8454f8367152612247488ef701d230049a4803f09020e344ef88f124aa166a1b3cab706aa2a8c1568aa70f061f8439c910f184601b454b804b0aa50d8600b80a511e2013c1c6885c84571f8455b8355055a2a9c39d8361151e234455d836315260d9c53f83b9153e42ec115836b0e6e4372115c2ad154e1cec3c187e106aa2a8c555806d045632144fd874b152d0ee60d78a8b055a2a9c39d878306aa2a8c7f78c2314422a5c4a789b3150e0d1c8e8436b95260d5455182ad154e00c4437836b144226546cf8883152d0dae55b82ad154e1e0c3f08355154621dc753862d152e313488b436795262adc1568aa70f061f841aa8aa3131e172c54f90a31326265467989fd10ee3a9c2c4862d152e1ebc036911710de31321b1ce9126c23c7456e4361855a2a9c39d8ab70f061f841aa8aa3005e00ac20482cf11e2005c54f8fef1442288c4a788851d323ab473783650f5e2a4ca1b8a7e86ab0ab4553841711ca236c2ed8abb155e2adc16a8a83079e0aba16acfe7108a2a2a156c6eb06aa0b54089923b06e60de454980d715062a3c156885506c22a8c47288db1a26285c9b48aaf156e0da461280cb0e8e1cbc1a087af267a4c743b98aaa86c30d54156885505aa0de45478373035e29fc91d8a830dd6044c06b8a93105200ac01685cb085e24d449c8cf301ba2abc6c5845d26ca2adc247887b019618cca1c8a9e855b0d5416a8379151e0dcc54381af14fe223467185db152e2a8c99882ac85ab0ab454583611ea20d5437582d5119a1f1c671928885ab105c5518363153e20a455782d511a2405c6ff920d254a2a0c555806d15261dcc3a3910e85ab105c16a8a8b06c63d44543887506aa0d0c3758829151e21eca6b8a210b1e02ac4a7896703c21c6c4e1885506ce2a0ca58804b14fe51e419a9083152d0d9e5478aaf06aa0d0c3758829005e00ac1148e99062a1d1c54943639516005c1b0c84515750d56674835502562a7a1aacfe30bb62a8c414942514fe33a454b85a7005600b41aa89b512523d4454380b9021a0d241af8a8b24762a0a1aacdef055d0cc643488bd117620cc91a43198d222472176c37b1b1d0b5e0338ab28377207c0dd93e885ab005c20b8a9f0c662a8a15dc67f0cd6003420b8aa2855f3d4454342ad88ba2ada12dc6f10dde115211dc6eb091235147488731097636b40e6850b27d24d920b3ce7f1b6620641578cfc82b742445a241119d0a406a06fd4450a0e203206cd41104b5030e06f8b6680cb35042cc8f5c809f0edc40a86f3009e43cc39687d300ca4d942ed85e301850196667804b1f8d013e0258ccf1f8e013c40a86f306ae123c248907901e6011c03280c30d2a176c73189df030e085c7ad885125b1030e667804b104e20ac40a86f320f20e8c006812b1a763504a3d887b144a36ec483911d017240f2032c35701e6333c415804b0b5a085c0958827102a277c73187bf0de641e4416862310560e8c40b88111a8251ec032859f109e030c09f8abd14c63082061d445058202a406c81670a76066440283d70ede21e45108a27135e243c20794b680cb20ac4168827102e20544088ec303224dc4054404f999e205c40a881100961bcc1ab839100ca1cbc10b804f1f8e324481285e3217603b42cf81910152030c7428abc810720ac40b8cf310f650e473e404f9f8e013c81240658f7e1f4c079804f1f8d018e43d8c1310c5013e41388150bc603b442f8e6311e1012e04181030fa20e44047904d06ae08543798d4f0e5e085c0318c4900ca005c20b8d410e5a013c8c281111ea23a14772876f027a078473a804b017904f638f843718bd012e3798017082e1f4410a8d4f06ae1cbc10b8063010631240328d41009e0e448c28bf1011e040c82681111ea21cb47428ee50ede04f443b8a21144a259c483855916e62d740258b45061a40c40f0844118bd04f65d48b6f16b22e9c5ca8b411fde0d14510890d0b1d04465f880171a8239d427f8bf10221013e04181030fa20e44047904d18921bcc0328357042a353c397821700c621a420b80171092205c414882d0862213c027813d17222ecc5e68bc11746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b766518bae8d6714ac4ff85888d43287c8a680468d1b24ec7e0467f872633a227ac6a909ea03ca32ed3330d8918363068b20824b0494863465382a2150c111822c8c83123c445463d9c1a408473d853a8c5315bc0a8461f8b3e4a2c8f5461397061d1c5d7460d96d61d1c5bc45b9970e2cac3a38bc88b5f2c7459e874716950a3e14790668b57150c9ea9365091e4d4a2cdc6eb112223343e38cdd2172141c3ce456f842e2bf22b5c0cb065e02a22a4c05d14ae0a2c52945298dd650ba0bcc6eb235a3bb40bc8f7e8807100c70a43eb9b161cfc76f80f287430684214407381a601ca153c2f707d603ca0a1c3a1067500de43982a7002614a40a680770286005c01b84dd1949050e4398077029a14a401b84dd002e050c15385450c56111c96744dd8a8a514c097915c806f13740a6854510e601dca298143054e18ac2238bf9006d14a6153854510e6136437c916900be0a5476743eb87f6449208ac121022a16020a1c2a70026053403b8873102e15240a183eb0a5244920a1c14d054e004c40b8839106215240a181970f1615bc2a2887319a204bc2ce856a8287053403b8873245a44940a183d48ad720ac26ec01714150a9e0a68873002e0bfc26e9383245a0fec153882b1a1d0a9e43982ff054e151461644dd854e0bfc0cb81950a510a9e2a2887305fe01e4153819726ce13748b4407380e62f722a6cbe91c122f52294c873029a48b48de81431e4d01f641a854510e611a452a807c8a3b21cc7a0814f0c51009640e881b0049146640e881b027630921f2cbcb17620f943358017177d13462e6859e84cf099c79343cb8796027209cc3dd06a900ae1dc8354803300ac00c8138899f006443044bb803200ac86a44a9803200ac2674453803200ac22944a1803200ac8984155805600640aa4481805600643094455803200ac8ba445180323ff2214c02b003233e202dc0190056016a011c02b0032008a0cfc02b0032067a211c02b00321142206c02b2311102e01588fe87bb00ac47b43c78056006460443b9803200ac490436b8056006448d4069805600640344367803224621b0c019122d0d5600c891485372dcc14d8b6e8693249c512887a867b541c9728422863b3494679831d066700d443b431d97ae2e8c78c870885af0cf4514833885ab3bb491f42bb88ba2d9a157c76d0a1e40b2115d4691a8d06ce3798d86821b1bd437b89de816f235435280b682131784889848914e6168437b85cc81b32e5c3358b98816f3684079406d89120dd45fe8c151d02255a01fc7c50e6100ae01582d68063122437591bb0fb61cc497a8f02805f12246008c10805b12242f080e8805700b4018803f153600ac4db802f154601b454b85a901b101b60178aa3005626dc01f8a9b005a00c41158abb002e2a7c15d858b0b6a211c53f8d9d151500be01f8109153500ae0368a93007e2a6c015802d126600bc54781b3220202dc2f8900f28262a0c5438619152e29fc9fd80b90b5e04320d9c02f151e26ac0368a93154606cc00b87e311a22a7c5438c87152e37bc53f82ad871e3fda0d9c03f063a2a6a017c03f15360ab42048a1b00da2a4c16a802f082e17c49768fe7156e108c04e8879155e1e0c553402f95460abc16a8a971266252c50d89ab00da2a4c01f8a9b005e00ac0168e5114fe1e1c2fb930f154e3f9c4138a83156e06cc31f85b30dfe220216ac93300da2a4c01f8a9b005600b48a685eb1b3a2a0c6af8a7f150e0b5455185b5085d0b560368a93151a0d0c541882b0812258c50d842326422abc55b83cf10f62a9c3168d9880db00fc54d831d05aa01b44158495007e2a6c015802d0062005c20b8a9f15460aec2d8858b137a27044cb892921461ce43a38aa715063d441998f9d150e29fc547835b21b50b56036882b007e2a6c015802d00622abc3888aa30b6208ac55d8017119a224454f8c3d06860aec53f858b138224a408781a926be2a3a115c03f10862a6a036c03f153601b45518109882e0c72036ca9700da2a9c22d803f153616ac016803108ba2adc2d989ab136e03662c58843057608aa036c06d14fe00fc54d8a970b5620a40848a8f071e320ca098aaf154614ac06c4109905201b453f803f1536102457a8109155e233418e410980da29fc01f882902122a8c20b92d31f8d042601f8f51150e2a6c54b85ab02122a0c16a831d90862aea16ac03f153601b453f8931055b211c545422b8ca62aea084c495005e00ac16783590e8e08fc64790a281b31bac4148a97007e2a6c99f9423156e2aec31f928c8107274c35e406d892a00fc081804700da0d0c0418fe31fb617ec47288e9151e0d941ad8a8303fe2a1a041c06d068612540818047007e3d44543835b06be0d245478a8315160874084406d807e2a6c54b85ab00da2a9c41482af005600b405c810d063a24d42258d2b209e36b2036c03f15362a5c2d5802b005a116c18e80b9055d00fe017802b005a00c41568aa7007e45ac549808314fe01b454780d915061d041b2822b105a0b5454b85c508b612a44cd892912aa10bc74c8aa318f22aba16ac22b105a00fc670422b80da2a3c06c8a83007e45ac54982ad154e1d04017802b150e06cc4a68d2525c6338c54b40d980da020c53f803f22d62a4c1568aa7005600b47508e4f05b62a1c6718623152e171422d80b9063901b601f916b0106) (ReplayFast.packedGroup 6 0x23440068459071a078c77b888283c7076c5b88459076a2d0c25288dd11d2078c6a08bc11052108c1dd94b1161a233c19a86ed191a1f9c5ad433583c6076c5b88459076a2d0c414842329622c3425288e7177a23a45db88dd172e2f045dd92d1144248ec4b3833516b511667a88829094a076c5b888d111ce078c04e84230abe509458686eb08b2163462f81e105fe2d6c5c28b29172e23745e088e916860eeca618f7d0a21157e0f18829094a076c5b888d111ce027437584590846163462f81e116b62e145948b9711ba2f04474838310aa0e3c5a183bb161a530ca54851192d222144314459894a076c5b888d111ce078c04e842311ba2f041bc81011fc5108e25281db16e223444749089174e23740f18d41172e2edc4738bbd178220a45c28ef10dd64b1a0f1c4a503b62dc446881e30baa22720f1c4a503b62dc441494c883b7043c04241258dda20a4a1381510a8e14441388cb10dfe1f44816410f894a043c00688c5178223345de84170abe2d6c1a28459161a161c5d385e329a22ca416781e303b604945108a23144e2e144b38885121e218c182841510d202ac0cd86b883c71654252810f001a23345de8459161a161c5d385e329a22ca4167855f16b60d144628bc1082e2edc4148a59172e350443d858f29ae28745108a23144a07840f181e9017602cc1ec83db135e22144838423081a1af427b876f0ee61c6c3768bba8b2b043c0068417176e129446288cd060211645868587174e157c5ad8bc1177a0d142f194d116520b3c2ca94d701563e9c43d8a27121e10540cd86b9172e16f45c2840910521c4c40f83148e27043c0068417176e129446288cd08b22c342c38ba70abe2d6c5e08bbd068a178ca688b29059e1654a6b80ab1f4e21ec513890f082a066c35c8b970b7a28ac5c246b98bc653444148543024a402c8418565009211a42e68ea88b2b105c6a086b913f2076a2c3c55f093911662af8b5b10d6043c0068417176e12944628bc10abe2d6c9988b97068a23345de88290a8617542c3890703b628844b38305061a02ac0f0857f1b3618b49bf8b8483b7175420b882910f60a1c43c862d10d21bb43b78f9913ea392c22c81db0135161e1a28a2512d621ec38983048abf043c0068417176e12944628bc10abe2e9c0d78b0d0b0e4cc45cb4587821e003420b81af161a12944668bbd176e20a42a185d522062ca402290cf218e25fc2108b848abf157c5cb858708d611a4087800d10521bac329888b0425161e2af8b97094a043c00688cd177a105c5db88c5178220a47b78d9d0ede2c3443c835b0352289c48790cf08224eec594455f8b0e1294087800d118a2f041808417176e18fc43d8a21135e4cc47d68b0d08961e1c41486eb12621652087c4a5105211745e088db021e157c5de88e5176e3d44294844b108a2d6c6ce81af172e1b6e5ff8ba68abf117444f8409094a1f84478810f10524b4c47d410f91f6129444f845d021e23945de855f172e2f0441488db16522c3404e8b850b8a037451192db094a227c08788e5177a157c5cb882911b62ca4586809d170a171406e89690dd61c6c0f090f91686357c2ed88828abf1bac252810f11ca2ef446d845d1782102441485e71fc61b6c67b83930abe11d43b98bba8db7043c2f38fe311b610243b794f90abf043c2f38fe311b62ca425288e5177a0b3c5868365008a11745e08373168621e45108a2312ce22142af865308d6366436d84c48abf1bac5de8829241232345c28bbb01a61d1c883410f91b62ca4586836508ba2f0444f8409094a20a45db88f103521eac3758f510aee14a45c288fb08d200f42e58653019623ac3b78a6b0ffa21e43978a21044624dc06481450abe043a475c8290dd615dc329821311d620cc11193d507d624ec33048eb9ea220a4471d0f521f51eae5868bb708ba1eac5cb48db810a20a446d94b11105236e46d8b9708ba2f0444f8409094a20a45869331108a2edc5ad88e506fa51ac44148db91f60df46748882916b011c47147ab97824cc404244a5894a0034422888116b6529425287ab116a040444648d9908600323d5c82921264b0c5868b430f562edc63c88b5894a2276441800c8f57129400687ab16e24cc45cb8ce3110512964458c5b111612945ad86eb0f960f1443544a58dd606f43e58417111622f41e29443181e3f04252488b913e3e9a432c8bb117e1f5c20084f48f571eac43287e38fc64ae2431cbbb176e2ef406987470ee616223f1c7e3111a1bac80b88290f96218c45a90b90e5e26b421b832090c720a425f87e3111a1bac80b8fab078a218c4f0822708f20c842b385c28f57219480b8829190e2b340508b0d174e1f8c25f8b430f5611745cb84171a823b2a441c843174d220622e8bc090cb2194006486b908e2e9a432c84522862d6a431c6eb27ce1cc491a8dc090c301ec03b86a887db0fb411a48398fba0ca2419c6eb1b8a1c6a418cd451daa324c3e491708fbf0e348aa47b9961a19ac587479986fa2b52001d3d5042e086c00180f30f1b277c634478b81e60fe40b6877b903a2a948f58a0885af0be416b4761a9de34223a9c8cd189646943a7c509264d1d16637857e8e6f0bc4138804c815f17bc1c480ae8c0b14ac30247218a86466238ac07b0f9a515a067c3e30afd02be06780af24d2054237fc7d30ed91ba603d8077204d)) (q (ReplayFast.packedGroup 6 0x4534a6e80470526083c0a142938a8a18ac9c185050525079633487230e2d022e33483bb01160fdc6b99089025620ac42b85eb03c9022e1dd866907ce022c7a8815a8117022c2528301025613ee4158859187a0e4a045c4a507ea1d3496185031056215c2f5815b09f6005c04593af073214d62a2882b10e60bdc7704399873200d471244fb8cd213ea281c669025613ee84484f590da3a3a252c4a5002e04ac41592051f8d12961dd866907cf0f9c84443f59656108c59343bb87ea0a6c1dd801710e604ac2a2882b094a1da41fb44a58776005c006812b1056215c42c83430b921ec42528423227606a4422840706fa2c9c16786b4894b0eec00b800d0b921ec4095882b10ae17ac42c84a5108a101a252c37d165616e498e43bb8cd20eea1fbcbc708462eb21fac6690ede0fdc5e487730f062f1c1fa8bc487ef1dbc36e87730f060fdc211c6750cd6003400b806887ef19a45d68bab07eb21c41fa886521110fd6414812b0a8a3cd47be43e790da22fc45d84010f9a13d20f2c0370e2e1f0c3ca826903ca247c40543bba1120c2e4368c5a859b4c0c07e881110320fd41fb80f303e640446419253083a352a06fc2e501be1cb215fceaf0b122c8a102c37505f60874102425788d646b440f825684b7204c40f857e84b3121c29a84c284af20d412d416784ae0a2c12c4133a102303c354818b026502163e38167264d01a64408085057e01a40edc7d11dd101a61dd8bbd00d22ca45b882cf03b62ee43c182bf082e2edc1668b0d057e105c5db83bb177a076c5dc830b00d22ca41e783a316860e245cb8c23230a2e12185c0691652076c5dc8b7107762ef41e78b43136601a459481db17720eec5de82cf057e1e0c20b8bb7161a0b36a3e8878810b0eec5de81db17721e0c04280691652034c166931d16e10b3616683bb17762ef40ed830b17710eee04280691652076c5dc845d17823d445a183bb1e7625921ddc06907ce0eec15f88cd0f8235cc560874f27bd0f9e9af82be8777222c15f4085810a076c0348655177a0afc5948bb90e822e1446687c70862140c586912922d6105c2ff845d1a820eec5cb42bf88ba2f0400683b707ce01a459481db17720afc5db8f5116860f3c5de88e5084625943b788fb094a0a349cd83d502c625ba252c7bf100d12763c182cf26310f9e042845d03b63cec5dd8bc1057e2edc0348b2917720f9c5de8423228a4de222cc35f1de5108e0348b2903b62ee43a081b717090f9e0ed8bb908ba2f04185c0691652475c61783e6857f0afc18542cd876a2d0a15fc00d01e22e5c1668bbd057e220a185c00d10920b3422e8bc103b62ee45de80f1172e20ac0348b2916e23d445a181ed06b223ec2118bbb1e7636747048965008a28843a089e312ce2e147b2870b0616215c22580ab1b7d108e166845d1ea200345de80f1172e108c6738882884701a45948b4303b62ee45e08b850e8225943b784d2859b03c45cb86b1001a01a459481db17721f8422e8bc108462dc447883cf190e2d0c5c28049059a28cc17888710de62c3462a918f2669108e0348b2903b62ee41da8b4303da11745e087830caa41d219ac5cb007a14ac4c989d313f612ac2c48d91216611dc28087bd033d0b360ed8bb90f0601a432a87e10d622ca4431884313f61d2c5d34209859e1ac499a87431c15078e2de926281e3003447d86b10aae227422e8bc1035e2c342e08d4100a60212043d389143d01a622e8087172e01a40ed8bb9178235040f18bbd0f06082488093a328262e145a18b0d0e7203c2104cbc1010e01a46a08417001a08245a18cb320ae220a104cb71010e01a46a08417001a108c0f18bbd03b62ee45e08087182628844b38b971bce2c320f1c08700d235045e081db2a0e078c82b85f1174e011c104849c83c7021c03484a51a81021e0438c49161902f63d78f7301a5021e043810303b63a8416381e2810f02140ed810306020b1c05e8086858f20ac1be94d315aa4e2435040bd817a1ac441580690c5a11742ea8f99178202ac7f3885d16b60d0c4228305001a259c466804b14420a1c5de4069866a2e5c034882b19c621645d3837d0939078e671808680d33d445a18335172e20ac034845d11ce23344728bc116e200345db887b144a289c483890f18922c340d490291e260df48a58ce90b4e4224360406991020cd45cb8069017b2edc20b85e708b101a619a8b9703c628944838c49161a2ef4358806916e20e34468855f19d2422487340698d620cd45cb8f511686076c0f18a27121e28944838a2313e628844b38c49161a2ef45dc878310ea2964204835b03524dfc4789029082a2e1402582c7059a45345dd80d316b602f479b8c5307b6079c1308e39081a256c82e84fb00d1157e41588491eca2172288c82b0a861754622433583b62ee419a8b0d0abe40cc5c2845b0a222edc22e8bc1283e178c36d455f866a2c342af8bbd119a161c5c285f7005a09ea2c3c45d178221ec51089af0a222edc0ed8f9b1771157e22e8bc10a222edc19a8b0d03b62ee42af8ba7005a308c5c2455f866a2c342af8b850bee3f9c24e455f8a2211742ab81db198d144619a8b0d082e0034211c5f508450cd604283350b4e17045db84a5882e11660068423908a3f9c5ad43bb80a62f0219ac88100a702e402941e383b62ee47a68bbc83b720a425281db16e2) (ReplayFast.packedGroup 6 0x15ec2be8151019a099a0aacbe5179a12f45ef86f306b246444fe8a03129e259c4838239041a055485a8bb30b621af43168c330af905562a18f3d1d11050e20b8bcd17ca2e445d18143166a05540258bd717be034c64241439722105c5e68ba30b7a005c6a08be5232201a4114874704b24a7c35e8bb30cd206bc0a18bd7236a3c644d88c2f110a265c94e8895260e128c5ef876f0f5e11dc3798a3704a221a434289f682872e4420b9191179a2f9400b8d41174616f412c86bd0cd21b1c0d38069253e2ecc32385230e8e08a453886eb1ea207942c68b4f17be034c7aa8481038e27f44d789670aba156c5748457089a050a12ccb910e8e27544eb89af110a156c8da8895089620a4124c76f1edd09165f28155166a2e444148417179a005c58c85cb048a2df40ac8d4124ad091646887e282b3055459a8b9117ca1d1c20b91911ea22d3c3758829179a05645d993e70b620834190844b048a2c6401e835f21fa266c4aa88471d322d9c25f8b7c848b05645d98d9d1ce5056637588290baa16aa0aad39710520564a588b190fbe2df491d8b67069e005c0aa8ba31722105c5e685bd1a823da20accbb3082e005c85a815517462f346a087df16fa3d445a78e5d163224c473941558fbe20a420b8159176609143758f6d0b36012c5708f6f14fa2f94193947902a9091623481590dd609620acc417179a2e446248b190b961f7c762882919d2338c2ea8543070e23348c881590d8a5224334862d18d2445c2bf91eb0dd6012ca3c824482b32e4420b8ce3119a46445f28ce9070e20a44eb88850096056406987f10ede3dbc2a1886d03ed091623488290489056641486eb049211a40ac9479048b1c6c12285d504b32ecc85e821d1ce509160fa86eb1052217442b8245217a1cbc01988af0f1a31720acc6eb10520564793876f292d0926375882929fd056e375849510525204a3a85f7062a5392020c35b0452125420b8bcd002e01a46a08ba30b82397405c8def216a19b43388e49136a3bdc020890f06fa24445b384130771056641480d317ca005c20b8b4f17221d1c59a87df15c205546a08ba302b252c43db94be82b3005c5c88417179a2f943a38b350fbe42d47868b19126239d20aac155082e2f345c8852b002e31240238b191d8a172c0ac90b5176619741608e411ce505660a886eb082e005c414864119c6420c8f5809b18d222ac4124155882e005c41494310ade31247099082825f2184461411f90da01dc200912481b31bbc21c8718815f02bc6b5808b0cd24aea057c08b0cd202bc95d9088818320ac73586eb018102be00b808b015e20ac2a288731f8e39ac1bc83e917f2343417b90c10dea4e2c9ba40af811619a479790890cd204ac38b882b0a8a09a443786f304ea136437f86cd26a9022e045812f211223340aa80d9144202bc609909e815f02bc097806902b218cc52e88751fae19f43408e7d105618ec31c80d9144225ec14d811f07ea022c84488cd02aa0b3c0ad8359050e46cc43c840f0dda0d543b783b907b211d420340af81b2288443c811f07ea0a6c097887502b23f5c73e80af0f720d94034863314ba19f4340863b0c7203644bd808b211223340aa82cf0ee61e241fb8355081e21a437683b907ae0f6420382ef0e6e1d820accd6301b319a40979089023e03640ac81e58dda21a43e8838b0e5e43fc90a8226839725641e34159823e0fd4097808b211223340aa829b213e0364434866902b21ebc46183d7093a0d3490a840682b304bc08f83f501164224466815505361cec63e40d9811604bc84488cd02aa047c1fa80690536034c1fb877301b2427c7e589fb19e627bc7ba887682ab1b745e440d987ee022c0979089119a034c4b3811f07ea01a414d877301b218b473e863302aa056c1ac931d1b3216e20aac08b025e4224466811f015e01140aa90c70b71055608f83f5053604bc1fb8773059e022c84488cd01a63f6206cc3f70ee60a6c08f83f5059e022c0979089119a034c4848a23144e221448787f7220e036421186b70c2605540ad94191a3d055616783590d69036608f83f50e8e0a6c3b989091446221416784f7144e243c50d893d1052259c4d7812f00d2022c84488cd14ba2ea42dc868101b2040c4df930f232a056c2038343143a535c20a83d915d205640aa84bb0c1d0366097806917521a0408f83f505361dcc4848a23110a1bac16784f7144e243c414808b2112233402287b906ca48648638ba914ba03641a8855b09ce112c296871f134a269c0f083b906c2097c140419d82c64d6a08fcf51025e4224025887501162334847829b00d2056c1438a2112ce19a408f8407068a35b4182830d144e243c51189f307ee1dcc06988470ea23cdc5d484cb0992133413c81cb0ce2050c5ca8c49161606a471c84290829050e05980bb0271047e466837d23a608747f382a92702011c2f7811f033a22c419f412f802e022c43a88f1025600dc39f808b10ea005c478812b1056079412481430a8a21cc5fc86691b3a0114097885506e60b5c0b0805d0ce639ac12c814f1c790b5e0ad83f5002e00349d786eb073104be09582491b3a022c43a801711e220ac0f2854510e62fe442e812f03b20b5a097c2f70a8a21cc3348293025e375431593830ae2111c91680a9066e1cca149c6f5029d050e095887305ee00dc334837d1892))) (q (q (ReplayFast.packedGroup 6 0x26c4148c7916fa03e458c8f51169e2f3482c81931746350472e41938382026c7a880f900021bac6c580dd1052175490f936507d6123c07b8fbb1d1a084c4758fc1068229ac064851881f301045f681af22a5026e04d80dda47608ea04dc0dd1052010404d85e3284a22341c788f081372f940e08b91166a1d1c04d8ba301ba2f342de919110522c6401e80f9110a265c4a384ad08ee112c85c8f6f0f5e400a07ccbe50136037402081c11722275c0958bcd1746350482c8ef081bb010404d8ba317ca07045c8882917da1b542ed8b190b8a33b45be80f9166a037449c81931abe454a0c9cb1903822e442ed882919da1bac50b8c5f01f22cd401e8fe306862e8c2e28b4f00023d541c980b91a2607440e683690a6103e60208bed2206454a04dc09b032633a204dc5d5008204c441481c10daa150c2ea804119d2338c375809b01f2344c1b98c4104421b2c348878b1f31088617c854319d20dcc2ea8d1310521b54634832f04410a260fc90df05121e3a110c54326b21cbc30f933d0a2a07e416a40f9813620a40e086d50dd633a40ef8c6901f201e40c3853d0dca3bb4a1590de83bf33a402386910d2a03cc10f842b0442077c1c992071b05026e41481c10daa1bac6718ce9008e175414c86cb0d221a547cc89f50c0e03cc04d8071019210ac02687cb0ef60e4c0fe800304a90a663758ce918d208ec1be8373248a03d211dc04128f507064148041022202842ef808d038223c411d854308d648242c087930dde1bc48238c688477010408881c110523bdc5f6809d06fa454a0e0c0410222177c0468b7d10523bdc63c8bcd03821e1c1b98b19169e15dc5d1823b089609646a090590ac509662a586eb20f108ee08885df0475070608888290bbe487a0adc0411ef104460208056811b20a42b68f890f660f2a020c111008217dc0ad8e91011a2eca0adc111008226fc12c88d1119a4c3ca30825f02b6070212fc0170de61f44434872f0e5a121c241902d018b0acc50a404184b223340888417008203145d9825f0bd6357c739425f882e044412c88cd008203145d9882d11a23b145be8be5002e1a1c73a40c5905a130477b907b28bd010612c88d1082e3b1458c8b7d119a2f940888b4f04be03142ef826700820a1e8bc831484cf1224466841722ba0f3465f88af220a0112062cb19082e005c5d982670c5a350414386f30fa20312143c417002e099c6a08bb31ce60444546825911a2233420b82a92306431c0e040c5822217ac5a7825f04b2234446687770e5e211c5b382a9018a088c0e0828182a240c2133c417179a2c645d985b5002e42d45a7825f04b223447628b7d119a2f9408886c11cea27541548687129e2cd402290c717ae070416c8f110de61f446be913c84bf09644688b7d0222105c5e680171026205441590791a822e8c85a9267176509660888417179a005c643916b1a822e8c85a8bb304be2c644238b6725862d3c9338b7d097e0de452483f3102e1f6c12c933a84bf04448198acd22123fdc4df8431071e1f443e381c084b3303c19d424587fa30620e0c0d326e504464368111048a07045d988cd0f8e10c44208e72848b070408888cd048a0b343e38cfd011e4f3420e9022848b07040888239882e1f1c07e88610ea5076e01e842e8383044446681c10f9a1f3c079923510da3a520e0c86d0381071e07c93e322b5070608888cd242d05ce46684170f8e10c404788570286056440c8c4b0d4a1a9c2c889b882b3362c3979193288a091c8d24143919a1f1c218885719fa23042c881f2822305640a18be5172204441228bd70e72105c5e68b190b96464400b806902e62df40e08bdf01a6212c3f889fb140627bc483860523f107060ac862d028604441228bd717ca105c00b804b0fa221a452f8c4d222e42d20b9c8d102e62f7c3e88869038d05ce58c882b1f3a2cd401e88d1082e2f3400b80690c6218d45f28bd70e724644538874d0ee2034c0e08c5913e227bc4ca847d13f61f6c3ee8ce30fea03cc5d982cb058a05ca0e0cbd70ee22c644158f9d166a00f44688417179a005c03486310c6a1ce453881c123f227c44f7899508fa27ec3ed87dd19c61fd40798bb305960a640b9c17308f600aa0e0c77111a2105c5e6801700d218d431687391632172c53881db13ce34944cc89fb21fa1fd422582c105960a6488b84bb176605cc4238b6707e607047a241dba3ae4e620accbe5172204441228bd70e72105c5e6815901a6212c0ed88850b11076e0a1882b082e2f345c881111632172c8c8801713ae52244688f9d1dd21f6c3ee93cd19c642d45d986bf108e066c5b391e11e89071e7d588bd11760fcc91a8e7482b304441228b191722105c3e8815913ae3ba4a44415980962cd401e8be517ae1ce420b8bcd0b9646444a88997095611dc51b820d02aa0ed46338b7c82ab2cd45a78f1106be08f20a1cbe5172204441228bd70e72105c5e68b190b96464400b8d41174646d478c89b1185e265c94e90fd17be012c59a411197ca2e4420b8bcd002e04445be88d1070a0e3c6a08ba30b7a3f6c5eb91b5136230bc94e81db17bd044620b8bcd17ca10245c89191002e050c4158c4902b217bc59a804917ae36d45198b4f1e2212f45ef86f30fa221a46268155112a1dbc3b281c710d21f44379882b082e005c33181111e861cd40ea8150838f) (ReplayFast.packedGroup 6 0x1dbc7f78a25120e3bc45b18f5127b252c42f185291119055631f8d3681f3028407c802881e304ac07840f9801a18fc94d93f50f41038698a8068814321d40508fc70bbe3a448ce815a814303842ab80f9013a3f1c3758829014212248dd912f0e621ff43e240f981c200a400685571f8e45e44808f5100d2211459c8b1f16be32e45a940e19f8e177c2ab80f90052003431f8875005a3a440ad80e12982354498440f9801a3d4475a40e1860221146bd4031a5de2d02014c031001a52f40bf802901f2155c018809d10ea529407088f080633d445a2817f105200a42ab801700d239f401887df282a2dcc5878c3925be535c2d3914b16b900c6014803116ba07cc0aa8bc68063005c0348f51005205fc4148557261e00c461c83511255055607c8bc90ee605fc3758b2b002e01a42ab8e7d1ea22d14414802914ba0d1c0aa85f703262dcc18a8e27143a02bc05d858f07b20f6ca0081e90975055600b85571cfa3d445a2817f005230e40aa8e2716e505fe07c8bc9178a1e0c01485570eae39f40bf8db70bee2c3c7a88b45180e44da0bfc7570aae39f45e2817f175223645e280f9179200a41048d5f05522d141e78b2a84132f142ab87571cfa05fc08541f38096097a0bfc0f917921e0c014887522d6056c74888d102fe3bdc43b8b7301a60d0c51188851f962cac016838712ed076e2ef815a81f300a42ab80f90bbe076c77b81f32306082412c89010912527a104c1db005203e42ef919d03e6452c5958ef706e62d141bf8c39161e460c5b988570aae01a473e9315144226bc4b3856121f2112c0f081ed098a2f14401871c83e700a407c85df03b63ebca5e800c83b700a430e80f8838323343e384311f5d03e601480f9036e2f3c46687c70862215c0e084b5010a0aa408541c1919a1f1c04781f3193222f4195810a81f32ea49d58b5d06f24a5446c40298aae04ac0e0800d01f200a4473821303b620fca5e41db838206dc00641c1847600a62ab81c10d3a2f1401480f9170e2f2439c87830eae01a473e81db179e08246ff83a317e2156c02589b124e22caa104c0f90eae01a40ed8bcf04260e3ca1141c181f207041094029842603e401481c183260822014c1c11752155c5f888750d3a096c01489e71986156c6a0801711b1096e0e08ba911b208ee07c8213071e0ac20e0c21301f207044738a78838308ec9f68557005230bc51181c1179e005c73e887e8383155c0e0423b8426178c33b80f884433ba4468837909ea0ebc68685171c8508262ab800d0383076c08740f98aae3d4410482211ea203e45e481c1119a1f1c218909314b6232459542219ea203e45e48213044207060e0800c844320a4466817315e9084e7a88557041334ec5878b450aae04ac96f8068821f04ac03440f9970e155c07c8bc50d3a1ce492f40f9968a2dcc2ab80f90256043a07cc1db179e2dcc7a88b45262a28844f182091052259c4d780f90c6e1bac10982210bc6153c0d7858d26a5088637588290aae2fc4361855a84271bac41494d11262169c2ad8b5d0896329c18642098fc2155c5e28029079e012c59540f983b603e45e741db8c06155c7a88b4503822c3c69d92de838321145ae81af036f210c5d44193871e45520aac8d11052028425f810a822320a41bc84bf1fc604ac08040f98aae34ec5878017176e155c7a892df1689021ea698799010d03765a28b4b16022cf459f8b470c5e35947cd40579be62c8a02ac4f9201e27aa020c45d0073010401c811100aa23942f881b722d609ea02ac04117da015402b80f91631015e02b8041179a2df406e8f51169e2e8c0958d412521015e02081110072239c8b58056822300e402081110bbe05540adc36311e245aa0aac0390222177c0aa823b2296205468994dd0d2237ea0aac04117da454c088803901ba28f201cc15b01ba08ec01c8f5129d605540d78bb282b708ec17b803906fa3d446678fe729a636ac3cc85c308fe287a0aac04128b1037606e815b008a00e45eb8b3502aa1d045c88193105617ac90f8c8700822fb4546923100a9056e06e80391ea20b1c11d415583261c445e680dd163220ac01c8bd7045201140ad8b670cce3d447628b4f1aea3c4408885d50a86338c67492311722172c0aa8709089616040558d431b51055606e8b1903261c445e6815b16ce04442ea8ce90452011467192311722172c01e85431ea22d3c01c8bd71056199c5be82f71d8a279c4f48d2112aa076c6d4815501b602ac106859f02ba1f2c1a0419381ba00e402081110baa064c7f3855319c6285c30d87291daa04a464990470d96096a0c9c11101ba0104022819303a20704a3d41d1905632fc76a82e31df107065be8be500720b6459a85d501ba2c644158bd700822e4430d8bcd11e2082469a8f10832704440c9837919d1064e08880dd008a064c0e0838319d1071e2a18e330b4206540e341c1966a037458c8b6706a600e4088861b17222f9416c85d510562f5c5a78f1101c62c645e685cb0a8611dc4a38f151325064e415856d197d03766ce823a807301045f6803900a9026e41486eb1d0e353c2ba890b019500e60e08829013631e45e680dd166a1bac7a88b4f01f22c64000835f032647f47c4858d0baa317c7aa8ba303c2074401c921d1dc1064e0e0809b1ea203e400086eb1052064c09585d5243e49dc1f541938082)) (q (ReplayFast.packedGroup 6 0x4a1c09e419b814202f4014863f0aae1f6c3ee88af01e607240cd8187030a075c0578bf11e45075e3f080d30052041407880a1002e01a42ab85e31c4201842d1881f1046075c09e817e83af2a149d241c981421f743ed80f3009202f42ab81c90bc63884076812d1fea28020e4c0a10fba0414011855703861bac4f0838920d2089c11685f8838700a40118084817b00a43f0810501e2008c050863f0aae08d445e8a5b078a22fc7d180bd17e2510c0c581c908e200d43d181c283930e3c216828d256504160788023014200a44088829020a06ec04280e683871acc53041bb919a33f2042c63f01090416414882d102a204440980f10142005c03480290bc6483c03081430fba0ddc759821f01ce1e8c6488669205a056c01a8d8081e302840788813102a04142f1806100f601dc1644105820a03c44148023014200a431f81bb119a021407341bb81e2028440987cb061504160788829105a205401180a10bee28ac0f981c101a6039c0828ff720660e3c1889402820b204c4588e8b0e5903c601180a1002e01a4014863f0aae03c446688d1115a22c40738105137e50dca3081f3015e034c0dd83290e661cbc199940308ee120c40f88210dee288450d85a9135e26ec49e855d0b16182c05587e4837751cc4fb4105814203c446680e70046005c03480290c7e0414a588193010a044c7f689d30ab1044e0578113170502162ab8bf110ea02120c9c55717e218fc43a86eb0109041605080f1119a039c45988b1115a234401180290c7e155c0ba80d303261cbc37587a301ae0ccc7ea81048327028407888cd0aae008c45688b1116605d406980e7002e01a401489f705724a1c0eb85c30aaa2be4710817f8f4600d48878d8082eb005c379838b0e5a1cbc4fb84790b8615540ea849127f104461d580f3022253340e1924f03760182088c6f31dca1d9426a82711ab209d2082c2bf0f062e249838b2c81e302841858a5b2212028445b80f1038221642f1838f047103c605088b91dd200a407391090046028431f855710ea270c23885ff010b030c42384fe804702841fe802301420214078837f05ee388c24d833b0446144c820938a81e306bc1bf88af117203c4849408580460dfc05080850fb6100c17b849a810b485405040238142008c0428101a03248d2042c0a1004648543ed87dd1876100c0798fc125ea4fa40e4940f0b49008e050801700d24c5451289070aae02840428351015e005c03480290c7e21d47638023092a41442fd81c10221008e2ab80a1010a008c37e80290c7e28944838351015e005c0348a1b127a182435e84f3144226bc2ad843309c60404297408587e60de446880f12845008e014863f0aae0d440578a25120e1af428d80a10046044446687c7086221040424023805218fc51289070aae0d440578ec70d7a146c36080a1002e01a451089af0aba286c49e860b02ae18242ad843309c6112c04a89bb13c614ac01181a9020a2dac0ba858a80472c44583878305521cf457f80230e0d05d623b82a91e71056e31f93c08227028400b8069005218fc4669315289e039a080c63f262a3c8c5108a1b144a26bc49e89070aba156c304860b09ca3bc4219817508c204044c34111a09a3bd45bc4101927e03e2078d33b10223aaca4240d796f22dd46118b6a814305fc014800d0142155c0c98a3d01ae03c408040d78142064c0d78f51005218fc088855701ae52cc0898a21135e15742cc815b1cca2d1a089c45f066504060508193035e04040bf8f51005218fc00681110cce155c37583eb1b16044c03b80f7296628b40ed844b2189076e3758529083246947e087af1a2d064e080817f1ea200a431f800d0142044433388430aae02bc9098b41164e21ec72e8a1314422c2c84b89af261e424c2948bf11ecd05fe014863f001a028408081110cce210c2ab914b240a169c550809b02560ccc0348a21144a19bc4d7890702b2425c7638e65261e2e0a0acd4d3035e0b6a088c00d10860e8c414881502020284014863f199e04440d79097164e284c12088e702fe1d040f141118142333c00688430aae04ac03483a3105200a4088909716162c9c1af8610822304042ab83a31052205c40980a1005218fc1f5811301ee0fec2cc833b135e21441bc8a2102b21efc19941018aae00a405081012612003409580690cde18fc5128907144226bc41691b11de20e8c6f783b7102a0c8c00688431052454403483a310ea23c40888cb902fe333c57f417f801a210c0d7837f1fee2e0a088cb05035e484a080c557005218fc00680a1020202bc43a811111e2424c2ff887b02ab2894483813190863b1a088c0a10aae00340808f5102620de442e85a7022202749b0812b10862ebc85b878317550446050855700520404057837910ba169c2fd811101cd04c643a837d10b200844784111801a21d42ab863f108613fc5c18ef113aa274c4d78cf30ab621dc22582488203028409888750aae0c6c0d787570202044469a88f10836334a078c66f01e104c605080290c7e155c43a8131144228944d78907035e076c095815482b72cf405c8b0682ab05540064131a61200a2088c875022204c20aac069236241943378def1de22cf2050c557005203c40148155014103e604a8f62814303e43758029001a19bc41480a10c7e155c4228fc716aa16f42ad844b0e32) (q (ReplayFast.packedGroup 6 0x8c3f780c3810a00bc011841701ba008c20b855701aa04ac01788750046105c00680690c6e21145aa8b030b8a030a046c08d005e008c20b80db01bb1b547e340db80461fbc046c5570046105c006808d0062043a046c0850046155c2ed8c77011a18dc087408d8aae00bc43d8a2113c602344c18b48811b008c20b800d01b621ea042c023010a176c4538417011a044c27c802f0daa1d5c034800d0c6e037443d4113805e021401185db114e1b54046805507263f8a042c08d0109035e2fa909c811b1d5c0348637005e008c358808d01ae176c2a78c792206044c58e8b3b169616bc16787a71696008c20b800d02362d246e98fd5220d044e0118c79011a21d420b946b0686176c31b802f0aae1bac50b8eff0b1d035e011808d25a61d5c20b800d023a044ca53835b01ad0476011841721360032089c0690c6e008c20b800d108638ac58540558dd633b402a808d91d23272017c557021e18dc43d8023082e003443a8557005e20a42f888a7013a02348a58f5128c2037675a80db9442259c4228ed7160500c684d803101af210c58540318c6e02e4a7e931529ae2884a418b58805f008c0178031010a17c430c40858046019620b8fc68063008c20b85f1005e09ec01188750aae00bc0188f51025601a431b8085017a2d2c0328b78817b008c20b800d0143210c0408b40810b008c20b88750aae00bc01880e71f8e4c3c042808107450216011841711b102065d583cf164d019643d8a21135e259c032913721f22eac0f68b2680cb413457f8d97162100c609585f10a722394973882d1d4a00c436f86e70ca205ac1ea40318be20cf4472885f006204ac20b86af031647c491740318a7201e40df9023049e4202017c02f004623948b5402f8aae008c01885f122d61224748802f142e09dc60086d105fe209495a90128063008c2f88e910aae008c7a880310be2105c244856d147a45e477b8a172a420e4c6f8811d1b1900c62ab80231ea212242b686f3147a3bdc6a2873107261f4c3af8d88805313cc27e8db0804702142ab802906a2008c050801700d23d4401892df010100a604280a1002e00a405e804b01b600d40828065042a05cc7a880d680cb019404280a1017a0414023804b01b600d400b80290f8e1f7462e872b01ba4b641c380d681bb23448068fea80cb028405e81050096036c01a8085002e00a460080650f8e1f6c3ee80f31a0e037406b88d1201a0f1206bc557296618fc43a87b701ae156ca5094b481bb028403287dd0fb603cc05e8c01246a16940868ea11152098a032c0bd010a00a42ab80a1020a012c06d8035002e01a443a863f042a05cc3db80d700ca3d4406e4105a2d6177c2448c010b3a22bc97940db817a1bac06d8489180241e206dc0bd01421f7c375882900960214014863f0aae21d4a59804702e650c40ff8ae127d24f94648848f08921f742258e1b0ab6036c4da89af125228849ed92d1255502f605080bd01e323444e140bd8142008c0428045017a005c034802902e603c40698123020903c605087d110d204cc0118085008a02f40b981130aae03c4648872d109e26b40ba8250824703c40508023010a011405e81730226005c0a181230fa207942c8872c828702840118085008a02f40b980290aae52cc00b8069162a4b7c0dc8324824702840118085008a02f40b980d301e204cc427801700d200a40a181230372466a091c557296618fc295812325a21dcc512910f120e1d1c46f8afe8247048c58991e9165d050e5b5860d26962dda099c9c3014103c60508023010a011405e8173002e01a401480f1056a2234069810481e302840118085008a02f40b9802901e220b441483a32336035c9eb8c23296903c6078848f092202840118085008a02f40b98113002e21741c982f5026621a43e8902d20621cbc0ea93e8826702840118085008a02f40b9885d0726005c034802901a606e4082c8750c7e0412078c0a10046021402280bd02e6044c39687310fa21f7499b902f01e2215a089c875010a028400b8069005218fc37986eb01a6041601a87a306661edc5118a77110a0afa078c023010a21741c980a10e5a1cc477d82f50fb622bc4548d8903aa1c942d140bda2d6177c24488cd1eb102160508557010a26fc2fb81c1020a02f40168e91050d02f60508085020a17dc0e080f1017a51841c88043102204cc4618eb30fb64b6439594ae820b234415640bd8052028404285f70382039c01181f301a626fc31f80bd105200d4a018333144622144238b1f16a63f2c5af40bd815e00a405080850bee0704073802303e6034c4df801700d218fc05e881f10421bdc37a86eb28060ccc2d48a21143628944d7893d120e15742d9860b1bd202ac22581370a36533c05440bd810a02f4050802303e603c42ab81050fb61f7407981131df6120c69341138142155c05e80172769041600b812f0e5e089c23c8ca0817b21b4050408581e202842ab8105010a039c46687c7028606ec52d849f118220640de886123490216050886d014203c40118017010a012c3e886f304a21cb439781bd017a324491a821f055d02f609787ec810b02f40148105004618fc0bf94b1015e064c04281131fda274c77883ac82ff1f8406980a100520414078801700d2155c0cd81c31c425094433817e8387008c0508557025e070c37590b90e5e) (ReplayFast.packedGroup 6 0x42e40fb85cf06ba1544249410f86ae1bcc8798275086e1542070c2bb0fc2035c5ac80cf16ba02240708b5f021e03747ce8fc4821f001c5ab8875019e013c5468c87071a036c47840e1800e2d5c37580e116aa17ac89f40e18fc2033c5ae80d716b214ac7e2804f1606033c5ae80d716b216d4044801700963e745ad8e1116a618cc92e40d7819e2d74044804f1606035c5b48017009604147ce8b5b16aa05cc5a985cb16c606a4295845d16ce3844319925a81af227c0678b5d0112013c58180d716c61174a608b6716a6001c0d48b570baa150c07082070dd62d540e285cb16b6149465540e188ba2d9c0038b57019e147c673806a81af227c06787e109da018a067c0890082001c5ab85e70e22215c06b80e100ca150c0948ed519261b2c06740e18082001c5ab84171135035e020800716ae179c659900f0e22022402782070dd6011c169806501ca150c0468003051e3bb416a860703be187a044c8491056022404ec00716ad013e03185ef1056013c42e4075800e0102031cb57000e0aea027c391163e0e3c1c48b39105617bc42b845d16ce01d400b804f11e2018c316809d16be035c070409d871215141c888730181013e4728b63079e013c5af407588ba2d9c2f7882b07222c7c1c48b39021e2d8c1e78b5f02364c5c08e809d00ea43a464d411d8712043c2f7811b10564c5c1758fc682370e4458f838916720e3c22e8b67021e2d8c1e78b5f16b620ac2f7885706862d74478863310f628845118967110a046c6cc905f02f1046e5b193c901a621a409240638bde215c1c780170a8a33142bf845d16ce23c403189f521d5018e03183bc822721d4020409d84ae0272087c45d16ce001c5ab8c49163e17bc5ad882b2646215c7d78343071223945b48b3916ba1494319887b143624f42c7810f03da2d7a087c1e108ba2d9c0038b571056291c9978b610dd643ec529876f02a649d404ac60b0c12025426684c90941038622e8b67000e2d5c41585ef26460e2459c885711ca2d741a18c49163e07b40708bfb16b5038622e8b67000e2d5c991838916722d546248b1f0e8207b483a876f0dfa01ac2d680c50f2d03765aa87390f061f843588b53000e2d5c4158a4701ba01a400b854501c22c0c0d4810f163e13b443c8b5919e61152087c52b0842280c44a40e1800e2d5c62489b3163e0f3c59c40dd8a561e0c5a9800716ae20ac3198a6f14462894442890713164dfc94f8b1f160644ec97f40db96a62c0c20b8b5d0352005c5ad8633000e2d5c5af912916c629bc5128907190e099c203903916b1035e0038b5701ae2d4c41585eb25fe2c7c0818b5f10ba0e245098aa881af20ac9b040c38bda095a05ec0bd081d021e2ec8086817b05dc20a408789123a0450b93e901ea1682042c46b0bca14e403e84c503fa011203ec46b0bca14e477681a5224d018e01b8873019a298c9d487c31e4e47140634057906a4632029d0e10e8900c64388030809f179c415864b27e221cc2a2807d13ea15940a7403184e21012017d5190889008e4388c56800f3d440118417000e00c402988e50bea217c1bf8fc6800f008c00388150062189c02988e5005e013c02485f5102e2044409855710ea362ca099369059203cc2458e7f0b3e1b4c9b8812c80a7013c01180310bea001c41488151022204c0178417001a039c02980630c4e02340798a17043e021c0428057196e1094816408d8d224dba043c7832535015e011841710f228844f18007105200bc02787a31b02014c01880e700ae0032042c7a30faa00d47588d811442278c02b40638062039c0278007105202f2029c03101ce013c01185f5000e20a41bf8d230179013e0118417001a155c0038829025601a4018950701ce014c3c189811442278c2fa802f009e3f9c3d08057908a2ab2029c0310046001c41485f5082e00347f3929a8063001c1d18829005e155c09580690c6e00c458892c500a500c62ab8031025601a40178023082e003402b8063010a3ec42d385c51fce1e82042c557000e20a409580690c6e0e8c01780230f06023451089af12ce3cac2b08b8d0e06504487c8b6a80c7015c2ab812b00d218dc0178df725ae158202bc00700620e8c0118417001a02e44228ccf160500c600383a3005e00c43ab80571442038202bc9e3135e259c02b81ed08b207b49708b068063001c1d18829005e155c58892c5017200c44d7930b021d00c62ab8a21262a043a003c02f0aae21d404280c30eae01a431b8087000e2c4496280b91a6e3cb2003c0870eae01a431b80630062008c472920501860214017855701c228844d7896700ae07b40038b07226e43e429f89d9280d001e0038e65142642ba043c75700d218dc0618085005e2d1c59e8b0108b617142b440638aae04ac042802f010e1e8c0318b8d17121e0c6c0406380d218dc04380c3010a00bc2ab8063258a17145808aff03464132031c0690c6e021c0618085005e018c31b8b471db22d2a031c55727ae018c76c8a21162226bc6fc4087805e030c0238031010a021a061c031004617d48a5802f004600c485588e50daa039c04280bc8063008c01888e901ae008c01888e91a06008c042802f0aae105c76d800c811b1d5c0704031805e008c20b800d011a030c47280db10ae176c018806910de1bcc42c87bf21e60e4c429879d1bbe0b8c0c1927881b7))))) (q (q (q (ReplayFast.packedGroup 6 0x479441692b106f2343417b83e921820ebc1068223213200e40038069035e056407b80f516122e04a1a835f007a1d04046823d1a822e644a68cf3063a3fbc99e84d51cb5044e000882d0136209c01c800723ca4ac4592812b074620544088813079e2e7c0cd81131612065c1f580f723fe398c510934c822700e400381af2131000622e8039000e067c84c811310e2117401c800705ee068c5b6932502b20ed40008c2c8347068c17b811310e23d440d781590b2e30b20d1c40908ba00e4089809b000e2c940958d411ea22cfc1ac887b144e243c2c781a303c24ac45cf932f1735067e089887108ba00e4003812b0136105c1108d4103362e7c43d8a27121e067c0d1c007173206bc2dd419f8256117401c84171a8221ec22e8039082e001c5ca812b022621c40cd8b9f04422e646a08069013628945138907121e4a7c5c0930f182d066e1fe81ba8227117401c800702560bdc0cd886d082e0ff46a0819f022606ec5cf4113882e02bc0958007173221b45ce80691ffe286c49e860b026e1ab40899124833f001c20b822116da2e645ce809b164a04ac03486c9173e025c7ff8a23110a4c1c0ac8b808337026c22e8039000e2c94095800d0336067c0d185db18ee05640038b81173a2e7c9e892be8347003401c80071a824bf40ac8007173206bc69d8f251611067e22e803903360034003812b00d22db44ec932502b2001c5848b99173a2e040cf8b9f0ee6263a0cfc0070cce2db20cdc45d032f00e40039098822704ac9da409b82260df417b809b032e3d4412986f51d0d065e01c80071a5e39541be8197199e3f9c9c092d31f7d065e01c80071a5e0df40cb88f12039026e424809b02ea065e1fe902a8137395401c80071a5e065ca52889f013623c20cbd103294a20a41be92d30be22394023938083272f245b98bc5168a064c5e3415982b228f20c9d1651655060e0d083e1082105fe0098547009a10f42bd89a90b0505e6069884902ea210ca018c4901a60b1ca01417790b2215c1be85eb0f4505d60068bea82731334264813882e71ed4a32416b8f22489a0a1c059049a0b9c40341338df6225a093c2f717f230b437b86f51a4e03d497c8340824b03bc17b90d70b4a123c293821106823f04093856b0292309202bc5d300ad048e37b8a30823f21b405bc8d5016e48d43e78fa4816f23547e980b6823b1244170411ba37a0644007c163001d043e0c8811e81ff21a470c88be81f709bc3768a6681c30bdc06ec19d0765036e15e81970a2e03ca06bc8d7265a4b043f587db01e5034634b88f4809f467c02740cf8ff21fcc13f84e906c1031600b806980d2019c5df409d85fa3d7a044d3e90b4901c6a8c84de80c71bac031883508d636b48d682c31dcd01ae39f832880c711ac37591ad00e243b403185430bd60c3a031c07103e211ac03188230dd646b403580890aee43b42f683b707350226411806b00e207c441a846b119636b403189051f7a2a142a1815110360224022809d0bd60e6c1f783410e4a03ea04ec83508d6232c2be8eed22f90226038846b0dd646b42f690ec80e320d423582c31b5901ae3758deb106a11ac4658dad0dd646b410e8223120a05440688ee680c720dc235815103f636b202ac19526c5013e20686c48047008c02a80cf009e11745b380071ea219fc5ab402380aa02240278023233a2b72011c089004601546768b5d019e2c7c0278b0316aa00f42e5806b11ba23444738b6716d22d8c00387470a562d5c2ea854301ae018c25684ab089611dc2c08f4323d61682031c99713ae38d4031406b80aa11745b38ce30139015603280550575018e01b806880ab01543f083b7018901565b18f511f8e11745b3800716ae008c0678089009e233444887c7072647cc070886900d5008e031807101fe01c40118b63019e2c7c5aa874701b62ce483e80550cbe2d7a02ac02300e22d5406d907d16c6033c58f8747009e2c0c01e80890dd601545ae85cb0a5603742ea854319c616349ea936511a211dc5b484ab132e275c71a82ff287201a206ec02316c62d5406d808900e201545ae852b009e2c0c2e586eb20fa033c58f8c510e8e00f4523840727ce0834190844b08d212b481389931336265c2788cf312aa275c8d9823f058a067a06dc3b500e1035e4818b5d0706033c58f87470112013c5818a470baa461c7c58cc1038e2d7c13e8b6916ce123c3c1898f066a51540348eb71ac22d82038c023019e013c06b8041000e2d5c2f380db00ca03942a1861b011a1bac7f180f307260bd467b8d1d26ba222403840db8082001c5ab841716d2013c067804503a2185206bc023057603165ae80cf009e3a0c5a98b63008a2c7c0448b03000e2d5c06286eb218e2d5401e85cb0a56495c0f586330f5e01a49e4854505e503160038b5710ea2d745b1804f16be037406d88f1190d008e0678089009e117439f8b67000e2d5c070806b1ea2008c1c98ce901ae2d62011c5ad018a43cc3798f890ffe1754017802281c311745b3800716ae033c044804f1ea20054375857721720ca41908d3d135a11745b3800716ae033c0278089002a17545ac8f5101ae239c1668fc681af033c0278089072622447e240cf8112013c58180cf16ba035c2038b590b6a03845b1845d29822d9c5a9800703522d5c791862d0c6601a42a28873006e1cfc08780a50aee) (ReplayFast.packedGroup 6 0x282057c5170a161b82050c82b004e013404e80a108724922050c82b10e2009c026809d20921be47a44081809a009c41588710002150c8b690a1010202840a2809c814320ac2a185d51e86017437c846508d210e421b80e3203e16842ce8cc5019a17a479880ed0a2e1aaa04ec871013902060408f26813b0bfc78482748103428441588710a8645b42ea802704d202042bd8f99013a025e41082ff08723b3a040c0270a86175485083c304d220ac4388001010248b441082ff1d9e3074700843f0cc616842ce83c9022a1b2c42d40818a8617544158871074e4124326404d81020e940138c1910e21bcc026405f84de09a443880370e2e017c079850f1c5a14741d8927c8103009c60c882b10e2020404b882128ba0bfa04bc8712092053c9cf4081804e306441588710102025c04ed04901320eca04bc0970102009c60c8151105621c441082f105fe1db421c809b8af617bc0b69340812f020401381711e4e0a5460c88710eca3d4422e83b710421be404c8af08103025c0b88080812f009c60c8151105621c42bf85830bd643c43874081804e30640a8882b10e23c9c37982751e66093455a85830b02179c331402790e2009c0408271080a0edc0408a4d105621c48b6854304e21bec0098f51004e523c049884d0fae0abc6b994cd00960792049c0011f8d0206415887101020e74824408182a220ac14e4027802e00360068001108a008a000c2f7000220ac01388730a8a02048248dec8103009c439800110560bdc22e809306e60de41bf808121c2025c916805f2761025e013845d05ee21cc000882b0a8a209404b809b01260de41bf8373010243840ae820f06820764149408181260dcc013845d0072026c04b837f06f2020417b8873000220ac2a28825002e003401b83f901e602740a3915f20c2057405780a102fe11bc96a40a18a8a18b4199927f144a160448385a70261027622e8039006a005c00684dd1c5a18b41998a2117ee210c84b8b4117061d04911409b804e14d40004097804e00044158873012e1514735409781260dcc1bf80010bd6009c2a2882b10e6058402e867323060bdc01b814f245a0fe41968009015238b42bc875c812700046748001004e0bdc439882b0a8a2094375802708ba00e404082f710e600044158545104a005c00680370dee1bd40e9814f01260fe41f480091c5a18b45fb88432426425c5098b4081270bdc86091248103009c000803710e60bdc8a6837d29ba40ac6ce8ce9008e36ac19b820f02ce4e12029c19d2249009e01383fd20560004029906f000202040a88053004e0ff4110841710da20ac17b905f02e202349088d0926b64e941598c2d2249020602980270442105c22e905f010202360b883d48103009c1fe82f72422022c6844053804e0ff4110886d05ee11740298081048a46f413887d902c61c946848031a91e00c2040c0011056009c17b828100a7009c43683fd082e000441582f701020134029808d01ea10f488b408d82a2023485f820f087a045a046c86d274a48b48928fb3025d014e013886d00020bdc026815108ba0ff411084171056342419d837f21c2014c7cc858310aa10f474788bd1a4e510a040c45d0101022e0ea819d27490206013886d0336105c04b8069007208841fe800110560bdc7e086f70446392c7119211211e0d0c1bf80e104ba073ca7a871b006a064c758803d144625e44f98c4318b225d2038c6fb0139009e0138040807b33cc7f74027804e01a4006800110560bdc01e80630dd636743298e8727d602040468f5100e2022c9f38223064211a4475876f14d603240a281b70ad618cc42e85a702aa21f2038c2f70002018c32993eb0dd601c47438641214223aa046c875001a23c404b8ce301ce423a040c2f70002018c32993eb0dd63a1c006882b06f2320c8c3884317522ebc5938bad1706184c1b7403d804e01a4000882b01363d4401e802106f20ebc6418a8d0446054422f809301022f24965838081031e8c0068fef1442288c06a89e3110a443c9c69161167a475c591403d80d200340138f5110ea000401e8d9d058e02044218ba916de2eac5a08cb9164d02060008d9d10560bdc2a185d5011a014c04088190e7e1f24330872b26c902360008ce907f60fe4195811d0011020664880011b3a0b1c02285d519c633a4918846f0a22000201ec875004e3d4404d8069000220ac47890ad190e05dc1638d81007a150c22f80970326443c06a403d80023d4443a802711e242b4163800d211e02840bc4027801a000441585e7004e00f4388808d01020dcc5468e5f212902065e98fe7013600044158b4710f2288c44280a10102460c42e40a1800220ac17b8871185a150c050408197a62cb45ba82cf17a2034c88388430f460744040408d8002009c38885e71fce003441580631abe194ca1380d3011a0354073cbf701ce210c30940e797ee484c98e8773094d023600085e71abe3f9c031865301823674375882b05ee344c0468a1726d20da43c58c2505aa0d0414480f4807b000401e871101a9026e000876f09a600d201ec0010bce3f9c006803d0dfa00042f38d5f014100f637e800105ee1c4404d800101ce186c8a6803c8137179c2a18d130dfa1f8430d914d1a2a522c01ec04503a100060958001104e00e4003811316da08844098811102a20a41d1809b164a)) (q (ReplayFast.packedGroup 6 0x443d2923926be4d5a008c00105ee0ff41a0800d10da005c0348011104a076489286f50e4e349c04c9215202a1a5c2848025131a008c1b6841f00ce009e0008be917ba2f545998bcb169a3ffc6029378804b4d7ca36401185ee0ff44368fc1224a4fa40a880a708764ddc00083fd1f820bdc006886d002e0174008810f242a1ebc3e38f51004a14848fb85fd008a0d2c8be806709d500969b98001131a019c019400d85ee0ff4013834110da00340ea82b307524492006c031270e0bdc1fe80270682087400082f707fa009c1a08039006221b41d9833b001a005c7e086eb044a00dc012871b01e6112c41a810f030a052427a8467084e14f48f888f500ce1b845ee8be30f362e842d38d0a80731f6c37581bd242900c61fe802700723f040184039804e0bdc1fe8f6a806f0c4c87a403190da1f1c85c92150a26455c80a402787fa0bdc436801701ba0bdc00b886d07fa009c01882b3107100ce0008dbd17b900c6892827300ba4d6a013c3fd05ee21b400b800f04d6009a007c725001d009e7a8886d00621a5c51f921504ca0bdc00b83fd0116388c01980eb0232048401380f2806700c4136886d0d2e28fc51a9215039e099400082f7002e0ff40458e230736004c92a87db0b8e00cc2498255011a12dc25c805480630bdc1fe80170116388c018921509ea00043e3842711e900c60ca9235261a510c749400f801e0eca013c08d015d009638e8719106e43d2011c0011cb203444614015800208d40688250801b00046c24009834e0e82003c1cf0509000e0e58260800300040038003006a0102001c0010ede3d44001802710561bac0318f6f0e3611a4161829104060edc22e8833011a3e62000c00100460024436803a80130edc004802710563d4400180c10dd6018c2a1822d0642159c42b854702a220cc00a800d01ce001c32188c529e900567a88003004e21cc2a280c0801b003422e8003004e002403180490dd6039c7a8882b00020edc27d852908d20bfc01285430baa3b849ea801526ca122c97886ab03163aa4a704025801a024a004c0010046002401d800da6be00c2004c45d004e0024643800d000200944688fc6804b00347a8800701a6000c0008023108e1382004c039001a001c06980e7000600043d18025002e01a40048a60804b024c006c0270a86001c06980e71ea2000c00694ab01e2270c01c88791442288c4f18885004a28ac133402583261e8c15f938d1696092c5e94009939e443c08540039ea2009c415800100060e347ce8ce91f8d000e013800708ba00dc671804b000604a40318ed5192602941f18f990d9631ba001c027189220ac0038001008e00243888e5f01ca1bac001805905a500260138ce30baa150c415800111e2147c3758d8b038a2b647f9800908d207dc30b8025042e07d47078328804b0324012404b804e00dc671854308ba00e462480010c46001c00b8069082e00c4133804b006a21e45108a2512ce241c02f8ffb0baa150c415858108de10dc071405f968a18cc9c84037804e20ac003803710ae179c03280a500bd0196000806500623f1a032c45d004e00dc643862900023f1c013882b000e21b40fb94f51edd016614787a8806f0004032845d004e001c02c801710e6151401b80a511e207dc3758ad92872154417f405980b2017e0138c4908ba001c0008023007201a401a8879144627cc51089670c46024c01880d30432477c6b68847175a2eac5b78b0b0ea231641868e39240209e40f3813880b3009c00080630c52012c4668fc680971bac22e80271056001c478886d03ee53fa013c07500820edc5b68007173a04ac03480010046009c0068417173200c40698b9f0ee63ffc8878a2317022214756804b164900c643687c701fa233493693df0b264c9c047880d0a26091c39940278002008c01d80270002008c3648030804f00040118f51167e009c5928875076e2db40038b9d10922e7c8028845144205d44b3830d03c201645cd91e50dd6511a02cc00100461ce45c0804b820a00c2013c9cd04520edc5b68007173a00040118301004e1de495892730619009e1db8b6d0002008c1a68875000e2944095884917364794375884502ea21b420b8b991a8221ec2c78a23144e07840f48231110a243c38d8e3f082a103c3b781a707ae0f640dd80d3173e10343fb40078002008c06a802708ba00e40038d2f00950136379887104de016465886cc8097009c095845d0072001c6a0887b144e243c02f882d001a0134364887100021bcc15a804b0fa2351460b8c37045601242f18389116606e4088405f804e117401c8007001a01345b6812b1a8200040118b3f068a163c0f0804b0fa24ac457c8b9a809b117401c8007004e00040118031908e2e52013c0010102009c04f8fc6804f009c02681510a8a046c04080011ea200c47978fc6806346f40b18030809b20ac14e804d105621c41d39048809b20ac438804d004e027482482f100be1d6c3ac82952856293404b846918ae1eb204bc82b0136160a02fc82b10e2009c026809d209245b40508113012e16042c181150bce017a08ac8930a65025e04b8f2680bf20ac02f8662822720ac438916d004e013404e805f0142412417893410bde039c08993950df221c43b58c6f087215ea02fc05f1839044e2998893031d039e000802301ab105c01d40a182da) (q (ReplayFast.packedGroup 6 0x6de1ff81450e2906be080920f11863acc2e380f282ab20dc87d411b81161dcc02f40e38ede029443486f30fa21d94137876f1dca1f44007886902364bdc1e0804b01c6355c91a8fa082371f4408d401586ae005207fc69302b230dc09780f2810b122474082de80fb01f40aa8a6b018501f6042807d0f3e44e2037c0ff1c621a5a035c06f00d5069637b82231bd5068e10d82e0823b087408e401980321fea084d119021105663488158833f180c33240698c4201a20cec62500d1066e7e88068829f053c0344147828e01a20a6c14d00d1065e34f8068832b1a3c03441938d1201a20c7c64f00d1062e3258068830b135c03441818d3601a20bfc4d900d105e67a0806882ef152c03441718a8a01a204ac87300d10076437806880271bd4009848f1df5006600e80188037006c04a40cf803a033a0b6c70d095105ae03d9192821300b4084416786b631fa0b1c0cb04a5058621b8c268277032c09d401f803e114a0aec01d094105662a1935882ab17b487441518c5e3e6a0a4c8710499051641b914681b70dec06d40578a86015a09bc7c7065104ce37b94ac8263231c117412f90da0eaa095c4370d31048639f811881b703bc17693e901b5010e02181208023004400640db843a36ac19f88210196123c79e80db0b4904a631580688243087417d8dcf02ce4ca47e6411b8d2e485208cc21d107a0ca46a784431042094a08ac8210dee089437a8114822f1bbc37880f4822b03d41a040018002268a089c0011319044600083e4821f00042a6410b8002133a005c0010015041600086a281fb000418340f1800216fa075c00109d5039e000868a81cb00049d040e380021d9a070c00127c10376000906281b3000447940d58002343a069c001143103460008a0a8183000418740af800216da053c001073d029600082e880ff000403f40a3800246e2050c001207d027e0009044813b0004558409b8002370a04cc0010735025e0008b32812700045e5408f800229b2046c00116f5022e0008bdc810300041cb407580020e52032c00116c9017e0008be280b300044774053800220ea026c00117d1012e00088f4808b00045c7404180022ec201dc00117dd00e60008600806f00045d0402f80022d32013c001162d00960008bd4802f000400b8ba1179600942de8ce7171d0096000801717962fa45d0800f081223bc0128001001e05d433780690cd218fc3799299171e34dc00087bf1cca06045ea402580022e8431f86f30f7e4a645c7887b144228944d789071cca1af45ea851b0f22201200bc0011416003e3e08017004e00040078ee5098e1174136801700ce0092007c067000211745f4801700d2003c3b7826d00222f2c7f78a2112ce2f54017830f15423d445998a95169900be3e08017004f30dc3798d8b009a4052008c00100ce17cc5bd400f84da019c00088690f822f2c01380b716f6003c58b81a90f221bb419888c717d2005c8428763005e0044404403198564abc791401180021e443e086ed0662231c5f48869016e2dec00882ab050648d417388c302d60f5c5a6835b185500be00088c717d22c5c37e801700d2141448f84db235a03642df8ba125be40da013c001001e2c5c5e588690dda1f043c88763098e1bf400b80270a0a247c26d91ad01b235745d0882f206e00bc84690e4804f000443486ed0f821e443b184c7002e00c4012cbe9005e42141a4400f800221a437687c10f221d8c2638011002e00940078d5d004e00dc0188be9069200ba01bc00110d21f043c880110dda1d8c01280271762003c5d08bcb098e005c034851b0a0a136c06c882f005e25744e98de8804f005c05b85e1004e141474284db285a03648fd871d106e2a12013c5e110120aac14182e70086130c26284852859009643486ed0f821e443b18025004d00c63c887c1118e2012017c001002e01a41f28be9210a1822013c02f21710096008802504de48d2012c8690dda1f043c88763118650cc200813301e64fa426a850d0b9a1692008c7910fd1003e3c880c2801b00046c280670002004400b886d05ee0ff4012803700a6003c12e808b006200340348bdd17c600e4152803b131a009a01dc697147d00e60008be310da008c3d78f3680230bdc00b83fd004a21b401b80530116388c18b8010806f004400b886d004a0ff40708813043d00c60088813004a09b41fe82f710da005c3e39215032a040443086a900a6022c915402580ce000417b83fd06820874006868b17d208944368fc1224a04dc012898d0062485427a87af006e235c019403780022f8c006898d002e01a44b880268063000400682f707fa0d04112886d1f82449409b8be90d1600945f1821d131a005c03491570d2e48d40139443076a008a012c001002e01a413687c71796421490a8fef0cd2491a008c3fd05ee00447b58011002e21b41fe80e104d60acc17b88e10002004400b886d07fa038415b921504d6009400682f710c209b436586cf109600c4412806717d22ec47a88b4d10f20f8c37a8a210afe4e2c4d7879b174244dc58b4031802e21b41fe80e1056e09ac40f80a30882458a012c07700f60ff417b886d002e4bdc7c282b701c1004617b886d07fa004400b8053001e077412e808b001a019c01287af242a1a5c91a922b181d00960008be917ba368c5ea401187fa0bdc1a0821d001a) (ReplayFast.packedGroup 6 0x1efc3798aa108be05249f4820b044601c2088c0950221057e1728dd082971d04418804481d305dc0c080e9033a0534079405d8b0a052c02e414586ea05120aec109103e4af20aacd4f022503c617b80f0829f05340ca819c828f12247409416828b1bcc10e815e81a702341ad80d30146009c021809681eb1bd407a9348828305dc6084131a82e3afc1118fc1067203bc04c400782f2001a095c2dd2889042e0d086c70d8a18d41b0810a81130bdc0444127814a0d0c000835900fe388a08bc7851ced04465fc86f717f2049c37a83f907f603d481285a480870dec021410b8ce20f1a083ced5079a1f7497940f18632039423940e9830a01a2073c637180e3cb2071c6f71f0102be2ee80ae805717749b693e90056134205fc1491e4d02be9b685408107023c1dc810b01620d5201ec04d008a017c0498111015e14ac319803d010502ce3ee85ce813b1244074407d8dd6362a03dc0bb1e4e051c0ce402b8bba285a000c3b700010016002802a80ab430402a405d8b4a0d04112936c80ab52e419d4007812a053c0ce400588ba039c02e83b7016600143b7807b000e43ec38e8815102e00340ba807d00ee0fec04e80551d0206340de4055886e04ac395846d068212c402a409d8dd6353c85c939b0256202203ec6eb0e7e42e476f823323d9001e22e80e70dd602cc02e83b7000a1dbc148809d017e001c39f807d1a9e0ca47b788371209001e3b7800501660edc22e80e700ba027405f8041052201dc00381070602038c078410780f20f5417b8106817f0a4403d86eb010e362c09b80770d2a001c05f8f6f102e20dc1ea810781ca050205fc0f708da221c67d409d8dd6204440d8f6f013a362c09b80f70d2a344c0b085a4813b20447b782910dd6027421b85750e623d44482409d852220447b7807d00f2207440d807b08da14e41618f2702d204ec0fd8e81017e06940b084b301320154096407d8dd61cfc6a790b91dbe08cc618848d24dd01ee375883500fa027432990fb01960a4416188251e4e0b546e390bd0dd204ec10e82e701e61cfc29b880880bb1174002805d0a6e0edc059876f01ce01ec03c87c90dd6041c85c89c510121234173828b0a921c7441a846c80bb001402e81170d2a196c059813701cd045e02e80b3000a045c09886970f8e039c1128328822f0104078c84302e90176059800501e206f40d3805d0e92001202ec0b3026e02cc07b8117000a1dbc02e81b102ca03940cc405d80ba067c05d405d80ba372c09b80f71a26169436c86d70bb2123c407846d05161c7209bc6eb07d5045e05980050cae196407381371b9617442cf8d13022e0faa078c0f102e904de06880f191a613d205dc18f1e4d02ce002802b01b209b40ba403f812616f4051887b1d9a163c51080bb016626bc8ac815c800b00140ba80c503720094049876f01e220dc41a9055206e00dc01f811b0c661f1c0d588d5023221ec2c78a2103c226bc18f40f183720094375800502ea1dbc0a2802b21f604dc3e387192172055428380f082ab152440482431209022604481ae828b06e4012800502ea1dbc18080e303920ffc3758155026e1f1c38c81fb13ee089c85c81b708562024078c4af0a7500160dc8025000a00bc0c886eb028a0efa01fc0370126169c07885bd007600fc0224191800a07240174005800a00ae08d81c6800b1dbc0dc8025113e001404b86eb005600dc04980571b1603541f582f701ca070407b80771f824fa40c690fb263e0784026863f0b1d054e60f8128814f0bfc04a80f3188e087c0e5401380262a040cb83ea80af227c0684005837200943b781530236415402b804d113e0014053418d9022205c6939125091e06340c885a482e31bac06880d517e608741f580f719fd054e0dc80250dd6054c6a780cc82a7009444f87c901aa040e44f80e51d7e0342066c84500c9030e05d8e2880570edc01540bf8de23e7a001c2a10005027641a86ef08d21c6202bc6eb292d00ae0e381b9004a227c049808b011e1dbc43a811b0f021dfc02c802b0c5a18cc322835500ae02fc04e802e817f040c0e2808d012605c441a835b017e02ac2c1846b008a030c0e78302818706a44b58d2b120e25e48a0816720520f7c1dc40bf811a0d6c0498845060a0194695897920520f5c04a81bb0379015e01280270186227c43a8059106a1bac87d8719204211a4145863d1e4e090c0668721217900ae045877f0f02046c0dc8025106a155c047876f0056015c017887b1442259c0e980970dd643ec30b871903c207d40a984690612024405f836683a720d4051858f039f078487d4057913e21d402c809c8057022c3bf878103720094049876f00ae3d44015409d80c60ffc0e7402b811a06a4047802f06b63c8c6158e290cf619e41ef80b50055015e081808d013e027402b91ad0156223c7b0802e839f073c0aa41c9823607220e8c45d0019073e100863c807f1bac11b84891d2200fa0e5c14f076507261e0804c838f117402641c58b4e03c404f91b70139070e0bb812501de3f0c0c0c197030203ca0e0c34306be084401341bf81de06f6421804083772fe409386f7022a1bd40c0814f054d06e637e81a788ba039a0d0c1a7034200aa08cc02f0686034c0518119012d06de3ed90b90a26141c98181b68113100c3ed810109221dd49e1808881c702941e880e30019)))) (q (q (ReplayFast.packedGroup 6 0x5dc41a80951049006606a80d102ee04dc07b81970b4a123c06584890b3e05c47d4803900c6194c41a86eb026e118c00980f7032e032c7e0859f21a6066c2b980a88023000c13680670006003406880d5076e0bdc2a185d102b203c468980e500aa03cc08a8ad90131002640086e08007019c04981c700060314319802f004a023c0068009002a001404583331446286c5128a2713e624f4487801d0022023465c858f1c52025c0f781e70e02041c02281050f8e048c64880910042133400c875105461d52010c0c50042102c02884c9128205f200cc907099a10d43a885010932125c277810a802300940088113020e041200ac00f0226041408386f30fa20554060400980ce024c0e38003018a00bc012800d0032023465c8097002a002400ec1d1018100260e38093018a18cc43d8a2113c60014382808b144e243c5128907144622142c781e703de32e404b8e29011e041c022904b089e008402f801d02e614ac7378009195a020a010c7e10f8e048c648809107ba257c9268354802b03140e3800f00be012c3c182b5002900660338093038e000c0628633005e00940068019000a0ccc5108a2313c622144f2809700760084060403b805e0064002870703ce279404b8705038e022c3be8409011e047c02f8107008a16247378117089e1ed422882d112be49d405883dc803310240e380c5005e1d34007805f0f0629bc5108a2313c622144f28097003a00640228107028a030200cc78314de28844f18707143624f451188850c66378c2c48e6f053e006200ec6331a0a00a48434015802a00f200cc52b022e113c00c4011816e2064418814b01bd000e0338093005e00940e3808f001a05d41db808d0006017c3c18c13079e28845128a27012e259c483890f0306035406892750606036c2a180ab03de009c0d49029016a228c1ef840d009e41742d3809f0c5a3a442bf4003876e013403381c7011a05d4049802f004a023c006801d01aa03440218005011621e493a8a211446289c4f1896713e6243c54a83030306025c38081ef03ce036c0139029240202d40018139002200ea021c6f30b5a052c03f80cc803b03443f083b7009a019c0e3808d02ea024c0178025008625e406a801d04522a8406d80050116009c43c92750efa06a40568a21016a22644f1816d12c100760468093004a071c04b8cb9003a2592021c02519e6014c04581c719ce010c3b78965012e2a84066404390e21efc3798042807b117401e401788ba005a011c45d0045014e22e810e809b117402c404b88ba012a00ac45d0366100400a40478d263b52021c805123e1d8a01dc21d00761cfc08e812b01e500ee17b814d01ee065c1fd8189033100d604a814e803b1dbc01a86f3003a1efc0a1401190623b542448c93021a068c0c0400398a61c2c3aa87bb03ce000a006c45d00ce0094026801100be1e0c0068037012618fc43b8a21135e308c022802f007603146f78027008e0f3c0218096808f1174033800d012600dc012804d0022017c3c1863f10ee28844d7802f007603146f780271846011402380530142044a029c45d009a009c3c180930c7e21dc5108c23008a488c0508096807711740338037009a0094008805f001a024c6118045005e01b40469331079e009c04b802d01a1003602d80010686019c0178011001a044c082821d075e034a006c45d00b6000404d803b11ae0fb4006403b88ba026c0008067004a0134008805f0f0600bc01d8a2113c6014a04dc45d00ce0094026801100be1e0c01780d3182603ac657405b88ba019c012804d0022017c3c18037005e026c062863710ee28844d7896700b6044c082800b01ae023407380270087010c050c02d0181016e22e8067004a0134008805f0f0600dc04d80c50c6e21dc51089e3005e378c383805b24e9026e008806700be038c089810501420354068807f0136320409985d901e9039e31b80b921f21c042b040e388ba019c012804d0022017c3c18037005e304c83a8a2113c6259c382805b060901b606a804780ce00940178011008e017a029c02501a22794382809700da03aa023c03b1442117402680211b2e025a01dc45d18260132008c0670076004407387c70231004622e803b00021024008803b0002019c01b802500a6038c075804681c700ec000806702ea0d0c01780e3012e0d7c01381bf1a1900ee22e8067009a00dc02980930c7e00bc01283b7011a21ec51089af2662009c07380c502a238a42c7804500b6156c0ae803a81cf117403380530126013401780370c7e21ec51089af01ce011407585bd0ab5039e22e808d0126013401b9331004e039c06840df81be025a023c45d01260114026802f17fe01040778375008d03be04980970d764c9401340e7810a0352071c37501c5011e0af8047043a04841f88d1881bf1f1c46a80df05ca2064a22880d0a1222ea071c2050dea058a061c6490185021e0f7907480a709b40338037005e009402980d100e2035422e85dd009a036c07780970092021c8e1863714260232043c19302ee167a038c75f02121cfc4c2405384da117402980d100ce00940178037004e021c37987bf19ce011403880651512038c04b408780ce001406a845d00ce009c01b80d100a6021c07e8087005e02e422e804d01ce064c0bb811081c7038c64893e904e905060c9814080e3) (ReplayFast.packedGroup 5 0x71c01780f91c5100661db82f710e204c440a800712f2019c04b800500be023400c80270132433c02a809309220172009c067038e0edc00280730065001e17b8067038e33cc009887b006e001c31f8092803b0014033805f038e0edc046802f001a000c01285430ba205643c183cf182641d40438d1324ea025c5108a2703ce03cc05580db13c6259c4878297004e1c140b38e392402112c00f857d078e18b40c586830052500200bc2f707fa07443e88016803727142ba8fb51d7d00660bb812503860fe40c0401790d20edc00280fb0045001e01b81c7000a21e443d9315023618b404a819302ee001c0bf80688027071c0028cf310f2002408d400790e21bb40c9801301d2001c00b81f920d5005e4388e96802721c40bb819300f500462ee809d005a02bc01588152861003e11b91bb091217846e687db246a2682004c2f7106a150c7be4005800a00041db8067011a0464017835906b61f1c04b802701b60342002c009001e0074004826d00ce001401380110dd6002495e87c7038e0314049809f002618cc04681a910da00c2002c01100121f1c85c848b000a234c34985dd259a167a002c01100121f1c85c848b00ce1bac95e80451922362c0078005038e029406280930c66004c43d92750b1e288405581e1135e006400b8037027a16f440a88170ab6472c225803f0e3a025c535812315b202a409f80f28027362c95e88d500250066375810101124364408813c802f004400487c72172122c64886eb257a20d42a185d700c201dc0598dc924a2031c06e401382d6038491a93028013004400b806701a203540e3802f026e004c00c8037001218dc715802680131a5403b807d0dd601c42ee81b501da02bc01585a3102a50c409e8049039a04b41948c8902de00243714019906a150c2e88a1700361a542cf818713be00640fc91c905a9006641a86eb21f6006474f401b8ba2285c41a807d01e6311c00d8a6b0f3e032416a401b8dd62b6441a88e2803320d432c8a5280270254375819302ee362c00c80130036053401a8153031e1efc05f401b8dd601ac053401980321bac6c581770326050404a8ad901e6053401a8129031e02ec66d8a6b293100660bb8095106a062c2e881f70af5005e008806701a203540e3802f02ea024c09b8079003218cc33783b7011a21ec714858f143602ac0f0893d0c12182c26381570042005c081808b0036025a010c0d501a204dc07b80790dd620d42a1864114a61a3409d401981aa0344008813701ee01e43758067012605d401781c702ee065c2d2859f0912123c2d380450196006401080370c7e040c43d8097144200fc4d791ca8043)) (q (ReplayFast.packedGroup 4 0x1a4c00785dd025e004404b807500920b3c7838134801b0024060806701260edc002804b001600dc017800900ca071c046800702ea031431b94d70172009c436800300be003c6a48045273a3e8c0ad400b80061bac0338009000e05d441a800b0126030443685430ba21a4c744848f0b39002e033800300c6011441a800702ea21b4375800900ca0314002805f076e023401781c70c6614ac43d94d7144a02ac48388df253e009c02085430bae402c2348e88800700240608067076e00bc002805f038e00941e7809700060034004800702ea150c1e980470ba21a4c0ac80ff24aa1674076872b010222d2004c067000e05d400b8067000e05d40068009002a0742004c067038e00bc012800500be304c5108967060a02ac4f187830006003400381750e0a112c1fe81d100de094436786cb0af9001e02b80d900ce00141db80090016017c04680130036025c3a38045010a0bdc0038027028e25e4867817b0125004e002800d022604141b88bfc80130364002806700be071c1db808d005e007400d809700260b3c003800912f227ec01b840f017a105406183d71142228c1ef80190ff24c5431b801f09e6477200fc005076e019c0e39315143624f451089670c6e017c046802f06d60f1c4a18945003e182c33788a5035a033c87c401f80ce) (q (ReplayFast.packedGroup 1 0x25c01380db024e0342001c00901820034033800b006e00bc00283b7001201940e3808d000e05d4062863729ae02e401380ab262a289c487800300be) (ReplayFast.packedGroup 0 0x1ea20edc033802f011a000c00080a306b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h64 h93 h94 h102 h115 h116 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2893,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3830,Z889,Z889⟩,(R u93 Z1576 93),Z2275⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1079 u30 30),Z3944,(R Z1079 u30 30),(R Z1079 u30 30)⟩,Z1774,Z2395⟩,⟨⟨Z526,Z3325,Z526,Z526⟩,⟨Z1269,Z4016,Z1269,Z1269⟩,(R u7 Z1977 7),Z2557⟩,⟨⟨(R u7 Z704 7),Z3619,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1412,Z4102,Z1412,Z1412⟩,Z2167,Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u115 Z937 115),Z3876,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1620,Z2323⟩,⟨⟨(R u65 Z408 65),(R u59 Z3229 59),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z3962,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1818,Z2422⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨Z1319,Z4035,Z1319,Z1319⟩,Z2017,Z2592⟩,⟨⟨Z749,Z3670,Z749,Z749⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4120,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,(R Z2220 u123 123),Z2794⟩⟩,⟨⟨⟨Z164,(R u59 (R u57 Z3003 57) 59),Z164,Z164⟩,⟨Z977,Z3906,Z977,Z977⟩,(R u65 Z1681 65),Z2342⟩,⟨⟨Z446,(R Z3262 u123 123),Z446,Z446⟩,⟨Z1163,Z3980,Z1163,Z1163⟩,(R Z1849 u116 116),(R Z2458 u64 64)⟩,⟨⟨(R u93 Z609 93),Z3445,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨(R Z1374 u123 123),Z4053,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2063 u102 102),Z2663⟩,⟨⟨Z787,Z3724,Z787,Z787⟩,⟨(R u94 (R u93 Z1514 93) 94),Z4138,(R u94 (R u93 Z1514 93) 94),(R u94 (R u93 Z1514 93) 94)⟩,Z2236,Z2834⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z3132 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3925,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1716,(R Z2377 u102 102)⟩,⟨⟨Z484,Z3305,Z484,Z484⟩,⟨Z1202,Z3998,Z1202,Z1202⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u70 Z664 70),Z3546,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4072,Z1390,Z1390⟩,(R (R Z2142 u41 41) u58 58),Z2745⟩,⟨⟨Z845,Z3776,Z845,Z845⟩,⟨Z1544,Z4161,Z1544,Z1544⟩,Z2258,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2908 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3858,Z896,Z896⟩,Z1587,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3195,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z3948,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u115 Z1780 115),Z2409⟩,⟨⟨Z544,Z3333,Z544,Z544⟩,⟨(R (R (R Z1294 u25 25) u30 30) u58 58),Z4021,(R (R (R Z1294 u25 25) u30 30) u58 58),(R (R (R Z1294 u25 25) u30 30) u58 58)⟩,(R u71 Z1993 71),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z720 71),Z3633,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1417,Z4106,Z1417,Z1417⟩,(R u59 Z2190 59),Z2768⟩⟩,⟨⟨⟨Z88,(R u121 Z2974 121),Z88,Z88⟩,⟨Z951,Z3880,Z951,Z951⟩,(R u94 Z1628 94),Z2327⟩,⟨⟨Z417,Z3239,Z417,Z417⟩,⟨(R u7 Z1130 7),Z3966,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1823,Z2430⟩,⟨⟨Z570,Z3388,Z570,Z570⟩,⟨Z1351,Z4039,Z1351,Z1351⟩,Z2025,(R u115 Z2636 115)⟩,⟨⟨Z758,Z3696,Z758,Z758⟩,⟨(R u94 (R u93 Z1462 93) 94),Z4124,(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,Z2224,(R Z2803 u102 102)⟩⟩,⟨⟨⟨Z190,Z3052,Z190,Z190⟩,⟨Z985,Z3910,Z985,Z985⟩,Z1687,Z2348⟩,⟨⟨Z454,Z3293,Z454,Z454⟩,⟨Z1174,Z3984,Z1174,Z1174⟩,Z1860,Z2462⟩,⟨⟨(R u93 Z618 93),Z3501,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1378,Z4058,Z1378,Z1378⟩,(R u121 Z2100 121),Z2667⟩,⟨⟨(R u1 Z795 1),Z3739,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u94 Z1519 94),Z4143,(R u94 Z1519 94),(R u94 Z1519 94)⟩,Z2240,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3142 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u93 Z1039 93),Z3931,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1727,Z2382⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨Z1212,Z4002,Z1212,Z1212⟩,(R u6 Z1921 6),Z2487⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3568,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1394,Z4076,Z1394,Z1394⟩,Z2147,Z2750⟩,⟨⟨Z856,Z3783,Z856,Z856⟩,⟨(R u93 Z1561 93),Z4165,(R u93 Z1561 93),(R u93 Z1561 93)⟩,Z2262,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2931 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u51 51),Z3862,(R Z924 u51 51),(R Z924 u51 51)⟩,(R (R Z1610 u30 30) u64 64),Z2303⟩,⟨⟨Z368,(R u94 Z3199 94),Z368,Z368⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3954,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u115 Z1789 115),Z2413⟩,⟨⟨Z553,Z3351,Z553,Z553⟩,⟨Z1303,Z4025,Z1303,Z1303⟩,(R u71 Z2000 71),Z2577⟩,⟨⟨(R u71 Z727 71),Z3651,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1421,Z4111,Z1421,Z1421⟩,Z2201,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2978 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,Z3896,Z964,Z964⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨Z427,Z3246,Z427,Z427⟩,⟨(R u71 Z1146 71),Z3972,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,Z2435⟩,⟨⟨Z577,Z3422,Z577,Z577⟩,⟨Z1359,Z4044,Z1359,Z1359⟩,Z2035,(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z769,Z3712,Z769,Z769⟩,⟨(R u93 Z1471 93),Z4129,(R u93 Z1471 93),(R u93 Z1471 93)⟩,Z2228,Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3091,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z3917,Z998,Z998⟩,Z1698,Z2361⟩,⟨⟨Z466,Z3297,Z466,Z466⟩,⟨Z1184,Z3990,Z1184,Z1184⟩,(R Z1875 u5 5),Z2469⟩,⟨⟨(R Z628 u69 69),Z3512,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1382,Z4062,Z1382,Z1382⟩,(R u121 Z2107 121),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z826 65),Z3758,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u94 Z1525 94),Z4148,(R u94 Z1525 94),(R u94 Z1525 94)⟩,Z2250,(R u115 Z2843 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u121 (R u93 Z3149 93) 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u93 Z1048 93),Z3935,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1743,Z2386⟩,⟨⟨Z512,Z3314,Z512,Z512⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4008,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,Z1958,(R u121 Z2523 121)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3609,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1404,Z4093,Z1404,Z1404⟩,Z2156,Z2754⟩,⟨⟨Z872,Z3805,Z872,Z872⟩,Z1566,Z2266,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2939 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3868,Z929,Z929⟩,(R u94 Z1615 94),Z2307⟩,⟨⟨(R u65 Z399 65),(R u94 Z3203 94),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z3958,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1807,Z2418⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨Z1309,Z4030,Z1309,Z1309⟩,Z2005,(R Z2588 u116 116)⟩,⟨⟨Z735,Z3658,Z735,Z735⟩,⟨Z1426,Z4115,Z1426,Z1426⟩,Z2211,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2982 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3901,Z973,Z973⟩,(R u65 Z1673 65),Z2337⟩,⟨⟨Z437,Z3257,Z437,Z437⟩,⟨(R u71 Z1153 71),Z3976,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,Z2448⟩,⟨⟨Z584,Z3436,Z584,Z584⟩,⟨(R Z1370 u123 123),Z4048,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2054,Z2659⟩,⟨⟨Z777,Z3718,Z777,Z777⟩,⟨(R u94 (R u93 Z1510 93) 94),Z4133,(R u94 (R u93 Z1510 93) 94),(R u94 (R u93 Z1510 93) 94)⟩,Z2232,Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3100 u116 116) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1002 u116 116),Z3921,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1705,Z2368⟩,⟨⟨Z473,Z3301,Z473,Z473⟩,⟨Z1193,Z3994,Z1193,Z1193⟩,Z1895,Z2473⟩,⟨⟨(R u6 Z644 6),Z3519,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4067,Z1386,Z1386⟩,Z2135,Z2729⟩,⟨⟨(R u65 Z834 65),Z3762,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1539,Z4152,Z1539,Z1539⟩,Z2254,Z2847⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3940,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2390⟩,⟨⟨Z521,Z3318,Z521,Z521⟩,⟨(R u121 Z1257 121),Z4012,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1968 7),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z695 7),Z3615,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,Z4098,Z1408,Z1408⟩,Z2161,Z2758⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,(R u93 Z1571 93),Z2270,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3831,Z892,Z892⟩,Z1578,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3186,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3945,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u115 Z1775 115),Z2396⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨(R (R (R Z1291 u25 25) u30 30) u58 58),Z4017,(R (R (R Z1291 u25 25) u30 30) u58 58),(R (R (R Z1291 u25 25) u30 30) u58 58)⟩,(R u7 Z1978 7),Z2560⟩,⟨⟨(R u7 Z706 7),Z3620,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1414,Z4103,Z1414,Z1414⟩,Z2168,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z939 115),Z3877,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1621,Z2324⟩,⟨⟨(R u65 Z409 65),(R u59 Z3230 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z3963,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1820,Z2424⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨Z1322,Z4036,Z1322,Z1322⟩,Z2019,(R Z2593 u116 116)⟩,⟨⟨Z751,Z3677,Z751,Z751⟩,⟨(R u94 (R u93 Z1458 93) 94),Z4121,(R u94 (R u93 Z1458 93) 94),(R u94 (R u93 Z1458 93) 94)⟩,(R Z2221 u123 123),Z2797⟩⟩,⟨⟨⟨Z187,(R u59 (R u57 Z3011 57) 59),Z187,Z187⟩,⟨Z978,Z3907,Z978,Z978⟩,(R u65 Z1682 65),Z2343⟩,⟨⟨Z448,(R Z3263 u123 123),Z448,Z448⟩,⟨Z1168,Z3981,Z1168,Z1168⟩,(R Z1850 u116 116),(R Z2459 u64 64)⟩,⟨⟨Z610,Z3446,Z610,Z610⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u121 Z2093 121),Z2664⟩,⟨⟨Z789,Z3733,Z789,Z789⟩,⟨(R u94 (R u93 Z1516 93) 94),Z4139,(R u94 (R u93 Z1516 93) 94),(R u94 (R u93 Z1516 93) 94)⟩,Z2237,Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z3136 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u93 Z1032 93),Z3926,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1718,(R Z2379 u102 102)⟩,⟨⟨Z500,Z3306,Z500,Z500⟩,⟨Z1204,Z3999,Z1204,Z1204⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3563,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1391,Z4073,Z1391,Z1391⟩,(R Z2143 u58 58),Z2747⟩,⟨⟨Z847,Z3778,Z847,Z847⟩,⟨(R Z1555 u29 29),Z4162,(R Z1555 u29 29),(R Z1555 u29 29)⟩,Z2259,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3859,Z897,Z897⟩,Z1604,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3196,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z3949,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2410⟩,⟨⟨Z550,Z3335,Z550,Z550⟩,⟨(R (R Z1295 u30 30) u58 58),Z4022,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R u71 Z1994 71),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 Z721 71),Z3635,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1418,Z4108,Z1418,Z1418⟩,(R Z2192 u41 41),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2975 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3881,Z952,Z952⟩,Z1630,Z2328⟩,⟨⟨Z421,Z3240,Z421,Z421⟩,⟨(R u71 Z1139 71),Z3969,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,Z2432⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨Z1353,Z4040,Z1353,Z1353⟩,Z2028,(R u115 Z2639 115)⟩,⟨⟨Z760,Z3707,Z760,Z760⟩,⟨(R u93 Z1466 93),Z4125,(R u93 Z1466 93),(R u93 Z1466 93)⟩,Z2225,(R Z2804 u102 102)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u59 Z3060 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3913,Z988,Z988⟩,Z1693,Z2356⟩,⟨⟨Z457,Z3294,Z457,Z457⟩,⟨Z1176,Z3985,Z1176,Z1176⟩,Z1866,Z2464⟩,⟨⟨Z619,Z3508,Z619,Z619⟩,⟨Z1379,Z4059,Z1379,Z1379⟩,(R u121 Z2102 121),(R Z2672 u51 51)⟩,⟨⟨(R u1 Z798 1),Z3754,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u94 Z1520 94),Z4144,(R u94 Z1520 94),(R u94 Z1520 94)⟩,Z2241,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z3143 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u93 Z1041 93),Z3932,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1733,Z2383⟩,⟨⟨Z506,Z3310,Z506,Z506⟩,⟨Z1213,Z4005,Z1213,Z1213⟩,(R u6 Z1923 6),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u70 Z674 70),Z3569,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4090,Z1395,Z1395⟩,Z2148,Z2751⟩,⟨⟨Z858,Z3793,Z858,Z858⟩,⟨(R u93 Z1563 93),Z4166,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2263,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2932 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3863,Z925,Z925⟩,(R Z1612 u64 64),Z2304⟩,⟨⟨(R u1 Z370 1),(R u94 Z3200 94),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3955,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2414⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨(R u94 Z1306 94),Z4027,(R u94 Z1306 94),(R u94 Z1306 94)⟩,(R u71 Z2002 71),Z2584⟩,⟨⟨(R u71 Z729 71),Z3653,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1422,Z4112,Z1422,Z1422⟩,Z2203,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2979 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z967,Z3897,Z967,Z967⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z431,Z3247,Z431,Z431⟩,⟨(R u71 Z1148 71),Z3973,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,Z2436⟩,⟨⟨Z578,Z3432,Z578,Z578⟩,⟨Z1360,Z4045,Z1360,Z1360⟩,Z2042,(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z771,Z3713,Z771,Z771⟩,⟨(R u93 Z1480 93),Z4130,(R u93 Z1480 93),(R u93 Z1480 93)⟩,Z2229,Z2809⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3094,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),Z3918,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1699,Z2362⟩,⟨⟨Z468,Z3298,Z468,Z468⟩,⟨Z1186,Z3991,Z1186,Z1186⟩,Z1889,Z2470⟩,⟨⟨Z633,Z3514,Z633,Z633⟩,⟨Z1383,Z4064,Z1383,Z1383⟩,(R u121 Z2109 121),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z828 65),Z3759,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u94 Z1526 94),Z4149,(R u94 Z1526 94),(R u94 Z1526 94)⟩,Z2251,(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u121 (R u93 Z3150 93) 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z3936,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1744 u102 102),Z2387⟩,⟨⟨Z513,Z3315,Z513,Z513⟩,⟨(R u121 Z1251 121),Z4009,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,⟨Z1405,Z4094,Z1405,Z1405⟩,Z2158,Z2755⟩,⟨⟨Z873,Z3806,Z873,Z873⟩,Z1567,Z2267,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2940 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u115 Z931 115),Z3873,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u94 Z1617 94),Z2309⟩,⟨⟨(R u65 Z402 65),(R u94 Z3204 94),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z3959,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1810,Z2419⟩,⟨⟨Z560,Z3376,Z560,Z560⟩,⟨Z1310,Z4031,Z1310,Z1310⟩,Z2011,(R Z2589 u116 116)⟩,⟨⟨Z739,Z3660,Z739,Z739⟩,⟨Z1427,Z4116,Z1427,Z1427⟩,Z2214,Z2788⟩⟩,⟨⟨⟨Z141,Z2998,Z141,Z141⟩,⟨Z974,Z3902,Z974,Z974⟩,(R u65 Z1675 65),Z2339⟩,⟨⟨Z440,(R Z3258 u123 123),Z440,Z440⟩,⟨(R u71 Z1155 71),Z3977,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1846 u116 116),Z2450⟩,⟨⟨Z587,Z3437,Z587,Z587⟩,⟨(R Z1371 u123 123),Z4050,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z2059 u102 102),Z2660⟩,⟨⟨Z778,Z3719,Z778,Z778⟩,⟨(R u94 (R u93 Z1511 93) 94),Z4135,(R u94 (R u93 Z1511 93) 94),(R u94 (R u93 Z1511 93) 94)⟩,Z2233,Z2820⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3101 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1003 u116 116),Z3922,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1707,Z2371⟩,⟨⟨Z474,Z3302,Z474,Z474⟩,⟨Z1194,Z3995,Z1194,Z1194⟩,(R (R Z1900 u69 69) u102 102),Z2475⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4068,Z1387,Z1387⟩,(R (R Z2138 u41 41) u58 58),Z2730⟩,⟨⟨(R u65 Z835 65),Z3763,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1540,Z4158,Z1540,Z1540⟩,Z2255,(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z3941,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2392⟩,⟨⟨Z522,Z3319,Z522,Z522⟩,⟨(R u121 Z1258 121),Z4013,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1973 7),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z700 7),Z3616,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1409,Z4099,Z1409,Z1409⟩,Z2164,Z2759⟩,⟨⟨Z880,Z3827,Z880,Z880⟩,(R u93 Z1572 93),Z2271,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2906 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3832,Z894,Z894⟩,Z1579,Z2278⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3187,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3946,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2398⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨(R (R (R Z1292 u25 25) u30 30) u58 58),Z4019,(R (R (R Z1292 u25 25) u30 30) u58 58),(R (R (R Z1292 u25 25) u30 30) u58 58)⟩,(R u71 Z1988 71),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3629,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1415,Z4104,Z1415,Z1415⟩,Z2169,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u121 Z2945 121) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z942 115),Z3878,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1622,Z2325⟩,⟨⟨(R u65 Z411 65),Z3231,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3964,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1821,Z2425⟩,⟨⟨Z567,Z3385,Z567,Z567⟩,⟨Z1339,Z4037,Z1339,Z1339⟩,Z2022,(R u115 Z2632 115)⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,⟨(R u94 (R u93 Z1459 93) 94),Z4122,(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,(R Z2222 u123 123),(R Z2800 u102 102)⟩⟩,⟨⟨⟨Z188,(R u59 (R u57 Z3012 57) 59),Z188,Z188⟩,⟨Z979,Z3908,Z979,Z979⟩,(R u65 Z1684 65),Z2345⟩,⟨⟨Z450,Z3291,Z450,Z450⟩,⟨Z1170,Z3982,Z1170,Z1170⟩,(R Z1851 u116 116),(R Z2460 u64 64)⟩,⟨⟨(R u93 Z612 93),Z3472,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1376,Z4055,Z1376,Z1376⟩,(R u121 Z2096 121),Z2665⟩,⟨⟨Z791,Z3735,Z791,Z791⟩,⟨(R u94 (R u93 Z1517 93) 94),Z4140,(R u94 (R u93 Z1517 93) 94),(R u94 (R u93 Z1517 93) 94)⟩,Z2238,Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z3137 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u93 Z1035 93),Z3929,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1721,(R Z2380 u102 102)⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨Z1207,Z4000,Z1207,Z1207⟩,(R u6 Z1918 6),Z2485⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1392,Z4074,Z1392,Z1392⟩,Z2144,Z2748⟩,⟨⟨Z849,Z3780,Z849,Z849⟩,⟨Z1559,Z4163,Z1559,Z1559⟩,Z2260,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2910 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3860,Z898,Z898⟩,(R Z1608 u30 30),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u94 Z3197 94),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3950,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u115 Z1784 115),Z2411⟩,⟨⟨Z551,Z3337,Z551,Z551⟩,⟨Z1297,Z4023,Z1297,Z1297⟩,(R u71 Z1997 71),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1419,Z4109,Z1419,Z1419⟩,Z2198,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2976 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z960,Z3882,Z960,Z960⟩,Z1638,Z2329⟩,⟨⟨Z424,Z3241,Z424,Z424⟩,⟨(R u71 Z1142 71),Z3970,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,Z2433⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨Z1354,Z4041,Z1354,Z1354⟩,Z2033,(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z761,Z3708,Z761,Z761⟩,⟨(R u93 Z1468 93),Z4127,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2226,(R Z2805 u102 102)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3078 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z991,Z3914,Z991,Z991⟩,Z1695,Z2358⟩,⟨⟨Z460,Z3295,Z460,Z460⟩,⟨Z1178,Z3986,Z1178,Z1178⟩,Z1869,Z2466⟩,⟨⟨(R u93 Z622 93),Z3509,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1380,Z4060,Z1380,Z1380⟩,(R u121 Z2104 121),Z2700⟩,⟨⟨(R u65 Z821 65),Z3756,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u94 Z1522 94),Z4145,(R u94 Z1522 94),(R u94 Z1522 94)⟩,Z2242,Z2840⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 (R u93 Z3144 93) 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,(R Z1741 u102 102),Z2384⟩,⟨⟨Z507,Z3312,Z507,Z507⟩,⟨Z1215,Z4006,Z1215,Z1215⟩,(R u6 Z1925 6),(R u121 Z2519 121)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3570,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1402,Z4091,Z1402,Z1402⟩,Z2154,Z2752⟩,⟨⟨Z860,Z3801,Z860,Z860⟩,⟨(R u93 Z1564 93),Z4167,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2264,Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2933 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3864,Z926,Z926⟩,(R (R Z1613 u30 30) u64 64),Z2305⟩,⟨⟨(R u1 Z373 1),Z3201,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3956,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1799,Z2415⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u94 Z1307 94),Z4028,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R u71 Z2003 71),Z2586⟩,⟨⟨(R u71 Z730 71),Z3654,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1423,Z4113,Z1423,Z1423⟩,Z2205,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2980 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z3898,Z970,Z970⟩,(R (R Z1661 u41 41) u49 49),Z2333⟩,⟨⟨Z433,Z3251,Z433,Z433⟩,⟨(R u71 Z1150 71),Z3974,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,Z2437⟩,⟨⟨Z579,Z3433,Z579,Z579⟩,⟨Z1362,Z4046,Z1362,Z1362⟩,Z2043,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z772,Z3715,Z772,Z772⟩,⟨(R u94 (R u93 Z1508 93) 94),Z4131,(R u94 (R u93 Z1508 93) 94),(R u94 (R u93 Z1508 93) 94)⟩,Z2230,Z2810⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3097,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1000 u116 116),Z3919,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1701,Z2365⟩,⟨⟨Z469,Z3299,Z469,Z469⟩,⟨Z1187,Z3992,Z1187,Z1187⟩,Z1890,Z2471⟩,⟨⟨(R u6 Z635 6),Z3515,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,Z4065,Z1384,Z1384⟩,Z2112,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3760,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u94 Z1533 94),Z4150,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2252,(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3937,Z1057,Z1057⟩,(R Z1745 u102 102),Z2388⟩,⟨⟨Z516,Z3316,Z516,Z516⟩,⟨(R u121 Z1252 121),Z4010,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u7 Z688 7),Z3611,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4095,Z1406,Z1406⟩,Z2159,Z2756⟩,⟨⟨Z875,Z3816,Z875,Z875⟩,Z1569,Z2268,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z933 115),Z3874,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1618,Z2315⟩,⟨⟨(R u65 Z403 65),Z3205,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2420⟩,⟨⟨Z561,Z3378,Z561,Z561⟩,⟨(R u94 Z1312 94),Z4032,(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2013,(R Z2590 u116 116)⟩,⟨⟨Z745,Z3661,Z745,Z745⟩,⟨(R u94 (R u93 Z1455 93) 94),Z4118,(R u94 (R u93 Z1455 93) 94),(R u94 (R u93 Z1455 93) 94)⟩,(R Z2217 u123 123),Z2790⟩⟩,⟨⟨⟨Z161,(R u59 (R u57 Z3000 57) 59),Z161,Z161⟩,⟨Z975,Z3903,Z975,Z975⟩,(R u65 Z1676 65),Z2340⟩,⟨⟨Z442,(R Z3259 u123 123),Z442,Z442⟩,⟨(R u71 Z1156 71),Z3978,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,(R Z2456 u64 64)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3439,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R Z1372 u123 123),Z4051,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2060 u102 102),Z2661⟩,⟨⟨Z784,Z3721,Z784,Z784⟩,⟨(R u94 (R u93 Z1512 93) 94),Z4136,(R u94 (R u93 Z1512 93) 94),(R u94 (R u93 Z1512 93) 94)⟩,Z2234,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3102 u116 116) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3923,Z1004,Z1004⟩,Z1710,Z2374⟩,⟨⟨Z478,Z3303,Z478,Z478⟩,⟨Z1196,Z3996,Z1196,Z1196⟩,(R (R Z1901 u69 69) u102 102),Z2477⟩,⟨⟨(R u6 Z651 6),Z3531,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1388,Z4069,Z1388,Z1388⟩,(R (R Z2140 u41 41) u58 58),Z2739⟩,⟨⟨(R u65 Z837 65),Z3764,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1541,Z4159,Z1541,Z1541⟩,Z2256,(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3182 u30 30) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1772 u51 51),Z2393⟩,⟨⟨Z524,Z3320,Z524,Z524⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4014,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u7 Z1974 7),Z2541⟩,⟨⟨(R u7 Z701 7),Z3617,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,Z4100,Z1410,Z1410⟩,Z2165,Z2760⟩,⟨⟨Z884,Z3828,Z884,Z884⟩,(R u93 Z1573 93),Z2272,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z2907 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3854,Z895,Z895⟩,Z1585,Z2291⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u94 Z3188 94),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3947,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u115 Z1778 115),Z2408⟩,⟨⟨Z540,Z3331,Z540,Z540⟩,⟨(R (R Z1293 u25 25) u58 58),Z4020,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1991 71),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3632,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1416,Z4105,Z1416,Z1416⟩,Z2170,Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2973 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3879,Z945,Z945⟩,(R u94 Z1626 94),Z2326⟩,⟨⟨(R u65 Z412 65),(R (R Z3235 u61 61) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z3965,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1822,Z2427⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨(R Z1343 u25 25),Z4038,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z2023,(R u115 Z2633 115)⟩,⟨⟨Z755,Z3690,Z755,Z755⟩,⟨(R u94 (R u93 Z1460 93) 94),Z4123,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,Z2223,(R Z2802 u102 102)⟩⟩,⟨⟨⟨Z189,(R u59 (R u57 Z3015 57) 59),Z189,Z189⟩,⟨Z982,Z3909,Z982,Z982⟩,(R u65 Z1685 65),Z2346⟩,⟨⟨Z451,Z3292,Z451,Z451⟩,⟨Z1172,Z3983,Z1172,Z1172⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨(R u93 Z616 93),Z3498,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1377,Z4056,Z1377,Z1377⟩,(R u121 Z2098 121),Z2666⟩,⟨⟨Z792,Z3737,Z792,Z792⟩,⟨(R u94 Z1518 94),Z4142,(R u94 Z1518 94),(R u94 Z1518 94)⟩,Z2239,(R u115 Z2837 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 (R u93 Z3138 93) 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3930,Z1037,Z1037⟩,Z1722,(R Z2381 u102 102)⟩,⟨⟨Z503,Z3308,Z503,Z503⟩,⟨Z1210,Z4001,Z1210,Z1210⟩,(R u6 Z1920 6),Z2486⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1393,Z4075,Z1393,Z1393⟩,Z2145,Z2749⟩,⟨⟨Z854,Z3782,Z854,Z854⟩,⟨(R Z1560 u29 29),Z4164,(R Z1560 u29 29),(R Z1560 u29 29)⟩,Z2261,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2911 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z923 u51 51),Z3861,(R Z923 u51 51),(R Z923 u51 51)⟩,(R (R Z1609 u30 30) u64 64),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3198,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z3953,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u115 Z1786 115),Z2412⟩,⟨⟨Z552,Z3339,Z552,Z552⟩,⟨(R u94 Z1301 94),Z4024,(R u94 Z1301 94),(R u94 Z1301 94)⟩,(R u71 Z1999 71),Z2573⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1420,Z4110,Z1420,Z1420⟩,Z2200,Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2977 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z3883,Z963,Z963⟩,Z1640,Z2330⟩,⟨⟨Z425,Z3245,Z425,Z425⟩,⟨(R u71 Z1144 71),Z3971,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2434⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨Z1356,Z4043,Z1356,Z1356⟩,Z2034,(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z766,Z3710,Z766,Z766⟩,⟨(R u93 Z1470 93),Z4128,(R u93 Z1470 93),(R u93 Z1470 93)⟩,Z2227,Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3090,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3916,Z994,Z994⟩,Z1696,Z2359⟩,⟨⟨Z463,Z3296,Z463,Z463⟩,⟨Z1181,Z3989,Z1181,Z1181⟩,(R Z1874 u5 5),Z2467⟩,⟨⟨(R u93 Z625 93),Z3510,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1381,Z4061,Z1381,Z1381⟩,(R u121 Z2106 121),Z2703⟩,⟨⟨(R u65 Z824 65),Z3757,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u94 Z1523 94),Z4146,(R u94 Z1523 94),(R u94 Z1523 94)⟩,Z2243,Z2841⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z3148 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u93 Z1045 93),Z3934,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1742 u102 102),Z2385⟩,⟨⟨Z510,Z3313,Z510,Z510⟩,⟨(R u121 Z1246 121),Z4007,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1926,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z677 70),Z3575,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1403,Z4092,Z1403,Z1403⟩,Z2155,Z2753⟩,⟨⟨Z863,Z3803,Z863,Z863⟩,Z1565,Z2265,Z2871⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2934 121),Z35,Z35⟩,⟨(R u115 Z928 115),Z3866,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u94 Z1614 94),Z2306⟩,⟨⟨(R u65 Z396 65),(R u94 Z3202 94),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1805,Z2416⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R u94 Z1308 94),Z4029,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R u71 Z2004 71),Z2587⟩,⟨⟨(R u71 Z732 71),Z3656,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1424,Z4114,Z1424,Z1424⟩,Z2207,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2981 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3900,Z972,Z972⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨Z434,Z3253,Z434,Z434⟩,⟨(R u71 Z1152 71),Z3975,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,Z2444⟩,⟨⟨Z580,Z3434,Z580,Z580⟩,⟨Z1365,Z4047,Z1365,Z1365⟩,Z2045,Z2658⟩,⟨⟨Z775,Z3716,Z775,Z775⟩,⟨(R u94 (R u93 Z1509 93) 94),Z4132,(R u94 (R u93 Z1509 93) 94),(R u94 (R u93 Z1509 93) 94)⟩,Z2231,Z2814⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3099 u116 116) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u116 116),Z3920,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1704,Z2367⟩,⟨⟨Z472,Z3300,Z472,Z472⟩,⟨Z1190,Z3993,Z1190,Z1190⟩,Z1892,Z2472⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1385,Z4066,Z1385,Z1385⟩,Z2117,Z2728⟩,⟨⟨(R u65 Z832 65),Z3761,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1534,Z4151,Z1534,Z1534⟩,Z2253,Z2846⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3938,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2389⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4011,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u7 Z1967 7),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1407,Z4097,Z1407,Z1407⟩,Z2160,Z2757⟩,⟨⟨Z876,Z3817,Z876,Z876⟩,Z1570,Z2269,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3875,Z935,Z935⟩,Z1619,Z2317⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3961,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1817,Z2421⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨(R u94 Z1313 94),Z4033,(R u94 Z1313 94),(R u94 Z1313 94)⟩,Z2016,(R Z2591 u116 116)⟩,⟨⟨Z746,Z3668,Z746,Z746⟩,⟨(R u94 (R u93 Z1456 93) 94),Z4119,(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,(R Z2219 u123 123),Z2792⟩⟩,⟨⟨⟨Z162,(R u59 (R u57 Z3002 57) 59),Z162,Z162⟩,⟨Z976,Z3904,Z976,Z976⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨Z443,(R Z3260 u123 123),Z443,Z443⟩,⟨Z1158,Z3979,Z1158,Z1158⟩,(R Z1848 u116 116),Z2457⟩,⟨⟨Z607,Z3441,Z607,Z607⟩,⟨(R Z1373 u123 123),Z4052,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2061 u102 102),Z2662⟩,⟨⟨Z786,Z3722,Z786,Z786⟩,⟨(R u94 (R u93 Z1513 93) 94),Z4137,(R u94 (R u93 Z1513 93) 94),(R u94 (R u93 Z1513 93) 94)⟩,Z2235,(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R Z3103 u116 116) u123 123),(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z1008,Z3924,Z1008,Z1008⟩,Z1715,(R Z2376 u102 102)⟩,⟨⟨Z481,Z3304,Z481,Z481⟩,⟨Z1200,Z3997,Z1200,Z1200⟩,(R (R Z1902 u69 69) u102 102),Z2482⟩,⟨⟨(R u70 Z661 70),Z3545,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,(R (R Z2141 u41 41) u58 58),Z2742⟩,⟨⟨Z840,Z3775,Z840,Z840⟩,⟨Z1543,Z4160,Z1543,Z1543⟩,Z2257,Z2856⟩⟩,⟨⟨⟨Z315,(R (R (R Z3183 u30 30) u58 58) u61 61),Z315,Z315⟩,⟨(R u6 Z1076 6),Z3943,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2394⟩,⟨⟨Z525,Z3321,Z525,Z525⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4015,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u7 Z1976 7),Z2553⟩,⟨⟨(R u7 Z703 7),Z3618,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4101,Z1411,Z1411⟩,Z2166,Z2761⟩,⟨⟨Z886,Z3829,Z886,Z886⟩,(R u93 Z1575 93),Z2274,Z2888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
