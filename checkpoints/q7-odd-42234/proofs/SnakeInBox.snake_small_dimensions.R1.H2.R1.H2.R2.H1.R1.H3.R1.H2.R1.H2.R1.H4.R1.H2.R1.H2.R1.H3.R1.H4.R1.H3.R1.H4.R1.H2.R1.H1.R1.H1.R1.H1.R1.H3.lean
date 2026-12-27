import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 14227767301) (lf 828759099802173604) (lf 828759099802173604)) (lf 119311039013063) (lf 140202699579599)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 106114751783081) (lf 1187892) (lf 106114751783081) (lf 106114751783081)) (lf 16040730831) (lf 6913024039)) (node (node (lf 88520954912905) (lf 3375425) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 14362001460) (lf 1548349) (lf 1548349)) (lf 12617996333166656897094) (lf 68726792478765)) (node (node (lf 35736342749209) (lf 3441003) (lf 35736342749209) (lf 35736342749209)) (node (lf 6644342851) (lf 139652339056726) (lf 6644342851) (lf 6644342851)) (lf 121510733373595) (lf 8855513644349823500462))) (node (node (node (lf 1613957) (lf 140203706269886) (lf 1613957) (lf 1613957)) (node (lf 7315267629) (lf 16643981317) (lf 7315267629) (lf 7315267629)) (lf 12175256455500821782594) (lf 123710025113761)) (node (node (lf 10109185061857406386195) (lf 3277079) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1387139475112755220) (lf 15302008932) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 123709085556937) (lf 6913040425)) (node (node (lf 14698127515) (lf 3195211) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 15301640246) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882133) (lf 139104127639725)) (node (node (lf 8265006124671624773776) (lf 3391859) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (lf 12839492372788972978204) (lf 132507191877809))) (node (node (node (lf 7379382255801213173892) (lf 141304224555201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1105974) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 3195173) (lf 47830433718291) (lf 47830433718291)) (node (lf 66524816023607) (lf 105563317338136) (lf 66524816023607) (lf 66524816023607)) (lf 6107586627) (lf 8120770601)) (node (node (lf 12684861595) (lf 3539287) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 136352327729216) (lf 17114325167) (lf 17114325167)) (lf 136904298930391) (lf 69826572574827)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (node (lf 47833655337027) (lf 138554572243056) (lf 47833655337027) (lf 47833655337027)) (lf 139103053717661) (lf 206716306915384))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 15436144742) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 59930162520133)) (node (node (lf 48929945346069) (lf 3375413) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614182553) (lf 109962437656616) (lf 136901614182553) (lf 136901614182553)) (lf 119311307415701) (lf 131407546245323)) (node (node (lf 6375596059) (lf 3309923) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 15034122324) (lf 106115557171361) (lf 106115557171361)) (lf 9150593986187843240088) (lf 132507192090831)) (node (node (lf 126455515504774) (lf 1106053) (lf 126455515504774) (lf 126455515504774)) (lf 127008023109831) (lf 12913288357382577569822) (lf 1711436586065690716)))) (node (node (node (node (lf 9518817198302440767492) (lf 14093884496544365527102) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802157192) (lf 14630469637) (lf 828759099802157192) (lf 828759099802157192)) (lf 119310502109321) (lf 9371954918371161194654)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 12886089792) (lf 132503030833321) (lf 132503030833321)) (lf 14966972615) (lf 56631493189671)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723839311917) (lf 15435874356) (lf 68723839311917) (lf 68723839311917)) (lf 12617996332616565440534) (lf 68727060930605)) (node (node (lf 88521357631641) (lf 3309933) (lf 88521357631641) (lf 88521357631641)) (node (lf 6644392003) (lf 128657491050586) (lf 6644392003) (lf 6644392003)) (lf 122060556427418) (lf 1974385))) (node (node (node (lf 319495) (lf 141304359002305) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 17046683653) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206509478091) (lf 123709890961569)) (node (node (lf 46732801122323) (lf 3490073) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396149973103861798) (lf 15704662122) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8265082710607389065360) (lf 8121016393)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (node (lf 35738356211743) (lf 16643981366) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882073) (lf 139104396091597)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 138553766936676) (lf 117111747289283) (lf 117111747289283)) (lf 123709890977949) (lf 1153054011731837136))) (node (node (node (lf 630801) (lf 141303419248833) (lf 630801) (lf 630801)) (node (lf 7449485359) (lf 13422878792) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 6778806339)) (node (node (lf 30238650327059) (lf 3211559) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 119856968712216) (lf 35737953542185) (lf 35737953542185)) (lf 48933972369429) (lf 1925227)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (node (lf 35738356260897) (lf 117661166649416) (lf 35738356260897) (lf 35738356260897)) (lf 136903762043033) (lf 62129856897103)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 139654889193596) (lf 56630687948871) (lf 56630687948871)) (lf 9298167940976811278492) (lf 140754200232120))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 16107233392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8707854109071898132676) (lf 6778560549)) (node (node (lf 84626873552489231146975240) (lf 3506485) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858360472) (lf 15033761832) (lf 136351858360472) (lf 136351858360472)) (lf 120960776315028) (lf 130857723322570)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (node (lf 141300197728417) (lf 131955623329876) (lf 141300197728417) (lf 141300197728417)) (lf 1794139) (lf 132507192058031)) (node (node (lf 89462576903014139050622984) (lf 10200743941) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486466157489772093574) (lf 140202833862875) (lf 1711436585126035516)))) (node (node (node (node (lf 1089541) (lf 141304358887615) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 15301640197) (lf 11745468587) (lf 11745468587)) (lf 972888033719779464) (lf 123710025212121)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 14228267092) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1712209) (lf 15973802150)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11658900736126696652828) (lf 16912449588) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 122609976533143) (lf 132507057873125)) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (node (lf 111063963566275) (lf 139652607492186) (lf 111063963566275) (lf 111063963566275)) (lf 51133398294605) (lf 7584194641))) (node (node (node (lf 1368199) (lf 141304358904033) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 141302345441489)) (node (node (lf 46732801187861) (lf 3244315) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396149973036613654) (lf 16644186232) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8855446076609772716176) (lf 7584129097)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 69823216672815) (lf 116561118134336) (lf 69823216672815) (lf 69823216672815)) (lf 66526426767385) (lf 9298240007368016167116)) (node (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 136354877866086) (lf 125907840344261) (lf 125907840344261)) (lf 139103053766861) (lf 1153054011731607728))) (node (node (node (lf 1286289) (lf 9482770506746634698944) (lf 1286289) (lf 1286289)) (node (lf 7449468967) (lf 14362402902) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 6913024035)) (node (node (lf 84023517438318590189256710) (lf 3162411) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119913) (lf 128653061865496) (lf 66524279119913) (lf 66524279119913)) (lf 48933972254741) (lf 61030076801099)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806208974138999439392) (lf 126457259802696) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 136903762026697) (lf 69826438324327)) (node (node (lf 30239724199971) (lf 3408255) (lf 30239724199971) (lf 30239724199971)) (lf 118210990497987) (lf 52232909938767) (lf 8389615723))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 16912539772) (lf 62126769446957) (lf 62126769446957)) (lf 6375989323) (lf 15839568068)) (node (node (lf 84628054252200188107210760) (lf 3424567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548459) (lf 131952670539816) (lf 1548459) (lf 1548459)) (lf 1761367) (lf 130857655943338)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545760) (lf 119861129461846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 104576584825608357357961290) (lf 131407411994831)) (node (node (lf 101716705222823) (lf 425989) (lf 101716705222823) (lf 101716705222823)) (lf 40136939708425) (lf 123710025162911) (lf 139104127525053)))) (node (node (node (node (lf 565253) (lf 140754603065534) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 15704342533) (lf 1417261) (lf 1417261)) (lf 58829174317131) (lf 123710025179345)) (node (node (lf 1712273) (lf 3522835) (lf 1712273) (lf 1712273)) (node (lf 33538930286613) (lf 14630920282) (lf 33538930286613) (lf 33538930286613)) (lf 123709085573325) (lf 130857387475110)) (node (node (lf 1270031589472165906) (lf 3342663) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 16980123837) (lf 14227767350) (lf 16980123837) (lf 16980123837)) (lf 999917878962077846) (lf 139104127639781)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021443) (lf 16107962480) (lf 55531042021443) (lf 55531042021443)) (lf 68725718605853) (lf 132507192107217))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751841) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 116558434312324) (lf 3244321) (lf 116558434312324) (lf 116558434312324)) (node (lf 31339772813337) (lf 17046839422) (lf 31339772813337) (lf 31339772813337)) (lf 5704933395) (lf 6778593321)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 12953575583) (lf 125357211287616) (lf 12953575583) (lf 12953575583)) (lf 119311441764553) (lf 9298226494919463764140)) (node (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 136355146301546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709890928797) (lf 811091))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 12819243183) (lf 1835143) (lf 12819243183) (lf 12819243183)) (lf 14832738507) (lf 1876069)) (node (node (lf 963857191877664902) (lf 3391789) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 66524816023577) (lf 139648178307096) (lf 66524816023577) (lf 66524816023577)) (lf 12544182333624451366932) (lf 109411845445267746617638954)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 138551887888456) (lf 141300197744825) (lf 141300197744825)) (lf 123709622395033) (lf 69826438291503)) (node (node (lf 88859811084653856798556166) (lf 3539327) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023060679) (lf 69825364451359) (lf 8255266907))) (node (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645356941328) (lf 10201735192) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7449862223) (lf 129757741613220)) (node (node (lf 101715094462613) (lf 3195197) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 442420) (lf 1564827) (lf 1564827)) (lf 52232641470535) (lf 62129722712141)) (node (node (lf 14966579351) (lf 3211625) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 128657222615126) (lf 1597507) (lf 1597507)) (lf 104576584816600607743361050) (lf 140203773452495)) (node (node (lf 97318121808009) (lf 12885426181) (lf 97318121808009) (lf 97318121808009)) (lf 5973352521) (lf 140202699612375) (lf 139104060407996))))) (node (node (node (node (node (lf 548869) (lf 1720444884832075870) (lf 548869) (lf 548869)) (node (lf 792726454291169416) (lf 14228168788) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912455614601) (lf 140202699579551)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 442385) (lf 132503030849705) (lf 132503030849705)) (lf 13893198023) (lf 7449927719)) (node (node (lf 119307817394325) (lf 3408193) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738221977645) (lf 14630469684) (lf 35738221977645) (lf 35738221977645)) (lf 12617996333166656897046) (lf 68727060930661)) (node (node (lf 35736342732825) (lf 3457387) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 15034171482) (lf 5033746499) (lf 5033746499)) (lf 122610245001371) (lf 9372026984762365821102))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 16644087928) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 141302345490593)) (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 1387141674136010772) (lf 15435874321) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 132505178579145) (lf 8121098343)) (node (node (lf 14698143899) (lf 3342667) (lf 14698143899) (lf 14698143899)) (node (lf 1135012671898615964) (lf 15435874358) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 48934106603545) (lf 139104396091621)) (node (node (lf 8265006124671624741008) (lf 3424627) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681079912863791333380) (lf 128658162139236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890978005) (lf 141303419347153))) (node (node (node (lf 7379454313395251101828) (lf 141303956250849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719403) (lf 12885426183) (lf 3288719403) (lf 3288719403)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 30238650343447) (lf 3227941) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772715033) (lf 109961363914776) (lf 31339772715033) (lf 31339772715033)) (lf 6107586579) (lf 13282196226605658701896)) (node (node (lf 14832345243) (lf 3178841) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 138551351017536) (lf 17114325151) (lf 17114325151)) (lf 123709622509721) (lf 62129856929871)) (node (node (lf 94569275629700) (lf 3416479) (lf 94569275629700) (lf 94569275629700)) (node (lf 47834058006599) (lf 139654083887216) (lf 47834058006599) (lf 47834058006599)) (lf 9298167940976811344076) (lf 141303956054201))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 15704342535) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 59930162520101)) (node (node (lf 48930482233367) (lf 3391797) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565532782744) (lf 116559507521576) (lf 105565532782744) (lf 105565532782744)) (lf 121510330671253) (lf 131407546245291)) (node (node (lf 4228112407) (lf 3342691) (lf 4228112407) (lf 4228112407)) (node (lf 141300197728441) (lf 125358553464916) (lf 141300197728441) (lf 141300197728441)) (lf 9150562459341049888920) (lf 132507192090799)) (node (node (lf 1384489) (lf 1187845) (lf 1384489) (lf 1384489)) (lf 7896134315035445444742) (lf 12913288357382309134366) (lf 1711436586065690684)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 972891882211819716) (lf 9371954918371161129118)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 13422362641) (lf 132504104607917) (lf 132504104607917)) (lf 16040714439) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 15704342580) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991) (lf 68726792429645)) (node (node (lf 106113677910173) (lf 3342701) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 131956025983066) (lf 13356277955) (lf 13356277955)) (lf 120960977551514) (lf 7584211053))) (node (node (node (lf 581639) (lf 141304358969585) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 17046741118) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 141302345474257)) (node (node (lf 29139004497941) (lf 3522841) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396149973103861782) (lf 16107044881) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855378520966094717072) (lf 8121016361)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956087) (lf 16912449590) (lf 69823350956087) (lf 69823350956087)) (lf 66526426865737) (lf 139104396091565)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (lf 121510733455565) (lf 1153054011731837104))) (node (node (node (lf 368669) (lf 9482770506747171700960) (lf 368669) (lf 368669)) (node (lf 3154468903) (lf 14227767303) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 6778806307)) (node (node (lf 47832446984211) (lf 3227943) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542169) (lf 15033630744) (lf 35737953542169) (lf 35737953542169)) (lf 51132995625029) (lf 61030211084387)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (node (lf 11806208975238779568176) (lf 119860189937736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709622493385) (lf 62129856897071)) (node (node (lf 30239321546787) (lf 3539325) (lf 30239321546787) (lf 30239321546787)) (lf 98530627489893313900199942) (lf 9298154428528259072156) (lf 16711876792))) (node (node (node (lf 385031) (lf 3449251) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 16643981319) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 59930162274341)) (node (node (lf 84628054144109948558278664) (lf 3522869) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564861) (lf 125355600674856) (lf 1564861) (lf 1564861)) (lf 118761551593620) (lf 130857723322538)) (node (node (lf 10805829783) (lf 3457381) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 136353669906516) (lf 141300197695649) (lf 141300197695649)) (lf 52233044189259) (lf 140203907735759)) (node (node (lf 97318121824421) (lf 10201636888) (lf 97318121824421) (lf 97318121824421)) (lf 8486466157489704943750) (lf 123710025195679) (lf 141304224653533)))) (node (node (node (node (lf 73733) (lf 141304358756543) (lf 73733) (lf 73733)) (node (lf 15772000427) (lf 15301910628) (lf 15772000427) (lf 15772000427)) (lf 972891882211819656) (lf 123710025212113)) (node (node (lf 1187977) (lf 3358995) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 14362001425) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62127843434569) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11658900734476825231388) (lf 17046683700) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 122060287959238) (lf 139104396091627)) (node (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 15302656100) (lf 1613893) (lf 1613893)) (lf 68725718605909) (lf 7584194609))) (node (node (node (lf 1630343) (lf 141304358904001) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 123709622460577)) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 5839167571) (lf 7584129065)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 69823216672799) (lf 117660629778496) (lf 69823216672799) (lf 69823216672799)) (lf 12691760790363645214744) (lf 9298240007368016167084)) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377215173) (lf 138553901154406) (lf 125908377215173) (lf 125908377215173)) (lf 139103053766813) (lf 1153054011597390000))) (node (node (node (lf 1417361) (lf 9482770504547611443392) (lf 1417361) (lf 1417361)) (node (lf 7449600047) (lf 14630469639) (lf 7449600047) (lf 7449600047)) (lf 100344827939109294114947140) (lf 7181459523)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279119897) (lf 131951596797976) (lf 66524279119897) (lf 66524279119897)) (lf 51132995510293) (lf 61030076801067)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 128656283091016) (lf 106115691421881) (lf 106115691421881)) (lf 119311307448473) (lf 69826438324303)) (node (node (lf 56628540137507) (lf 3441023) (lf 56628540137507) (lf 56628540137507)) (lf 127007083520195) (lf 69825364451415) (lf 8389615707))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446953) (lf 17046683655) (lf 62126769446953) (lf 62126769446953)) (lf 7449731147) (lf 15839568036)) (node (node (lf 84628054252200188107194376) (lf 3473719) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548443) (lf 136350717116456) (lf 1548443) (lf 1548443)) (lf 52232775721043) (lf 1941613)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 15034138710) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 104575551798932480008470554) (lf 131407411994799)) (node (node (lf 97318121824393) (lf 1089588) (lf 97318121824393) (lf 97318121824393)) (lf 5436416071) (lf 140202833862863) (lf 140754468831452)))) (node (node (node (node (lf 1122437) (lf 140754602934462) (lf 1122437) (lf 1122437)) (node (lf 3020251173) (lf 15704563818) (lf 3020251173) (lf 3020251173)) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608667668) (lf 1835025) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 123709085573321) (lf 7584145509)) (node (node (lf 1270064574955225115) (lf 3457353) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091053) (lf 14362001462) (lf 16980091053) (lf 16980091053)) (lf 122060220711062) (lf 130307900350669)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 16644833400) (lf 46734412161093) (lf 46734412161093)) (lf 68725718556749) (lf 132507192107185))) (node (node (node (lf 79791760605864921497911300) (lf 141304224751809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218149) (lf 425991) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 116558702747780) (lf 3277089) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136309) (lf 92369177608216) (lf 66524279136309) (lf 66524279136309)) (lf 6107619411) (lf 8121098313)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 17114341567) (lf 126456722931776) (lf 17114341567) (lf 17114341567)) (lf 136903762043093) (lf 9298240007367613317292)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 138554169589866) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139103322218701) (lf 203417839222866))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 15301640199) (lf 16040468655) (lf 16040468655)) (lf 15906480331) (lf 7315693667)) (node (node (lf 117658348609670) (lf 3457325) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115288604825) (lf 11274715176) (lf 106115288604825) (lf 106115288604825)) (lf 12544200348022960848916) (lf 109412288176133265261412394)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (lf 136904298930329) (lf 110620845065368920025317422)) (node (node (lf 127005338443943) (lf 57349) (lf 127005338443943) (lf 127005338443943)) (lf 118211393151171) (lf 69825364418639) (lf 2072701))) (node (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 97318524526761) (lf 11274616849) (lf 97318524526761) (lf 97318524526761)) (lf 14027448523) (lf 129757741613220)) (node (node (lf 101715094462601) (lf 3277117) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819194011) (lf 12885426228) (lf 12819194011) (lf 12819194011)) (lf 52232641470487) (lf 62129722712109)) (node (node (lf 14966841503) (lf 3228009) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (lf 104576584825607806998102042) (lf 140203773452463)) (node (node (lf 101716168319113) (lf 12885991488) (lf 101716168319113) (lf 101716168319113)) (lf 99135164195684672269221896) (lf 122610245099679) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 1720444884832075838) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 14362001413) (lf 828755251310133384) (lf 828755251310133384)) (lf 119310502125705) (lf 9371954918371161194702)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 1187894) (lf 132504104607919) (lf 132504104607919)) (lf 14966972619) (lf 61029808365639)) (node (node (lf 101715094446217) (lf 3440961) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 1835060) (lf 35738221977629) (lf 35738221977629)) (lf 12617969311018801217558) (lf 62129722662957)) (node (node (lf 10625473221738958618640) (lf 3178861) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570617411) (lf 125358956118106) (lf 5570617411) (lf 5570617411)) (lf 122060556427466) (lf 9372026984762097385646))) (node (node (node (lf 73735) (lf 141304359002353) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 16912449541) (lf 7315234853) (lf 7315234853)) (lf 113813212455107) (lf 123709890961617)) (node (node (lf 29138736029715) (lf 3408153) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638441930775) (lf 15436226662) (lf 34638441930775) (lf 34638441930775)) (lf 132506252353741) (lf 7584145481)) (node (node (lf 119857371906203) (lf 3375437) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564735) (lf 15704342582) (lf 1564735) (lf 1564735)) (lf 66526426882121) (lf 132507057823949)) (node (node (lf 8265006124671490523280) (lf 3473779) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111478853827) (lf 131956697071716) (lf 117111478853827) (lf 117111478853827)) (lf 123709890977997) (lf 141303419347121))) (node (node (node (lf 237585) (lf 141303956250817) (lf 237585) (lf 237585)) (node (lf 3288719399) (lf 12886007872) (lf 3288719399) (lf 3288719399)) (lf 6241755211) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3309861) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136297) (lf 116558433779736) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 13282160192310947151912)) (node (node (lf 10805813397) (lf 3227993) (lf 10805813397) (lf 10805813397)) (node (lf 1144019871287591070) (lf 139650862661696) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 136903762043081) (lf 62129856929839)) (node (node (lf 125355601207428) (lf 3441021) (lf 125355601207428) (lf 125355601207428)) (node (lf 56630687899719) (lf 138555109113976) (lf 56630687899719) (lf 56630687899719)) (lf 8265136760400524181660) (lf 17181909208))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 15704580202) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 55531981545509)) (node (node (lf 48932092846103) (lf 3424565) (lf 48932092846103) (lf 48932092846103)) (node (lf 136352328261800) (lf 117659019165736) (lf 136352328261800) (lf 136352328261800)) (lf 120960776315076) (lf 130307900137643)) (node (node (lf 6375596055) (lf 3375461) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 126458065109076) (lf 106115557105825) (lf 106115557105825)) (lf 9150593986187843141784) (lf 140203907735783)) (node (node (lf 26940786663461) (lf 1089553) (lf 26940786663461) (lf 26940786663461)) (lf 8486430125394151096454) (lf 123710025195735) (lf 1711436586065559612)))) (node (node (node (node (lf 1597575) (lf 14093884496544365527102) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 1835013) (lf 58827026571307) (lf 58827026571307)) (lf 7969930299079227113608) (lf 9371954918370892693662)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 13422960712) (lf 132504104607913) (lf 132504104607913)) (lf 16040845519) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723570810925) (lf 16107044916) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 68726792429613)) (node (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 136354072559706) (lf 13624713411) (lf 13624713411)) (lf 122060489179290) (lf 62129856946225))) (node (node (node (lf 1122439) (lf 141304358969569) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 123709890896033)) (node (node (lf 46731190542357) (lf 3162395) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396146674501730326) (lf 16107315312) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8855446076609906966672) (lf 6912811049)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 69823350956079) (lf 17046683702) (lf 69823350956079) (lf 69823350956079)) (lf 48933972287513) (lf 139104127590605)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 128658296356966) (lf 125908377182403) (lf 125908377182403)) (lf 139103053766869) (lf 1085498367919390896))) (node (node (node (lf 630813) (lf 9482770506747171700928) (lf 630813) (lf 630813)) (node (lf 4228243499) (lf 14228185172) (lf 4228243499) (lf 4228243499)) (lf 6241755205) (lf 7181492323)) (node (node (lf 47832447049751) (lf 3309863) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 125354526933016) (lf 66524816023605) (lf 66524816023605)) (lf 51132995624981) (lf 61030211084363)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (node (lf 11806208975238779568160) (lf 15034024008) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136904298930389) (lf 69826572574799)) (node (node (lf 30239724216359) (lf 3359103) (lf 30239724216359) (lf 30239724216359)) (lf 98531217785703672605851654) (lf 9298167940976408625308) (lf 140754200232120))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 16644104312) (lf 62126769446959) (lf 62126769446959)) (lf 6376005711) (lf 13134568224772871192612)) (node (node (lf 84628054252200188107210772) (lf 3359031) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819341483) (lf 126455112319016) (lf 12819341483) (lf 12819341483)) (lf 120960574849172) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 138552693194836) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 51133398278219) (lf 140203907735727)) (node (node (lf 101716168335525) (lf 11274616837) (lf 101716168335525) (lf 101716168335525)) (lf 1646665) (lf 123710025162959) (lf 141304224653501)))) (node (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 15772016811) (lf 15435874309) (lf 15772016811) (lf 15772016811)) (lf 972891882211803272) (lf 141302345490653)) (node (node (lf 1319057) (lf 3391763) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 14362484822) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 62127843418185) (lf 15503769766)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559213) (lf 12885426230) (lf 12953559213) (lf 12953559213)) (lf 122060287959190) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 3375473) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734143692867) (lf 15436873830) (lf 46734143692867) (lf 46734143692867)) (lf 51133398294557) (lf 13577312605488510795824))) (node (node (node (lf 1122313) (lf 141304358772929) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 141302345441441)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558581) (lf 16912621692) (lf 35737953558581) (lf 35737953558581)) (lf 6107603027) (lf 8121000009)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 11732417495893667069982) (lf 119859653066816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12691900403601495359512) (lf 8855504637150434525356)) (node (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 139653412798566) (lf 125908377247941) (lf 125908377247941)) (lf 123709890928845) (lf 1007715))) (node (node (node (lf 1679505) (lf 9482761497348356702400) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 14630838362) (lf 11879702699) (lf 11879702699)) (lf 14027432139) (lf 7181459491)) (node (node (lf 86871620378758) (lf 3244331) (lf 86871620378758) (lf 86871620378758)) (node (lf 35737953443865) (lf 136349643374616) (lf 35737953443865) (lf 35737953443865)) (lf 12544200349672429731908) (lf 109412288176133265261609034)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 131954818023496) (lf 106115691389105) (lf 106115691389105)) (lf 136903762026649) (lf 69826438324271)) (node (node (lf 56628540203047) (lf 3473791) (lf 56628540203047) (lf 56628540203047)) (lf 118211393167559) (lf 52232909938719) (lf 8523833451))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 17046757502) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6375989319) (lf 129757741613220)) (node (node (lf 88520954929301) (lf 3506487) (lf 88520954929301) (lf 88520954929301)) (node (lf 12684976283) (lf 138549740404776) (lf 12684976283) (lf 12684976283)) (lf 48934106587159) (lf 62129722712165)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933327044768) (lf 125358687682646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 104576584825608357357961242) (lf 140203773485263)) (node (node (lf 101716168335497) (lf 442373) (lf 101716168335497) (lf 101716168335497)) (lf 4899528713) (lf 140202833862815) (lf 140754468831420)))) (node (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 4094009387) (lf 16107044869) (lf 4094009387) (lf 4094009387)) (lf 58829979639883) (lf 123710025179297)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 1387141674337476644) (lf 1835153) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 132505178595529) (lf 8121016421)) (node (node (lf 10671595675) (lf 3539273) (lf 10671595675) (lf 10671595675)) (node (lf 16980091037) (lf 14630469686) (lf 16980091037) (lf 16980091037)) (lf 1777753) (lf 130307900350637)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55530505183301) (lf 16913268860) (lf 55530505183301) (lf 55530505183301)) (lf 68725718556701) (lf 141303419363537))) (node (node (node (lf 110512261243017) (lf 141304224686305) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 1105972) (lf 15906349229) (lf 15906349229)) (lf 1053962173398221003) (lf 9445746397716005191840)) (node (node (lf 1237015) (lf 3293473) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 10200973336) (lf 35737953558569) (lf 35737953558569)) (lf 5839151171) (lf 8121098281)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 140200686117039) (lf 128655746220096) (lf 140200686117039) (lf 140200686117039)) (lf 119311441764505) (lf 1957999)) (node (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167501956) (lf 139653681234026) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 139103322218653) (lf 2039929))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 15301927012) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 6778806341)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 136902151184553) (lf 11274731560) (lf 136902151184553) (lf 136902151184553)) (lf 12544200349672429617172) (lf 109412288167125515646877738)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 117661971955796) (lf 141300197744817) (lf 141300197744817)) (lf 136903761928345) (lf 132507192090855)) (node (node (lf 95668787273862) (lf 1105925) (lf 95668787273862) (lf 95668787273862)) (lf 127007486173379) (lf 69825364418591) (lf 68727731888189))) (node (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 11275477032) (lf 106114751783085) (lf 106114751783085)) (lf 14027448519) (lf 1892455)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 13422362676) (lf 1400987) (lf 1400987)) (lf 47834326425623) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 136353804124246) (lf 5033730115) (lf 5033730115)) (lf 122610379350219) (lf 9372026984762366017742)) (node (node (lf 101716705222793) (lf 13422362629) (lf 101716705222793) (lf 101716705222793)) (lf 114912455614661) (lf 140202699612367) (lf 2089087))))) (node (node (node (node (node (lf 548883) (lf 1720444884831944766) (lf 548883) (lf 548883)) (node (lf 828759099802173576) (lf 14362386518) (lf 828759099802173576) (lf 828759099802173576)) (lf 119311039013061) (lf 8265145767599913156766)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 12885426193) (lf 106114751766697) (lf 106114751766697)) (lf 16040714443) (lf 61029808365607)) (node (node (lf 119307280490633) (lf 3522881) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311925) (lf 15301640244) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 68727060930637)) (node (node (lf 10625612834976808796176) (lf 3195245) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644359235) (lf 126458467762266) (lf 6644359235) (lf 6644359235)) (lf 999920078253801626) (lf 9372022478413690945710))) (node (node (node (lf 188423) (lf 141304359002337) (lf 188423) (lf 188423)) (node (lf 7315365933) (lf 16912523388) (lf 7315365933) (lf 7315365933)) (lf 120410416455883) (lf 141302345474265)) (node (node (lf 46730922074131) (lf 3424537) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307581975) (lf 15704342545) (lf 34638307581975) (lf 34638307581975)) (lf 132506252353737) (lf 7584145449)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 16107044918) (lf 35738356211759) (lf 35738356211759)) (lf 48934106505241) (lf 132507057823917)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 136354743648356) (lf 125907571876035) (lf 125907571876035)) (lf 139103322218715) (lf 132507057660081))) (node (node (node (lf 368657) (lf 141303956119745) (lf 368657) (lf 368657)) (node (lf 4228259887) (lf 13422362631) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3162407) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (lf 51133264076883) (lf 13282196221107966115880)) (node (node (lf 12684894365) (lf 3277145) (lf 12684894365) (lf 12684894365)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (lf 119311441666201) (lf 69826572574823)) (node (node (lf 125355869642884) (lf 3473789) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687883331) (lf 139654620758136) (lf 56630687883331) (lf 56630687883331)) (lf 9298167940976811344028) (lf 17181909176))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 16107044871) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 7315693605)) (node (node (lf 48930482233365) (lf 3473717) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261784) (lf 119858042454056) (lf 136352328261784) (lf 136352328261784)) (lf 990910679573102740) (lf 131407411765419)) (node (node (lf 6375858207) (lf 3391845) (lf 6375858207) (lf 6375858207)) (node (lf 141300197728433) (lf 128657088397396) (lf 141300197728433) (lf 141300197728433)) (lf 9150593986187708924056) (lf 132507192058063)) (node (node (lf 22542605918217) (lf 1187973) (lf 22542605918217) (lf 22542605918217)) (lf 8486466154191170060422) (lf 123710025195727) (lf 14020088513050138345532)))) (node (node (node (node (lf 13020217476) (lf 141304358887647) (lf 13020217476) (lf 13020217476)) (node (lf 1342097980676988962) (lf 1835141) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 936859236700815496) (lf 9371950412022486253726)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 14227767313) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8781650092566125297862) (lf 15973802182)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570810909) (lf 16643981364) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815) (lf 110016382146554406048989228)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 138553095848026) (lf 13624729795) (lf 13624729795)) (lf 1810525) (lf 7584210993))) (node (node (node (lf 1237127) (lf 141304358969537) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 141302345474209)) (node (node (lf 46732801155093) (lf 3195163) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579666835849238) (lf 16643981329) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8855446076609906933904) (lf 8121098341)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (node (lf 69823350956063) (lf 109964048269376) (lf 69823350956063) (lf 69823350956063)) (lf 66526426865689) (lf 139104127590573)) (node (node (lf 6644097059) (lf 3408249) (lf 6644097059) (lf 6644097059)) (node (lf 117111747322053) (lf 131956831289446) (lf 117111747322053) (lf 117111747322053)) (lf 121510733455517) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 9482770506747171569856) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 6913024067)) (node (node (lf 84022336846697872777953286) (lf 3408169) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638497305) (lf 126454038577176) (lf 31339638497305) (lf 31339638497305)) (lf 51133264076821) (lf 59930565173323)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (node (lf 11806208975238511067168) (lf 125357748158536) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 123709622493337) (lf 69826572574767)) (node (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 113812943986883) (lf 1826911) (lf 8523849851))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 16912449543) (lf 35737416605737) (lf 35737416605737)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 84628054252196339615170568) (lf 3408183) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819341467) (lf 128654135607336) (lf 12819341467) (lf 12819341467)) (lf 990910679573102740) (lf 129758144315562)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545776) (lf 139652204838996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 52232909905995) (lf 140203773485287)) (node (node (lf 92919941079177) (lf 11275378728) (lf 92919941079177) (lf 92919941079177)) (lf 4899528773) (lf 140202833862871) (lf 141304224522429)))) (node (node (node (node (lf 303109) (lf 140754603065566) (lf 303109) (lf 303109)) (node (lf 128654538801323) (lf 15436128358) (lf 128654538801323) (lf 128654538801323)) (lf 1663051) (lf 123710025212065)) (node (node (lf 1450129) (lf 3490067) (lf 1450129) (lf 1450129)) (node (lf 8855301943827363070096) (lf 14630469649) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12396576851988690042896) (lf 130857387475110)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 13422362678) (lf 12953559197) (lf 12953559197)) (lf 118761685827734) (lf 132507057873069)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412128323) (lf 15705309290) (lf 46734412128323) (lf 46734412128323)) (lf 68725718605901) (lf 141303419363565))) (node (node (node (lf 40134926082057) (lf 141304224751857) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 11274616839) (lf 15906250925) (lf 15906250925)) (lf 129207314768067) (lf 141302345375905)) (node (node (lf 85772108734596) (lf 3211553) (lf 85772108734596) (lf 85772108734596)) (node (lf 31339772813353) (lf 17046683665) (lf 31339772813353) (lf 31339772813353)) (lf 5704933443) (lf 8120999977)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 12953575599) (lf 15033958464) (lf 12953575599) (lf 12953575599)) (lf 123709622509781) (lf 9298240007368015970476)) (node (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 131957099724906) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139103322218709) (lf 1007699))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 11879702695) (lf 1835015) (lf 11879702695) (lf 11879702695)) (lf 13758980293) (lf 106993846205060452603936802)) (node (node (lf 117657945956486) (lf 3309867) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524816023593) (lf 138548666662936) (lf 66524816023593) (lf 66524816023593)) (lf 12544200349672429731860) (lf 109412288176133265261609002)) (node (node (lf 2214846487) (lf 3277151) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 136352864600136) (lf 106115691389089) (lf 106115691389089)) (lf 136904298930377) (lf 69826438291535)) (node (node (lf 88858040197222780681601030) (lf 3506559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127007486189767) (lf 69825364451407) (lf 8523833435))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 10200743953) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449731143) (lf 15369535652)) (node (node (lf 84122774184073) (lf 3522871) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 139649252048936) (lf 1564843) (lf 1564843)) (lf 52232775720983) (lf 68727060930667)) (node (node (lf 12819095703) (lf 3178857) (lf 12819095703) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 126458199326806) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 104576584825608357357895706) (lf 140203773485231)) (node (node (lf 101716705222821) (lf 1089590) (lf 101716705222821) (lf 101716705222821)) (lf 4899512329) (lf 122610245099727) (lf 140754468700348)))) (node (node (node (node (lf 1351813) (lf 1153061708313116862) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 16107217008) (lf 3288703013) (lf 3288703013)) (lf 58829979607107) (lf 141302345490641)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 1387141674337476628) (lf 15301640209) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 132506252353743) (lf 6913040457)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472877) (lf 1835062) (lf 139101174472877) (lf 139101174472877)) (lf 48934106603593) (lf 139104127639757)) (node (node (lf 8264866511433774596240) (lf 3359091) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042054213) (lf 17047486590) (lf 55531042054213) (lf 55531042054213)) (lf 12839352759550854397980) (lf 141303419363505))) (node (node (node (lf 6198790635083801870468) (lf 141304224686273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486564) (lf 442375) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 9445746397716005126304)) (node (node (lf 30238247673875) (lf 3178789) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558553) (lf 10200989720) (lf 35737953558553) (lf 35737953558553)) (lf 5839151123) (lf 7583899689)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 140200686117023) (lf 131954281152576) (lf 140200686117023) (lf 140200686117023)) (lf 123709622509769) (lf 62129856929895)) (node (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (lf 139103053717709) (lf 8120901689))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 15435874311) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 6778806309)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184537) (lf 105564391079976) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237829) (lf 109412288176132714901618730)) (node (node (lf 4228112411) (lf 3228003) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 119860995244116) (lf 106115557171377) (lf 106115557171377)) (lf 8265118743802991411352) (lf 140203907735787)) (node (node (lf 126455112851590) (lf 1089543) (lf 126455112851590) (lf 126455112851590)) (lf 127008023044291) (lf 12913148743045081579550) (lf 68726792364093))) (node (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 426001) (lf 132503030849709) (lf 132503030849709)) (lf 14966989007) (lf 7449927779)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466222497946) (lf 14227767348) (lf 104466222497946) (lf 104466222497946)) (lf 52232641372183) (lf 68726792478797)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 138552827412566) (lf 5570601027) (lf 5570601027)) (lf 122610379350171) (lf 9372026984762366017710)) (node (node (lf 6789194545579406164104) (lf 13422862408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119310502125765) (lf 140202699612319) (lf 69827243532351))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd042fe8c5f0f6a1bcc3f6845b05fe10ec105825d071e1b6434c8c638e7e2e52630c45b0b15317e5f18573172e1f545cf87d1173a1f645c18a9d141e2f9c40787f7063a0c6c0318c5d8fe6116c62dc2f30b153166243858497cf2f8c2b98b970fb22e0c62a8be698af116c3f94c5585e616225f3cbe30ae62e5c3e88b9d0fb22e0c3fc8c070b112f8e2b98b970faa2e7c3e88b9d0fb22e0c54e8a59141e16c42d9806306362f8c6208c5510362f9c4104c55987a15fc628c21105fd31061a18341010d2f9e2b98b970fb22e0c3e88b9d0faa2e7c4118b9b163e2c144148b37056a2f9c4d6887312fa20945cc87eb14b2283c00785b1153a16cc031831b0f6a1cf4408880f18820bfc2c6820b045a105c1c686d90cf21bd45c94c418ae62e5c3ec8b830fa22e743ea8b9f10462e6c4128b9917c6296454e8123010e1dec6164be394b2283c0078573172e1f645c187d1173a16b45b0858f0faa2e7c3db85fd0862163417c88211036122c4118be307220e4c6204c4f8ed6209440b4c4d938626ba624c0cd01963042615cacb184b02bc5824973933a25ca608c1d303aa2fce5f980088ae730946268b9d18221b942b98c2a91b30a740d886788ae723645cf8a9d14b2309410a8c4f010e0d0c60886e7189231345ce8c511032208c5e587b716e62f8c5b0857317261b942c784d518a70e4c3384c4f982229645078c4e98a31b9c10a8a9d14b2283c6258087189f10cc0074c4b8686180c4104c49989a2e746088c2504262a745078c4908b217040314c49989a2e746128c110dca30ae17887f891b3304452c8a0f0fae312a2b9cc2505e231345ce8c2518221b942b987f88e0b028c1504573982229645078573068630aa2b9cc25182231345ce8213153a283c22c80630b662e0c0938c490b1e131427886e7082e085410587b714b22a6c5068819104220a441188250b9e121459b8b9b17962e64582808709ae13545f0815301520e844d689af10e621a44a488d90ae60464456885910f6013c3828303037609c41144c4d9822296450787d3189730c45c14c49984a3044373821504262a7452c8a0f08b2018c2d98b830fae2e7c5f18819102e0d0c6244be3925a21a44d78be310462e6a624c485010d311e436896a988b031c1554c43839e0aa261dcc35126d30a623386e89823309417e8c43184a30ec608858d17061f5c5cf87d3173a30a462287eb102d31163748c43984a30ec608858d17061f5c5cf87d3173a1b8c3af876f17322e543fa88230d462e6a620c4d5187f14742898bca98530bdc3fc86e31041304661282f7184a084c10a8c2917061f4c5ce8c3b0fae2e7c61f86e90e262e6438c8c11172530fe371880f0fe930a654e8a59141e162c61e8b9f0f9e2e7461485b300c530f62ff85fd010d30ee1788c2498732174054885b001130d6439892a982f00240dd8c16985316c42c54c278b62018a612cc27153a29645078c29173e30e461286f1186a0bfc615cc2b001d30d652c8a9d18522e7c61c8c250de2283c61a800e987330a45cf8c27153a2964507834305fe003c61a86ef186e2e743e98b830bfe163261bc31d180930d654e8a0f086e10b45c187d3173a0c7418d80629853309c54e8a59141e1f3c3eb8b9d170630a4618c437001d30a63778c050b66162a613c2f314b2283c6148c27001d30a6618812502862e0c3e98b9d18522e6c3fc87130e3230ce6048b9898632e0c3e98b9d0fae2e7c6148b9b141e2a7408e8c050dd61d7c3b78c2f973230b63518b949853283c52c82f9001e309c5c18c2d0fae1f4c0ba8b9f18522e72613ca9d14b2283c0918121183610dc60286f1173a1f3c6134c2d970604943eb87d302862e7c5ce88230fed30ae54e8a59086e10cc5c180870fae0d045cf4c299046206a613cb9f184b1ddc3ba808698472224610c04f183f217443e4c1d90ae002260dc4370ddd30660048c17809e215c4dd887a982b26ec42b4c13935a302e4e788ec980f1f545cf8123153a29645078c0b010e17f4603858498171f545cf8121153a283c1a08c0b08b6160c031872f0e561fdc4108823181b1dec5e64c0b8faa2e7c60687b702422a7452c8a0f0b0a173c2fc8b730fee003c414882510462cdc5cc8b9b17962f844d68873126e140460583bf00c611941c84c118d5e2e6c607c823103130363ea8b9f02421fdc414882510462cdc5cc8b9b181a16142e785f916e62f844d68873126e1edc54e8a59141e003c605806307520e4427283bf0a3a1402606c7f710462e6c4128b99153a0484507845b00c6302e3978c098d5e2e4a603c431001d3016390871f00c5300e21a8c018bfa16125ffc70317fb0c1c3f14bfb87b2144a5fcc39f16992fde1e78bf588620e425f9c07310b626f44444bf1911201ca5f7c7e117db21ac4e24beb871a1ba25f4c7c10d460b0459f4be39052209c59b8be317cf209c4128b990d462e544118829166e2f845b987c10d7614745a683d90a26203c3474be597961f025f0cbe117c70b0458f4be189e21abc35d8b93169a1f045e58bd907661fac3384bdf96121a8c5864bdd859a2c525edcb650d462da25ecc51d179613941d98bd796e614945a64bd5962e149458d4bd397a22c541668af897a30aec1608afa979b2f345e7cba717621a6c5df4bcd979a2e843518ba4979b1a743578bae97972e6c5b0852116e5) (ReplayFast.packedGroup 6 0x3943c68ca113f2355c4f8478d81ca288407189e90f1a1edc00c8017002a27c415088e910de1f1449989dc8f1b03943db8a2101c627a400c8017002a1e344f882a111d221bc49987cb13bb14742aa8d048f1b28840728ca113f2038c4f48017002a0b844f889f513da0a844718869119e240c4ee8a290f9e35ca072ca210f1a039407189e91ad6351a6bac873126e1402072c78d144203944f84d73944a20e450640e59aae03926b8c5490f9535be69e87e09aaf0ad44fa4d3d994e26fa3c6ca210f1a038c4f489f11a7a355c5024d6d8f9235ae2ad8a0c9aaf005c00a82a111d221bc49987c50a3a15546ab4d658ebe2f8269ec0e313d215243e2478d944227c450688471072210c41689f9144a28745148d650f19277600b80131056287413981e9054e208c4ee834a9a770cac4034cbb991a1402651c9b31275327e61d850091fb273c49b433580e60cd4446898f11f923e64de88f881c7038c4f849dd860e2892071c9dd14420b4c00b80150542238c43489af01c627743e08a20990b0f64209489192b6219e03988671121277664f80e3140a27746428d3d13e932163db8019002e0054642853b197532163e28ca31419277650289dd1a7632146a3c2b30f9134ee07282bf13e927765028c8513b9349e18c87f693bb27743e24d1787160f924eec0e51a7635944ee4cb38eae200a4eec9dd01cb03944fc4cb18b9e146a4eeca0513ba32162a08a0c93bb34ec50280e3017a27745008a0d1a8e345c49549dd940a02f44f189dd18e6145c2448c8513fa283442186150be22874272808707160f944fa86bf13da076c6594c858b9e006400b83d9142a201c4e6887312ca283441c88430c2a289450e84e50766284432287030cd9038e64f80bd140a038c65889fd0a3a27740088d270a2d038e0718a210a5e14c45008c8513f935a63928062990b02f45028c8507a2359e4ee8011001d359619589f4992f1c443d640e381c627e428e87c501cb211c50640e393ea34bc07280e3192e0cac69dcd3b1451358e5f687e4992f005c00a8d63192e28a26b1c9f1141a20e44218a250f1a28726b0c3d90a2d32c62968a0d196228026afc3b30ce1357639487b29ab71c943d94d438e52350a5f6cbed11c935665f6892e9aaf34245004d558c02354e3bc88169aa30f643474cc79032331c40d4d4f84c6021a6a6cc351399352e4818d499386238a6a3cce5141235162f2851492cf270c4b34d438e56018a6a0c0f3136e34fe4ae88a89a7b0ae44f84d3b905a283269cc3d90a3134de3a8868a9a6b274c43588f1055134ce1d784e49a6323b44e789009a5f14743e24d2d90d626c2695c683100922b64dd88ac9a5326c44d989049a1b173c6864d2787a2003a68bc873139a337c4034c979a4e289468b834d192e240a693c827141934960bd83449a470c941544d21900e11e44024d1f86021fda68ec58f0b11346e19582a89a3317bc40d4d17860e27c268ac9bd115d344e21b858a9a23140423b88029a1f1d344014d0d90e627344034d0b851a0dd23c6c017002a0c1c14d88e111c61e344724d0980320054683478d90e621a443589cd12062714402834b0f1a1f8a683c4b309b1341626c8a009a071eec47089cf133d34063b287aa99ff17dc21a858c99fb1cbc0314cfb905e33e616e87c699ef1d9440c4cf58b7e1fca679c9af19e3270c4e04c9790d2238c64b4cef8a8233b642387c499d7329c4704ce98a761f2a673c53b0f91339600c8015190d338e29d87c499c3302c4704cdf8b9e145266ec4a70c81336e29b85ef0a2933662fd851a99af1cf43484cd58a6e1452669c4370b1933462d18588999f21c44754ccd85ba332e146820699931d9440b4cc78c061db40434cc5863e018a661cca90f8133064d789c311c60a8265fc86f126532f641d87c8994320bc41d8ca0997728044f884d9054232e64998cb792ba23a265ac9c3125932ce50685410f8a1a4441c882d0e7a27c45128a29100a0c1c6384cb18a6e14542f785e514521f5c5044caf875a1392656c3b30b6e1392655c3bf0a3532a64d68ca7939e2732652c5f90a35328e4168839194328a43e78a24919726ac4654c9f818e27d264ec8290fe5326e1ec8c8499330ecc20a485d80e6222442e88af0231325e14d89f0992b005c00a82a113e1324e38c87f4992315443e24c8f8a022034646c93b1366274a48bc9ab122d322e25d85d107921402644c3bf0d29321e25a84d8990b14e428b4c838eca1ec2640c8350a7e17bc3204c4d989a238a63fc54118fb210c3e24c7b87b21a5263cc14f0b92116423386ee98ef1c1c384804e98eb1f6425a87ba98af116462b4c738a761452638c9cd13a621cc43588e1120223c414f834d01be0aaa485c37d088610841d1891f1376242a637c6770ce61194393806298db19dc3398465076d2f8e2458be298d71dec245808698d3191c37a86d698cf1d9c0434c658eba1bc262fc6470dfa1b52603c6470dfa2ff436a89bf17cf273c4be4be384ce021a5f0c82b102d15ce5f38be105e615cc5cb87d917062f845f187d1173a301c3fc4be18ae62e5c3e88b9d0faa2e7c5078a9d0fb22e0c5f18c5f14b230f41a088190b162f843fc831d0636018c215800e97c3105c2b98b970fa22e743ea8b9f104a2e644118829166e1f645c185f916e62e6c5f089ad10e625f452c8a9d187a)) (q (ReplayFast.packedGroup 6 0x25c24cfc873133d384655c8a811c222a2454282bb1cb226b443989cd1c62179454c87d70c2a18447248a910b9e163c04b80951c961fc41b98325100d39662c78a91157238c42f28a99096a2a043088e1115122a1415d8e5714f21f042958a8d0132024c20983d90a222a946c386ab14f9395e29780af1cab135c4968869135e1f02725c4b50b9e267c4e78e4a933f1f5c4a4899f139a15c43dd8803082e1b44729c73d1c9d384671885e515321f5c54884b50c22173c2c782cd1c22392a728c7411c9f1ba45544e4b935a392c4d6892b0132025404987c10a562a3420984150a220e4c08680a309b5393629782d90f81392e3e0852f14f13926718805500a217342f285ca9c8f384c3e04e319c622a72722c3bf1ae9390e02989e70385390649f895d11e938fe49c89c3134138f62808c3b09a938c63088e309c77387453c4e398f621ecc3b28723154a1a745504e379c6626b2718ce31152a2a442e7858f012a024c02889e71c7238da64fcc9f1c2d38e654084b30a4638d271bca790176043271ac0af1c2e24ac719c873126e3872718c0751462036a717c415151938b647e89ac9c57031c2814e299256031c43989370a05387e70f829e9c4f026404b875f0e261eba42cc859153a156c2a68a79152238960578a809c4717a431f4e218966135242cc8590aae2a7270fc8fd11c137de3a0880290b30e74554851d151a21646fb4e1d8a0625ae0638a84926321cc436c99f0f75216632384b3073e1364498886d12d619b437e86f5156a2ab441b88589c370c043fc4e198d6a2a3270bc4b309ad38562d387f69c2726b4708c873139a381e69d8a849b9f20943fa4c75904a1fca61ac9d9120f0d34438c871120d0e760d88e111b9e2a247038ab1073a21a44778aa915021f0c15981b10c8e147404b8093037229f41708203150a29e40e482ad0552031c192832b152a2ae429d8e0f1522206c05785f9153212d463a84d9186a267a6e7ce071562384c16e8dce9c2706c4708cdcf012e024c1044e078a3a0e7443489af1c0d38361608a849c0f06c46e780970126082415987c09bff1f446ff4e01897a30726ffc6fd0fc5379e60982aa873b0e746e7ca7d03722a02437c8ed139e228a42cc099012e1bcc37a8dce873b26840d88aa90c8e196428e8a2d13c6025c049808900aa014c6f38aa51c022ac4101820903920acc3e182dd05c22a145448a8114f206d40dd8dff155a1cd470683931c1e2a54063886f055a0dfc25984bf11da2a4400488730aa2215c4518a8d10b2381c1ce887a9c1f151429d8a8d073e2a42437ca790a3a026404984f1018e0ab43dd88f50fa21f644378ab5153224fc3f985050b4e16b41df840f0abd3836496851d0d622a342a885451522341c54a4dff9552196404c80971bfe1ec455c873d0faa382e1958e03855223c443589d3100938066f38aa50362025c04982030392082455486590d5e2ab46ff8ab905662a1428e87c1135a21cc4768e031c0202f428e82b30f8226b443989cd0faa0b6c53c80c7152a1ad454683d90a36173c4018e098e7a1a3a1f8c50507e203ba703c183015603b2702c0091192216e4de885a9847308c0394e0385660ab2700cd1b151137fe04c809700aa014c3b28c830e721eb26fec223043e0d426fdc0c7055937e618c87f49bef2a446fac54d153937ce19480cd0555379e4968de69be31b7c36b8447084137be3e886fd17f937b63ea87510f1937ae3f18de9860e2a026f3c51d0d3a1a7c3348ab1151a15442a2855d15022a4454a8a791a0f02bc6834de5950a378e15d8a809907026404b8825190537862f78a9c90f721ec0274ddf8b9e18fa6eecab90e822ab25f7cbef1361376e2598dd9815e135a60ec8591839375e192830106e537561e285009ba70b1c5424dd185660c041bb8a889b9f1ecc5564dcd8d5e2ab26e5c2bb1509372618387e49b8f02bc14f4dc58fa2026404986f70fc22714435892f09aa1aec1c9840f15192646039875b111e25644c8491f9376247a6e1c38d08ae0eea67ac83f1b8233143948cf49b831fdc3fa85c11a85356e2528d5a998b0c846624dbf88c211743384dbb9b7636f62dd872d0fe536ee67e87f30fea16f46624db998ae10e26dbc3e11aed36d623380630b7a1ce26d9c463076d36c61ef868f0d2a1da40ee4daf9b5a2d342a08b489b5b15142ab8b729b57118c1dd4d919b2236ac57086b3169d36ae35f86b115d536a63b487b09b4f025404c8a95153a15043204da5805e00cc28d8a509b47014c02a80990e721eca6c8cd911749366e6cb872d0e5e366a6d0c01f004227fc35c8d9f8cee284a6cecd970e561ca46cdcc2700c6366619087f69b2f1fcc3fa831f184d3656167803701e5364e5c0853b16dd36465aa86b915e1363e6c78b510d722bb26c7c69f0d422b826c6c16b02ee0dca613c5b3184d25f63f389bf10e625f44cf86d50ade1eea6c5c33d103f1db440f4d898ed612743d84d8785b6066c0894d858ab219026c1c3d70d1d360629e851698cf1da46334d7f802e00541504d098a4234226bec7d71a7535ee3d9825b0f51246e4ce891a9af30f4c0074d778ece1a3a6b9c017002a330666087c09adb1bcc3384d6b87be003a6abc3bf0d31351e0e482a89a0b286437e8a10994332d44d749dd8472018a3c6c32b1009039607189e914421e341598d6d1442) (ReplayFast.packedGroup 6 0x20e43204ebf822a29e2650cca109a93af64578095013221b454e88270c813aee2db8a9c9d732a7441e86409d6f1c8c04c8097106e1eca6d3c641153922be436805100aa2a7431388af152a369c29b8ab10b96189c29f8a8d0d6a3adc5504cb789ae24ce4998cb7053d3ade7338099012e1c8c3d94eb58a3a3872759c7651d631ac45564eaf8e8e0f14756ccbb10053a8606382bf1c560cac72082aa915f22bc5588a9d0a9a156c53c8a91153212ec28e858f1d422ae42e98e359c6a2a02750ca9d115e2ac42ad8a790a9a2a44313851d10da163c40d8325150a2a0415c80c7015e385c1558e75981624aa457ca9d0c4e21b40288055115e39d42e58a851532174c55c851d1bca1f044d689cf11da3a84552881710361d941928aad0556031c53c8eab8d763aa62ac8a8c9d4338e43518aac9cf30aac62482a89117222c0394e75953222bc2e98ab9153a189c2a58a8d0132025c73a8e3b9c761ec273aca8d1ccf1aec5564e3b8eca3782457ca9d153212ec313851d145a02244f1858f1c762ae43eb8e670f8226bc4d889ad138626cc4e7892d1382252c4e989370aea200c40385010a06094c23b8163013e01cc44489bd115e21f473c8a910b6e2ad473a87e10fca2ab40968c769cf3385c095c12b0231399e71d8ab9153a189c28e8a990b1e39e42db8a911ba629e42ac8a8d05661f5c25d8097012a3a844d989d3100e0c941ba8e669d4324bc49d84d507de140273cc2b3153a189c02880550b1e2ad42e5854f1cf229e416c8a889c77379454e8a99097614743e08ea11c763a9e2ac8ea599062a3271dc51d135a273c49b8e3a9d432a6425d851d135a273c49b8a9d00a201547504ea39ba629e2750c5cb0a9e38ea74fca8d0ab238ea74ec9b31276387274dc33b10353a663918dce9c73026404b8e389d2f2a0474ac2d30f81393e72582aa99071aa435d8aa519062ab26f0c6a9154921a6434881a90d721a4542833b151221b42c7805500a22ad44358a990b92172c3e98627105a20c45588aad0582393c6f089ae9c9f1a8c72786bb154a2a545fd8a8c90d721a454e8627105a20c42d18ab1155a21ac5484dc58fa21bdc3f0486b956a21b42c78a3113ce003c17c858d086e0e3c5548513152a12cc2908dc490d30154029805110d2208c415882f105a2ad45568a890b92173474a873715521bdc2c78a3113ce003c5428a81056a0c1c3f489c510d6239414f829d01463844550839d09d60e943588a8c9d2b2ad4436858f1462015402989e7001e2a147478a81056a1bcc39d8307075a1fa44e2886b11ca0a74439c1b10ced21a64348831153921a64368821155a2ac4439858f1462015402989e7001e2a1454082bb153a209c41a8ab515123a5c2d18a911d2a2aa439b87d11b921abc4e08aa110d219c44d783a70f8214ac5464e9780ee01d40298051024a0bfc10b8e958ede1a8c5524e91817a0aaa747c437183639f617e858c9c230eb4338487390da28c402a805300a2279c3f7800f05e60c8c419882f106a2ab455885c90b1a10dc1c687370d5e19c4550486d9cfa21b455888731c21378643489c11bd1372e25d8e2a9b471edc281486d95022a746d18a891bc2163c7488ab510da26bc43489c10676384404b80950b46185454c83730fa60c043f24ce781be0a7a436cce7152a21b45568e111b96393e04c80930f821abc28e85251d1e2a826d1cce7152a21b45568e111c9e270443489af15020b343e086af0a4a2a846d18a8c9c9f3a4455a858f1bd237847488ab50fa63a52436ce7d10d937d63798e4e90db21b45424da38132024c1d984150a3a154c3e082d914f121b62c78e1119ce2a546f08e9110da2a2404c809710e62ac43d8875f156a2aa43e882c10132025c04987b31b461bcc3f089c110d226bc3e0851d0a4a3a3a439cdf50f8921b619d8ab5012e02541b9830110da026404b87e50fd21f443798aa90ebe1eba436c9bf10e621b474aca990bd22a72436c7d3097621b474a87650ebe2a943268aa89d2b026404b87b09d23339c708807900ea16b42db86069cdf21a44d087ba982b002460a88b49bc3339c708807900ea18342d1860e99cf384473e8e951bc2339c5584de19cfa2a146f08e6f156a2ae470885cf0b1e378c7484e959cfa2a146f08e6f156a2ae470885cf0b1e0acc6718ab11d233a443088a9c9d2339d455686af1d222a82749c747100539d63e78099012e39d2748c7cf012e025451889e71d2221cc4e688071a760c94544837306021f9454089c510d6239414f80a309d60eb40074e918f9e026404b8093137e1f8437987b3155a1aec747cc9915193a3603a8a3101f20352745c9cb1d13333c14e4e87939a273c4ca4e858f0a1ba2741ca8515721f3c5448d3b1d03273443989bf1bd337a43f24e7f954a398c5464e7d8c2a2a7273dc30106d939e63e78097012a0dd41bb83250602201c73bcd3d0fc939d63d987b10de61cf4739c7e11ce334f44014e2f8132024c35a8e2e9cdf384403c80750b5a16dc3054e3186762062708c05500a238c470885ef0bf21712708ce11153939b670687c09cd70cac5424e698132025c41b87b09ccf38345444df78faa37da732c3d91549398e04c80931cc30f642a284129cbf15143e54e5d8362396e05782a09c23184430a8e110f8a2ac272cc32b1a6a34ea725c9d31c9326cc47849719366))) (q (q (ReplayFast.packedGroup 6 0x27144d9892f136213543e083931ba638bc2ac8a78931b26ec4c64efb836e0c0c14e4ef980e6033c446898f11413b7617c858c9d87208c40b4859915e3aec42c4eb390561f12618c7d10dfa1f82518c6f3125b1f3c3f04859915e3b744348859154a21b404c809500a201542c78a910b9a12cc51886410a3a156c2ab8a79151a0f14759892d18613ace4e1893912d61412518c86910b22a942788099012628c403c862710862ab47598a8d1d861a6c5504ec3882a104c1d383ea9d6721645528e7d8d4a2ab242cc859153937961d3800e992f026404b875d192d369e2a88c9890b32164457886910da026404a80930b1e169c2d18ab5152212cc6f28ab90f9e369c5468557082a19041c9884710862a2455687cb1bd20acc4e289b3125e135426d8523014629e408680bd1d862a126d3c86910da21644578de51572169c55a87cf0b462a4425984f1146201e42c783ed0a3e39f439e8da7108e2a246f489bf139e3aca6d3c7cf0132025c04a86410ab629e4618892b125e273c4d989cd138a20143f2832506020dcc6d34ef78e060e7c77ac7e11ab21352762c9b3125d39f634783e3086e39f43784de5905a3b3a42cc8590f8a37944218a9c9bcb22bc6f28aa91d822ad455686f700aa1f44028858f098a17343f0882d108e26fc55c8a89139e1d04759c9cd1d89216642c862715392166760886d00a601543e38ef50e6e216440b805300a2279c02a8ef70b9a155c7598aa10ce219cc1db838b038607b434a4eb38aae3acc5464ef789be15443388a8d1d662a824b4c9b312d1216602a80531d821cdc434807700a201e43c1868f1dee173426f88589def21a42788a3100f2155c1f1838b10b319c442c8aa09deb2aa455a87d10a3a21a4457858f1bce2a742d1855b152229e4773c4b30fc227144d9892f1863389426b48a79366229a434c8af1d7621a46188ab1152a014402a853b0a821732434cab51dce21a45404e8d905e1f22434c58f115e2a144368a950a2a02f42898097012a279c518800f071e0e2c2c684eb05e60be4746886906da2ae454487cf1de70cac76f4ef1908a1f12777c2e30f953bb61a68d3105553bae139834e9dcf21b454a8c311562145405e8a85156a026404a805100aa163c2e68641105a211c55c8a890f9e0cac5408edf9b920ad47714c31952a3b046184ed58a722fea6f2ca9d0b462a42618cde5115e3b746184de78132025c6f14c3198623b7c55c8ab50f9e3b54556886d0132025c04a805100aa163c2e686410a3a1f044d789c313821f846f1c6f30f6530c65428edf15723b54556886d00a201546f18c311dca2a442e68627109214542898a89017a0f641958a8d0a56379a772cedd115d30c65428de31dbe2ae476a8aad00a201545528c3106563b9c5444c319dca02f46184ee9992e2a82618caa51dbe2ae455a87cf115e21b44f38a310b1e145428e87c1135e26c44e189b31382274c3f088050de61cf43a88c309dcb2a945428edf15722ad43e7858f1dd22a241608ee50f9e37a2774ced5155a014402a8ee790923a0c2e64ee5938a26fc4d989cf11e2273469582ae9dc72714770ce490555379e6f387c091ef242447b4c31955230c43744edf915e3aec76f8ed5155a21b404c80951062190440b853f0eca37845464edf80a201542e68ed5155a3a0c76f8aa49d071a743548aa1151a14e47414edf90da1d9443588169dab22bc76a8edd8b462a7276dc32506e53b663ea880490d321b44344ed5915e3aec76a4ed7815e137276ac99f00a201542e68ed38a7e1aec5464ed187be035428d4ecf8ede205a766c2db06d93b064578ebb8b4e2a72732c8291d35267e35d893b9cca2a32457c86d013202540288055115e267c550893b0b8a172c320883d1d822ab43578ab092773aec49d4e7f83720a82664c8251991394e65488029ca31cf4728493b90da0264457809500a201542e48641133e2a642c78e5312762ac2729caa11086394c5568a950d621a6c73f493b90da0264457809500a201542e4864115322ad43e9899f1542024c2c78e2f0d6a1abc34e84e3151a2ab4552841310620efc1ec8ab9152a174c25d8ebd0fc227144d9893b0a02142429480bd1d93043453c4ebd8132025c37986fd0f5a1d745544e5389762ad43e98aa100a60154421882d155a1cec55c87030ba61f844df89cf129227342b888031bee105c7294da79bd22a224cfc8af10da026404a805100aa267c2e486411d7a22bc4cf805100aa17242e58a99156a369c436858f1d922ac47668aa51d071aa47414ecd8a260f7c765c9e71462003a764c099012a1904421884718e62a243e98de9017a2ab43e98a851d860acc3e54ec3937e273c4e689c5136623c419582af100a072439e87470d222a926d3c86d013222bc04a805100aa267c2e486411b4e3af64358ab89b4f21b404c88af012a014402a899f0b9219042e58da7151221244238aad15623ae635d8e8399322a326d3ca951532174c3fe899f156a163c1a38e82933f22bc4368099012a267c75c8aac933f369c3f58ec3156222bc54c858f1d922a3475e8ab9153a16dc4208a911512267c54a8e658132024c3518e650825267e2908e6d0ba612ec4cf89ac9d933b0c763c6bb15613b1673588049b4f22bc4368099012a369a64cc09901263262761c8af10da026404a8ec11539266e4ce899a9d83) (ReplayFast.packedGroup 6 0x1f044d789b1126e270c4d985db1382238c4e9887d0fc53db67c383151522280c18b80631f7e29347cd8f6d1f9f3efc7e54f879f7e29345018f87051a3db47e54fcd810e04740314fcb97b63e127c3cfbf149a280c1b782dd16d63db47c38bda9f930ec439b4fc7935a329c6fb4fbf9ede2dac7df8b471f8b1aec7a54fc3853a3f064d988e49f7f3eec5018a4d1ed93ef62e98b5e9f773dbc5b58f4917b53e7e4d7897f938625fa7afcc4d0f8123b65268a030e7a23b47af828d16d233e47dd4f7d83d61a427afc8ed0e7a2a445018f5f062e0c540318f9b16d23df45a386bb1f0b33e45b54f7d91da1cf47af83171522280c18a80631f362da43c58aff06322db458c830119f22dac15d86af16c60ec440c8b6f0f9e1d043f18b67138a1c6c4d9867511ca3d327afc8ed0e7a2a44501836f06e60b745b58f5f168e1aa435d86b516ca2da45b18f9b0f561ec4399819909523da623e868e9ebf280c526873d11da0dbc16e8b6b10322dbc7b68c3d8e7a2d945ed87510d3a1eac5b3871116c523b67a5873d11da3ef45b7874716ca293450186910d1e07ac6bc8b470d622d8c007838b0ced23b63c5873d16322a4450188ed06020c6418b831515fe2db40318c3d16de1d043e78b670fc627144d988e51ed21aec3578f27053a2d1c5b181b10e363d7a7b4cf6f16d53d9e38d86e908ae19c261ec78916322934548882f106a2dac5ed86bb1e4e2d1c41086910d1e076c1ec8c3d17962d7c3e087d31ad73da44d748ed8e7a2c647de8b6f0e8e1d045b28b671f0a35ac4238b5d16d63d9c15982db158a2bfc29488ec9ecf1cf47de8b6f0e8e2d943a08b671f0a211c5b586bb168e35ac5ae8b19149a0db47b3819b15fe3ce456282bb11db3a5406389ad139e23b47be4f859f7a1e245268a031f3e2dac42586bb0d5e2d1c7c28b629f3f29345488a0305ba0db4348868f03b635e43e5800f07be0f747cf4fbd8f122934501882f1f772dac5ed86bb1eda2d1a7dcc4bb16b93eb6252863e98ef1c5438b8062911330143fa487d85761f3c4028331066601cc44489bd10fa3eb463b4efd9dfa01ca7dbc231042d3ed62f4881a9f670c3c3f24fb184a609441544faf81560c3c14f4fad861e1f947d5c139053d35ae5268a030e7a1d1c6b58b649107013c4ac88829f53174c7d3c4bb0a013e960a6863a8c6b0db4311863503363d0c28a4fa38fa23e8637b87e29f3f021c0c7855e9f3b18cc3d94f9b8f5611843d84f9982de0dd27cbc0c705720ab472085069f2b33c449c4f938a921f227c8cdf71a7a37126b5cd6b0d1d221e2ed8073111a221c4c789bb117621d401d80ef01e202ac0c34f8f83e21a526f1ca911406378a7c6c19906e53e2e3e787e29f1317942894f879e5a2d8242dc85b00113e1638c8f46983f09d40278c1f11bd243e4d5890e9f07076c34a4f81848e09141544f7f81460a7a486c9bd12193cce01e8f329efb1cf47b186909e6715640cd81151e660dc27bcc73d10023de27bdc13f01753de66ab85069eef35e434a4f75877e1a3a7b9c03d0aba044a7b8c0c715893dbe4238b609edb003c7b5c3d30d1d3da64e189c10fc53d9e1b6816b01b53d963b788209ec707241564f61842e0bfa7adca9114060c0418c8317062a0a745b6806303621f3c1d88f5a9ebf0ec433a4f5d894218ea7adc7e30de619d27acc45b0e6d378e1808319062e0c545b680630f9e128c6f187e29eaf1d444014f5584260bfa7a9c22d038d3d461e885169e9f173c4014f4d83620a727a5cb691e9321245b04f47801e0e9c3384f4586020d9c14e81b104013d0e0b580d49e8317e44104f3f894e06646d14f3d82d204f40cf4f3b8326048c0be4f3996d62d7428e8bcb0a522b1401e8d869e6f163c6e24f3586021f8a799c31701753cc640c881b091a05e40434f2f89762d7a796c849094e1ec2795c7150dd1368e39987b2926f26b44e78937136226cc4e98da310053ca61d886709e4f0aec57f4d698de61baa399c7271ad11cc639880610e653c9615d8b18922726ec4894f2380be017439a4f218b0a08f40a08c5700c53c7e1eb86949e3b05dc0bd8c729e370ccc78cc5dd100d3c5e06385270a093c5613082169e1f1f04626829c9e1b17042df80629c1f16ec2de806283f707ec20a4da58c9a1eea636cc6d198f008433b4c4188c212a233dcf0f1056383c278867b0bf2206c6d28c408cf73c544158f071e1a331c00689e114ba1c8c3e387c50fe6373c29d8541029e36cc18d85c50cf6117c0e181f70f65331e7878e0f1056331c7878e0f18813c567878e0f10561d9466487c51032180c28586971a9f00c46a74f0d9e1e20ac7838e0f1e1a3c4e3b68f1186822062786cf0d1e093c3e3008c4e9e1b298434f8a489e170a0c3b687b09e13007401084ea9e0f15143e24e278a7613a2707c82b09e221a43fb830118ea1bcc75b8aa11c4e2aa43238a810f8e1f14159853b0a92383c1ce8a9114f219b4057896d199e0a7a782c0871882180c40d4f0394da021a780c1770a353bfe322864717593bf64dd88869d830e3421d4ebd803a052c6a14e3f8f7638fc2804e2f803a0084276492f9042205c19d885490d72a944978ab91d822a8442c8ab10132025c3578aad0eca21ac3d8492f954a3b0455a885915622a8443488af0b1e1f3c54e85a3152212cc29086af0d6a2ab45468ebd0fc2)) (q (ReplayFast.packedGroup 6 0x370a42bc6450c9e194400481bf10ae26ec45f49b1829e1734030832291c700f408943538632385206cc0d9149a2a4419b8339010e3c7c1a988e3051a319c7b487b091c72da447189b0987b0f8434c49b196d60d4c06c8b1906762dbc5268a91066e0ce4043832513623c9c35d8de307ae2d1a4d8c0d916d60d4c58c8a4d15220cdc19c8087064a2bfc15d8f04934318fc31c819b0ac523c64e189a11b490d4e7998b651e3e036458c833b16de293454883370672021c1928b61093e33e45b58f251e960b6c1ab8353158a30f447889b313a63cc440248f191e226c415587c1018e14745ae85ed0c8130f61468c3c9e97293454880d9066e0ce4043828d1e962a44501869d1e721ccc5b14f4b862e06641bb4f498e261fd27a3c4350dd13d160ca83769e87123423f87b09e731eac24087b29e67238c5ed8b6a9e631f3c5b688050fae38545af4f259e4a2bfa78fc0d91ede2dac7dd833b16de293454883370672021c58c83251e4e2d844208b6d0f9e3c146f1880507ae0f844e98b4716ba26cc2928f429e0b1cf4704869107ae0f840e48b4716ba0aa42928e8998261f026f1c68f0d2a1dc40e48b670552392c76c4da38d5e2d8a6bcc4350b0930fe21a87710dd1273601e8412930710d424748ed87aa144a472c2130ddd21f615c8c4481b303645a3887d051a2da435d8b6b11c70b747b787c690fb03645a388e516ca21f458c8a4d1522280c476898316d61aec35a8b6916c61d9c6338f27139a0b6c5628aff0a621f044d789c311c630fc1808317062a0a74399806303621ecc22e8674987f2a4450183730316064c39987b31b7e12a24e6c87d01b22d1c4728b6513062dac35d8b691522293463388ed06ea064c5b0498399f223b606c8b471ede3f145b548e58d4a1aa45b48b6b0c6b0b741b4c8450f8d036631a80d906ca0d7c140828d15fe0c645b68b19062a2a44501831700c60c041b48da310fa23b44c18b630f8e0ec45b588e505762dbc4e6848b0f062d8438d84a10cea30fc0d88e88939b0ec434a81f303d635e24c1c0d9051a2da41b486af1f09221e4ce898281b318d457f831916da0c545488a03062e018c1b488ed163233e45b582bb11ca2dbc3e7888716c61abc5b48de3094627144df87b31366273c23284671362273406c87c110060d8428e85cf0c7a2d82443c3691b4633e44728b6f0c6a0c545488a03062e018c18c8b6d15fe21f447683b101b20d8416d8ac50f9e2c645b582bb149a2a4478f8f0509160f640438b5d16c2221c29480c7094205e43e089370c7e174c2d28b5e9e0b0ec434a81ed03ea35e633a8461081d03661b48cf906ea2d8431a831916da23945b787cf15fe2c645b582bb062a2a44501831700c60da46d188ed1e66064c25080d91ad70f6429f840a91cb18d457f8b1916d60aec18c8b6d06020da46d1887d149a2a443bc87650ede1dec7988f0516d22d9c79c87d10dee22a66b587c08c6b280c5268da311ca18d46bc8f8e8c6b2a44526887d1b460da41b9863519f22c6447688e505660b6c5628aff1e8a22a231ac77b0c693d165268a910eca1d746338b6f16ce36340b787d5110e37961ec851a91cb2a446d1836919f22dac43e88ed16322934501836f06e20a34140828716d21abc5b18f2715fe18d45b788e51e6606640c98063010e0ec425083d70ee2102c5b3853f0faa0362472c87d1b460da41b8836f050233e45b5828d16d21abc5b1828711ca2a4450187f50fee366c39681490b8923965268a911406379231ac779010e05bc40d43699b4621f458c8a91140618d418c8317062a2bfc0318f6f16d63c9c7a38b6307620da447287970ce123ae0f7840e86d318d418b8a9114060c5403188ed10fa368c180836306322db47b78b1916d60da47938f4716c60ec457f883509422dbc61f890911d63d147ad868d138a102c4d9851d1e8530fe3e789cb137227643f287c11006163c28e85cf0c7523965b48b6b16da0d8c180884b0ede203c5b387d10dee1f8c4e289b311ca26c47a287c10d1a30fa7a3cb6b0d5e3d2a7a1c9b10f8118d67a486349e3f2bfc16d808104ca31ec06ccac51632293406c46359b463dbc5b58b690d5e2d8c43e8a4d1522280c5b08835108222a431a8281050e37967c38f471e863efa454cb6b16d21abc5b18da310fa29345488a031151036606c8886915322a47a38f430f063c7c0f68de49e871c74371871b0ee23f3417f48a984ca3dda31ac83516de21045b687cf1ede2dac58c8f2711da29341b68aff03362b147a18635110f2dac1f6834703c62a3c5008a4b16ba3ce406387c1136226dc49b89b312ba17744e988a9110e0cc44024de59bca19da7e4c9c51a5a1f027dfcf471f9219da7c3c1eb1eed3db609085889e7f00f408a4c89839232226d1ca9114062d947b68f3f062e0c540318cf916d62f6c34e828d0946368c5b14f3f9eda2d9443e8a4d1522280c7c38b6b17b61a741468b6306e63cfc1b782db06e63cf417f82611e8e1b8c7db4f8785ba0dbc1468fca9edb3dbc5b58bdb16ca1a745b1887d0f2e29345018f4693830704104487d9522280c7df887d168e33e45b586bb0d6a2da45b1828d0f561ccc18b837303322d8243ecfbf11da2c645478a011496280c7c3830106322bfc5b68f6d051a0d7c5b48fcf10322dbc3e78cf916d60aec6a88b5d16c23ccc56280c70a52) (q (ReplayFast.packedGroup 6 0x140a81ac4b3113140ce058829ea06305bc1b9502f801a00c2816c6d7088e1b7a815c7110ce540a638e86789e431fdc3f98f210b11409e2428da4a04b193c3288bf2a0471d743475021972a1d1c5cc501f896e12e460e501d8986217a80dcaa314be308a80cc6c1169d405e3299015898239ba809c1b10ce5404676a8c9b1aa212340bc860aa01f0b443e0500d8cee19c411d81c2a01736fc25450098e32402478687f2a0131cbc3fa8239045e19e437586ef075a121c6dc4d759aea26b2803c4d9054240161c98872a0071c643f987f50ce2118c800c14f0b893ffe5b0851f16993ff664688029ff721c44ec4ff98c9a1d4473789d110053fde24583e29feb0eb41c84ff38c8e39ba067c85b113a033a7f8c5551fd53fbe7f385c10b7e301466287f495332a6400689589fdb0e8c00489109fd70b7c3e44fe990be22c27f3c7f30fee0c84602489f913e222a7f2ce6f13a13f8e62b839108ca118c3f94fe1805611bc1e6800912313f7e1d084d49fbb34545f84fdb8976140a16bc2d7059a2b6a7eccfd9058a0b4457c4fd995b60aec56e4fd7973e2e0c2e98b729fab13ac1c585169fa71804301800c9fa311fc24484129f9f268c4d5895f1352263c7938cf31bfd3f3606385069f972c9437e8b209f8b2eac7dfc6b715ed3eee0b7819e9f1f31dc3744f87891212141c84f8580b6015c2e48e2e9ef701ec03f86069eef00cc01785169ee712241f54f6f8fa61f445c44f5b977a1bf45d54f538e7e1b52534ca69176e1bf45d24cc7803e331a7a5c48d0f0a1826040860c8c0b182404186049e7b01fc03d860c9c8339041564f3397362d342988aca9b770ebc2064c63874a1032530ca61173529d60bc80da94e3318c5cb4a6d8d661af45d340438126010a534c6f70e062e8a511ca231562018a532cac9018e2c72530cb730a522b2a52eca590b92139252cc4eb029a139252ac22b0dd529461c683a9148929363818b06949300cc018869889fb13f41564a458dd2282c39d4a418d362bb251ec437085e15f41dc84e494730b2451ac1b9053928be21b8390944f15443e54a0b8dd208c437849e1845a070a4e7cd310695270e4208dba801f287c00749bb940e26ea4d9ca03136526ae4fd89aa935327dc4d449a7944e269a4d2ca0f1349268e51189a2933b28ac4ce498f9436263a4c3c9ff130d25ee4f9897a92c727ac4b14961942e25824afca1312bd25764f7895c92b3282c4ac408793ce021a47fc9e511fd00b600d802c8047277c01149bd803e3d4a021c01b008500fe00d803e8083006c0204039811600e201dc08b007500e601280388077009401d408793c2021a006c00d010d003e534800e9377294400749b3949a003a4d5ca45001d26a6520800e934f29c400749a594b2003a4d1ca6d001d267653a800e931f299400749879492003a4bdca3d001d258e51a800e92c32984007495f94ba003a4aeca39001d256652a800e91ff28bc007407d80fa003a03dc07b001d00ce019800e806300c4007402d805a003a011c023001d01fe03f800e805f00bc007404f91fe013a004c8ff001101ce4ac807290c7256443148bd92b222f2440c98f110121964c7886490c3263c43048959356225242fc9ab10bd25464d5897a928b26ac4a248c39356230a44fc9ab113d21e64d58878929f26f44c3494b937a2542490c9bd1241234e4de88d2918326f446048d193762342463c9bb118d22664d988988143270c05049499386252a442c9cf110924264e78948911f242444748ab921222aa446c95d111924fe4ae894e924b257449f4229933a08a23ddc9a90f75236e4d387ba9133268c3dd4897934a1eea32bc9630cad22564af86569127258432b4453924a114a114c8db0451028644a80a0911f2264050488d912e0282442c893014101ce447807291032234039404f910a013a43fc87f009d2196440804e80132194004486390c60022430c8610011217e42f80089d6b12cc75a497d8fa225f2638c2b918e136c60068db09893009c6244c11805230425f2cbe517353b460068ed09b3b20fc6ce4bd98f7a2f62603c7d1180d215e00b88569a6f193469b4f3185c23dca71cc8251c71362e4198d8a9ae70aec6b94f2785821f02635c03318d5034601380d084ef023c13b4279811e09e20c3c08d030d0616046818484eb023c13a41bd802e06f20dfc017037d033e01380ce83b300a40ec41d78052075a1e5c02b07950f3601583cc874700641d1490b8032242a24bc091092d00e600980388077004c01d40b3802a02ca78fc7cf17f93c163e7880498bf1f4462f4ec1907637e2620c0991881345e0198d169b6700846d94dab804236aa257c099095d0fae01983ea87c700cc1f143e780660f9a1f4c03307d10f9601983e4808700b402144b1813212c2254c099095112b604c84ac8957026425540b7803a02da05cc01d017102ee00e80ba8523025c148428f812e0a3a14ac09705290a5e04b8296833b02540ce41a3812a068a01fc02d007d069604a81a4808300b4020419f812a067a5f1c03317c5035601780d481af00bc06b41dd8062077206dc02f01b50ede01083b68527025c14941a1812a06820efc03103bd078601881e0877700841dd43b980420ee21dec0210779071e00f81c6838b007c0e241c3803e070a6f1c0951e79370e00e8f7a9b4b115c7604c678042) (ReplayFast.packedGroup 6 0x331c5099195143e210c3e287c70aae27fc1cf914f09b20c1c49a89ab199e0b748bd82a0a1f743ec0775195801625ec5079191140646244b180af1afa269c8bf8a070e0646548a7829f073e3f044c389c50aae1f1441687e30f9e28aa8cac00b1afa269c4bd8a0f060e26ac4238cf923271acc4ae5189941e156c3e2800b12f635f44d3919305be27ec18382e112ba27dc507917f105a210c515800f198e0cac8c48a12a327283c2ad801d00360454088819101b546462a68f08a31f249478b517f93e60acc507917f13d646362ad87caa2ff002c8bac2b9135135f65078a07001620e48bf8d7d0f92156c4b189a90fee27cc18c89fb057e0c047178a030016387c2e78c5522ea25642e98a2a9afb283c41c917f0fee0c047178a03140e002c159897b13ee35f42e78e1f13d6462e2ad87c49c3f12cc29180af1c3e38aa750c5231d4146260dc918784e63f0c482834a9afb283c41c917f0fee002c6be8c5512b135f6159800b141e20e48bf87f712f60c047178a03140e331c509918712ba06e414e88e1194e27dc18c89fb22ea28ac2e98d7ca30f12cc00582e105ba27dc4b189fb22ea148c51585d31d4145fe5078839001645fc8708986a30b1f5c72c517f941e16dc5018a071072002c2d38959230a331c50982b30966163c28f839f09aa24ac60588fd0f8a156c308896322fe174c515881b064a31144fb5185941e460e41c87c6a3030454088816b034145fe28e800b1c5626a28bec411214210528bdc1b912b945e613082fea2ef1dbc40c51759046206c761826700b2008402d801f06860bac04387f50ed61dd433b8734a2e70cec417881aa2e3094c611516f9e26021a8b6ccb909a945ae010800b003e25ec6e483070f9e1fa451586f3105619e40078703142545a649889bea2cf20ec6935165890a162a8b1c53b1e1145860b6881aa2bf05bc0d0515d8a6e13a28adc71d0e36018a8acc05f00ba1ce24eec7f50fe619cc0a789dca2af0c6c18e8f0d00c611943f951558b5a1fdc3f9831b063a119403150cd8966148c86651538242162a8a8c0a309d1453e2598523015e24cc26c514d894e104a1f5c38b07d5452e25d8898a293031c56c5147849606b41075145860e0b248a1c1b91f853b8e1958ee31e3d4506185818306a144fe155912906523bf251ed0eb0b4642242c48a3d0b1544ee2db87f30fee08f489d806308c218e43218361227b05bc0ce513b8296436289cc64b1131305e0da8c16a26f0c3438687e2a26b192c737512d805644b2899c53b0a2544b6610912ca263302c49882ab0552193c05f80c3182144be0b880d4a25b11d4895c16717e144a6155824f05590f0625e83c10a09449e052829ea24b00f420851238b1e173c31c5121801a00ba88fc5d7196544763ae8690a237145c2448d16a23314c42938b7ca22f0ed433851158bae200a889c5d316e944462528642a21f0a2c1b9510d896a15d2885c28b0f5d313629780af1d2a313414f51098a4240da756c74d07863ab2883c6af15d544160d581bea20702bc07751018152217a87fc8471fe141a600a801301ca35fc83489e8a1fb03c487dc8ab128143e63278898987340e432a8c38a1ef26fc4848570a1eb1364879ccbf11b543c63238898a1df066c31e4dc78596371a876c4b315c543a68748bf0a1d7168c27445df9122177a874d0551261439e7f28804a1cb16f43fb50e3908e43862ab87c4a1ab15343e448bd837e061445e88c49fcf3f9c2de90d4a1bf17c42f6902ea1bb025404c88690c7d436e3a7880499fb1cb467e50d3a1a6025404c886d0c8543662db84e8a1af0ed425550d59fce222418f8e0ea1a7025404c8640a1a300ac0138504a19f164426a50cd815e1362865c54b0b46419a5fdc53f17f5432638487e2a18f08943f14e1b8b1e386a862c38d08ae0ee2861d08909d943061d98676a17f21e443f50bd8ca6217a85dc3b3216d42e605184eca16f14e427250b583621c12859c5ad09d142c62d69066a117422c0c250af9f820a7a856ccf111dd42ae5f6829ea15312f428050a789661402852c55d0f950e1e1c383cca14715145fd50a188fa12b284fc55120cd427671390890b11426e241843aa11b42342c250998e2219c284bc679212b278437750938e4619ca848cbb90c8e2e9a6abc1c91aad423e844858aa11b05d42c5508b910222ea844c13f016d421e09f84eca10b1c643fc508388a23082840cad7158220fc569507f8aa6419a83ec455095141ee540800d12f541e669e8806a0ef11cc1c48bf2a0eb167c43289529ae735cc4fa507385161eca838c751176141be0518e26a0db14ec2aa8ac681c7005400980e301dd41ae1d98674a0d323a469f80eea0cf0ecc272506583663062831c4b90152135a688c5db1a2111de23b85009977176c65d8cb2a0af3bf482b8bf0a0c3191c585505f961a1d1c584505d96161d04586505b815a03ca82cc7f70fea1cbc613505790f60e5c42d50558c96192442d50538ea22e5a828cb990e822e5a827c8ef13a20aac40380bd19bd41362598b809ac3151c6b0504b870239ba824c7c1135e32d472a84dd203e0e8443d5047897202a472a4397896e0e5c26a489f85563ec444f80d0a08b1d1c59d5043974a1d045d15041967a1d0459f503f8c8e2de281ec39f09b93e4e16f8f92a07715743e25039896e194c44c50378966))))) (q (q (q (ReplayFast.packedGroup 6 0x55c12882251845006e00f8a0f109227ec043800b13e6268c010801d0f821474275801b1406129c2864087801627cc4d182c11351016e1988fb11009016600f8831141d015e10a86ea803f279c6638a13003e015c5158819102e05ec005805b135e01644d389ef140e27fc2f485f312b2021c21c84bb0fa6097c3788e6f0c8e286a4ffc00b134927be00f8819102e05ec300916e80b3002c02c89a493d716b42764059803e015c5158819102e05ec7764057803e015c4fd80590566279c4d68c0b001627cc4d18cc714261a7450b86910392346c4fb49e7803e0164159800b13e6268c010801d2322147466384eb1426280c34e86b50a42285c4c38d511375007e02c82b3001627cc4d1801f2322006c6638a130d6a261c2538a0e803f015c4fd800b13ce28ac39e89ad194e27dc1958f05134e007c76c8a1a803f002c4f989a30042007c3ae89610e2635f24f3c00b0eca25844f989a3198e27ba00dc00b13e6268c010801d0036147427584151406143629589fe80af002c4f989a30042007400f850d1456015c4d984ed1c621d943b6876b12c2021c19f881b13ce05bc2ff8f8513d61fc46bec67913df1a7450949eb86e61e6c3fa40578042007c6cf800b13e6268c8ce850d14560164159805700160b6c146897b067627dc4b188191036279c789876b0b9e3eec04383730c060c0470f8a068a1b27ac02c82b3001627cc4d189e513be0084008801f1afa14347178a03232a269c3e089af135a32d46788d49233e19e450991a313de0b6c4bd8963226e02bc7d782a1233606d42cd9048a347284c00589f30d6e268a8d0ccf10cc21f828cfc021003e367c00589f31346269c15986f311521f044d78cf10fc204ec2cd89ad1a9232d48cd919d8d6e25728cdc2b313ca277c005801105b625ec4b19137015e21ec15081b5203e24c433284d889a7134c15051959a4e14366be89eb0a1935f600587d50f9e263c4d387131bf127ae00589f31346008400e801b0a3a13ac501852b0a5e14844c389eb1376283c253840d0336043428886408a1b163c0058059056646444d789ad19e214345019195142635f44d387e10dfa263c33084b31376002c4f989a30d3a1ad450b898723331d746a84661996a39bc33084d49afb01641599191135a14345018df90b1e0acc0059191135e33c48ca8a13135a1c4c50d8647126212d46be8958a32b0084005801f0cf21bcc39187e1134d464600589f30f82268a8c4ccc714251436005850d2312269a286cca71e12163c00589f3134601641598021003e1f044d78cf10fc21bcc33c8a130dfa263c8c891950a1a200a8cac9091e121cf440086e9082e283c2c7800b0a6e168c5038959097615c28c8cf090016201c286ca0f0a6e168c50385d312b10166005897b00b226cc8ca8a2b232214344d55191801627cc4d18021003a13b42c78f090a3a0b343e089af19e2465c8c889a6a32f1f3c6e45195a32a0d0c8b78021003a002c02c89b309da3c243b588170c22283a8cac9e7141d01662868058a2ff09740f0450d801627cc4d1801b003e331c50986b722fd0166262800b13e6268c4bd8021003627ec166850d06020c1c4d387f50e261c8c4fb8a1b1426016451591950f82147429585210d3a261c4dd841107b2285a8cac7d50656002c4f989a30c8e26bc4d68e6f194e1ad425988051bda261c4dd873d1aa2285a50fc17b22c101663fa87130fee01647898217143e021c1a1881b22c305d417f4a1f80ae016c6278a1f0bfa1712776d16f143f17cc62749e79032206c3b6876b0bea021a286c00b12f627ec4f989a3059a143462689628a1b002c4bd89fb232a28ac4f389f313460b3402b801d00363bb48cb89bb0a861434085915f22c20682286c50d01a6287c40b51979dda27ec00589f31346015c00e801b0f8226b44dc8c0b11fa21c48cb810b017a44242e7881b064a0aac4fb519782fe0d34192881b0c3a457a776c9fb00ae007400d8115022205ac0d080db1a320c9477689f693cf002c4f989a313ce008400e801b0a3a14ac2978521130e27ac4dd8a0f094e045468c85ef081a06445f18816a32b002c4f989a3059a31344f589a9001627cc4d1801d00360cac776851d0f8226b44dc8c0b10e20aac1a680bd02fe042a776c01d00360454088817f017a3bb28c8c021003a13b48c4c5b7141d45fe4f7828d0411287e3b6876b010d27ce50f89f2a2eb1a3c34a876903b928d6324864b1839287e0058a35134e287c41c8a0e943f287c8c487c4a2d715248b1c2e10f9136862f788169afb169c5074a35943e002c51a82b30f9615248ba8962946b331c5098a1f22c6280c010801b001628d42a284110f8a1f2c1ec89611afa02bc4f582e11b4135f60058d7d1b431a844ae4d7d943e458c501800b05c20b744fd8307053e3f044e2916b0b1e164c4ac8a0f0bca16248978d44946b331c5098a1f22c6280c4ff839f146a23a465f8d7d1b4227bc8bf87cb23131504507517f943e458c501800b05c2258c29684dd0b1e164c4ac8a0f0bca16242a0912f0a2945ee12e81dc9afb287c8b18a03001602bc4f585490f960b846d0895c946b331c5098a1f22c6280c0058d7d015e27ac2a487cb05be0b844fd895d060e28d26beca1f00160a7c18389ab19de283a50fc00b140e283c6be89a722fe464450184b312f646244b18523015e) (ReplayFast.packedGroup 6 0x36c08943eb88260fac20a5251859a41ea927c71b07561ba42458390a49b0a343d5524b8dea1b523ffc7ff0bc1492612390daa48f04840a852458a46376a921c93f13ad490629d84e4a47f119c0a78062a03b130480e46978d2e095c3d6523da47616f46ce8cf510bb0c6c3fa412f8af615c40af812f10b948ee3fb87f3063a33d291cc4a70a9618e291bc1db0d2148d619f881aa46720a4918c77b245f0cf440c522d950a00344d4522b9daa326c914c17901a9489e41f9225851a1eca911c8051a42472c1248bf0a44310b4377521f894e212432151eb809e262c38751658cc60a728add1650b11258e53c800d12c5455e15a82a8a2ab2bf43528b0c87ff209c1ff4e399c72373289dc271184544860dd91eaa15310dc765496b92d603b21bdc37b2151002e0059154a1bf002c8ab50598016437a817c00b224133f60058cfca013002c8ad4889801622227f7c00b1fdd277600589dc9f1f002c89d4f2180163c827bbc00b20b1365e0058d969e7b002c8174f0d8016402203ec00b00f9388e0058f3c9c1f002c7c7407b801601ea017c00b005d01fe005807e8063002c0184dc180163dda019c00b006529260058a489b6b002c786473380161cca6cec00b1c1d31de0058c769b37002c6e04d43801636d267ac00b1a8533160058cf49907002c6cd49c38016270a637c00b198930de0058d9c984f002c6134c05801631ba031c00b00c5288e0058c0490db002c61b43ff813202547114053898a0154029805114460ffc03c807500ee2a6425d85cf0a3a13c42b18a79015e387404c8093127232d426c8393081d0ffe03c807500ee2a6425d84f10c0e21b42e7851d077e140449c8d4919061abc5468aa10a9615641ff8a9114f219dc3fb80af03620c041515209829e050c17f4f7b801600c40198f7b12be482434a8961243e154434e89a2a43f002c7bd803100661a544b0895f0d3e261a90dc4ed242b052c05b521188ca0ee2904c00b1ef648549048033005a3b2c27284650772487c6a18c052436484290fc00b2412485427284651ef60ee42748033005a052c908c7f70826002c904807f0f46003c256883924213dee0059215241201fc765872319fa1cb490f89a3213e12ac91084e91ef6051431d89a4a443487c4d1854d13493dee005807f24121c64396843b1d9633f490a807b1eee13a409f814b0b161fdc7bd88270c1d487e90487232407480c007521d8fae174c401521b847a1cd47919219875e485e27284ed0aa602da904d209242b16dc4d252138aa60432905c00b241548263f9920910722692904d209001e484690189a2a41f115c21c5203801600c401986a3240548361358202a41714ec7bb5209a40a2692903c32b135148162db883d0fe547ee00591faa4071a544b05201818e24da8ffc14506e5067e0a4819ea25711b489551fd8ede1a628fdc73d0e8e29244b04fe780163f9a8fcc8270fe5305e18387e887330e841cc8c16a3ef002c01880330d3a25848fac75d0d2547ce253840ea3e3141423a8502922b24545f883cd018a14128dbc503236e03b27f3c8411fcd47be06380eca3db1dcc02b51eb861a3c3a8f4c5d31bed479e3cc863ea3cb0f9428d51e38bb632ca8f0c69b001d477e25d85d30a05477624f87a8a3b7153441687c8a3b30cbc61151d78fae174c40351d5904a206a8e9c83b0f8d47462598504a39f161424686e8a39b1dd42fe8820a39705640ad8806a39302bc8d751c78a421f028e2c7e3238733c448151c18fa21f928dfc58f125909161278244a37b069c14e4245848a0d2a8ddc4b91cdd306604d8c18a3730e5460c51b782fe377a8dac7d111e146ce2918e2aa363164c3e987e4a35f12d42c984d69c0b38140ec421f86060a7410f834a911f02a444751ad918606fa8d5c90319e237228d4c52b0f81469e0d788cb03b1469610a86f0a347099c1a2519f860e0cac15a89d313b246767e08e4910e20a7415481e5233541e63e785930ba641e48cb519b860e0d2a6f9c2b51be541960db9064a0670c148194d298f8234a41a643c38bb60f0c28051958e823b628c8c8071a42177a8c7c307189946263ec88e98c9a236a1f8c4b30a4602bc8a7829f11c223a447e8d3f07e124ce05785231266376a81ec52d207938a625a85231bb6174c714516f81de21be43782aca19321143e65077a1561f8a824c1dd0d213e163a98efc9e130ccc1558165100d3bb604e81189d5b0c348644e2f8666030c1554d9f8f8238b42824d7d91b61eec65f8ccf09b219a415048fb90ca23ea670c0bf20ed331e2cd87e09457066c16d81149437338414f4a1786fa1082509d18f11e9283e1ab863c940f302c1564a03878a3c5a4ffc931135927ee29e80d493ef096c14849f3864a173c41049ef8e9a176c40549e78a42385a099c34f02660d2a225c827102d1126224844b1c4127964ef834d026a04c470b49df827604dc70b450d8a8e1452043c1b5054101662ed8eac8043076c00fc28104d1007619d88351f6900462a185148017002c008800f13e6268c35791888023002c00f8011134e20f4507401b83760a72008c01f004200740058a0f002226cc784862709d9004600d89b910e226b46058ca7135e3524678801f141e21244fd808700b228ac3e7800b13ca277c008897b13ee0c1c8cb8f1f06560aac154829d069a04d42cd88051a42)) (q (ReplayFast.packedGroup 6 0x14c55a8e69896a164c2978e259c4a39526e6c52f00a62ad4516808900ee01d44f180790b9e17bc2f28ab91b9a2a6270cc52f10d22a540298ab5145a026404a808900ee01d44f1807921a618fc86e853f0b9e179455c8a8d15321f3c6e6c593096a1f0472a89af135a02b465a8cf11292329c26a91b10fc244342b88803100e0e6c673c22702be11cc8b848bd86120d2a0adca95012a21a404c85cf1da618ea029c099012a37340298839107a21044138ab1155a339c5448ab90b9e18ec0ad8a950a8614dc53c8a911c322a847348719117939a673487f89c33014c41e88391562209c04a8dcd0132339c2e7863b02b63862734c30124d5056e02988391562209c41e8ce715722ab403b807500f2174c54c815b1c871abc5504e33935a302c5428705865631121cec4370b09014e869926d073a2ac40298dd314f2156454686bb155a1c8c3824053873a2ac48698053154238cc70cca950a7e3862029c39d1562014c55c926d013202546e6863f0b9e434c28e87230e322ab45548e39998637da719c39d15622a848698e391c662a442a58e189c7314744d687c09c6712cc1ce8ab1013202546e6863f0b9e434c28e88fd0d6a3a7a1ffc03b01e5014e1ce8ab100a638e45504053873a2ac486980530a963a92029d26d0e462ab41ce8ab121ba37341ff8099012a18fc8698ea71522014c540439d813202546e6863f0b9e434c28e85410a9a155c2ad8a8d14f20e743fb8e33154a390c34f8aa09c873adc73e4e33860239a45568a8d1c661ac45504e33952201e403b807520f62a543e382b31c6619dc1c9914e9c672a4403c807700ea41ec0578a95096606c414d8e3311c10e76869854d1522150454a855b14f2155c546926d013202546e6863f0b9e390c550839d0e263ac21cecaa1073e1bcc554839d0c8e19b44b288fd1d69390e546807700f23adc38c8aad0f061a94552868f0d220f8c3e3838b0cee07b4721526d9b9a1fca935cc4d1501056e04a8dcd0132339c2e7863b02b62a442a785852152161402880791b4a267e05b84ec82b7339c4208a8915722ab40ad88bd95522a143a082c10656267c6548ed882b702546e680990b9e18ec28e8a89157242141808a8505820cac4cf89af135a26e46a48c0b10e20d2c1a6827104e6056c16083010cb201dc03a80791a3641ec8de8c4d1e1e40cc45e4e6b916a0612673c84115122ae47358ce69d73026404a926b0c75267e3e0899f0a3a3ae453c4dcd8b4e22ba673cab91b9a2a845568ce7133e29e2935c5e50a0e2a524cfc99f152a3aac283499f8a86267a673c8411512026404a807700ea01e46738a9510d23b4c31d85e515321f5c40389d31a5a3ae67268eb91521339e4208a8905b201dc03a80790a0e14a4313926b135e26b44dc8d49194e23f44388df7100e2aa43db90850a060c041a68ce720f549ae7268a910d76152c546526998163112626c2d31899499e110834aa4cb209c3fb526380ee01d403c8593153a17a454c4ef58dee3bd292fc7c3040d49768e1834ca4b707841014e698eca39a292bc54121a5437654a85ef21b9495673788ef18893b2649c8e2a9a8f12ec7f291d69933028c06d810c90d7351c3484507a4b2141c290852515222a3464c886b24ad39ee04a809300ee01d403c810d014641ec18390768a0f3afc54685070e0b1ad455045079d7e49645528507017a39ec3e089ad194e23f43828ab50f9e3b2493088030e7a495465784f100f20f8c347525595223dd62598ee59eea1402764c705156a1f3c28380bd1cf61f044d68ca7135e33c465a8a2d0132025c04489e30b1e1f843f286f3044e3b24403880302c61cf412987ad155a1d34772870717e22a444ef8c209d931c1455a87cf0a0e02f473d87c1135a26bc678858f0fc21bcc45788fd09fe2a742d18a9118a6497275dcddb20f51c1628380bd1cf61f044d68ca700ee01d403c87050e321c8c5548aad1bee174c9308ebb15311c1628380bd1cf61f044d78d49196a01dc03a80790ce219cc1c981b120f63b245488705216622bc2744ec9812a024c25984d9014602bc7644e7b812a024c92d450789e2025404980750a0e2a4492a8e7b0a0e2a44259925900ee01d403c89af126e32d467885d324c22a6454e858f10d6169c26a8ab507261f3c6b687e09cf7141c548925909e2025404980751cf6495692a91c69cf71cf42598aa5135a23f47ba85048a0f3b9492c8aa509e2498473d85030a0e1edc93189ad126e329c605880724be3de40e484fd1509498e278925f0f8139ee75f8a8d24b22a9404c8097012a24e4651892519e2274c4db86b50d762a845568c9715521f5440188070e7a0c943d686f30e462a1455a8f270f821f8c54482b31cf53afe92c8ebf10d6498455084f10132024c20983bf24be1f044d789ad1a92329c47e85010a0e1edc05e880724c629e47e68a84a4c70254049807700ea01e40868113014641ec1508a8503720cac53e82db1511498604c80950b9e18ec54e525f812a024c03a92558566374c92a4ebf813202540498c990826105454883bf072612cc92e8939124a32d44db84d90f82028c1598dd31d7d49762598099012a024c28085050b9e02f454e863b0b1e135465a89af0f82496e15981131d454966278867d0132024c03c86a907d62a3292bc5210a4a2a4454684e5074a3b2a92aca7924a7) (q (ReplayFast.packedGroup 6 0x376c54a88690a86434c75c884d1532164c51887ac80a3025402a855b00a62ad4262815b1572216404c863b0b9e1f3c03b807500f241ec02882e1150a29f470ed19f1a75014604a809300a237a605d81149013056c55c832f00a62ad43e780550132025403b807500f21cf470e8ab110b2156c31d85cf1012274c4e88e4919e237a454a907b1be62a126f4c09510b2026402a855b0c76056c55c8053156a1f3c03b807500f217946f44e1d8e7a056c55c832f00a62ad43e7805500ee01d403c8f0513a627446518d2d19e232646428aa51bb62a5443485431d7237a654c85931bd1376e02a84b30a4249646ea8ea8990b321454a85211cd9321602a80990126150c70691a9190a2a3264cc15b1572015403b807500f217742ec8a9510d22a642a18eb882b701540298ab5013202540ad8831105a2ab45588c990b1e498c755863a9ba70b041574dd19c1a0d3a694c26d227532660ad80551ba234a44168ab1106a2a246e98a85096613c404a809300ea0b0464c8e549ba701540ad882d156220c47558aac9ba32a542a18ce69a53056c4168ab10a3a1484673c099012a2a5443485ef0c75056e02a90d30ab615645588a8d02b6399a3ffc5710fc2105c73e415b80aa434c2ad8ab10ab22a3404c80971c75015653c815b0a46339c02a8e97156101563ff8ab900aa056c2598a790a46014c55a8099012a216431f85cf24c638d2673c055135e34a42e78099012a18fc2c7815b196a29e42918ce69a5326b447e815b096629e42918e1c8fff01540298ab50132025c04a87cf0ffe2ab4694863f0b9e3744401873d0f6137460ad8099012a0154694863f0b9e12cc53c85231d3a274a694c053156a1f3c0ad805514f2148c04b80950b1e21645588d2913a627446968cf11c9a1f046e887e49a53056c42c858f14f2148c03b807500f234a44d78cb51d7534a6262805521a6056c278856315621ffc5568053156a1f3c53c8523012e025472687c115120acc1ba8f2d064a1cf440247ff950229e40ad85230966014c55a87ff15623a5c4d688fd1bea1f3c6888ca7135e33c465a8055145a026404a808913c6376c756858f0b3a166c610863f17e2173c3a788028fff014c55a815b00aa434c53c8099012a21642ab863f151a173c3ff8a890966148c04b809500ee01d403c907b150a031c71582b912820fc447b83011db631123ffc7ff14f101560ad8a7900a62ad402a8ab1105a211c55c8a890fff2a1454085e1857e02bc1838a1b0e09015653c8dd30f7a1ffc0298ab500aa166c2c9859d0b1e056c2598a790a4613c42628a2d0132025404489e30f8226b44db8ca7181623f469f8a85018e38ac8f885cf0c76158c1f685e11a520c2489f887a9a53031c8f88053156a28b40448a89109220d45568ab91bea256c445888110f222ec0c380f10d7a00ea4adc74f06623c122f0c7c1135a23f406391f10a0a38ac6058053156a02244f188a90bc22a244248aad22523114384912c8bc31f044dc8871135a329c04489e31c7a08840278c2112b639442f08181065234a2728ca2d01120cac911834c9c7b28b4044834b064e0cac194886712b61782712c3090e1222a270cc0af053537d606285dd0a0511de23c84769a2323f46538d10912328b4044832d065e2fc23ffc053156a01542c9815b096629e429187cf157220d44168a8915620b6472689ad181623f45428a2d01121ffa02aca7900a62ad402a87cf157220d44168a891d4a2ac23ffc0c71c5644a462291f102ce22443ff405582b612cc53c852300aa2ab4421884915622a2416c8e24922b1d64782405594f237d402a8ab9106a20b45448e4d156101566fa8055151a056c2598a790a4602640498e97156221642ab9261082a104c1c983bf1c79015603a807700f2245454c815b096629e42918053156a13141f686bb1dee2ac455088591ada3b9c02a86f30dee2aa433883b7086e16147288f4e9beb056c53c8523135e32d4673cddb1501245653c8053156a245455c8835105a2a2455882d91cd124562b488af00a62ad40ad8a790a4613c42628099012a01d403c87fd0c1e18ec673884710922ac42b18aad07da3a5c2e987d30966148c516808913c626bc4d68cb519e2252465388fd235e13548d887e10ae2200c056837b0886089c3a6874f0e8e308448a4ce780a62ad453c815b0a463864544415b94f2014c55a8099012a024c03b807500f2015454a886902b62ac42a092570c7620b442388430b9e179455c8a89155a2a643e78593096a339c5508e190a5a2a347318aa50f0a10543a383a7100610e44e88cf11b8a37d43f04e7d8de61ba270cce19150135b64e989d11d8a33c426a87e1072635b270cc593015e465c6e6cd59235d339e0298ab524ae20b455c87cf10862ab434d8aa51cc62a342968ef682b729e40298ab500ee01d403c8ea31c32056c3e78ab9106a2a248c7907a82b729e4751852f10d22a540298ab5145a026404a808900ee01d44f1807902b614fc31d85cf0bde179455c8a990b2612d43e08e55135e26b40568cb519e2252465384d523621f8488685711006201c2218ce682b729e47518e191d4e21245568a8d152a373473e8eb1157214bc3e089ad194e01d403b8079153221a42c2815b1bee42a45544ea794f2014c7538ab49d6338640298ab5106a3a9e5448ea595023a7e1838c4c9cfb) (ReplayFast.packedGroup 6 0xb843e54a518656455a4f1c4fd1c5526864228fea91f720bc7f8431391f60c4a4b5c34d06a2091c13b48af8ebe20cc71848699d120ab204cc3190ff502563b28690812739dc40240898aaa1f2a03cc221044e0d4203bce491a3501d60e3820880ab0e3c1f240538e261fca028ca9d013202540298ab500a22a4402a808900ee2a342a5863b0b9e01d4558882d108e210c6d38ab915122ab455087cf150a34ec4e88cf117fe2a0203ac051152201dc546854b00aa025404c863b10d201e403a8ab91d72183c04983d91d062a92049c051152201dc546854b0132024c2094869813201445488077151a152c0498415011220c45568051152201dc54683b31c85025e09a834c80ef022403b8ab9105a278c5584077915e01dc03a8079012e41ec15a8a84812f025c55888af012a015404c80511522153431d85cf00a62ad43e78e0700a62ad403c807700ea0144548907b060e025402a80990a9a18ec3fe89d31f8221a4278860f1efe43aa434c07900ee01d40288a9120f6015454a8f7f1c4d025e0298ab50f9e025c457805500a22a4404c809500ee01d403c89a1152a14dc706863b0b9e200c4e98fc122ba028c83d8507860e0a7a04bc08910d22aa404b8ab1105a210c6ee409780a62ad44348aa90fa21cf445783470112015404c8097012a1ef44b5863b0b9e141c54a8ce71c1a2ae44268751154a29443e0853114f21eb434786f30a2239ea528c053156a1f4470945078112141c55c89e39062399a4b5c053156a21a455487d1115e02240288a910a3a153c53c82d90f8226bc678896b157220c455686f71bd525ae45780511522153c53c82d90a3a14dc4b58a9490d31cf4434808910862ac404c80970d6a3ba24d0c051152222bc28385250a9e29e416c896b9c661f0249dc4bb0ba63752434c8af068e02245568869157220b476348698e7a022402a80511522014c3fe884d0a9a21a2457c0891512211c4248e67156121a62728ecb10b30eb4528415b8f0a1baa044c05500a22a440298ab50132025c04a90d30c7e14742a685cf1562056c2f48ab90f9e02245568859151232644d789ad19e2329c40188070e7a0c943d783730de63cd242cc053156a026404a80550c7e056c2f48ab90f9e014454890d30a9a2ac42a78a790b9e147416c8e468113014c55a8099012a015431f815b0bd22ae43e780511522434c2a68ab10a9e29e42e7851d1d2e26b465380891c0e2a22044c053156a026404a80550c7e056c2f48ab90f9e014454890d30a6e2a542a68ab10b9e153c53c851d1d2e26b46538807064a26dc69f89af19e215a404b808913c632141ba837305660c043f187070e1241d409c813512d5056e0288a9121a614dc54a854d1562153c53c8099012a015431f85cf0a3a01dc03a8079153212ec71b8e9680ab014454885a3115d014602880550132025403b807500f212cc25a8a9510d22a642a185e50c75014649d805514fa156c5588c99135e32d449d815b1572015453e855b1562150c54a8053156a216464b858f0b3a014455689a1150937464038a2d82c6140a4d0c7cf193226b46888ca7135e33c4516808913c63c6c4ad8bf118423ab4540405180a62ad40288a891276015453e855b156215640ad8ab9193226b465385430f9e131404c8097012a21244d085cf100e0c941b983751bce0c0415988a8993301dc03a80790f822a1415d907a992f056c55c805514fa156c5588543152a24ec0288a8900a62ad404a809300ea385c0518c99155a212464b87cf0132025c04a89af135a33c4653892d0fca1bcc18087af06e61cf41928f04993301542ad8eab1561325e3e082b301b6042a642c7cf012e02544d789ad19e2329c3f28dd7100d29f649d80511512056c55c805500a62ad404c8095012601dc03a807921a6211c4248ab1155a141c434863b1d72173c54c8593190a135c051811505b61af453e4c858f9e24ac7628ca7138a200c3c5892c92770144544815b12762ae242cc0511512014c55a815b15721f3c2cd88590fc227144df8ec51212321449dc51d21a6211c4248ab1155a141c295893b152932160298ab50b36056c55c87cf00aa026404a807700ea01e46428a9510d2150c31d85cf0bca2a6425a857108861352642c0511512056c55c805500a62ad42598a31151a156475f90d3108e2ac242cc053156a01445448099012e1bcc3838aad10921eca028c053156a056c55c87cf00aa216428e85430ab22a5454684b3190a26bc6788891196a28c40284891861620262ce87e480a332144dc887100aa21642a18a950a3a12cc0ad8ab900a62ad40288ab10f9e26b46888ca710120374516808913c6326464b886518423bf445d8891030a3c141248dd0990b015442c8559151a01445588c851bc1325e18487cf145a02244d789ad19e2329c68887e31dfa1c343808709065a2a845548aad1e0a325c3ac8aa49933015442c8543152a14740ad8ab900a22ac44048053156a1f3c06e808913c622d443d81851c1a0c248e388a91372088443883509463166c1cd84d490b3056c55c80511562014c55a87cf0132025428388690c76173c7038053156a056c55c87cf00a22ac4283886900ea01dc03c8eb91532164c740480982b62ae41978053156a0d1c3e780550132025c03b807500f220240288ab11932201c4e989d1194634b46788c85154a)))) (q (q (ReplayFast.packedGroup 6 0x3ac2984c26303b94c1e633840ea607180c98153059daa326c30186011d614c0e300877ea6032ba435e8b98993b32743fb832119f923b629c88eca5ff13ac52c80b6a5fb186c30a84e4a5f717cc225529b8ef24a6a97cc0af20ed4bde297852b15854bd6183834ca5e7399c34a52f187be1a62977c2590f5d4bb6006899ca0b7060c82d52eb8ee61dc475852e98ece1da475852e78f621ea411b828ea5cb230c43f52e38eca20cc40e52e187be00ca96fc00d13754b7635e8aeca5b7081c102823305254b6603183b509c94b5e02f8145095618ea96ac23305214b4e23e83e2a5a3153c93c84e8a59f1de43bd8eb0a59b0f5428c52578bd6495a463c76305061eb2125c1a70496086c46352cb85b6066c08752c9896638fa963c46710764b1c1b9836f02920b7c031823105fe378c0b485a702494b1e233823700c6482412a82910e26085a962c2dd06de0dc4143814900c53e163aa8f84a58714bc74a52c18b2615e295fce272482052c2328062a44716242c28121085e018a841c307048a0d2c14e821f03ca231e0ec88c7037d30663e7832b0d0e193c60c4221860e1f3c48289c513a6466c1a68f1f1b9208849118135210539e672488990c9e39e26a5cd4b05394af64228f06a4cb16dc93252bb904e346295cd2b915820b0455f52b985b20b1c58a513d8c8644f431c52b78aa23aca60cc307056a20144e989d113b23f047248cf110e20aa41558dc917fa087c14f91bd0272114460c52b590763fba959c5b918ed3fde3488ff70d294ac62db91f8a55f1dec40c52ad862e0c5403152ab863a4aa618d8062a54f1fdc3f9831d19f94a9620d8c22a5474a846cd831b1b694a86412923aa47b20f491e4991900a34844c85267844e499a94fc2bd0396346a94ed29d15d61aac5d0529d8d3a1adc576523f97521adc57a405180a248fa91ec051247948ee028923a9fcf01447f3400b80a2002a86fc05121bd4166028905899fb014467e500980a24022444c05111113fbe0288fee93bb01444ee4f8f80a23e3a790c0511e413dde0288f769b2f01446cb4f0d80a23c32707c0511c1d0036028800c9fa701447e94db580a236d2399c0510e6536760288d9c98ef014463b4ebd80a23af26cdc0511b35350e0288d4299eb014467a4cc580a23312641c0511905270e02889c298df01446374c3780a230da613c051184d31ae0288c6a980b0144602403f80a200fa020c05100812f8e0288be280c701440314a2380a2288a436c05110d927fe25989ff238d4a6e1eb8692a5332e3c8eb8bc8a52f1c4c376529580a216bc2d58062a52708e40e352918596449a781c0511e054a3e02885fd0bfe3c0a946c0511b6a1cda945cbc306562cfa944cb1f039e2e52943c0510bde346440b834317c6144a942c8431e0d4a0e8eb852919854a060288a230dd549fe289851b0a8e03528f3c79723cd49f6028800d12b949ee34a868f04ca077293cc0510b6a16e403152778b56162a93ac32b101549ce9388bc90fa62e42938c7cf0fae2e3a937cbc10f9e2f0a936c227184149ae02887231e522772931c0510766419c338867714b2119c11d8062a1930b74864526189060e3c21c52598866085a92bc051085e018c2d4811f0b11493e3bd8820a49718f43d1863aa36f05140ce51a98dee2c2a8b8c17b22e1463e2c9892ca2e305cc2c4513b8ea22c2a895c28d1e59447e1638af8a22f212492650dd8c8e27fa463c8c7117d09c61848271069543660cd86408ac300f42b04eed8af215c40b08eeca1a71dac40b50a9867e0cf483d507d85160dda817c0510f561ea414584a51b3a31bc3fd501b9d8a38820fec05103fa00fa80bce6f209d3fe623d907c9ce71f3c7394ff18f9e24b469e8d3a9fc31a6c5864f4f84560a3a79ec0510c42066463b87ae9e6b1a6c5844efb8a8a015277ac5410a253ba673789d1101939c63e88e7118613b9e2448c989dc7329c4848807100615c4129847313213b4e02884a70aae432431c82df05ba00fc20a8413071636aa765c55708153b1e22c843a9d7f45a43f04ebb856a0b2456e4eb980ba173273dc051103639ec40b4eb78d3e1a6c5aa4eb5961a2c243528afc9d6301448174eab96c2164c5c14ea984d60802753c47b08aa12b2752cc670b1a16140a184630b993a8e06985149d3b180474bc775102d3a263bb88189d0712cc06380af0a460ae462288ef11ea32d469f892509ae163c8db4a1b94363112740c051001a269a73ec411082611741dd4e7b82ee2f8a736c03d041139a601e82069ccf09943bfc0511e791c1615f87048efb014409f80628b8f1df4042877e8b87170c02f85c69cc71f4477a4399802e0e62728c7d51ff11096212924e9c8f0ad47714e1f8572387a721ca15203538f6323924a9c770b2477d4e378e4a445a71ac3831fc138ce3ec90169c271d4476c4e0d8ed248da703c091225537ae3eb911e9bcf14dc86c4055890601526f0c39308153776028800d12c1376e77b8b169b4f014400689aa9b07360c6734d4f80a21de46358c990d29339e028800d149132660288d4e992f42e41504c85915624d255cc1e1040d2ad61d984ec95630c1c556c2b505392aa605282a0954b36942c24aa18176043254ec2f121092a562a38414952302bc15c829e951b0e3c2c24a89860e0cac6388d3a950b0c1c7454a818aaa02da53ec55514f3) (ReplayFast.packedGroup 6 0x52b601994ab805e1462a54c38d11c9529e9c3858ca94b08bc37754a3a55a0bfaa50c3ad1349365e41d8d96a93f085c904549d84261bb2a4dc26104ba1a62a4cc5fd0bfe4abc006549786363142a4acdc5172d524e5a8852b16c952466e48b04a28b45144e2548f84264a52a46c803178d522e62d87f8a91317dc2fd800ca7a714ec9e95487891a1e0aa42c5e70bd60032a41cb6916f62c9c70f8ad2a9030a141b94bdd85e62f72a3fd47d169214b4563547d8a3e148c561547b969e2d8c2968acca8f3200c3a8945aa8ef191c5dd547596d612cc5be547388a21f8aa38cb191bf62b12a37c373050a0032a36c32b15f14aa63fc83a92551518ea318b52a8270c54a09546b900e516c6fb9438a8270844a09546996520cac5a05467967234ec59054658a562d32a31cb67175a2de49bb946189663752162c2c1058a2b7aa2fcd3b165551762928b32a8830774a20545b967a34ec59251cfa11a473ca00800ca8b320ac7895457964a2de470f8ad0a8ab3704711545390662062a28c2f102b701f40ad544f95da1d44577544da7be200aa25c5e927c951262c2858908ae04840315447964a0cac59e544586361fe2a21c2fd0ddd5106244848d0d3150fe5e186a715ed464e8c9800ea87b01f403f807b273950ee7568c22a17b42f44455439a5162c9aa1bcb3b06562c8aa1acb51165e37b458b54338fa22cec5d78fa1860e3e82a18d34d174950be195942d96721bf459e542b8d422b8aa14c1230bd6161aa13cb510a4a2dda9a7c5e9269d509603f94238dd250043c25407a80e2ca2304c0850c11508607a836ca83f01f403f807b23c1507616e87c89d0b50048e78e84a8373ffc5b94fb5905a3ed2503ca0712554fa69f491190a522d22a0cc13506a1394e2e78e52a35346a4586504da09a2dbaa0bc0b509d1505605a92d0a39f10d48e7541384fa08faa08cb13059a2d12822d045167d503e21a85e70b0950365bb8e2b159d4d165aa8ad3164e4d1478b540b96c22dcc5828d07159550269db8b7d16d6148c56a53b7a76e2d742948ac4a80f2c5c3548b22a80b2c5c6ea8b22a807031c56551ff829647fa0ded2e50379500637482610ddd4ffe15d82d3157d47868f08ddca7fb2c8458382bb053d4fee6ee869d12bd4fe65bf8b6d1622341c56b53f7a426044416d81a0a7eb02043c253f396421a6c59353f18d362cfa9f7c28106dd4cce5e89332a7db121c6d253eb8326487a9f4cac70a4a2b0a9f3d0c50772118c2c253e58bfa4f8e2ff93a6a7c3378c1b953dfa7be1d1c3a08baca7bf2ebc3a88bb6a7bb179c24753d3a2664f4c28b53db8dee2cfa9ecc9af19e224b45ce53d7868217f400653d596420aec58353d38bee3ac29d8c17b276140fe81f8b74a7a344bc28c53cf8bf24f1c5f18816a79b2dfc5888b2b10fa2b5a4d5c7d112f637244d553cb81aa14529e4c7d1018e3b7a9e3c5f90a254f169b282130dd61bbc21a878485f70bec2c653c3964a1bdc5934c839076320a9e0c5a900c54efe0bd85f7193200341338698a77b2db42598b7ea7732d9c9dc8b6ea7772c346e28b0aa773384c5b253b78a5e148456353b59052320a86cc83521b14bbe13392eea7671a649a053b1810605cc6d2858ca6f70a2c9bd536995da4da45d043578c820d5c3e453af85ee1baa9d5c5fd27554eb65938af1167e467c5865349a6922f0a9d5c00d275317a44d253a7801a26929d2d1bd21054e4e9ac84b327254e8e28d85130a9244ba9d0c2bb163d4e7e258848ea73b1e0c673539b8a4a14845a35399a72a2dba507d05d16250d661ac8a0ea72f115c1c683b6a72b2d6c28f8b80a7271bdc5bc539181c627a29c7cb4716ca1a945b4538d965e2cec3528b3ea7172cf47098b3aa71316149c3cda5071a01fa89dd13b16114e165dd8b2b16222dfc5d98ad70ea221f4725880ca7072cb415d8b12a7031bf4454537f87160f8a9becbbb0ea22eca5eec1c5047d2f465e88b29056a2d025e8cbd117b94dee41f87aea6f329a43f1537796a614ac5b3537596720c1c5835373860e22a29b8cb5917664dbe3528bc0a6db2d643548bb2a6d729a45d48bbb0dea2f029b4c6b3175d4d8e99e9362a6cf4084402536584ce097c3755363a6a62f229b0c8490f5d43968728b6ea6bf05ec0b98586a6bb2f5c5cd535b8222044c0a280baa6b32da42598b7aa6af2d9c3268b64a5134a24574535598de1fe29a9c7cf0faa2eea838d07117714d465d1875117414d3e4188638a69b2e843528b4ea6972ea45d986a115e94d265d593478d362ed29a2cbaf078a2d529a1cb5b17861a945da53419dfe2e8c3268ba0a67f1a6c583533d8f9e1f445de533b8ff21fcc18c8852a6732dcc5b093378a462b2a99acbfd166d4cce5879331961a1abc583513188ba0eda812d13112620cc481251e1a3c2257a997c063085e383a996c26306894cae0b880daa6532ecc2c98b86a64f212486c50e58a422e7c2f28b809387210487289c2a64b17c42f692eca223212488849e3927223bc4f15323a2b636942c5532189da1394051851d1ebe0a7a98fc5ad1eee1fcc38c8cfd0282052c98ed15b0b163694276531b8ec21d8c75853199c42135425a8b70a62f048c2c44d85894e361298ac03d0ab20452989c54b24c527ee1f0851b13f6144a988c3df0a1e3702987c76f1aa14c363bc868ea617144c28a83e101a6)) (q (ReplayFast.packedGroup 6 0x81a700c4bf1c0137861df8de0ac83118c338563f905e1f1ab1ec44d12a9286e05782b9143558ee3a891b513a23b62203c84521920a3420387b2934315744d056398ab6458a683c0af0a463b147e08d07200a0a6ab1bc1b1155958d638886710ce64e5c84a5633ac360afc55e562f957a2b644f48a3314ee2b44b178220819f0f142598fc11946226415194610a0a193c32880a902ca033ab18c2e10f8d58be3268898ac5b56f44108173276216242c68eb908b21cdc338562b829205f2b14c2e1214939ee2a085151dea20b473d5627908e3fae2ad8fea9427155c2ad8b4f159a0f145098c44ac4b1ecc3d887170f0d588e25986451cde23bc622869f162d588614682092526071c1bb823b1f39587e146820703c2099413187b10c660dd2b0ec69f1585586e15a82b9158158665a8855d159d537e2a291e502e605dca6f858cac2f2e4cb0ad55f1729556eaad8b62ac2722641105611859602bc857d0af0441583e5978ac1015e40f2b06c645073e57fab05d6092c161732b04c4672c11582e0a7814906ed582622f87b2ac0f1ab4575560596122c1c34f8afcac072dd43598ae4ac032c1c3598adaabff43cc26a55fd972657ee3508ae8abf30adc1678abe939f273c8ab55f78b12161402a93a2abeb2f043a38bc8abe7156c087862f0f914fd604193f4ab5756ac56b55f188ce1ceaaf7cb6f170224cc56c556f806601fcab755eda7be1cfc5de55eb86da2142af4c5a30a9a1392af3c39f16b557965f6829aabc7249446d55e18a3e149c56250eda1da2b92aefcb810ea22de2aeecb530ea22d6aaedd351175557665b3875116dd575e119823906e557562908b689e4316b479055758e5a55d2ae9c2b7161d574606382c30559573e0e0823eab1702c4ac54c2998522912ae6c33d067e3c0aae5d03516f957265988afb1cb62b02ae3c487087557165bc8c4515a1570e59e82c1164957065838645161156fe2458487072201faadec08301021e02addc8b7030956e641a92349e8f1dd47a355b7a782495c2c255b58c9e0e8aad9c1c120513d4e3268f52ab6310d450554f1a9e21f82ad7c16d02ee044a614c42f185156b6143836cab572db45bf92451621544621a95a72a22300aab6c4352ad956a615e8c42ab4f31dca6e55a58eda48baad1c33b103956865b6852116fd567e006895eab3b4a84613872b0636373aacdd3351609566661887d1167237245835597833218faacac2db06e9564e3af8816a39f10dc8e755918bf2205aac7c3432b1b00344d942fb90260bea4cec21318362672ac3d5872af1562e0548398aaf355e43f9558982ae061261acc351c25561e51185b32b0b21b43fb55839082349aac0d089264555fe565957d8a5e2d82abdc8530fe555e62d892ab0fe955de61387eb050e0dbaabac5b10fe555ce2c5843700f955c651187f8aadf12b4206556d941654eaab5c2872ad34ab41b6556785762c424aac04f12aa1682ab2cb2705762c32ab1c2bb055555861958b2aaabf1a6c5cc555d967e0c1c586555b8d362da2aacc69b16f54c762d18b9ea0632ff45894fad82f640c279ec315255a4f047d64ebd850a1d8c79e41418b5a366c02987f319ea3af40a0931caaaf12cc58c5555a55a0cdc1b9555391a2451a7abc7d51ead554695587f8aa9f16b4272554d80fe10eaaa5c2bb1609552616d819b06ed551e21b8a0aaa8b05340315543886e5374a7194c2aa831cf4782553f82421632a9ec7cf138a088427cc32d09f154ee94a9222aa730234047834eaa6f50dc4035535935a329ca335533896639baa98c9ff166554be1958b18aa5b1c341848f8aaa57084c03155298b4a11a204bc9b910e226bc678830b012e1f92a6dd3c1244522f6613922284df09bc45e4809861e20228ecc54b29b513e644891d8879716744ef87e4870b11d427c83850795549e424952583363612a91c83d0ff554860b4813d0339547e253853f0c71547627284ed0aa64222a8dd1470dbd54662d19238a9d725fc6788c3129d6317a6f7cb09167637bc5d052f7a5ee2b142988b46aa2f309c3fc55158bd61622a89c88713a954460a1858caa1f541494a90c2a7434e84582550d95fa0aec58b550baa1249bc3e78bb316562d0c3a39274aa13201c40194390e8e50daa83d3df100951a6a348bc6aa0b4a542c455038fa23b7aa6cd4d9180154067249156a9ff17f486954fd801a53ee17c84310b1953e63b587aea8a308e49e29451210953de6538b951c262e5aa7ac43707221ba42459422a9e735bc40254f1a9d61b52a77c32b166d53b62c48585024210ac03154eb8b1e105c2c254e9a52a485a5fbcbf700fd539e4f094c90385539690485cca9c71d8c02b53c18b4a4f02a70c543264d537e02a851aa3cb003475891e4a9bb10d43b086e8a9030cdca4054db8b461392a6cc43100fd535e218800c9d73018475c5465a8ca2d82a6ac589225e146aa69d10b00c553465538a63143208845dd54cf8a26150c06a54cd97662bd43558bc4a997084401983db2985532611c82fea98f1634a62c123274d52bea578f02a9870034091858ca983144c2a18ed0a97f2d041838b0ea21f16a43148627221e018aa5ec7d5172d52ee3538ae8a97318b41b954b795c6073c58c54b5977a2c2c8cb8b3ca967127c9ee54b18ebe2faaa57c00f0d76261aa28c8e50426160421a945105fd) (q (ReplayFast.packedGroup 6 0xad43e78e03100a52dc638963115895a7e88088512dc22e545828573141a295c54d8b37173e2c7cb4f832b2bda0ad47018acb2c624a22b70d10117393a1674296db0b1544069f18719255644043fc55fb8e962392203c40716e53d2e1bb8339033d1d2685587e4880f2e547a584070e922e4c31a95faa9bb4b143f84f4b880e585a641c4350b15101e3a48f4b1906101ca6e8b6109662e545828b97173a2ba49448b1f236a0adc47782ad018e1ab456589a116995b7e16f855ea9bb18d43a44407a9ba426438884072c6a0e9c4d24407908a0a34203900b0f6550ee39e924c9e972e543a48f4b105e33e4a5d4f4b972a2d843a48c831e964d8c5828a0d14ae2a6c5cc8b9f172e2e7458f86f70c9a12ccb1d8e5111323afc19983310bb627142cd859d28755b7676292449e971d247a5882f06765aacb6096d9a39a4e9a7a5cb95173e5b645cc89a50e8e10dc7a586f3201204842c5858d0b1e173c73956db82424022b6cc74919062e72b6bc2df21493d2e21b8e8f1e961ba2b68d6d1174150fea1f8bb4adab1ac45a856d397422e94b68c6a715d55b0e9ef880aac2b200caadc7cf1739327e2598c9eaa2f556c5b2545180be017439b53e38e3610bca11842528491d263a48b72a203309c10988e5278a1d2e2c082fe8e932e545b096152a2e1cf4a288b052d3e2e7c3a48b9928b220ac5f094ff27c51d2659b8b9d060e2a6c52b8a0d0ae63d1c3a58749266a27144df8fc11c922c7c25982b51be624c414f888b0c9e1944880569f8e7a1d1c3a88b99172e1c44a6e94e30dd25a7c9d3568fa9fe3a0217dc43505f5591e0658504a8a31cf4b2396b72d1e2f0c9ef871928a15a3eb5b96470e7a196439f8747257e5a3ca28d4510dd2569e9cb8670aa2f569c59b42fb85f61bc2a28c7192d6e594433883a7076251449559516ab4f5b0c4e989c52c2a2c142b996d1173e5adc5ce8bfd1e8e569ab68c5732d662012b67c2e30f8d5b36193826d069d08d611a923aad930cac55f56c3966e5b0cb6486a70d4a2ba45cf8e49169a2c7c382962915955b2658296152d6e5b245ce56cb81960ab2b64d6c32c2a2d8418386a70d4a2ba45a696292d913d1e37986f7172e5aac7a396b1274d5b265658d078596341ab61d6c316095b1e1c9900cad875b0cad3d5a717315b16b6093a6ad8758547248b610966283452b8a9b173e2e64b238b9d163e5a2e15a968b2c255b062ff96bf8686206ab5ec1e125b55aee57182c9163252dc68d56b999e2305ab5bc8231eef3ddcabad57525555ad601e82e10aba4d6ab59c32b163d5a860638b2cac2b2e4cb509614ad6302042ff96ad00f55abe1a083431b4d5ab621b94c2ad571ddc10a96a980fa5a9e21b86f0ab1f0d04ac756a59d7257c2b50d6a12d4720dc91d85b10b664aac67a87f4ad432c145ce8b7316c2569c5cf8b93172a12cc3228a0d14ae2a6c59b8b1f2c271f3c19582b52c255a768b48dc8ab4f516441594ff27c65a72a9fc4352a7e569ab4fc43700f55a76415945910360d0c9d35559aab22dd2b4dc5570f955a669f88b38ad2f0824102825703c152eea5d8b98ad2b1a9c56f5693908e33e2b48c6450f721ed45ba8ba5169e147c757568f97561c645de568d991a5182b45cc191a355a2601f83eaaaef0b74abb90c8ad0f2d146e38ad89af7210c2538d7aad0b0a0c3d54f99908a0b741468f430c1a05ec7cc56838f62310662087aaad031a84578567f9ab21f82744c33d1d1159f69228ad8acf72b647158b2cacf30cf4b3bc82b0eda2062b3ac4cd053d59ce0068986ace30b2c55f566f962e1a7c5905647906e591ab36c8372c6159ae2ae8eb2acd311842564689855a1a242825667850e07047365665847219d2b31c887112d59862ac81910c79597e1d88062acbb16a4804446d88f211b43ca565b8ab2129c4e6565990f621fc60e88c301520a7c15182c9037d35762518d5cac2302c426b40cf8a3e033aaf6c3072c214e169a99384a7ef00f49fb4d478fae351a65dc83919751fc63f88ec0a77f0f7c9df52c1896a4b0295fc7892bd93c3602892be9b7b4c7c78649c39082270c6de8c6eac4315748b14ee38fae3b8a27cc7cf09f14fee00693faaaef2124b10546b8ffa51aa9fbc55327ed30660148c18939f0ad44e7556f805a55baa05c05d29b53e3e99c940a997715347c743c9879232ea11ac5a7046954762d6951c9e7b212479e54c180a255da96bc3df29813e863e88fa0a21f169488751e1801a4782750c4b31d414b1e0a692d68fe31fc49634ed3908a3b4a75ec6231d7954462fe9510a72713149c952c18fa64b02817c849205d223e25c888ea0073c3480154618a3e5182adcc5f52b7157b633e95eca6f71cac9bd56578a6e3e229ebc17b27ad4afe11e92bea51b119c9464ecb894e3b2ab19c3472c6539ee2f28e7aacab17a422553e98f7a4fa2992c5ef264949660429258942f110c50b520f871a483a028c23d00a139b616d8e6caca702340478350aca31c64339564f90061a144ff54dd8e225372a98d53116813bee28a8efb0a355036a068b22ac9b116c39a564babfe12cc59955efabde2c4a11ac5b10b66309c67a87f5046a5922afed5fd172959263d98f390951591eaba872313b93dc67b88b5ca9bf205c40d94ff0eda537a7acc6711eb20e42b22d6450d5a1a94578564596aa1a9c57056439cce) (ReplayFast.packedGroup 6 0x19dc11d86708f1b26fc653878d27194f865da8eb717551e369ef878ca78f048ca8a525f97663adc5d451e5a7e62c8a8e6c2b50e913f8603d8efb8102020cb564e1d9b923ad267fc12301ae05f42c4862f0f89101e41c85a71c2a55e4693831d2556118462b863f0c7250a42ad819c846b101c11a85f919fe15149e383d1288533fe20382350bf245cc67f882b29be1f126cbcb3116ce2db4a818afe99ff5c2420382350bf25adcafb8eb91b2e387477d8cff2d62479277dc407046a17e4b5b95f71d72550a67fd1cd05f233fa70ed6b72d56550a6cbc407046a17e4b5b96f92dce01046cb8e1d010a078496d87c32b22121c245972e9c3b17e48f283411e82206c733825b24bd365e04196b12c59142e5848fe1160d08d62038d970bf6142c9f182349b2f101c28585451b2e08d4b6b97148f3f57645b2450b880e08d4285879f1b2e3bec2e79247108a3e4cb0585f7269653f4a4482852d060cdc39e82611c3a0c049f082fe9c3b4d8c5cf8e1d1005582e20382350a163bec92388451f2617dca7e9489066e0a14806900b0f620eac13095551bc6528aa7ec98712ba1ab44b04c239432298c5538c22a8df284452d8a9f18453bee11a960b0f3e101cafb8eb91b2e21147c994431df60ce419b94fc9df7510c42295fd033e035477d851b0b1a0f6c179946eac171e7c20395f71d72365c28596172a8753040e18672a983119c39b5443806600bc28d4d97880e08d46cb8f4b0bf64f8e2a296d71ea13d2e2a297009b2f1e7c2038f4b1b2e5cdc4d24d97880e365c21787152e5e550c0194f4bac2e1e7c11a840728864f8c6cb8f4b066e582a7a5c4070f3e510c9f18d970a1617dc806960b272e0854a118e85241240226cbc407298257da3cfc50b046a101c41d87f11f260ce43cf85451ea11e7e11a850b186e491a285c407046a365c16e8e5f1e9618d43cf96170f96152428580412d2e07044d29489066e52247ac82810756081c956806304ba048417f573d96222cac56b973b8572396a3cfc2350c6a585c203823505ba397c3e5879f0a924f8c02092ad2d2e070403181212c160cdc10a82feac1717ec2fb93a69e97101c11a82dd1cbe365cafb8f4b2e76585c422828d2c155cee20382dd1cbe57dc6cb8cf90f961524020973b066e0d7455c573b880e3ae4afe80d51df6146c2c6803302420e2c2e684670ce157f60418081024601eca61821708b2528a7a5c407046a365c16e8e5f2bee3ae47a595fd008254daafec407046a365c16e8cf91cbe2114afb93e329831734090858d1df610dc0174f4b880e08d416e8d709b2f0b7441d8d970632349c7c98c2729820a1c7a547f190761fc46934e1d9a7a5cd211ace1d080e08d4afe85451b825ce61d3900cae6f10dca44876323495c863d987a904b60a3a880cb950d5a2ba270ecb9f22025a8cb9082352e6e38745b28ae30d5a2d1ab9bcb3b165e1ab456f4e1d846a4404b518e1d080e5cdc2a49363172a2c7c5828b970c9a59d2b9bcbb315ea4c6e3568b589c3b440470e97372e4138768809737080e510c11a934b2636173c3e78b37163e2ba470e8b04a65f06e4542531b880e1524afb85130a2a3ae402a80d326361634090932eae6f20dcac356e98dfa2c2a11ac407046a1514b7c96e90bf63d466e080d51ea15ba6b7494ac846b08d45cf57359f165cce5cb97318dfa2e4ab97d3a30b1908d611a9100ae5b33c48275675860e0cac15a904f19e2352473796750fc908d611a84072df25c82b95d60f167154de0e39696846b20dc11a5479a8f254dab94c0af01e55c9e48883a2ae4b2b145b68aff060e31c2b91c1b104055c5628985152dd20f54b8a56e78a26145402a96e6a8874264388939729c6510c2c6858b291236cab90cb61141a295c54d8b37173a2c7c5658b05065657b2b8fc1c91c055c7639986708f3f1f1cb7c804121321c449cb94e30dd207843cf8206ae37104c208845d09595c66264829eac831dfc96d5247ac8a2ebc57686bf16a144068809247173e59042e7950b13a233c4b8bcb3717322e74b89cb971f422c12b20d247080e4404b8985452c2e1524afb8eb9136257dcb8b8efb0b1a048403184672c815c5e89780d5010205dc7b05715a25e3b1e2c68ec70b115c4e92388510f895c465e0970f8d662bd2b86cb9317325c2e3588b4cae1350c475b8b94ae0f161424785b10961491e9239616ae0b2eb4b81c6a115dd5c0628983d11b815bfe15a82bd15b55bf63fc846925555bee15a82aaadf30b846b856f7838219d2b79c0372d8702bc8b7548bad8650dcb618f57288d33ae57c8b2516462afc7ab8ceb1cb5491e203924729161514b228b94a917101c88092472de617dcb7b8dc1291633f4090858b1b4a4032b7bd247080e3704b799489220216c461392ab0afe084417f87cb064a0acc2b98b99173e29c458f92891c05522ea4587f92deb10ac95556f39b82144cb75c38b2019491e20396eb0a92151405c89a52dde57dc2fd81a32de233f418e9246ade319c43fc83ab25555bbe2d98c2719fa5bb60e08672add71f2c3e28dc105c202e4b7485fb0346035428b838b0ce233f43f687eb248d5ba62898515071e5b9e897858cadcb144c02a8584adc71f6c3e78e772a155b8612d8206864708f4191569f88ca0ef2880d61722022144b4f8b6516622bfc5b48b6d16de2c643a383070656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c5099635108655dcb4c8ceb24b6121c1b08585221e1f1279ed607169d0d864218f3d06c21f1ab1ac2351086589c020961f2c6a1e1c2f384872d0a356c79c92ad2e7f3e3439956858516502e9e0858487cf056c50982352d0a55dc91e88432c4e5a64a0580d71e76496c24f87b10f520a2c9e0873929da109c1f3540bad323f8492d849f28161ea2b4cc5e70bd6496aabbc8432aee58e40205685846a210cb1380412c3e5a14b4c87ab0ce60a2c0e15699894a4ab439387330f4e4f040cc812123fe0542b42c7b10f520a2c392873327824ab40cc81212cdf02e40a8561f90860b74b0f90c8ac0f581c5d055df9086577ab17c7cf100e34f47c556238c4a1f120efc1df04d150bea178fcaa9672d6c5d586b915ed0f9e1f394b2a817502c63b4f6d8bce17ac93e959f0d423772509ca1302b63db411a561d8d722bd29f7cbb317521a7c5ac525ba4fa567c35c967281271f3c0494ceb81063f843c34a1382b608d491e88432c72284c2e785e70bd6496c0208ceb27dd577eba187b0abb33dc472353ef850617ac2f388430f8a18643d887b31cce080c996c23b038d496e6d38e8125be59ccac68ddd25da48b419587cf28fa12cc6ea8c8d100d31469e094ec9427056c92d8283010208d44219639008233ac91e8a1323464cb4b428f9b040608ec9e092230e71284e0ad925b050602040428235108658e40208ceb247a1f143e382b318a20484a908a1318ee4fbc73391e7040608ec9e053ef8f621894ba082690392161420b95df16ca2cc45b395d927dd577eb11960b26c64d04b0e8b772bbe4be2b0ec4b31cde23bc68d82ad2a2b031c5604a13850602040428235108658e402096850f661cf43b18e670c4a4d8c10185850362105cb05934125f2284c5988b6727df2db45b18c0715fd4be65bc8b3316022dd46038b7e9427588c259893111c25cf4ae4832b1425314697c85892782014462852f98506210cb4287b304c2189462a82fea4b708d40ad88432c72010491e92f92906127c9f793c105123ce411d925aa5f3056c11a88430106048c97c816d2c3a1e1c63e95150c7e1ea43d88237278154563129514ac3b08d40ad961d0e2e56dab11d66f1645587611a815b10861f14b0e82892b6d587611a812310861ecc312858894271f3c5098a1514be2a8c59d8b092bda2b3a509ca132c465872a7ecb7f16da2c4450d8ad6a5f3048c421963901ae05f43e286292a2933ae11a815b19d63db6b4c82352d22056a675c2351eda17ac2f3815b247a210cb1c804129060a0c6ad94fd0b52048467583010f8a02e430e815099d7056c11a923d1eda210cb1c80410bd6179ca41973f2e8a1bcc2e788432c723a8491e948305061f143e3861905661ec47338203036233aa750cb6f17022cb45898e1f15b133ae9b1974719d62cc458c832b2e4a34ea675cceb1d422c0497c8ac69d433a845608e1f15f53a86259832b1d4258bc567574796862cac1959384ae8b0a0c42187b32e8718643e2573f8e22538a7b6c15b046a210c7b6973f2d225b3ab9fc49f108658e49f785a927821ccc1448f38a7df18fca9085889edb08d40ad93ef247a3db4b9f5741842253b403e573fad225a6642196cead23210c8c54f6d846a210cb1c804129060a0c6ad94fd0b523db2a7ec2830e66018cb4281c11cce080aa41cda71d024b7cac692ed245a258c2f0907aa7df08d4421808301021f147f093170f0e16a431287330f514d0e13e955482b708d4b4c815aa4bf0b749f74961ace637743c6c6a5001d056e11a815b0b9e25842d3925f046a25842d393c102b616a42be85cf0cb238743c693429c3b084c80486ee92c3056c2e7896129fa4d0ca41936326d638749b8548382b6173c4b0823510721fdc180918b28624e3c75a94830d622d2458b8e1f158553f64b0823502b6173ca2b925fa4be4d0ca8b950b2ab21f3c4e989d1096633c475a88992d222cec5d08bff175d515e41c95868f1b4dc49b1950b0f1a38744e989d9278611448d487df1f82392443894fd0656467c8ab82b5155a069c1a695391afe499c0df813525c9258611a973702b6173cb9f896126c64d0ca2689d119e24dc49c7878d1c3a46a43ef94831f46515a70ed44d13a233c470e573f846a156c53c9246ae6f20e4abad5750fed2586742843712c15c2616e82870382589c0208208adb74f8c338845b00c5555eaab8b1a82b708d40ad9699908e33e4923569788b619c2b16c7cf29e55566aac8b76aa072b3c569869b159950961ce94252db6161a70ed50327191e369b893631c3a541ca1b9439288e1e346e25543886e0e749e0805111c9056e11a840702b64794b16936326d64f84aa19395a86e50e41959394ac5b507c21b839d0b4a0ef45228a2f2b7e0fa2b05cbb516b61a7c5d555f78f9e20144e88cf11d6a2ff4a14d69916754e5634d8b389c3b2744678938d1c3a4dc20adc23528524f042c7815b080e491c0e093e30ce60e4c37995f716de41349ca8bc3177a398c5e455f7a6c6550ca1b94392bee1f843c6c78d0d4a2c5aafbc6a516b156461838b12aa874f7c40289d119e24e349b895039e3e3ad2a7ecb3f162a2cf43c68fa2a853056c9c4896127c653b24b0c987001e1a944b0415b846a50a42d493c1201223941098435086e056aa14d4290469537e8e5834ca8530e74a07858924460bf438e815aa7c7) (ReplayFast.packedGroup 6 0x76c2c28695071e01f279ac15b0f8a157cb18910f20191d2e0ad874b2446021479a81dca62f121c241868ea4471a4424586949e6b5bbc2c48585024210d49c396da8e97056c79a925b0e96488c61393e3227b0e9ca1e474bab0e1c64b28913d0fde27843a586eea4b75bbc911d13d0b12048467e93890ce144f638c90851e9719c41d892aa9e6b056c7a58f3502b6309c9f1910fa6fe49ea7a5c15b2dde3cd673d94ed0e5e5bc273dc3e300621a526cbc69f1bb9286e58c8f711b2d08d6b19967082b708d40ad85e9080e3ed48b9882d102e39ec6c7855b143639d62438edc94370d0c1a0832520f6563cb57922d1d024b7c50d89629b1f20b43e24d6fa55a0dc26b4d5dd16a133fe4219638852b0a549ba4c618906102a4c1c0610b4a488a1b0c03d05c24d6a0adc23502b617942a08361108e3e4c7a596e686c308d40ad8c7f046a056c2f28ef50c6e08d40ad85e5080e0d842a096e50b1e260c9b191e527de4f849ca933e930708d40ad85e51dea01542a096e52782532c2038361283e479460d86f10de61cf49f7960b272a57da1b0c5e51dea0d8431bc3d100650d862f28ef50a825b949e094ad07164f8a177c00d24fa3774353800e83bf211c2ab941d2c4e5a220adc23503be211c870815a83bf08d40ad855718fa077a14bc64d0dad097eb888ba883bf056c11a81df064a097c1b082970c6e0bbc73a934885df20e42d387f70fe64aac1778c608c6f08d40ad81df06c20a5c12f832528ae4794a8b9353269255643e784b319fe35a46b7898320be41145fe8307138a3f047248899155a18dc32281b915d935be37993649ad3173c25993490f9e0c941a280830f0a4c5c2c793c1042635a44c1892d20be41144e289cb1de65bfc1838ec51f8239244389077053a009c27b8e210c6e54e4ac5436184be077c192815b046a15a489e91e1269635bc9ba8295060e3cd4586425f83be0c9411a815b1b1e0d849a9925b0f9e097c99f858f278e443c1a2525b976a2f0c5a28b2d16262bdc1838273039e273a12fc25f24b54d4e5d98bc10d4e2bd21b0c2351b1e056c0ef83250ad20a5c8f0836126c64d2c99f858f278e587c1a2534b96de2e045a28b2d16262b6450dc30714354cfea8389d119e252d449693bb1b924f6a1b0c1df06c2097e133825f2d51496e1a285eb24b61c74adb525ba78a4f049e351e196fe2db45128bc915662d0c5958b1115ae509443e8523060a0c0c4778cb52b5658f49fc42978aae00f417095af068a021414b4e85801a369c0078fa1131d39d69b593df2696260e3e7880513a233c47c59375052a0c1cb008b0c852b4fc459d41df9d0a08d40ad81df227a4794a8b93492ab212cc14a935326824e544c142959d0a077c11a815b227a545c8f293492ab212cc14a82151cea173ca85941f13a6274460d8ca319e21bcc8d9960715ad42b634d8baa9ceb08d40ad81df227a3a148f285572ab2507c1ce8e8f0f96163c37982b3215a2d0c56b95ab1cea1c126b7d55923ca545ca8193951436142a17ad33f1611077e14a8081010a3a140ad823503be545c8f2829726964d249ca87cf2ab212cc67f85cf05ea35ba67fd1e526964e54a8589d3275a392431b87030d3658bc59d8307161118de59c8ba11422296c54f968b160d0bd610a87cf283e10dc1ce8e8f0de2163c379873d29e50a5e2ab803d2c720b841f5863724a5077e14a8e85046a056c41c85a70fee1fccac396210636171cb26829705ea077a14ac23502b60a54742925b0b8e33fc8f093dd283d50965a1832b29f94f7624d83cf29ae4f7292dc235052a3a1450991e1283e10d411a85e702b644f47428557073a163c9e088e50de61f2c1598f6d215a2d1458983072bdd42b68f295592a064e5449690ad18893db65d98ba90d362f0214ace8502b608d47b6951723ca496c9a59349272a55643e784b3052a35be9a089839fca541a14ac2951426478424d85e70f9e507c0e283cf073a260caa1858f27821cf4109823f100a1bcc6b7525b846a155c53c4f6d9072101cb108f6ca27b155c41c85a70fee0c7495584a122790d861b082351b1e496a742c361046a363c0ad94251d0a587e03e8569074e19c49f186f3278253b439b85cf0882587c5a28bc91d432c4c1838ea0ac3f4d8ca85974713a627446518cf11f161f8409d960714022a3c598830920e9581ea7a8f1f15f22c04a538abca9eb2ccc58a8ac1294f12cc8d95433961250cc5d64e8580fa10dc1d394f52cba3a12a12c15b046a0d846c78cff1f3a520a191d45106453e767ce8bf699ff155c2f58cfea4b7284ca4185e724b5284e2f58fe086c308d40ad83611426443e80683a700f9284e509903a9b1f169cb9b4a139072284c8878d8ea4b710d4a1285a91c3a4f02887d00d1f3b0e9c03f4d8f801a41ec9768ddd1d0248b493e8da71d761f3c007832b039e1d1c7014a138bd6048c7f093c72782529c9f14361846a155c01e82e12d7a020406d935a82b7284c0ad823506c20ce419b8d8f046a210cb1380412c3e443c2f38f9d090e5a1479c87270e664f040cc91e6a21f0f9cac64f9d893e179c3d8828b06b64f0431f43e792c64b7cb398ddd20f648b493e80c70a4602bc15c8037039e45ba1b0c15b046a284c1b083e71b1f55dc675cd8f1e790bd617a858a87cf0a1411a88431ab655540cc87331f3a1f121b0c15b046a)) (q (ReplayFast.packedGroup 6 0x2f0ca12cbab0d622d6aa05c25d04c21a429eec4070bca1cc49b5815b0bd64d2c9ce93631f3a173c2b481db0d22096c130803307160f4c1c793dd0b16048417994250f8e58e4159804123c2502c10154258bca4d8c2e785690c36187c3e5952905660b8403191e1047e502e0d88ea1a8163a845a2540ba8d6274c4e88fc1194633c4ae496071e3e2bfa9eec6110c2a1f129a5c15b080e3cee244848d0d1d2f765838b75164221f45664a1b97022c4c596887d15b1260eb018b7a8e974f745b444078e96260c203808502b6488c98b85850b4a4f0403f83dd07221a3c2408a1b077a5c240ee4a1bac4e211c2ab8413283a00fa203c74b080e056c4c18a1b010a020c2b49223262e16142c685a52782370c03f8bdd07ba0e44347848103ba1a3c39e83930b1e07249b180db2b0e478479d8041077a070433986f3046e1f8410489c505663b14724934b28162e0458d95f71665502ea3e8e20a69751c45ae4f3b8aae104c0fa87ca9d972dbcb3e8b80943710d43b895b12815260e0ad874b1306210cac5950b18a2169450d92ad05164d2c00683391b1a3cea50dc74b02b6260ca12958b18a2542c9a594c31b4a0e3c7658a1aa697210c13f96231b51286e0ad89830e965094a85858f2b1631445ee840726c6210c2b4868f1f3a1a5439e876902460724a618da527c607743e387c519fe0acc31491e101ae05f4192934b1436380c57c4a1b8126201450d830726ea274c762960ea84b1d74a6d941384261c5c3754bdda5c23bd24c1c9830e96101c0ad94fd25c200cca85838b071e0f4c2d285a92782530c2c680bb0102544c5ee93e30e6250944239413255a4b140e254258e96101c398936b02b61a4412d873d278208442c793630ad20bcc11f81b1038a4cacac38041040e0acca1291e126ea1f844e28fc12b920c1c586946d8d622bf28f0cbc916562d0c19591e0a84b57bca1287e5012627147e0829d28da5722a12d4251655561e17095f297bb084412b81db201a1cc45ee553f96aa1d045a95043a0862eaa4c1c74b080e056c4c194db1426561cac5871d086e00343b98a44a9371a343d65477936216229d8cb37163e455c58252f9a33e20123a5c15b2b1e526cac796a30e96056ca89833902ee048ca9f9363064a4ec42c68589082e163c03d838f0d1e49ec34a8cd90e7a2d84b058b9f25f251dc28e8fff06c24ce2a3bc80525f22e4c4e989d1096622648d09476ac1719dc33881ed0f2e1f1aa9fd53f02b63f84a894bf98fc227147628bf909a9563e3a5958f29f753ec03f558f8e96056ca898fe129fa048c0ad858d071e50f2a89cf9d19322f8c34854cb8faa1b54a898ed88e971d2c0ad94cb29371d9ca4d54cbab1e2114b51815b2996562ca858eb92bfa3e7400683d3050a1da4b4155fb81ae06940be558fad46056ca65958b2a164d6c1c794c30b1a1da409086910b9a095c233845f0f59562e01880330d29542e2c2858902463e74a72c38f0065532eac3875d18ee29240908cd2a6b75a8c75c815b0d2a1a3c3b48e67042e048c752c9b105fd281e289851b0a9203523a5c15b0e9635e4503935b2996542c0ad943d1d4a2fd61ee8bf4a997021475c94cb298219c4231821729c9532e3b8949b8d1e0f74524535ba6b6056c3a58d79140e3ae4a6093ef287a57f400694fd07a6071c6c882dd03b60a0410053ef8ce253f41c5943ca6b7281c0ad874b1af23f849ad96a527dd4d6eac3900902424824372858c9af31fc4546c83b19f1281e0ad8d7902b61614a65943d071e53f23a5c15b0e96281c546935b2d4a3a94ac58c3f2935562e0ad8a0726b61d2c7528a8d2d4a562ca4dceb9287a4b841c884590b9a4824a4d8216ab173f848f693a3801a510a9adc15b140e2a343a5935b07c2144c2a2958aa6b74f145fbd2e129f92a362c492e12745281e546874b2b1e281c7528bf6940f4d6c2c7815b151a0214041958f1b061dc439e922303924c5c3a585b303ba06842c6932b1e622fdc99c83932bf62dbc5c08b45165a2b647109633018e281aafdd339172e1f545c98647163e57dcb258b30abef58cc70555dda62e16124e7c273139d563e546815b26b6563cadbc3dd0065563e3a5958b02b6542c0428083287a535c7528390ab17056ca858085010616c41de943d2b7e0f74a6b9706aa1730fc9e296a4a6b72a340ad8d799af250f4887c0850106535c2c24a8da21e1d2c0ad8a8d2d4a4d6ca8595879fc2550e8f69483801a520a9f7d1ed001a4fba546c15b29962a34a85d4fd07a650f2a7ec6950d1e09943c14a8da9fa2a341f154fda996056ca7e8589024600347c1927aa9fb50f40ad54cb82b63f841ce93eea90700cc9f8d2f314914fbe5248773274d443e3a5910f27c34f6c5cc53dd8e822d9a828d051173d4f6e57493498d662e4a887d35b02b6443c9e2943d07a64d2434a81db29854f162d892ab184e16cc51182132bf5443e0ad8c550b0a1624887943c98ab22f462a87210ff14d6e3a5970ca693309c1c785810d1e525c3c1513dae162e4a887c38f02463e7634a8e670d1d1d2e0ad874b28864b8434a868f2e5e49ec0ed8487086e1e0a3a5c15b0e962144887808524463e743e2855f2c620772887c74b10a21f1c79a903b05c61d2c428815b1e6a40ec8878eb92692530489e8670a6933f84a41807d267f0f4c1d38a2ea21f056c2c481232906) (q (ReplayFast.packedGroup 6 0x52427454f581065ac2a5ed0ab182d3ade5d78eb7174951f64b0882b105a51de5cc93d3a3fe2e529d5c00d001d497e6789432a3ff1a945a6514595da4514a19496dac82399cb70496192da5aacb608c9123fe4eac40b877512c1486e2aa82e2a3ff25b46b285e90bfe53fca2c93a69ceb4314378496d92da17f440d8e75102d2a962aa916292db25b455296c49a630aac69892f492db2a94789896c954b168caf485e9154925b67888fb512d9002e005954e9f6b15543e2496d992202041338e6704b6098440d85f907d20d6440d814726e2491c582807d1f6a50c41ac936b268201043e38203056606c40e3929300ba0bfc05b857f09da0e4c336896d199e4e347ddc30705393ed61d693e31eb13a3690a82fe86b316b43fb800b2435051e417814706b226ee2fe8d5286b320bc0a3923106b251dc9d343598b4615342f48fb506b2476a177d1ff016d051e0a385fd22e5051e4dd947711f60bbc16e8e8d23b615440a38961801a25820a3c2dd105e0cf492f828110360dd40a38fba85df26eca3b82ef00fa491c47d83a50aa24bfa4ddd47711f620bca7f92b72cf218d493e800d2ce6258c01993d31376149c79a8ddd078a26a44bd81cf22e6173c7cb5477905e17fc91a53ef8ee648da9eec3e31f394e76636900d038601841db535b90721f129a5d317071e3e7299fd4f51661493e3b986f0945f056c2038a2f0bfe0d0cb6091731eca3ed44118f7d82460d0c2ff80810b1251dc75c8f609e6b1d946734a2f945e101c0ad882f067645cc9578fb50bfa4e9a711c1db201928be2038e230bfa056c51788231d4b520c73bc341255d28be51784071c4617e492780db0bfa056ca41877b068201f43478819071e1a44a0581db00863a9479a8e769d4b3a942c54f358242370c79a915f1ef9493e2038e230bfa056ca4191bf8ef63dac03e4f998682493a7bec7c302153cd60908dc30342043273bc55f1ddd388e203815b1c2b562c62d9513249e003262dc77907ba1a3a517c4071f6a056c2f4882d1aa60d04a4149b180a21eb230ece492df5101e0ad825f0c3a26c404084070bd617ec7cc8a2f00f52fe670f8aca945f21140ee869507a61f14b6f87c69363097c0ad861d108a101c79d91bf27ba1da41428da91f361884aaa461d880e097c30e817b136205bc0bc85fb0bd6056c5178e23086e423499f8bf9071619dc338900d2012014416e920906da1b8c7be4bf99af21a5493d839105ba0eac3e592ad0b9a157c1b6814d03e6042a517c4070c3a17ec12f89b102f635e42f580830b9e2fe462d83bf07c60e3c846858f1d7257c4374873d145d316e30e8bf9136201ec21b8391077a42325fcc61d17f201ea603c7cf1cee200a517d41b173e2e743e7880313a627446518cf11c2a28bc5c943bd88c60ef25fcc9b1086e101c30e85eb02b6097c0bd8d79211a3ae4af886e90e7a163c2fd80810b9e0f4c34a839107260774b6b80d917322e7c99c8bf90ae6200a5fcc9d313a23b146788e212b562dd4517c703125926c6203861d0bf6056c040817b287a097c6bc936301061e0c2f585cf29fa1a441e9838f03ba506c84680d90b1e3ae4a6093ef26d62e7c5ce8b97172639c45fc874126b118760ad84070c3a26c479d91be9363056c2f38f9d28fa4f722c1c5830856528a30ec15b080e3ceca89939d2a523e7412f8033237e0e3c42389b106e618743e249b184be4ab42d28c5a84bf056c203825f1e765a8c2e789b10eba408c34883bf039228bc2f585fb2b1610dc1e9908d0dd2506c2c786f3180e2e048268b4516262f242808f95182d301eaad8c069a2755845a14c079e6a274c4e88e49194633c460387e11a253cd679a8cf1163e1f8469d8b429e6b24e46038ea19a762cda603cb1b2aae1402517d47d19cd26c60ad825f2d46101c51780810bd6562c603838f211a3ae44d88217143d301e0ad840704be28bc040812302f65a8c2f58f3b0b9e1a3c34a935b0e7a07240ee858b082e409cb058b9f2c2a274c4e88e4919e22c7c689973526ea2cdc5828c07172d344e5888a51168528beac58f3b001a46fc3b495292bbd097e12f934b080e28bc091817b00f63a849e28d129d43097c203934b145e17ec2f5815b00f602042e7878329fa1a441df83d3071e077484696ef0b624aac50f820b173e52f4a0d946b1726274c4e88ca312fe38545cb874118d138565bd93590a0128be0ad84072b1646fc7ce88390b4e0e3c62d8e1484bf4d2c203815b04be2144750958b237e17ec79a83d3074e28bca7e4ea184be4d2c203815b237e3a8412f815b080e562c21b908d2d4a1ba439e85cf086e42342c78b99173a4784ac787cf173d563e3f095878fca1c0c9ba51e1937e329cb0a8b9ea37f18349708f9c9d43097c9a5840702b653f475092e10c113a869b1815b2696101c2e7939d173e51ac4e88cf1287a4dac1c78b9d237e423212fc15b2696101c2b485e50bd63e749ee947d26c6097c019838b201a19dc33881b10de63a848f094858ab629e2750c5cf290a156c30d8ea10f8d52163e58a791d430acc750547d8ee60854378843700654f76a42958a84bf056c9a584070bd63e749ce940b00660e2c1e9838f2a524f740e2873126d64d8c20385cf28fa097c3f093790b1e0c042c5823f0242018c30c8468aa53096c12b86908c33186430f87c4a8fb26fc653946b28e3) (ReplayFast.packedGroup 6 0x261e1a0881a895f021425781070b0a36942c48815028e27ac09f8bcd27ce01f2083d1db020e512c2f485fd0eda0d044d841078bd2051c5cd91db0bfe17f440a810710663c4c4fd41078bd2041c99194a10242476c40a8147298a17e42f4935d0bfe17f45e987c1135e33c479e936d130e12a403183b9228a09fc3d686f31bde1a745d18b39160e1f445fe4def9bde2eb24c3c3a912be1ad44c34107a3b6051c2f485f9020e13b42728565016a5c7279ec76d27f5041e2f485f9028e476c40a94c50bfe17f427684e50146159405a8109020e4a3c79e84a900c64a74144964327530a24104823b0f593cf69ae80612a6e3cf49d486fd2cb94ea65d68b530d5a2bba947cbb30d3a2ea28edc8150bf217f41f491db251e15f47fa93a8a7e31aec5a8528fa3b617a4a5091db028e2054a8593f1251d542e27685f9028e17a42728565016a20542fe83e900fa5b6c1c853f18bfe17f44fd51db828e20545e64e7ba1be1fda4fdcddd0d5259ca40ac81513f61dbc2fc8f992ada312c67349fb902a17e44fd87651e8236dcb1e951293f727ec40a85f928860eb473d49fba3b620543b285f91f32312c4fd8ce6a3b72054b4c85f9028e3e648ed95dd0ef2542c94a85ab0b5a2e6c9f896c10686048c42a92ad29464b84115851b0a261a5405e816b0a3a07241b682b30f8226b460582ad163d4fc63bc94af18d64fc2aeec5f91f32051c625892f19ce16b4aee5699a5c2595a36cc7b50db15a2698b8da50ce25144b6d5685a5721f02b40c6bb169d58f6041963cacfb1ac45d3564d9782587e3578ba8a9d70a1c1b681ed047d3c864138f20a98b20940a04a498ef648da40aca49102952be5fa800c84fb0c5413e836ca7cf33f43fc96f52df9258694a85ab0b5a15fc10894a310a9205640a964b12c2476e7cc93e7218a587a4b0d1db102b20547cc89610eca20841a18ce718b601fc6734f1196ae2e9c35c8af292c3205473d89611f32168c66885850246535c98b93dc9cf719c49f1928d29da562a4b0c8151f32051c73d85ad1e42553c2c489eb0b0a20a42b281230212041ca6b931712c2567a73dc815028e4d7473d892f0ef23e6478894c50b113c4619d8815028e24bc3bc8f99252a16ac18a8f110246528c763858d04560e3c93d8ecd0aca4bfa766c18f1d993c4600694ae9cf7051c49787790e7a3e6442a96c1245a0034781959f1d02369c793898f29d626ba40ac1470bfa17fc2f48e7b102a1d947888ce71066209440989b126ba13b40518e0d2cba5934b3ccbb9174e1bf45e2565dacba2d0459c96718d6e2b7ab2ecfcf2c9b2f4c3e089af1a9259049fecba926ea4ff2b20c6b529331adc5704fcf97722ca45e28b0f0fa25bfca5f907693634a542d5857f042209fc25489b105fd39ee2ff85fd27c619dcb268f9d038645146359236902b205473d833b028e17a42ff85fd09da13942b2810902064e9c03e934b2a52162c179836c9cf70cec2fe92950b5615fca518211228a39ea40ac5e9028e3f3caa789eb0aca042440a4fcf828e17a49ae85fd0bfe17a442a8f110ef6451479acda71d0241ec1838fce902b051c2f485651e6a16b42fe85ff0bd2051c27681072c823c4440a896d293159064078ce70d22076caf7cb931736464e35b8ae89e6b17f42ff85e910aa3c443bd91452b3e563c4b0d6412325051e0a3855112c21f1441692b71e6a3e64ab780830ef2360aab7d56f074a00b4af7556f89ca16acab784ad27af0f4c2054f3592c2051c2a887c50bfa17fc40791bf19cd051e0a389610bf244cc1ef920a828f051c4b08a498ede5aacaef8a49228a5ab20a3cf3527ae051ab26c5fd0bfe4f729ebc9612d6e562c1d693e30cee19c4806929503da29f4276809528a202da0a3c147218a25849eb8f9927ce587e62d94c2a7af051c4b091db8bfa17fc9bf8f9c9d4b076c349414792c2051c41594ff0eca5b0478841479e6a051c1708d9092f7587c59c4147828e25ec97f4e15a97a2c124bdc9611e6a1f0cb608e14828f2584af48f350566051c752954f09ca13ac9b5858f01464bfc17091db29324f5c4bd89a6a93352648c9895e92f717f49eb96af297a25ea8edc57f028e17fc2fe8f3505662584409880f19ce502c17f83012e2e27147e0829f16093a962ff85fd12c21f0c7524f119e22339a79ac9611e6a476cb25c3ad2b15476e79a90c50f96137c8ed938918024dfc4b093e50ef61a3ab1ec82102e63b1c2c6838f0d1d588e41587c69e6b25840a38f350f964f8c3e38555201a4a54a87882b101e010434894d90bfe076cb204f3592c2588c2fe85ff2c7a516479a563d8112588c0a38961008217f42ff8d910f8e20ac40792372c81588e4b096232c6b1d945f05623811201046c889611f32476c0a387c710564b6c018962318b616bca8556239c2a57ee1a181232bf552f618394bcac3f1ac4597560f8d662ba2b05c2c9157545162fe85ff001925864b08823105a45145ce547da8fa2cda8e6c307239951f658f8b0521570c1c60b82b5215545168a2947d2c0f15449315603ad5653d6a7a95f7abbe4e9aaf9d1ff173145164b0882b028e50a4a3e855112c220ac4168147228a5aaca7a95df001a563caf7c0332e3545162a895ef14f25b4caf99145161157ce34d9681174957be2a892ff074a507aaefc5fd0eea55b2ac7c00d005955860d081452ab7)))) (q (q (ReplayFast.packedGroup 6 0x37bc1a08eb111da036a6f7cf4101b536ee01a938908193186b4289af135a33c46058bdd279a1a746f74c039c4616324d8c69d1d2a2b32206c0350202103494789b1006a051c08094c518c2300c2d7914514c2485c3b595fb1b75485e0a38103020200d46018c61228a26c4a628f3514c20b9c94a8dbb093a486490b92fea43300fc20783cf0065485e24e828927521eb4202823b091e0804a6b80309d1b2f145be8b4115aa4f245944c61806a040c080855318c2048c1a18f350b1a206c711879d0815318601a81010206051c4d8855318c216bc2c794c5181a127447684150816036c01e83d714ea028c94e8e8c981b00346068ec69e6b0d0c4104dbb801a3cd2630c5850b12048ca6b8c61087600ccac784a31b75318624e8c60a28b040c29c971494eb06842a98a749f3f154c89249b1820200d44d84e8d961e2f14b3c8b4117a252f2601c0351f3d100e7e78b9285df076c12ec03d040500d62ff85fd274e040c9f285ff0bfa4e9c08081030806498c6af867727c614742a986f3252a13b490a81c3050600d4419833d05dd00d694a84ed02020a0c84480a3028e53142fc834105fe0b9c12e803517722c3c5e294bf17a23a32201c1010eda100c419922e8807300c2d7915f080529d69fb82e5021d100e0808c03252a09fc2be857f0b1e1db42fc94c50206051c1a0821100fa29d417f94e907220c0402887ad0802100c97f84eb0226028c15991451f9e2ee45878bc52cf23a328a2cba3160e2ea43e887489f9f1a745ca4e8d8fa241da601c5fd0206485c90c84ed00ba04fc2c5843b071e071c2c5841709da028c08184e50aa61474080876d028e53141a08e8d1032082c12a825d10664ecc1738201180659e47e78b4098075a144d78d4912fe4ff45ce8b970dfa1f4436e4101820245142f481032196168c601839d2d56051cb58877f006647f45e6534f807a0faa8ecc6b715e137ee5bf8ad716222cac1698dfaa28b0404a7a96ab0201447e17382009f3f1b6c081413d97a22f4c5874107a7fe447c55e41018206041c2d185e90a9633442c28f9f1b4a020c24d84830c7218ec2098835027a067408090ea9f3f041c8ec81029ee707041004e2389060e3c7634c63ab7a05cc41048e385b6238a206c1030766388c36d41078206041c20683b30db64f8c94a440d828e10345cd46db8b12048490b440d8db616b40838147081a137c5e68103028e24bc3bc956e881b051c2068bcd0db616b49b5858f020e040c0a38ed514c2318c99893ff0f8226bc67887e10fa22edc7acc6af1745318e36d85ad2c9910360818553081a13aa606c581298d103608386db269e040c2a985ad0b564a540a3892f0ef212b4206834302465b042c68ec710aa0e3c63194a3255a063c082822b06d910367cc8c6b2b1e103236dc1070b1204840819389242d041e60686db020e388e94a810307664f8a5ecce811d0a41ea409c55324c51b6e0838103076613b483385532112162c40985f90db65a247b9834107663a341088f5900f9204e2fe8103228a486421d46db97322e5c08385f917b2040c8338553076613b4844858b082e17fc98f880f1c46204c746820b1f3d00d601a96848db31b6436d4035936e34fc4d78d4917a6080410381b1006a2c7c1508b01157a031c0774f9f972a15cc5828acb14e2193474a8f9f0dbd388e3488e231b0530360a38b9a820f17fc2fe93a7028e303408353e5874a01f2746c4e509da154c4b0d0891d19041e9f28107028e0d044b088189ee70e3c7b9550b9776191c5d454e987a60e42a50c03f081d486602f9218820f17fc2fe93a7020e4d3e0a38bcc8b072c2c5868fa31621041e08383410206051c40c885500fa0e941e98699072209742c14107820e040c3fc92ab06360c741d794e8820f1cc47918341020601f41d294e92a3a525a081c1070206051cb5595df102b5ac47814107820e040c9a788150ebe20c440b4815820e4d3c08185a31806334440a96ab024627046ee5445873a01eaa21d0c30b114f9e34f8b92a69f4d3c08381031fc257da9b9c5ad0e4251129a7d6ab0205207e4148fee820f040c2f485ff0bfa5aac9d34103820e205408185a30b0a0154b2b881ea1df153c8774f21906a3a6a40fc103003a207a4e0c6a30d522d5240fc107020620540a389c116ae2ec4352881f177d270608381031382207e66881230b4616144188f21094a127c21d94d70682207a790c83119a2168c9a7863f0a9e54824e0c81513822eb43548b5293832f4c4e088151e424dcc3518b54a6e7270440a8bd30d523c863e88b3b175e2c24a1386f726e5270608381031e4220549b64103828e040c5cd49ab850e2702081c10313564a54083881527ce476c5ca53e7a8860eb49f149ab828e2054083810313564a3c2d6858f27cd512e419881aa7cf501c9b68b0526ba0aec3e089af19e22e5c6e28b989357040ca25814726ba16b42c7881517a64f9c3e083ad135e33c44d389ab131d512e0a3935d020616b494a858f102a4f8c9f3cbd30f8226bc67893e71bde56645a9869f17454f9e8ed8bb2a51f20cc74d51db8d3a1aa45a741038206041c2c285890246535c4d24f3d8d464fc24fdccfd00c61fe4257c2390ce5040e08384af0b0a02146d28589067a13b427290890212040c13e94ed134912be257810713631db41a08820895f051c2578855020e) (ReplayFast.packedGroup 6 0x3d04132825b16ca2c8c59d82c1161250cc1838c4d138a22a45678fc10a562ab435e8b51036209745764ea781fa17a4a678ca49c47388c7538f47977203f44188bbf104e2f1441a8b41006a2dac5d8864d0fa2572c58789c51f413a9e71180fd10623a9c76ecb7b1d731a8c5bb4ea7806a03f441888351c462f6c2908bd30f8226bc6788ea728663ae4763c6a3176d3ae63e8852117a61f044ff89af0c9a497a753c0fd104e20c47118e6597661a8c5e04e2381fa17a47cc4c55831e565207ec035145e03f21f1c38f07c524be492850481fb03f45cd48bd82463b1a2b0c7270f59098eab18b2a81fb00d407e88bd0ac2098c497833b1e82121c2c2858d0242173423195be925f158413180fd117a24bc7a0881b0ed62152497c26329f50ef61ed807e81fb22f42b082630106388c93f856104c622f41de8e230a2632947538c55276a313c49780fd01fe5af49234e238916120c76e8f4098ab0f84986492f806a159cb7343bd84c622f46278bcd0ac2098c45e83e1194a020c75380d507c2144c0418547077922f62b08ea704c64e8cb5888bc8a1b034c28648bd8ac23a9c131803518aa3d0440d88bd125e1e044198f7d274524be2b082631d4e31547a0803528c63ae44974c5586864e8a45ec2631d4e15847a091d50f0224bc091858d1c46144c28e8cd901a63994b4289af12fe22f2497ceb118d6329245ecea70ac23d0413191d50e7a15cc5cb93a71732048c763858d2702105c9f68e3d27c62e4a2b0c8bd0ac2098c62a87752a2224ba62acc5506863a9c9d34c5584c615847f08ea72db130069e28c54917b158445e877504c63a9c7f093a6917b098c79a85611d4e205c9d38435180222f43f5949c85f73d943b78343102e0bec67345619736514c2b0833b04c6512c5cc45618ac230b23f4c30d0fd12fbe3e093b3163d29d658d82bb16011586a7a826328a629d401a8561179624bc3bc826314ea3a9c1318573163e4e9c5828b9902460aec7a385890f82163c5f755318c8e547615d89fea9eb1584a8e9452a80f21fc43d885f29ea501aa8ec03504c629d4753833b125e1de47408eb98246162475c95fc94eb1d9453a54639042206c3b28854a8a72e6c5b98b1f006a2f2c2b094532a3a518c59d8b43167a19345e987d12a61518e1609463172d547601a8b6d16625474a4b803516ce1f448df8afeaa3b00d47538f7d2b19531e16089fea8a72dcc13194530eca208401a8bcb298e1a440e48bd3238e26b4605832505522c7aa7ac0cb2251535e0e48b2b22ae2c42a63c2630eca2084192803516622c6479389ad18161d9401a86910392455c57f54538ac221541318d531d4e5b122b0c2631cca2e6ca2985612b3a2eda2b0d4530ac256745bd45618ac2514ca638b1f166e0b04a3154c7806a56745b45453a8a62e5aa62c1d5064e0aa2a29cb730ac22f4ca319452a92f163ca6c5463972a15cc32689fea8a71e2401a8bdaa3a300ac01391d1149d501e77e8c1d019647c29fbc6bb0d7a2b8292dc34327550ef61de807ea21f316c03f45619d4e098c2b0834305f216242c685b129ae55321dec035221e0ef4a5751d9a20e2efc8ec8ba4a20f29b48838af28ac3098c9fb856124b65ce4ac54561a7ee098c4108cc9006a3a9ca0381230b1a388c2b0927aa80f1de4781800d2b3e1abc00753f784c620843bc881b19923a9c9f293a7024601ec2c4858d27020e343f587ef0cf208b417f53e5a7522efc5d293c98d6a2d529d4d3a92cfa2d5a950cb57073e2e9a753c035145e3a9a2fec0810bf93a9e9508b9a8bfb4db403e456198ce3a9c2fe856108154ea63579680a543098c1a092a127514ece15d8bdea753098c7cc8c2ea703309ca76536d87a249fa983cda52db54a863b68820a42730142ffc1c100c517f6753930684c717fc2fe93a72d56098a746c0271df117e66968f2684c700d413185f902b620bc91845f99736098c19e85f90eda514a6ddd2ad06dd17e62fc8c2e981b12cc8da45f98bf22dcc5cd8e8d181a471c5248fd8981b3a3401a85f90bfe17f42e78bcb135a23f485383bf1f39098e2fe8035181a1db46dd815b2cee20ac13182590f8a1a4cb4184011b5136ee5cd85f91b762dca8dfc2cd1f9237226ddc03516c2484c01a8c0d237e36ec5b089af09662e545cb91b517394a3e5ca86a9169948be8ed8b5124331ad45d0521397a6471a6ddc3411b764a828dfd1bf0bfa17e42ff8c0d24263e749bf8e0d2019485e5b58b6716c62db43e89380a4272924af74c0d806a28bc60651458d662ce2606cb9b173230346164e8d806a2d826f7c301155930368df85f90b9e00d41a08c0d101e1dec6f78dbb2aea2f326f7cbcb16c22e6c59b940726da3c9c5b989af135a12cc67888fd286646d4a314c6193822d4435d8bae981b30346304dbb984e15fca4b4c618bf200d45e585cf17362f4c3e089ad11fa040a606c5fd0bf22924347937f201a3642081cb9516c22d34a308b7282032d848848b72806b040c08080350bd220c4a8c4a759066568a01ad60300691036135835084ab1e9412a86ea81b7067c1b94035806a036c9478100828f00f490940db881a00d408080db27da1db43b585850b1a048c60640db820610341d981470202531401a8dbb0b1e16bc2718f3501b629d48a28a6110420c941a08def18c22ee47468b0e9bdf360c08140db8206)) (q (ReplayFast.packedGroup 6 0x12cc1208bd113a627444ec88991c0640e47e08e4912fe21c432a821f20665bec6f980cb10c6216c42f88d717e221fc8a386f908321b624c7c5cf17a61af435d898f1346274c6fb946b16ce2c9459e8b790c5e2bbc3db92750a42471c39e89ad1c8a3a924d1cbd3131e34b44d18b19238e2c6a4d1cd2d0f824edc72489bb238e2ccc5728b4913462c024ddcb3115fe2b8c5a389a3865600f4b7d8415017a409c0868dc30b15263e2e7801d21ca41345c08af716b61f044d688fd0a0259ec1df89cc81fb007498f85ad10a64bf41da9323024227ea01ac5cf003a00d407e8bc3177e2edc5b48b3f164e1f5469d82c1102b274c69691c70e7f2e642f28b7a81fb03f401a85cf003a1cfc2f28815174e2eac5d18b3916422d8c5ba8df7058221ae4e98d2d238d20563578b6b17722f1c5be86471bee1f542598fe48e7f0074429867d0b9e55e439f87f7060220547ac8bb8902b2e4c53686af0c8e28845358b6b178e2ca45a08b0f266637dc3ea89d313a2276472c91bb1f8240e443891bd048a381239fc01d0afe309c0288231143e0bfca1e8345277e18222fecb6f2bce2eaa2f4d2a116d500d62e7801d006a168c2fe8bc3177e2edc59f8b27174a0b043ea8d3b13a634b43e086b50a3a2d542f484e48bfb00d407e85a30bfa39ec3fb954f13d64aac2a78c57211d17f600e92fd275217a61d2943c806b00d407ed64d178900d600e88530b5a1fdc62e92aa803b00d4517801d0e7e03f400e96ab102903f600e873f01f90bee38b8a550f5503f600e85fd01fa17a4ac982fa8f0308dc11e83728bfb00742fe873f8eea03f42f495b129b517f607e8831003a0bee07e85e92d560becb5893b4803b1e042fe801d0e7e53fc5df473f8bfa1e0404180fd0bd21cfc68c8be3102d1cfe00e803516d62ee42fe878118b22f144dd873f16f91e064c7801d006a2dac5dc80fd10622efc4138bc516fa1e0439fcbb10e7e193425987d10dee22644c089c51db905560aa812921151e062fe8c5b003a268a2fec01d0bfa3c0cb6085fd003a3c0c3c081231c451e0601a801d16d62df42598781003a3d1a3c0c01d01fa209c5e285fd1e0620c45df8bb91a3a271409187d124fe43c45d342c58b524f040e08c04803b0b142fe80fd0bd25b0400e8d19194a205a00ec01d058a17f4b60862f137653fc7be401d998e17f443582c50f0203f49fd94ff003a2cfa9fdc2c501fa17a466385fd2d823a6c6d34cc78bfa21ac01a82c50f02331cb6093fb29fe2da45bd8b270a423c9c4d79359236a2eba9fdc7d1006a377496f958d245a1934a6353c58dfe1c0443f4edd8fa203f42f494f08f03331c07e8781003a3a9e3518b3a8f0300d4b608cc71d4e3b743c48bdb1d720b043c04eb9a38e3ae276ec9af19e2525c6e24ea78f124ed2663d6c101fa17a44dd951310350b16162898f81fa17a42fe8e2302464e8c1de8ea68c5f00344c742c58c5e0b145d680fd10623b1a5ecc707198d0b1631780fd10620b145ec8edca5731a8c5bd4bd981fa20c401a852117b51e063518b228c5f1e042fe862f0ef2020c01a8bd916ba14ac6c18b48a3831abc5ba4bd98ef2020c01a85210a4a360c5a3462f8f021de407e85e910420c942358083106a20c401a886b0bfa0b145b38a1914c62a9c5db8b2516f22cf4ae184b31e4e26bc4dc8cb510e227946c1862f14622d4a317cf27137221c413889ad1816308445b8bd8858b21ac3c080fd010620d441893c50b1e18bc31391c105664ae492993fb167e2c5435d82c5007a2cba9fdc2c105ae2c9c01e93cf8d762c5a8e0c7c1135e33c46e2955d23814f16a6c878097b354e45ec80cd018e34a479ac185069d2f666cf8d57055d1e0607e88310bfa17a45ec87811e6a4ed600693819bba496e351800e97b303f4418803510d617f42f48bd90246496c9c0858ca7672d9c2908b78a7031f6c9c08b7b0d5e5a245ba53818fb614845b486af2d122d8a92dc86b01fa20d42fe8bd902464e045928b3d1e4e26bc678927f01fa20d459e88310fb64dac92d858f182e2c2a9c0c0fd1062048c9d99381164e1abc93f8b20a76703f4091883510622cfc357927f16714e063e880fd10623c9c4d78cf11a3a496c2c78dc91619496e09180fd0bd2162268ec12301fa17a468e8dc497b303f441a88310fb600d4ac692df245a369c2908f27135e33c45ec4ca5a7462f8e5f18487279e32942c68543225d21ae2fe886b24b64e04b60968ea703399407e85e91376206c1a18e80a4b7496c9c085fd1eee4fec62cc0fd0bd2169c62c9654a70303f42f4881b0b4e45c292dc0fd0bd233244dd881b0bfa5b047bb925b0d5e567a435c0fd1062209c4358e64a61b1a8c5d9486b81fa209c2fe886b1c46048c74083e11d4d21ae07e8827106217f443587791d02048cb26927f81fa17a441388312d121632435c03501fa209c5b68b7f106a2d0c59582c1238e26b460585e910420c94435525f84e60734845834e9fc31bcc4544f418ef6205a2fec5fd01fa17a44c34e2381fa17a42c48c030c4e144a2fecf4101fa20c45df8e230bd23e645d886a50bfa2d5a7a0c0fd106217a47cc8f411efb2edc3518bac9e8303f44188835104e17a47cc8e231cca3d045d789c1167e00d45b480fd0bd22c341838c4d15a6150cb804f418d4603f44188835104e00d42f48f991c460d0473286f70fa2) (q (ReplayFast.packedGroup 6 0x39bc36792c09eb332d426a844f20c63d6460e55758fa6001c04e92c1221a11c4211556f8fa62cb400e8b1caadb31bc3fa556789763abaaaec54d21d5553e55f8af91632148c05791af2a9b28bc58e554b89520184147553780ba1722a88d0230eba49843745455a8aa4e22a7fcb37163e2e7c5ce832b2c5d45d61c59174a9f72dcc2598b60a9eb174c853504da09a007479754f183ba1a4a797cf2f1a322d727e5cfcb16553d6e7ad8bc8a9d72e145c786fd1711536e5328b70a9b346bc26c94cf96b20e7c5d454c78b2653caa4ecb1d06562cd2797cd191e5d526e5a18593166136a6a948da8a92f1a3c3b38f9ca8c717c42a08514a8a73214079544b8bde18e29dfd11b1a2e020c06a53b5a4e62f24afa8802a747502c0ee461d9a760cac30e89d29fab14ec9d184e909d6118c1dc838b277e3f529d1c53b2746173c89993b525fd4e8e9158b9d274623846538b9f0a761f2c16e8b37287b1f3ca19cd3b163d4e8e29d87cb05ba2cdc915853b0f960acc0518b05053e0c1c5ce5275968a2c4c2838bc8a457338c41188392df249d491593a3286616fc2d6853b28963cec3058179287a145aa25c53b226650f61ef83b925fd50ce9d196f90a7649d491592411c4e4fec9dac38b276a0ee29fdc517277f48a428953b580be02da9d1c53b27460eb46e053a399c649046da87eb2ded49d629d96f925fe5be493a83a5241549d629d9274a667274c72492cd960a2cdc9668b1ea63f50e459f8b0d2df62c9a966c32b2df54a863ea87d71711446e29d911aa4eb4bfc93a911ba23631ca93ac0d52357020c0bc8d172265366e5d591ab1b3649d293fcb9124e6452a6cdca3917563f0417082df15ee2d1459681b9155a0c041838bc924fe366c3598bc2a4ff3f045d582e115ee0b7c5a281b9165a2ab41838bc910722e7a93ac08914732eac51c91ab8d6a2f1a51cca39173d46765178b90947346741f68a39168a55dca59519d87da51c289ac7f70e42367251cd13516de2eac1a38fc1233a33fc51c8af6a33b3f04b435149815e14b426c5135860e48f45e450f18a9a4d6a85ac7231abd42be7e08dc716dd364e26285552292364a749cb99172a15cc7498b9ea11f3aac5ce508b969a14b45654fc78bda4b327bec8391eef1fd43f9831b1b393dd651a86530e1d3d6689a870f1e8f19547374ef9860e42ba772d31708753b764338919096640dc2808ef9000e0f3273dc3d3006539b61e983a7081d39160318cfd1e511e7601e82db194a0a346658e6d0efe063c3ce823b045a08e419c94ea8f3b00f414682db199639b4722818f00c6071c01883d3074e103c3ce8c5506ee05dc0a5810a8f3b1e743474e4580be018425181c707621ccca4d840e95730b6c01e8ab88c0f181c00e860c9c47065479f4d1d9c5a442268cc4b509662dc2663cdab0c7532960ed8c5d8502081a62cc9c51d8a4c625f7c08501020a041038c9906d92aa61698aa897d321fc80e907497c71204246864094ab12d45c849cd8a2a034c9d149c1880e2c4c5b782e115b20b745a28b91096a2e7c9ad8bc924e60c1c6e388e112620b8416e82b30f8a1ed45898b6f15b202bc5a28b9f10722f2418385930e9126ee11d806293470e6426c498f860e09cc8d5834a92670c1c1959197044246744e5481585960c1c2c9893290230b2c19587050e7f39241104419901e20440be4159907a48e201ac035083205645e289c317350d4e0e4869282b3106401a81591782270c5cc4159883200d42e7801d02b217941a989c317922eec59595a10e7e37da1a9d0cb06a61aec5ac473f93a634b4ab387c082b31cfc58f86a30d7620542e789a3131e2f2c0ac8c2e931f1a8c35d88150b9e263c5d68fc717dd263e2e789a302b226ec5b38b0b16f20aec8e389ad11fa263a4ddcdf713a634b4aa587c093475194a868e3916a5205600e8bb5003a2d6c0ac8b8116de4e0c8e389ad11fa20524c7c5cf003a05643048b79290e3dd240ac01d21ca173c0ac8609209a2e04a438ee482b300744c7415782b2055c155473f8832173c00e873f17922eec6fb89d31a5a2cac35d881513451cfe20c80fd0b9e1cfc35186bb175a2c8c5a88df72162274c28e85531a5a2b3c16387c08e7f173c35d89bb0e7e2c9457c8b171bee498c4e985531a5a4ffc3e0473f902a1f044d789ad1a92329c6fb8b0b0e7e2d4a4ddc51d2c96553a40ac2bb058e54344098abc8e7f0ecc33b90b513d5106601a8419178a0d4c5cd4419ac9a30cc01a835390820d4a01ac5cf003a00d420c873f178e2ca45e28bbf1762522c4e98ca30d4e2bcc3528b57102a17942f390cb16fa2dac25991b315aa156401e83eb0c3e3dda39fc419006a173c00e89bb17862ebc5e08b272916274c6968be9138214748588b690a421cfa4ddc419006a173c00e86a30d762c8c5da8b3b16a2522c16089d31a5a30bc2f290cb16ee471c5b24815803a214c7bb4419806a2f3207ec01d173d00d62e7801d006a10645e18bbf176e2f0459f8b270faa03f469d82c1102a2da220cc0350b9e007420c8bc9178a4d8c5958b4328d60b044e98d2d173a17945bf91c716da268e3e086bb0a3a498c5ac498f8bee0f64a7e4623966614845984419806a03f42e7801d1eee214c311861b0c3e18542f285e70bd6263c5108a6b155e2dac5dc8bc7165251a45a08b7d1e062c3c6fb87d50e82) (ReplayFast.packedGroup 6 0x359c3e98ccb135e32d46788949235e135444887e10fca089c227887b115a247c776837d08e2108c3678e6e934b0d14976801d1532003c6d380531e060d840068ce71d021f4c4d289b30b2646fc83d49a5868a4bb44d28e85a5be3ac466d93a699cf0d1497689a525be0c9495d93a6934b41ec1a292ed001a26944d3801d1532003c6d3922d064e0ca467387d90c5e3a1441393a69d0b4e9c3c6c78d1eed339ea4b834525da48b4006800f1b4e014c78182cd003a2a6425d836111fe359c01187c1135e26b47378c0b11fa193c3288c8b17e2216c0658688934b003c6d380531e060d8466589af19e20d14976801d153212ec192800d245a0c9c1948ce70c5e41ec74289a5236a20c467b8ddc99cf003c6d380531e060d14976922d05820d8466589ad11fa26bc6a48cf1003a2a64006803311fe008c3bf91fd1bba322c77e907b186f1f4c47f8d671b920c1c5fe85990b2e0a74112887a868b003c6d3800d240e0d12600c4bb0ba604bc280838308450d161a28e81226a34b40298f03001e369c00688ff1ace008c83d8959859a08821a2c00d13524e9c1a28ddd12b248f49d5495980a61a8c7814345801e369c1959135135a329c8a68ce70ffa0d146d3832b001a1cf43c18c37100a173c3eb8c0112b1453689a89ad194e0034019877f23ea18bc349873d1db144d60298f03001e369c91682c100a63c0c1b087c09b673dec4d94c379b4e0034903880a801f4e9c00792df1b66257e0298f03001a00cc016877f0a7e31ec6ee914d24b5003e006895f001e014c781800d00661dfc35189638d2a37724afc28d12be4bb43bf883500a63c0c0068033005a080c4b196730d5237743b2869292c7129c20787b30cde4cb24afc7fd00a63c0c0068db312be269c7f389631bba1e1c895925a92c700344af89a71fce1ff4019877f226a1a4c4ac8c370f05257e6d987fd00a63c0c1b0800d006600b43bf87cf199626b4653896323f644d434989590e7a200c2e7895f0f060a3442484a723e654643d984650775257e006895f00a647dc78151fb805a507c1468849094e080cb1281c692c736cc0298f0306c2332c4d68ca70f9e520c6ee89631532174c40186a30e7a44ac9d549639bba014c7818361199626bc6a4800d219626cc4b1828d24b545b6019877f0d2936ce00680330efe1a546d951358ba61f5c0298f0306c20034019877f199626b46539599100536ceb398ddd00a61aa47814963801a00b43bf820704060acc16d81b120f6396c4b1478d90da44d21f3c9250a05014e029907a8223073c70140539b664b7c3c692ed07ce369c9d3800d11fe00b46b380231d6245b441c8e8100a648b4adf88110146258c170855b0221014e3c692ed274e45b441c8e810f9e0f9c6d3800d00a6003c93e89a90656467c8fd8804a2db00344d4800d00a6003c3c692ed274e47ec8b6918b12c545b63c692ed07ce369c1958db325be4e9c1b0800d11fe359c01180c710fa204447a8e49134e24944e991df1db22564a2b862e8f1b4e9c8b685570f1a525ea418ddc8f1b0034b3980530f1945b66c793a687cf0f9c67693a69ffb477c2e98ffc9d5f12ec75743e7801a4e9c2a689b30aae156c42383e69d5f1f5c2e98eae87cf36cca418cf907cd36ceac98541274d014e0068033005a57bc006805324164b7c8b68963001a36cc4d3923d274d36ce6d992ed2bce369c916800d11fe359c011881120f545b6ace8fb500a536ce0298eb30a9a4e9a6cbd5e31e2d014e006805312be520c6cb405387da41ec0068033292e056c54c89b300a6163c2c989a7106e48ea029c00d136600cca4b815b153212d46ee836122da269c41b87231b6657dc3ec8052abef314caff4db38e46003432680538ce218bc6d98052a2db00344d98033292e056c54c84b5245a3774af38da706c20c1c3e995f70c9a31b431781b121322ab41c9916cabef579cb4e8da6abdf57bcb3955e78efe00340168ccd2bee59cc00695e724fa57ec35c895eabf700349ce55f7801a00cc01695efab864e9aaf3c845274e577e2a687c4abbb154477855c38aae4532adfc32b056a3be24e7c32b060e273a268c4d1054146162e99184a40702d40cb810c92bb49942db823d23f10d8628e800d006600b4a418ddd06c23c0c35486a324050d86a418ddd0a3a0034019802d1d6256fc007869b0d4a1a9cacf967312ba5c6c2088413076626cc1b089630a464b7c30c94acab7f14743e2959d90864e9a901d3ab2ce6104c25393a699971f0466592511b4d332e159800d005a1dfcace895d1996480aaced00f20f5566639e869298eb1c8c63a4cad8a9632b28fbc00d0d5e47dc9d5559580ba084c9404f49907e3d2225ec4bd0ca639baac9c00d00663ac428b558f817a1452ac6c4eb08c6389a68ecd1d238d34e629f8d3888bb1174231863eab17153c6574f5d8b6a3d72aa5d6832a964b9a620cda92a521da462055798a2205e47ce54a59e763e740bc8516a5d30f647308d51090253f2960cd611aa2034c97451a185a60a7a7acc3eb01063f4431c8641029206724c5c8470aae507244dc051029e118c1c694a500c50e5654b801d156d02ce6788cb50fa612d48d887e109aa089c09b844f10f62194027889b1222262c1ca91a101663d647ba8e6ea343001c8d083a2872b32d425a84d5089e1f4c4a4839f072a1c3c7ac80b3013a))))) (q (q (q (ReplayFast.packedGroup 6 0xce4011511f8d22488c3c150598a3614541ec8566a0631abc5c54f0182f63c02679c741177d1156146820080fb01ec03e407f916a061a03ec07f00fa008a0c6c6e10d1d00c65cf875d08aa00c40c68715094a1eb20c6cbc708aa20f40188b2d10922d141608bc90eba383481886f30e221c5c5d5818d24f2481c5b789c51a5a471c35a8b811aa22d6a0c6cb2d10922d1441e82c1223a00c470690310de61c5c63b87a30eba1a3c0c68c3fab6e008a0c6d11f23e60634679851d0c76416461f8b80a3e7047c2c550318eba1eb4315861f093e008ca22951099e71f044d78cf1179249cc8184c3f8a3a14842948b6f15b249e4a0b40318f4a1d7434882890eba30fc03186e9085a00c261fc2890eba017c61f91f70dd130fe1418023187e017ca884455965a1d745e391f304d60a341448283168a0b048fd806308aa008c6db849f17021ea43798713179233cc8fe89b910e248b479d863ea45b2d140bf959106a147f64d991fd032e2b62679cbc90292481c67991fc88ab1d7422a8690a40f163c9e092730fc147f63e091c70a3a2dbc93c8642a3f71c5425287a888ab47cc146828305121d740f881f323f61c4c6ce86e90f521fec22a92aaa3f72f1c5968b45058207248fd8bc91e4e26bc4d68cf11a92302c8fe86f318ee1e9c0c68b13240e305c5c0858f20b218fa903cb2d24ea0ab405180bd018e042c56c51fd8eba47f28fdc75d23f647f637487a908aa47da8fdc51d18ee1e9c0c686410c8641640bc9279029a042c9db51f3a3e62f1a8fbd11f204547ce3ae87ab0f62129c388916d9756453635a8b5aa26b4ab419c8372a23f495c930509783361564471507b8ed21d9c01145638c7e18f425385629e07174c5c74eb1908231bc1b84e978b2221ea742cbc5180e2f1a740d70f1751377641a92309b97180430183d91d4a008a6decb630d5e2da26dcc25d223d36ce2948dca9a3f152c8334c51896a3afa5f6d1d7191a477a221c7cb056629e4628935b16862bec6c78b451582347c2218b351b4e0e2c59886710cee1bcc0d8918f17da396a628c7cb1b1e2d149ad8b430f9e2c5453c8ac10566314406a90451666031c5a28ac11a3e110c59a8da71ffa148c59840d59dea035428b4da7875a4bfa68fc443080e168c6574c51962a1f3c3ed87fd0f960b843e286950d1e2b0442881c90e7a347c1568e031c92274c22188030b9e144c599921d293a101c62890eb1acf017405b4d1f817a145c0638b329a17009c01482ad147d339e4018253100d332e16d8d0a9917008c2f98e9681ab17c406a4c3790722a667bb8cfd0b7a0c743fb49dd965a487458d49b38a521f024d4c3070a82153458d8b19145e553c58e8ec5138a46c24d3c719134b1fcc338896388c627724afc54126b523fe3fb85bd111123c641c878c8eff1194272477d96be2da458c8f710fae1d1c7fe462f89ca13a4232877c888701fc03e807b00a50e6629d83d91daa0d167e8971a86271c041868f8a85db166c37f892c80470034011916d1bb907462a784e48047008c93e80530d563c0a019c7d911e100b638c909680470034019877f0d2a377417680531e060d843e0802d004648b2016c00d005a26cc1a28e8525d9008e4d68c0b20f6014c78189a5001e369c8ab81d52ac623f44d78d4919e20d14976800d05da0744acf802d1366007454c836111fe359c0118df319163bf46248c371c664e9c4d3862f104e36f2176c00f1b4e014c9288f0283a30744a4186451bb907461a292ed003a2a64758800d005a26cc0e88e8100a63c0c1b08ccb135e4e9c66d92df09761f4c73741d1801a00b46d94161846e0a4a016d07b00a63c0c1b0800f1b4e48b416087c1137221c44d68c0b135e352465a834525da007454c802d274e16542c884b5134a078c00688ff1ace008c8ab9563043e21fc4618161054213640d381bf07320e7c065967312be4b7a0b0c34525da007454c802d0b2a00346b388ff0b2226940078da700a63c0c91682c106c21f044d78d49137221c410f8c21116e26b460595630b26269c9d388270b1e02bcac48d1f069900b600689a920f6014c781834525da007454c800d00661dfc01687d30fb2269c31791fd03a24e02016c0531e06003c6d38361005a46fc740402d801a00cc3bf8963068a4bb40078da700a63c0c016801d153226941b0800d1ace008c0b0862f24b60746412875f003a1c4c40c8db91b9e0bb494b4161896a193444c87bb11b657fc4a688f7197e15c48ab90630d3a106c1be81d30d523fb2016c00d135205840298f0306c2003c6d382c10f8226e443889a5069609ac4d78d49001a00b43bf907b2e460a720b0c0531e060d840078da705821f044d68c0b135e32d41a292ed003a2a6425a8e55001a269401988ff1ace008c3bf813703a205843ec82a9055618bc0b2809b23fa37740ea81d320ae174496f93a70d52257cb39416186c20d14976801d153212d40298f03001e369c1608e55026e1f044d78cb509aa26b46058ce7134a003447f8d6700460c4c1cd81612ce6174496f895f274d07460078da7060641ea0b0c4b5196a13544a48397088615e4776809d02c222c468a885f17e2074415443138582395409b87c1135e32d426a89ad181623fc6b38023062621ec8ab90471cde06bc1c08c1c99cf0d14976801d153212d40298f03001e369c1b0800d11fe) (ReplayFast.packedGroup 6 0x428c24692dead1f151478383d910a2203c3e58519259e034c1715681905e38c2b3ec81b067e008ab3dc19b10920ddab3bc33d06e941f657786fd15d50c7e6ce831f20f959ce0cd85590c85548e2db9522acdb2394aca8487241d12be5178b02805b00b4257565d8a82363ab2bc7cb0f8e15044284345868a144a730c5451cc20f646a884812e3559569218570a0031fcc80087f4a2631cbc6ce43fd87fa44c2b21c1dd2b3d58362f9960ca73b40343e382e3207649ec9ce83dd26fd58f6a978804ac4b2064ade9621891a181a148c37106ee096414844af8e32324c3f9814f095e018a84ad6510e324aac33887f9272e07d484a402d8e3e1fcc62b8463005958362fa8022ac070eac03e55fd891205e4011492f925e236aafdc54d18f957de90784870dd5369e5d595ef175629f403e8da70a9a2e7aaf7d00d2bcf0eb403e55b7ac964032acfd2230d2a4dfc80654ff8ec21d8c011535f93862e7a6cdd0f70fc1170e322864b03b110265698b2716f6031c2918bec84032c0c57d8b1315f22c0457f85d30b263fc20b9ca65166a391c58e41058e221c4c3b1875d0f2e1e6c370810517522ecc0f0932d0d4201f457a82011b3653fa082c1050e261c443b1875d0f2e1e6c3af8761004605cc3708409176a2eac0bd86f3067207842c6932d00fa49cc3508af70b86366e20287c48b872c4c5a282e71b722ff45ad8d9b138910265d581e10f8e4cb45e382011f7d04163af875d0e2631dc38886e10ec61d84011871526be05b40bd81730f361e5c39e86f3064a1f3cacf833903c21634996807d020a1f1c40294f313a2163c67891e70fc62e6c34e9374820b04143e2840505c6156c2aa81090b860542202c2e1040601042028409072104163e782e505ce53cc101858f020a0542acfc73d0de60ce43e783251676201458489d119e23c7aa7fc69d17894d7e0b6817b0e7a1bcc028935f23ce0c04adb8b9d255a49cc19294ff211e567aadbd27306020c945ce87e3137e329c4028bab178e1a745da559f81262eac5da8b9116de191462854ff9e3a3f5ca7f559d8dd6121c3774c3d8ee230f2ac9c6eb0de2116c21c557f9fca34eaa88c81710323c4ca6ec17b004538661838e18a92f0f8479d9132a9072dbc8d9c555230b0b7c3e54fe99f622e7a7f1ca2f1fad3ec641c90e09d9f1f0c4e04ce196aa2d3c34d8b5083eb2c142568a2f0b8607d441194830b1e078c5b08a5717062cdc2b98b9f096a5be456582cb015e33844e989d91d8a3f04724887109ae422c58f92cd06565cec68d80bf1132087c42b81c918f62e52670ca2f0b86520c0fa8837104612b459b8ce1173e2e642b98b4d163e0cac402873d0e8e35445ca4ce196c2163c51785c3290607d441b8823095a2e0c2b984b52df22b2c0578b37173e2e6429684d71256525c58f44ad895a2c12474c747243912b65b08a2f0b8607d44118f2f106e520c2c78fd714ae28345c18b370ae62c7c5cc8b73173e187415a9185292e0cac6a38d3b019a032c0d788e113a240cc4a4910d0ae204641c48fe883eb520c51785c30b1e23a40fa84ad1e5e2d8458f9631187512b65b087c50a3a1f1c159867b22d6295c5068a9b17062cdc2b98b05163e2b2c5cf84b5065654444958ca718162424498880d259a346c7178571035e3ec467041f5963e07d4256962128ed12b60fa8b61145e170c2c784ad1e0e53745c18573160a2e545a684b52c1a54445c9892b1262269c3268b96895b2d844748a2f0b1e3cbc61d41f596c228bc2c787c70f8a0b84abf855f2b263b3c8d9881910361de430385c300f60f4c34a8fe303ea171495584ad1cda3c8c3fa51b386860d0401187791aa612243474ecf8ede3b3c9f7917702f6360a61dcb0516e62b2c9228c3b2365564e5178b9f17062c145b98e29159555fe51787c50a3a2d8447494830b1e565c5cf94ef2b262e0c3eb880713a63b14abf55979aaa565caccc3430682008aacbcd5510364abca8cc603004523a65b085cf145e170c2c79519102e206c13383250686008c3bc8c4f0eea23a47978573160a2c7c5ca8b99172e2dcc32687bb11ee21f43528acb2c422d32474d4dd11d2564e25a8b8291d355fc65f8573172a23a45cb518995922b3c8c48ad0ab232e2c5d79189176d55fea888b04aa332e7c51785c31fae537478394830b1e2e0c25a85d90bae1f5c52b8a0d15362cdc5828b1f06560ad4a88892b126a302ca4b8ccf2df6455c5cc81c92cda2b2c020973b152202fc0d88301204a080c3fa8b950f361a42a88c4d7015e58c456554dd9e0e14748b1908aa92f0cac6538c0b100a455c39e874703921a445ca5483945e2a342e15457a55a20eca6e52c58632459c760883b0fe21c7c96254458a9a5106657807ca83f056c5b28b871c52163c8b39328a82f0e7403e4295860e0a5287dc52321f640da9f4d36328994ed69da8bb2a3732b8c5b186a116c928c66e6918e814f12d429691af09aa28c405680a723714b6e4249596a02b193c80a496da5b602044b653ab87a64e9e1d2840aa7032b4c2948b7aa5ef0f7c976c5130bda4b7e28b95790a254b669f48b7d15aa149c5ab52bba4f24b6294bcad90e822b4293ecad30a5e2da292dd57f1735495ea208022a4a33cec7ce522da5ee2b545b5852d16ad40c68188b84831b116c930818ca40f05e492951fd8ee247de3b98022a3e7)) (q (ReplayFast.packedGroup 6 0x2cec59195bf227530fe5178c3f05c24d340fb9616987f07dcb0b8a2f052b15343e5427ba72a0a54b1742058a76338c3e582dd10a107de5178c3f03ee18d42a685512e1907de5178a7d187e1544020854d0a76182400e819d1b2608143e1827b03ee4da413d5487a0f61a4a9b4c04104060a2494a86911fee1a5483d838f211907de0fb8f83a65a071c030964884f7010413d8203038e017400e8b9d0d223fdc34a873d071602dc276858f28e24daca798b4d28721ac45c9427b84f654a4149427b803a09ec88f42058f8e08144284d93987e28bc53e81c90a9a2c14304854d173a081c58f8b370a9a182400e819d1b2623bc7248cf1060e56f43f1832b2e6253426c9c2ad1a36364a103cf83157e2be41658b14840b081c1028289038d478657d832b162530fe61f873d145e1f143e582dd14fa182400e819d26d22e74428907b003a521c2e7817523c253c42c793ecab7b2d145898f5b17f953c63f087e5296a3d6c7389374a90f048c9c3c58d270e4bfaa2ac07b20f54fb699184e4a6d330fc5178a7d2aba57a42d1908927da162a61fcc3f213b39ec3474c3f945e427491b8c3ea13b29f400e8fd50bca168c84e4c3f945e29f43478c3f01064dfc97f534daaba57a42d19580a2e35a646a84e8b8d2207c43d8423597fa0c1c11a8e8aa1670214a78419f86ee0dbc0b6819e8c1318245174f6197862eac3598af69ae30f7c34746098c12157c00589eb90722e62306c0c70c39182600588390b5a00746b8853b0aaa42cc4f59443211218248ad860d22e202dc90a805d1ec142ce0058d710aa214ec41c85ad0abe00749918121024656f486285850c12181ca4384890d1e5ac45c94d71801620e42d691670abe139485993230242048c84481a12b7a51546b893691e624d34b58c69b2da94da6b69869b26d135c685985ad09ca4c8c84480f701f2002c41c812322ce04840d08d7124a551562d684e52646048c0058839003a4e24a2a838b24a1586e1d2807c833b067400e9363001620e42b955bd876a27eaacbcb3d0faa2d121accb0b0faa2c4a005ca2f001615541ac419dad6232ec411819d1e82565c95792faab2f5ac465d8823033a3d041a092fbac1a15ca7a0c81b1aa63d04791c343004532ee7b7959717750676b5888232d6e586cb588bad0abe208c5928cbb16ce515c58596c11efa462c79195bd15a20c941a18341033a008c97d8be3090215047418b78ad83586c5cb4cbb8ae65ac44118cbb186e2a94b818ba2ac375ac43ec855f10462e1cb60961aab7b157cb588823175a586c40d8819091a56f401182612db24a9c34d8ba2adb3014490496c5824a0bfaa2bc8231a4e3b0419d846728ad21769538db50e5e2172256c3ab153212b495356c18fb21f445c7869b170a5ade54c8572ad634a845de87d91721044633e8afb15b62c4c82f832b022124ce1648932a65f0b249978bfead5f33e4a5956ad9d565aae6e68dc8ad2f0c243f2563395d21ae45c9560bac662b04b058abcac6758cc16782cb15bd58ce57d82d515b5586e5c587d9176d434e30090d2ab2f1f645c7546d8eea1ddc0115303961a51b458352a596d22b8c3538b64a41714ec97f83ad24150eaeb7c807d07563d462a283d10a26145c0bc8f508757157c4af83ab28ed3e0eb19961b15f50eae03e90952456257c0fa96f90abe0f7c34796990d2a3e0c1d592a4a12b208cacb43aba12a1c641d58dbf2d2e11a2952d2a50f06020c76852a5a606521a8a4c41d254932ee2a68cbb0f9118a655d839f22910c7e314831ead4716ec6375619970e12d45b25229970a12d45b15061958a12d45644c8fa452145a613cb8109762e425f0cadd0d722c5a41bcb03096a2bfa2afc8370abe48ea33dc08301021e1a2dfd1d71601157e2df872b0e265a8c41b8d431b6a157c3cd867b10321f1c1aa825903ea0a3a33dc5bf0e5636d4b5187131a8607d4b5185bf0e261cac6a18c270cf636d441b8be10b1e1f1464793411e5e58645898b91177a1f648305619a6823cbc9509061160e2b6c3508b08a0c32e4c8dc88db197e147492295ff073e41843509618a0c32aec2ae8ae0991f2b945ba86a116ed2f862df872b0abe20dc3e38be12a520a3a627d061160d19ee2af88370f8e19ec31a8be186aa1fc233dc5bf0e5636d4b5187131a8607d441b87c50a925b3a2afc5bf0e5636d4b5187131a8607d441b87c72d4616fc389872b1a86157c33d8c4f191e59acb5580230c0e1db45f056ab99ea052402882e32d530cfc1b94c8f906e157c62785bf0e565a8c3898d4319ea5a0c3b68023106e5afc0bd949e989f3d0c627455f8b7e5a8c2af8ceb0e265a8c9a088370f8a1f1c3958db519ea05246138d4300a21ca42a2855d1e5e3f5c64782e325420dccaaa9135064a008c24e87b10e7a3ba2647caf717561a845da455f906e1f1c3e285bf19ea05240a1872b1b6a309cb5187131a86014464782e306e6157c2a296a91b6e5a0a2afc55f2d521ec4200868ead530ce483d4c8f8f8a14743e38549207603fc797927b00fa0efc1ee96830e7a1d9483d8fd70c0a05f419294b3191e4a847744c8f8f6a323c81f4a5594aa2dbaa0fd41f159d5a965bb85d3170d444e8898b848b7f20dc3f987f5255620dc3e380612c1216ec2df845f06be07d4b9056a38e4620dc4d2496392c61fca12bc26504ae1eaab4cc54507b2) (q (ReplayFast.packedGroup 6 0x58a459b941b09ae135400a83930cee06c45b98a57160a2e545a68ab1060e033a749cf2f267230ac26b4c2585ba58fc939908f0f9614746128b9d2e42559c3f090a5137e2b3c5648ac715b2329c4744c259fae49cc84780dd184a3a4c3f04c25ab5635349da43b78e320edc5ce8e9d2df21bcc38c810128ee0edc61286031ea1309684796f924e61f844e28ec51ea20b7472f8b6121162b2c5c18c25235d3d4684782072e290ede74e96f9076e110e7a8807c876f3a742a094772cba1c643888cef2cae2704159810124e65be438d86f3076e19dc0d8973708865cd2b9bcb2b16da344cb9e8d49209d110e11a8442ae6b5c5ca635731ae7a2db21dbc541076e0e2c06a5477a0125c24a3b556797323f5c5c18b95169a2dccab38b9ea8ef581c3889476ae5f5cbc2e9817316055cbea8489d313a2328c6788dd52e5e149c57e8bfd165d5cbe55e8bfd15815c8e2938eaeae4300b456943e79e5e2e3c5958b6d279a2b5c5bf88f5018e148c2e983e6ae3f02bc29691aea98f2c0c82f94c715fd3a4e4df8ca71d255c6e2c98e289a27344c5e45717a3c22be2945ca1d14ce2aac5e08bc3005a2c345698b2725162cfcaf68b68a117422c5b0571596c22c145658b37015e38527e9cfd30a253a76388970f248d09a610a82688c0720bc74497111d3a180c0295711905e3a2440b881b0eea0cfc029570fa01a5c2e1d3807caab7155405a955aa81b2ff45825405816a15540864dd5a81a50142818dd5018e2b0ab84c5b92889322e416970706860d046455707905a206c40c87772c195c0e2e996f596360cac59956e797662c8c59d8b6526525a947f8440988122f0aab9d32916c910265b48409171552263538ae6a1cb40ec6bad6d710a12f4e9f796b087cb145428d853f07c9058e25985211aea471a080c1012dea28ba080d00902421c7408093c12ddd04065cd96f52e060074b7385cf20121bcc0808bd32c5e5c1c87289c51a5a058a5e9d3a102421bcc5e9817b2912320cab98022a91315f42c7801d00fa0bdcb8486f104ce52225e9c301003a1bcc17f82150dca01f42c594890b1e5c22080c71120125b9c38c801d10965c0cb7a81210de60c94080830105fe1b9403e858b0b1e2f4cb84821529115c265e587c1135e33c44968b9e97a70acc9d68bd282035c0c3799707138a34b40808b04ae0f15cc3f141018e225b9cb8196f516c21bcc61785cf2e0e1f3c7c589c5137e328c65388030e7a0402b83c01d21ca058e9c187c082031f3c4018ce717322a6c35d874d0cfa4b0c52b8b4d1aa22f2c5f28b7302020aec0b18edcadeb4024090871d2de95c0e38c8b9cadeb4a54b77c58b086e01f2b73d0090242334c03e56df896614846884ca18a4212cc65091c6a7af0e9c9eb56b78336156431d56b180461dc46c153ad88ce0dc41b78149046e018a1bdc2a109b20dec8325369adbe2f0a016d6b1005927ae39e9680805b2c9cb7389eb2d6e2f0cb7393ad16d24da40ad8b8b096a2ebc3e682b305c20b7c5788b3f039e00b2b5bd6b72dcf2e64b138b0d1b1e5b9ab46c5d32d1a475ab73cb3f17864da49d6815b17162da45e08593096a2ebc5558a67143a465c4e28e492d162c9ab22c0b50b5e13a29d6ca7d26d22ebc9d69644a4df2f043e9926f2dbf00745c556d9a18a216490886e8a75b4eb416f855d0f9a5b7c9d6d629275a15746c78b98a75b2bc49b48baf164e073c59f82bd275a2aac5338a1d178650e4586873f8e7e455a725c2bd2db1310e7258c42a75b4eb45e0402d8fae346c4778e6f006619145db802d17495b56b6a831b10da36d43f956d58fee170444456998fae55fa9d6c55d26b62e629b4d6d5080e5b9a277c0b509dd462e27b962e880f462c5e187cf2dde5bd4b4c8b7b080e2da428f8b5526d23924b149439275a4c7cb80c4f7100d5bbe53e96d523161f6cb7a8851167e2f0cb4c8b7b161a50e4b7756f5adbe5b52203cb99080e3b14b6a884710722f04b7a936996d22cfc4e2918b161a0c1c8d89368adeb5b5441c8bc1108e5bd45864407880e2c32b7ec06d00de1d6a203d6d5080e5b7e4238b98880f462c5e1969916f62cfcb6f8ba52dfa2da42038b8b1732156c9ad8bc1287241e2203d18b080d5bf653e95eeaddf4eb4b7791d717155b7eb6f96d516d25b9cb7acb3f14fa5b548c58bc32d322dec3ed87cf10a25bbc5c585d3164e4eb469d56ef8aaa462c5e18aab14ce287487580a32b7e2c9ab6fcb3f23162f0cb4c8b7b0cfa03745558a67098a5b7c1cf96ef178249bc9b483070966174c83c91b106560cbc19689c5137e328c6888edcaddf27acb6a56dfad322dec25996d509aa5b7cb73c9eb17815b7e262918b0b264da2b6ad6992daa4e74b6f82e12dc340ec6c856dfad621f22b6cc1b925bd5b56b138b98ad63156c5cc518bad62462c5cc56c1967e45a45fe539d8f8a58c42aa939cad6f208c3e256b1905a2e628c2c5492309358e6b1829cad3315243e582e12d1f1524b4752df84420c1c7e1425f84be525c6e083df25bd5a3ea798dc0ab7b3724adf858f20dd53ce1ef927a950b2a146e454f19e0e35446c788232d1d53461ec8d510d2a1cf4b8f539582f6544a65cccb924894da62038b8a840b48ac1025053a0a62e529a6ca2f0a9a31f461f5053a0a62e7a6c9cc3f03ee28bc304937d0ea228545518a5f172a1534aae90c90146) (ReplayFast.packedGroup 6 0x4d0469a977503be5df40ad94eb2452164cb7480af126224ac8d784db0a3a51ec1c990c9094e00fc20a41df9a6a29a42a690c9007e41f45d088450de6338c356977b094e570c0ef848b0f514efe9df92fea44b489494e51dd806e514a69ac7bd153e284452d8a690fb64d048ee8fcb1a6a4324170916316720224415815b24523d6cb0996e89a6b41f43ed9679174229a47e58d35039e0b7cbca96e92f2e59ac7ad579796721f6c7e58a9f1422296ca17873eaf2b1f6cb3c97950fb659e45348d3519fe2e4abcac2e119d534d63ed967914d234d47ad882b0f9247762ad8b929a6b1f6cb3c8a691a6a26846754d35974241f43ed8fcb039e5ddc5d1942f1a6a384a77ac6f314d2143c0c988491dea1ecc321828b24f13bd6534907d094e1b04bbd45118fb61bcc53482d92cf2129cbbd8849249a1b0483e450f909241ec8ee851085b30b1cb1397532eea5df453496e92ef21f6c7188a2f1eb653ac2c98e291f950b1e53488490fb61bccbc88ef507c21444163850f05b21f14b3c42d994d21bcc4248ef507c214440c9979107b25dec163850f0c82129431e80d305b25e4e93c9463851644d2163c7db07b25dec1ef83e10a2a518c28e85430a6e59e41639774917b0cfc97142c78fb63f2c16388bc9deb1f6c3798a692f223bd4b3c851b17f6144cbbd85430a6e0b62bc8c8490bda17c428842d9aeea29a437982d92f2221240bc85ed0a215e4653486f310925e443b391dcaf231f6c7e5977d14d21bcc288816b1e025e4c6d8828d06e65ba41808c4c8a2341ec01182850f550b6689787db1f965dd4163977d0a560fb453486f307c20f7c28882d916725e4c83d8023050a1eac3d688491ff212a43e0845f135e161cbc85793858e5df429588bd8f8226bc45e979085b35dd429882d90f8226bc8978c032f235df465a8ba30e021f4454f8a1114b61f6ca7592290b263d1c053578faeea5e341f08515172617c4bc4578d8a2e144c0699250af17117c25457899c1a008abc3d07b0f595e1616696e8af075e045d1870d18455e0638086fd28dd5dfe2ac921e9ba317746e8577996f21bf45ba5777aef241f4bbb96e8aefb2d9c37e8b62aef72d4c37e8b4eaef32bd45889777856e3f2ab74d6e9160d5dd656886fd15995dce1458062903b583440e4e3190661d94718577184ae0772bb7c17102495db62908f26aed714dc1f08512ad53064cb54576985121ecabb3c7271abd5d968e58186aec70aec784576186562562bafcca923ad5d762ec832f100d332e0cd884919955d6e18391b089a719942695759815e5ab21a2c5451e0e0f644238345007e5d5e16e87ca9cc3397c73082dd007d5d562ad935aaea715346764c8589b232140774d0f8bb6343a7c4c3d91f115d469228d4d11d15d3e0d8973aae9b59a46af557b924a40da23cc5ad26aa55ea124c47904923bf2abac42d00f9350e25a87d30aea15c4aba811900de108a007c28d094e44ac3d987130e461cac67a8d4325b606642468fad06e6099c007574b9ab61c8c63786730ff65d260e08d9cae8f17c40698d38a62b0b6c98a57458b3a02b472a57438f2a1aec24b5741a38e26bc678859b1942113c496573991220bb443d84f91f0a201278cc32f1e315cd63a7972f865a2012059ccb5016646bab8ac0a905415b9eb06881aadc723340ec56bd96421abc5934c139826558ab2bc53924c542f636c86dd0e8a1d0c85e564f8a9e5102aecc5b524f2185430b9342a8a7514c26b525f857a497a39fc2b50e7d559e3fe96e29eeb593c0b1400380063dd2a84c7fd2a1137562788dd4a7d31ff49f4499d803a26724c7c2c9131d318e0ba8c629c330b2c70c425584b60952697cd2f1795553e3ae8e0e82b316dc0ac4e8f9d1e01f2a5ec76f0dd151fea4d8b349b9b37348d8546187aa151c28c53b5857e02bca5e539982fe18ea986c6a30d562bc2798c0cf0e321c445e0930d178935be9398bc92bea344c4024c598a6e5102612c3b314b1205605a85b90766139a204c5d5019a4422067c10120121c6c38c87110de63a74a3b83b7019e3d44939840916222ecc5c78b6d16fe2f24afa85d3243a274c651946116b2262c5a18d13165618741f380bd032e3cc2204d273081200b42ad82e12c4e065c1008815007a30940d88677072635bc5c8939916de2d142c98c5917f935be93996e70e8e35bc5fe89bf194e201419589dd293930969398a852dce1d1c6128d6f966a2ccca4d85d31ce530965fe89c5137e3f046538ab113ba2c72542cb91165a2dbc5a28593056a2a1240ad25301025af2204d2730812262c9458201184a35bc5c88b8115b220545a24d6fadce1d1c6b78b1515822cd4599949b1c5135be5fe89c5137e3b1465388050656553c58d4c2596de2c64aec8b30881349cc797877d184a1024423928b04025b9cb978b330e8e2b1c58d832b060e31c4402477d96de2d945ae8ac5168e149c3be4409a8fe30942048d6f16e22b1c51880af160135be1928f2f2e5e0b740cc8d6e881330942049567276930967978bb517222e042c98c24aacf559c5638ac3159e5a345645567815e28c45c394c78d4a2d2a9dad4c716253d4637987110e32040474e9477076e322c0674e9396222db45bf8b2b1d062b5a612cb13165a2d6c56c8ecb078a24ac47e8f16819f15cc5b08c25211e3cbc5ce87e1138a3b147e08e9301ba)))) (q (q (ReplayFast.packedGroup 6 0x59e423f977b14d2148cb9992852ef148963ed82c72cf229a4912866b2ef93d6684484ea83fb07f47ac52258fb60b1cb3c806b098a056ca758593033a077ca1696e9015e5aaa062c4bb0baa031428142c780d60b1c94e40b38b2602ca163c2c72e652fa630088ed0a1a008a163ca6908fe5dec3ed87bf1eb60074a758cbb03be50b437984a710623c2cbb487a92c1a1dac99e80232efa164c16387db0f7e3d6c534883108fe5dec253851d0a5e19040c897748f7f497491281df285a1f3c3df89ad194e3b4c4da8973135e25fc03593411a0a5e7434e8ba3153e4d443808e131eae0cbc5f4887b2f0644b44688fd588e2546c69b4be983be50b4912869d0f9e1efc4d78cf111222fa23dfc7bf2efa3f540ef942d244a01ac9a08d050fb61a7452d8a9f1f965ba4b0984c92b7d49760ef978528593f560ef8fd528591efe0ef942d0f7e3f56bc287c08f7f1efc912869d1fa948661e893a69fab13145f4c1df26ea5ba45d1870100d64d4454f8a5b285a48949a08d052f3a1f6c7e5942f2f2e584c049851103a62fa223fc06b0fb60fb423f92192cf13bd619794de9da71d64b974d7ba4ba1f9223fca6908fe5de463f9732999b5be47ea447fa44a1f6c23f94eb0d5a41f49a6973288ff489423f86ad20f911feb9984bb0fb63f2c91283c5033a01ac9a08a6919fe365cbba41df8fb63f2c912847f2ef61f6c77a967903be35ec29d9779078a155402097750a3a5ba4a7c8a690d5a3e5c83e81c9199935ee23f87db1dea59e4534806b219233aa23fc7db1dea59e40ef95dd14d1077e3ed8ef52cf229a40ef8f5b2e662114a2c960d1d35077e3fe97330fb63bd4b3c8a6903be35ec4c5957683bf1f6c77a967903be1bf40358a69134211fcbbd4d7ba0fa1f6c77a967903be01ac53488450de600fc35c977b094e35ec2ab8ed30f523f443c354f994d21f6c77a96790b9e53e4b9981df1da65decabb86b920f953e63ed8a691dea59e4912973303be153486486a120f93bd677a97328c031804a8c545390920a348e5533da4f248e28e5c4a70f653bd6534806b2396129c77a4fb38b323eca912c06b28a5472e534884900d61bcc9124f27894a4ab277ad2192ef535de8859278998f5554ae14907a4f243ba34bc76d0f55198624f94f888ff1a7c5d642d99a062a42035c2d90fb629a403596790cd628ba16cc7db1f9629a423f87651eb641ec0a9873d00d659e40ce979d29d61a5ca1688452dd21984bba82d9138a274c4018805243a175c19897792f06338c404977c85b31f6c035967914d20b64335d5fb2e650b667e08ec50fb601acb3c96e91f960ae4bbe82d9015e164c25a8e5b0cd6136a330c7db00d659e453494eb0d2e50b4422847f0eca3d6c39e819d2c4e3ed44d08f932efa423c16c97792836346433089d124391a5e3ed8fcb14d211fc3b28f5b0e7a01acb3c819d065620144e88cf12dd20c1c8cf91b118e241f4bbe8a7d2ee911fe3ed806b2cf229a423f88432e6511feb9987db00d659e453486f30f523f2c23f8f5b033a57ec253977d145e5ba4bbd94eb096a164c34b97750a5a0ae405791af125624d47628931199e271472d91970cc6077ca1646978fb601acb3c969114d111fe53487db00d659e4379882b0f5209464158f4108fe5442035c7db14d25ccc0358f5b0eca04de4188f132c1a205a035d733026e50b43ed8fcb058229a437987cf285e01ac04b8f27198e1474bbd84a704a25de4288873d0f5a09ac0998905120239246538d3b09ee5becb74451186163c1404989d9026a241a128c51107b235da035c137285e5ccca1687db1f960b0453486f300d6274c4ec8d2d10e23c9c28e8cc72ef6094434b89b31c9a5de4bbe85110bda3b5234bc06d1a0a04dca1687db1f960b04a9c979d24ce308445b8696998f04dca1687db1f963c9c28e8a690d6a149429886c12ef25dd483e978d26225e3a128ca6904a2054c83d8137285a50bc3ed8fcb058201ac4ec887113a63924b9986f3094e1eb41358157069d09466828137285a50bc3ed8fcb058201ac4ec88712a725e749338c2111be22dc4e98d2d1e4e1474b998a690f121bccbc1846b04a25dec28897790a521a5e0c292f52dd1144625392f707b235ac28885f120f61a5c0114511894e354469c8ed520f605ac66342518a621b040c28277069d01ae09b942f0f9e5e74690806b00ca019cbc1406b826e50bca1687db1f961f3c69d8d2105825e7403597832396059469896e880d704dca178f05285a1f6c7e58d0500d6094439f96e8858f46fcb744137ae661f6c53485110eca3d6c99e97a51f961bcc4248137058e0a343d984a72ef65e8c28e85250a625de4bba85f11d450b1e3ed8fcb2f4a144453487651eb64cf409b907d2eee1f0435b851d058e3bd4bbc85212ef904de0c98a6910921cf40a9979d0de61f6c4d789ad196a33c465388031e0a173c19887a10c7e19043d9858f0a3a0a2c3f2927927825df4a7591af0bae04dcbc147a1832621243d084a52269144653486f32e6621243d484a70a221ad4bbd48bd8bea22f2bd2ca690de6143cb9957a38f820aecb7457a1a0f65e7e6b8807caf3b1c2c37f8ba2af3712242418584af3326cc654921ca433476c90c54f9906653e2bcac5fb0bee008aae1c7ab1e721e1aa29cba10dfa2eb2914c03312710b66b9981df85b22e8c3e88a690fb6) (ReplayFast.packedGroup 6 0x5d4c2a690410f960accac08a0f296a272c4388b25065656fc76f80df81be4bd2ac0c58f0e822e5c2a687cb05665d4c82087fd252e57145dd874d0e9e283cb3589cb10e25604ac585972d2a1664611827106562c92b4ac32f03024bd2ac0d5e92b025572b35c7412b8a2eec3c58f1eac0b28c4afaca2f171157163fe95c52eaa4142ae2c7fd2b8a20e482855c58ffa4a5c304958b2b8a41043a0819d2bea2de42e98b250c1a283aafac7c50ffa150482855c58c12562c3a087fd23a60b7c50792972b8a1d2cafa8b7919de4142afacb251c52163c8b355c58ffa56a68789050a1fb43f48ef55919b824feaac5cb8b0e822e22501c4bb140555ce6da8051046e067a73fc2b71cfd54662938beca57f4cbc5824a71aae629c49ef951894e329c495f5573a7be546e5e18611173154665da8a718c2229c2a7cd5f51765537e59d8a5f1546285459194371c95531e24286f0a86314ec2a08a2f1d5550be3ae86eaa85b19643de8fc50d3a00c45da53b58faa1d0471e50c7861a431c14e5231906a48c4b735115aeba3bf47c291149fbb45242bc85710232175c7ee51318fee44c43fa53a78766154420a841108fa5d329c7c3c50a4e3f329c6c3ad0cf13d7e7af829aa5e70f6493d4d619ac2151c1ec8d5101a6144c24692f2a6e34c4428a4d559aaa14529a8d4f300f94a7e03e85b72b153556988851299ab36c403e4295902e20641a0860084df2b6c14a8b0f04de1aac584426f852a2c3c55e8af915f65bfc56d938d271e355458887d326e226bc4d689b9196a329c43893a716024d445899717253e34ec13785cf160a3a4453f89f1147634e457e80a719aa2bfa9a8cafb157a0a54587938d15f22b6cb7f938f26e24e9c58093b526a202f4a1653519f322b6c9a88c4b00460f8428d542d961e4e9c58082ab064a2c3ca1693518eca4d42a16c821276b17bc58253a7935a23f429480c71b66477c2e78b0516263114192881b10624d426aad38d052a2c3c55e8af91aaa2c0429480c7274e2c4cb8b8beca74f2c1469ac8271a6919aeb06866a9aab0a545878d5521632c3435e8ada9aab0a545878af915f65bfc56d90b10eca20946aa9510a71f0a5458788f713724dc456d538d852a2c3c55e8afb15b62c0c9c68b05271e23dc4dc86b71c9a1b045838aff21962bf29c7caf9157a0074589870515f54e365818b01052a2c3c56d8af915f65bfc00e90b1962642c439e86c11aa22bf26e0c3df1b814d4635e8b0c852b0b8c14a9350895f164c77b4295957a12bc57f8295160912be57c938d15fa149c06384c5271e2c4cb8b8bed095d4e3e3088b04a71b5a6c5825351a6a22c02858c7fd2e2e42c440289d31a5a4dc655e8afb1c9a2bfc35b8b070d822c149898afca1632be43fe97170d562c2455e87cf0fae2c4458190b1135a329c60582ab1016311405e85cf16024b8428d50b1957a2bec35b8e4d2d0a2c1c3608aff0a3a42c457e5351960a4d162a087ca82231ff408852ff8382080a8aacf2301aa45548c4c38b00f945562a08f2325fd03562a080d4a0fb41f456e86a7164541f683e943706565a5283ed3df2a0e58b44e986f71c922cf45d695a915dd3a0e2a086111d0649ca7e5c7cf06565cb45fe4f238a8229e49238eb78a823a4e97b807c9d071794b7285a302b539de11882fe82232bec5848af92dfe0442731c6a71759387e4bf856d1ea5363e40c881706825832308c6111b1d280e15c9254905b2ecc70f8bae8c2318442ab882d1cee0d041a1960d0046205c3b58a031d6e39dc501861106860d04011882d2c1a205c3b58481064a15342ab855b1e4650c4b028e630d622b0c7418b169407280c41686110682583440b83430046120419285410a9a156c61b8e929e4715042ab8fcb1691387e3ed8bad2ae63712645d34516f5280e30883430682008c416960d102e1dac2408e77064a155c2ad854d0a82280c5bd8b6915a62c9c7418eb49407155c73b85410c220cec1a18341004620b4b0688170ed6322c9c6854d0ab600747318a0316922b1c5bc8b1b1c3e1bdc9da8eb49cc72d943528b469407155c73b85410c220cec1a18341004620b4b0688170ed6322c9c6801d0a9a156c3fe904d064a14747918e1f1cc62eb45688a03164a250415f88f72b89398e3528dc51cc62b3c59189c519460fbc78b4f238aae39dc2a08c8b033a1ff42a6904d003a2d4c5a58b510dee164c3268ebe9c3f1f6c35295728c2315042a685570ab6147441697071e4639dc83e881b0c221ff4826881b0b9e375449c8cb5124a4e3c00e91551d6a4dc48c492a70fee4334a188301073e387c58b51558ffa41346ea8939196a24949c7801d26a24554ac89189248a164ca6353518fb600745848b65159e55cc922892b11fa3752957d5f9157a0b0c57c525dac86021404093dd2dd63e72501cb5315a2280c59240a78b26029a912cac9015e2d7a791c5411e462dec83ec82d28b25b9a791c5410aae2d247918fcb8d4a2dda791c82d1d0f4abcb734e77905a34d67a08e772c1934165178aff231e2c0a534ce87243919ae791881a88ff57ec58f42c790862c7a0efc7db1f961f6c163967914d23d6c035866b2eea34d437e8aa714c611fcbbd81df285a341419596e91c9658a483e4a698fb60b1cb3c847f2ef619acbba966b14d119ae912977d0fb60b1cb3c866b14d148963ed9225058e)) (q (ReplayFast.packedGroup 6 0x27762c7909e905b2774262882d18722774262882d2dae55343a1802d13ba131441686d30aba0674b148d050f9630546838a2f0dee2cd467682009a0b056ca448b86987328bc5c749dd8aba27749318b6c93bb2774b1387431a0a30e2683cb25167a511c58592f915dd34162ae926299db0cac7d08d3d1db130e601686d3033a2c645b38b310dee0cac76c89d119e22ff468249dd9aea2d82416c4c50e8600b461c882d0dee164c6e289bf194e47a44ee802d0aba067453c96d720f927763a186d30ad21574b6b87cb14f2305410089dd15ca2a4c5028a4f12662cca416c7431872131425a86d30ad206745958b9d144a29bc5598b112c4e2d0c68982b51db2380c4e989d113b207247e08e49207222646788949006621c410f90332df6195441694d1223e2dfc1208df30196307474b8fdc98731b4c5cb8bbb2c4e164c59e944701260c1c58541cb8c1230e441d81ca982b0f6497494fd01f63ceca3041cb83c603743a186d3033a283452b8b4d166e09cc16494bb163e2e541958e031db253440e589d313b23f5c5b98fc1207221c430e9033069e56240658c14987340ec5a64a39a9762e523a1cb9f14e22c4c3a189c51f822f245cf905d170233b45b78c3914723814b498b45060e430476787cb0ab6341c56c50c1ac725a1a702d2f315ed30e65cf8b5b21c62d6c676905d17022c4c5e48743139621c44e28e491f822ef45e1819d168a0c1c8578e0515ee09cc1648b2d06a249d46f98131187256ea702cced0e8627145898b4517920c1c857919c99db41745c08b9f16262f245de8bc30dee1d0c4e28fc1033a15347028b5b19da2d141838b2d155a0ad483b81b101465574860927f0c8e2eaa702cb9f0a9a33b482e8bc30e8627143528b9f0a9a2f246518e491f822d149798b13060e2cb45568af7170228a453987cb056629e456c8a1b0a4e449c06382ad064e0f040d38e04a5e71afc5e1505da0ba2e7c3a189c51f8245546778bc316262f249798ad9168a0c1c1658c91165a49d455680a30362389c860861517563b549a352f3ac5245c457b86a7176941765cf854117921d0c4e28a2f17224d7c5ad905d14f24bcca1f505d9d8a2dbc5e4859316264384b4d905d108e0b8a9afca2f17222dbc5898ec507da3c8cb8f8ad8a33b58a456c505dac523b2c72f8ecf1e0d35d66488d7520b91d0e8ce874316de43c45cf519d8e862dbc5cf854d177a2f0c5e48b131f4233b45a2505d9922289c42882dd007e4e9a3a1cb9f0e862f24538cfb1186e51c23a1cbbd17861bdc262819d233a1f82369d0410da618440ce873d20ba29c49c98bbd0e8a1d0c9af951b2b522d14589861117021bdc3ed8ab7145229cc7d08307056a271483b8e49014637cc5f88c392aba49fc32986550d22216c0e496ca987328a4539904d16de30e444c55a9a7264104369861114e21cf442390e128e21a3c67c900d2c8602149bf551b8da618448208b2ca6bf41043698611179220e47d8951b26be5abaa8dd0410da618445e4975510721f1c7d890f105c612b4a38490d921a0e8a85ec3bf0a113b8604280810c0e3e62369c6d314e227ce39e909c93d73b0c9ca8c0e8da74e4c5b9873d14e24e4c828951b173a417453889eb2b522cdc0ce8a9b141a295c5cb8b1f13e62c1437b873d241a27144e388991c92328c44386550da21b4c6f9868f217a0efcb2349f3a0ba2d349c989f3283629f435f8ae893e727ac59b905127261cf4538951b173a56a439e905d20a22d34b8989c519462c7c56582bf018e149c28189f31dc156a69c99051003a2dcc25d8b82ab033e84581551b9d86303c0bd8f3b0c0d280e5b98b1f17062c145018aca93d727ac828519d8b2646729c9d0f314e148367d08b96a1f706c49064dcb9b963b5282ed51b20831ff482e80ab17824104ad4874aa083410482e939316f602ac5e086092b16174c3fe84bb2e422c9c0638503128223dc5cc8fb1107254fc3e3958105662bc401b90fb015e283aac0ccf9263d4e4e9ef90f38e7a5e7a820d05d01562f043fe851d26b64142055c0ab0e964174b9087fd141e02bc5db802d27be06748208b27145e562c25a85931c522dec1a2953f0a5a28c48d786cb21e54a5e49588fd23bd4106055905d0ffa1f6c94540ab8ffa02ac820975320a102ae3fe8a0f20ba02ac2a68b9881574174b9082cb060e0d1c5db87550ffa2aac50e8a6727be19f494b81e3164e50e440895bf04421cfc5bd80ab1f8246f40ec8fcb11964f1294bc34720ba1f2c01682e2a0bb1ff4ae2929720ba1d2c04485550f8a0b7cafa8850a0bb4e4c3e587412b8a2eec2629581252e4174517958b0b262bbc0ce82df2082511c4c755f5a52e589c82087412b8a2eec5538a1914c64f7c3fe873d0d22283c0e48b25288e1cfaac0d29705c21f2c9c9d2970ffa156c8285297ab021d2c3a095c517764a5c2c995f4a52f56043a587fd252e283c05787412b8a2eec0ce966b059e4e4c8209605860e1d229c9c741172e211c3e28741172e1ff494b8a0f2b021d2c05795c517764f7c39e851d0aae1504b02953f16f24e4c922868f12560efc47e8f17164959aeac0874b0ffa4a5c0578741172e57145dd966b2d2a410442387c6ad2b02bc0ce830705961d22b35c74115de57145dd8aa71432298c16e8b252b7e4102ac0c741172e1ff494b95c517762a9c50c8a63033a) (q (ReplayFast.packedGroup 6 0x2f1a1f8c28700c50b3e5cf83f10aae17f4167898b168a3fa45e48b13060e2dbc5178b91236227148578a7915b117f61678b9f07e2262c5a28fe917922c4c183855703c628a453996ab17862cb4b0382b517561c0c53c8ad90bfa2ff483b89c50146029472490eb0e862ed48b88b811436031c93f8327055a41542e1c8c90b851d0e1f896ab1786581c85645fd859e0fc47f496ab17861d0cb038bab173e49cc2d1940f278e014c9f7934687e32c4c5cf83f1184e0b3c76785fd231a2b622fecb9f07e2211c5a285fd13822f241838c271b9a2d6a1f8c7c70bfa0b3c5968b9f2c722b646138e970a822e0406389c117922dbc5ad82b305ba2c4c5a2830707e127065cf88390abe269c3a145fd984e2dbc5cf82cf0bfa369c15982e113820b745898ad90a822d145c0914f060e29c45e44da7859e309c2fe8b6f173e460c5e49425178633fc6d38ad9162655dc2a08b2d05722d145c08307229d3a5ead482ce9b4f2e7c16788432b51365e3388673076a0704b848062984f2e7c6cb8847168a20e45e48f612d561d0c74b8bc31626309c5ff8da6984f2e7c5968b131b2e211c5a2883917925aac3a18c27138a3f0455881b10ce65aaca384d97abbe2e7a613cf61173e3a5c5ad91551702309c7b18b131b4e2ed432283c50de62e7c2a68d970f9219145cf8839108e2f245a28bfd24fe27126cbc2cf05c22b646cb8b2c9ec72e7c8aa8b811ec23a5c379854d059e29f43e593ef2ea643c456c8041165a0acc5898b4502c22f240638bfd046a27140d88e491ec6080ab55d5fb173d3d867b08bab173e4d362d194449ec32e7caf485a3059e19649a690c5281e42347b08052ad4351dc9744f8385ba21141468f8304115a6e3ed964b0ce2426433b86f326c606c411a4f898a7e3e224c4c7330e4e5052001c0171106262443d81b3203e02a4737800320c95a56a2980512d0f152c90f54758a9e150ca3a410b8216043c2ac8042ac8f066cb3d849f1e721ec47a1805123cd3a2641a8e892c8d48c641a92312b8a1de4ae6566b906a1dbcae25647906a5714adc87750045512e91b881c9b4320c46d085370f32512aafbcb630b262e12afac64516e936864188da097e729ac5108bf2a17349e485c55c59032205c19e960c917b22f428752e5844a4b9482555a993821f329cacf3b272952269578add05722aea882c7cb09d20acc7bf504b8cc644121bfc37f20953fbe4208feea5df0a14424819b2cf60dd402892eea907018402e85caa63b551c03e46258c4a28ba4cec3a5016e13aa312c01d26390b1660d807c81fb00745cf801d0c4a03f45e38b452906163c9e085a70b462f245b78b131d3e2b641628af70d822d6c2ac8f8927c62e041c98ca0858b00742d18b6f0c4a2d142d380fd178e2c4c9e094830b1e070400e8bc927c619cc1c9810119424d8c5c091bf0bca2fec2958b5a81fb007416780fd27820b140e094890e85189631295a901f9189600e8b130c4a2b645e18b9f2906163c00e93c10b4e168c5e4899d178e5a4c167499d803a2dbc057852f258639544d787b719e237143f08bbd0de62672ad4d3c110920a2c39387ab15431ecc3d0850e8c4b0074ad482cf178e2bdc31286bd17851896ad480fd2782168c2d4884903360a2c3938c052bae1ecc2878177094e18940218aa0ab77579c9f155a9803a4c7400e95a92cce4f045cf55a9945e00745ad801d2b520b145cf55a9803a2f1cac2c6bb1785520e00e8b13165a4e0c15c82b5178e2b645a294832a9b1314517551bae1619c2a5dd08d0c0e1612a59c67127c61cdaa44c1010ce55186ac287f286fb219443f88b310be0df477653c78b464f1aa1fc5ad0ff14cfe0a580629c0b2ccc702933ea727200c60a8804a227444c5668b21294e2dd2994cd0516da2b5c5958b7f018e148c7fe8c38a083444c34d96a49f7b1a6c381932912593a76b908b6917162c9cb8d8b7a9cc734f48c74d4d8396030417187c72d36214260ad703293920b625083b108290dee7de8b5c83974bcc060882d1d3a056c339867113c20ec41d38fdc81830b3c5178fb127264e9c0ce80c106f630540888ae9182a00b40ce83ed1a9a072c7314c15982a397a6a6ce5f05662cc458c832b0d4e53445b2437b85c6397a060c2cf145e4e9c820819d1f624e4c7978fd7287e4ce4b058d4d1536283452b8b8315d22d845658b73160a30ac90e8ffd0b2216544e980c11d8a3f04651837aa87f28bc7d893a707da00b45cb8ae916c2072c58253a7aca21c644f086712bee1bba6a6cb8316c22b2c5b98b05243a353492253939f6228bc41d8ec10632459c783872f19fa163c0a48f2f1fae0a4416f935f963e4be661d8b60a5e739ec93d52e9abce19c2954c07d224f13a427280b514464aa2647c38d00f90b3e1678b9e950b14ec6479132859f449c5e195fb224e2f0c63e8af7150a2d6c2ad8ad9006e15048268b810a3a2dbc58994b3015e0b3c80683932d4232128ced1cf00f937365b78a2f015e14b46e68b90a24f2a145ad86bf15ed43060c991349ec319645ad82151cea1dcc34f8bb4950b2c4c6ba855726b62f2487088471ec219646d38a2f24e62a1482ec1b12e1619da538c55f14e13f7637586ef090e10e274bc61124e620e4b6a4e058ba62cd26bac84321c1341e04280810c1d310e3fe8b0916022c0cb8b8adb1886475a682ca2f24e5) (ReplayFast.packedGroup 6 0xd3c48289011c92329c7488cdb0a2a269455b514f801e2a2c034806700ca012402280470d52390a668c49f004532069568c6b8b6a4442553c325038a29ec66593a3150d26962e785e5100e1f5c54b4999950623b4047808d06560d3a4cac00f1516149454d88ed038a29ec034806700ca012402280470f8226b44db8ca71a7e0e5453b86a90d762a8c5558691223a025439e8c23156e3b64abe83251901003e54d800f1546023c034806700ca01240228091008e594c55594e50e7a265404180810d5e2a7c4cc8c230f0631ec5498a69136a266c3ca86f30dee2acc41389a494d323b43e091c70a3a284e9318a8e9333594c55594e50e7a1abc54f8995001e2a8c04780910ede2adc63d869515260efc4cc81010de62a5c5348794933323b46af8a8f02c6174c5098a96932b53940078aa3132a2a9c3b996b0932b594c55594e525362a1c39e800f1546023c04886af153e1a5463d8c6b15262adc3ea89950f2a1bdc4e18ab2932b23b44cc89951a5a329c3e091c7100648748a78a8f0b9e334454b529b8e7a003c551806900ce01940248045008e5b2c011929b0ee25abab65c73d00d2019c0328049008a011c3bd87732d5f2adcabe8c22aca7003c55196532d5741ec3485653808e01a40248067008a01940078aa3223a308c04a8ab72ca621245438cd72af9594e02380690092019c0228065038a29ec0078aa3223a308c04a8ab70faa129c476808b011a539439e957d150e39a40c98a772b521f044d689b7194e34fc401839501e2173c5499639817a34e2ad4c51d0a5219042f88a92aafb2a0c476832b2a723fec76c54e5801e1a4455154bb894e3c2cb06912b28a60a343b5802303265aa4028863e801f003c54d942f86c22a1c54188ed285e2acc41e94bb156e0caca9c89010d3a329c54f8ded134e2a9aa5dc13706c150bea16890512023924653942f28e304dc55b542f95060cac78286830cd7455c53f4137906204dc789876b0cd550b654188ed011e02341a793a3864a0cac55b88311e265b9a007c00f06c31a8c555400f91da071453d808b011a39a453b836115660c6441f8cc5001e2a3cabe92198f82448e4db8d3f01e635160578a7e86c3071453d8e6914ee23b41b087c10a3a14bc34e8a9b151e2a7ca29872707cb49e48334361838a29ec7348a770cfa23b43de808b011a26bc4d689b719e2329c69f8a7f07ca02f4078851d153621248959453094e0d8439e86f3156e1f3c496912310050f960e28a7b1cd22a6c3ed8a77038a29ec3de88492256129c39e8d450a3a14bc2948361151e2a4c55b92191f8e1f3c1f24d4594ee23b4045808d072a03cc54980af0a7e35147e39287151e49cc55b921907cb200c2e783e49cd30a347345383807a0b6c0cd909724a605e40bb8907050e31529a3d453001e1ca46374e6985b639a28a7c1c514f613c4294932b212e29da7f4c8271eed32066658a86872b2a0c476808b011a0e524b1c7d5100d23b653f82bb15050d8655785310a5214bc5458a93151e129c66d85ef11da32046c5816b06c107164b18aaf00ca019c0238069008a01240e286ab1c853d8641196d492c70194033804700d2011402481c51c86258c559855f0d4e2aaa4b1c96328593d3655b861115353656057852d1b29352e183965292c7258c9a38a8692c729fc0328067008e01a40228049038a390c4b186a128dd258e4b18aa7060e0b24b2989051f823d348154963860e0b24b29890319e21f6c0328067008e01a40228049038a390c3e8914f2f0237244b186ad1515258e2c78d75213e056c84741c580d2019c0328049008a011c0e28c231ec229fca178a8712c62abc0ce8d4b0abe2acc183914f2ca63fa448281b11f85352e55581e30d662a7c767807c92c7258c35e8aaa92c729fca178a871ec2011c034804900ce011403281c518464e0c4b193a30ce62acc37987d1060e42ba4b1ca7f285e2a1c7b081b112c62acc1838d4b2ca5258e0f19383201a19bc4b1883d15354e0e02380690092019c0228065270550be02380690092019c0228065285e2abc9c1942f155e078c360970f151550bea1693479ec229fc2af8ab3268e2a6aa16c1e315561afc3598a8b2e1e2a7aa12c3a509c9502e1ef80d4a74f575c0e153a38d7a2aac02380690092019c022806521264e0e35b946ea68f022c04696271aea57ec53b8a8b151e02bc29680f3114a32d48d791c5945e2a5a8a7c307059242be8e296529fd301a403380650092011437986732f010e5606380f0858b1f4c1ca41c580d2019c0328049008a011c1628aab038a1acca3741c5858a2aac85781c50d7a2aba0e2c2c5155607147f48ab314fe023c048914f0ce61cf43b786f302022adc9398a970f2a265c6788bfd231e2a1c547927faea62a6a8a7c1c50ce604040c686f0a15f078ca059049038a1b8c33942c5858a078c9d1911c858b408ca728c64838b078c16281c4a15b1c44a1742c583c62784806866f058a1bac3778771241d3fa60f18fe9153e1c64b2893a713c20b127f4cfe90d662aaa7f4c55f0d6e2aba7b1c1c922393d8653f82b715053b3eb75927a9d2f201440181671b4e37345f88a97243a2a4a6e6ca53243a293a6d3c5db0bae2dc213ad24904e9309ea168a718d5e2f0a50dc2d3136527060c9862d29fe4d82464c437239e23949e04743a52a52ea2fec2cf2706))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c72484f1068e0b748e980470f9614740348a7d15963f3471583bf0d2a072458282b909f901a65ce89d119e228bc5b0908f1e5e1f846b687031725012628e868f0d220efc0e490a700922d82033c00f05ba58fc16787cb0a3a474c5ce8a0d14ae200c4038ce70e7a1d341998bf10d1e1a441df81c900922d84bcf8a2f16e62e0c032c00f1f5224e465a8cf12362463c5ec89df24d9012628e8a7d0a762b2c5b98f971609011e59b8635173101162cd8fde8027003c00990bf0075003e0238045009201940338069001e2abc2258e4300ee2a5c0ad8a9b0a9a022c54590cb10de1e82045c077152e003c557844b02b62a6caf483932aba028c0e282c515260194033804700d201140248e430116023404883c50a4e0fec48e88ab01d6031c5414077953607140478ab300ca019c0238069008a01242258e43058a2a4c0078aaf0c222adc2e980770a3a15342ab8a8f1516164c1e2870480ef003c5578611156e07140478ab3058a2a4c0328067008e01a402280490896390c03b858f0b262a3c4378aab0d365c8c54f9067151521be0078c7d155d01de0078aaf00ee31f45554077801e2abc3088ab7011e2acc3e981c5058a2a4c0328067008e01a402280490896390c474886f13a201dc54341c5801e2abc0e28a7b14ee0b848c68a9a90df0b14549806500ce011c03480450092112c721800f155e071453d861113162adcb918a8a858b0194033804700d20114024844b1c86003c55781c514f60b14559855f07561e82162c1c514f6003c55788ed14fe0b8453b82b310de2a1c1838d4b120a240c7e08cf1053e371c0518a8f1c4e163c3f29197058923b654d800f268a2aba437c00f155e071453d969315351e86a37869b15551c166a28c9e889729fc541800f155e1e84543927f001e2abc54791c50e0a2a4c3d08a87011e2acc225800f155e164c7148a772c4e2a6a3d0c44b0e0a2a4c0478ab3001e2abc0e28a7b011a0cac15a92f50cd624040638ca714ee475c53e91c48e0b003c5578eb7153519ae15a8d30811f003c557808f23062a6a047c44b038a29ec0078aaf011e023415982e105ba29dc5438a8306560d3c4828e490e0a2a4c4af8a9a8897003c7a68aae80ef33c46e48a7e801f2a6c023804900ca019c034804500ee51bc3578aab0d3a2a8c35a8a8b001e23b40e28a7b094e112c559866b150e0a3442494bb2256514c55b873d20f61a3437981932cb6375c53b95a90f8119ae023804900ca019c034804500ee51bc3578aab28e2112c5598047009201940338069008a01dca37869d15461ad4545800f03922a0c476899906561f3c48289011c9234b465382af0f8234ec05e85cf09ee34e4549444b808e0124032806700d2011403b946f0d5e48f4555439590920dcc3d8819319a10d8618c8f4880ef01a4033806500920114023807715560d843518e4286c301dc55583610d762a2a1b0c36114fe23b4045808d1abe2a3c1ca8a770a5e3a540578d40872b2a0c0e28a7b06c229fc00781c911da35845498a69153626b44dc8c0b10e20ab405e9097150e2a9c6a58ab71fd22aca1b0c0771556003c0e48a8311da071453d808f01221bcc53f83611546076c35d8a8b0cd61f044da89ad136e26e44cd8c0b1a7e21c43ca82ad0e7a02f46a88a93072a2a6c53b9097150e2a9c6a58ab715665834225466b80ee2aac35d8a8b06c22a8c28e866b14ee3584549852114250d8603b83608cd714742978a1280ef23b4034806700ca012402280470f422a1c03b86f30e221c8c6118ab30fa242bc1838a7e80ef1e845438a9b001e072454188ed011e023403b8ab710de0c941a789051c9219aa03bc7a100ee2a1a437c83104ae265440e47a19536071453d800f10921e8455b886f249a095c4cac76503c121be0e28a7b153621243d08ab729762a2c4ca8a8f001e072454188ed0e4e2624891927914ee36845498395018e21ba3d0ca9b132a2a3c0e28a7b10920a346ad8c251566003c0e48a8311da1f3c3d086f30e4e1ccc93c81992d0e2a2c89187c1115226b41808c0b1a460dca891c995151e2a6c298898914ed375e4d789ad19e2329c7c58dd71e093a4639e879923ce190c2e7851d1986200a3d0c849038a29ec146800f249a3ce43d987a11ccd30963918c6f2a45265654d81c514f6003c476806900ce01940248045008e26548e387c1152614ac2978a8b14ee596c1ec8e43134a50ba553c00f03922a0c4cc832b2a0224124d2c28d2256099455c49959536071453d88ed011602344db8d3f132a2a1c14688491ab64ab453f954914ee02bc29780f2932b26e4438942c80ef003c0e48a8311da266403b8904923714e4612400f932a2a4c54d800f14ee150c749914e801f003c54588ed01160234298891b24322a3a48dc00f151614c44d2914f132a2a4c54d88ed011602340488537154e26d44db891b1a7e03cc07880a3017a145c28a83bf07c217c41fd8023072657642734aa78a62448a4d2c99515262a6c0078a8b150e269453b8531154e3a44891ce9514fd3a46476808b011a26dc4dc8d3f10e203c44cc80bd19b62ada553c00f15162a1c4d28a770a6223b4045808d151e448cb4249a5a29e265454d800f15162a0c47689a5151e14ac3e089b910e254e455386bb155526965498543150626941958ab70bde3e6498549a58a862a0c476808f011a) (ReplayFast.packedGroup 6 0x133c8e842af94ae0abc5348a730f9a1ac435f975321e2296c51b8a4314de365c37988ec8f9b0abc53395fb14ad0abe1578a330f9a296c52b86b90d6228dc67f8a668f9b0abc51987cd1486589c52b47cd855e28cc1db81fd14be0d1c9ce89750f9a299a4bac2af146628ec0148a570c22156cbaa8a7314f229bc51f89cf146d0abe4ba82af147525d61db8a4f1496147c4ba8a5b147612cc0128027015e03bc64288a50726352472e867692eb0edc5278a4b0a3e12cc0128027073e298c64243b794fe0edc51989751e0e291c0148025004e28ec6718a3f040e292c29696c2876f25d47838a47076e296c2a491630d7228da4bac97514ad0d16b6b834492eb0edc52d8611108620e44238a7314ce29bc52188f38e0623b60138a3f1c8e28ea1dbc3b714de257c52b43b791da294c51f83b7056628ec68588ef19e2352447987c514f625d45214a7b8fa63724bad85070b1e41bc52548ed83fa297c00e8a73147628bc03e88ed1d9d23ce1db82b300520094013851d0a76152452588f31465298e0578a3a932b28bc52943b78f96150452b42af857228fa0fec1fd149e0abc1db8ce3149600a401280270f8e1f14159851d0a9228cc51f88f3ad8628ea157ca6b055e29cc479891d826e295a157c2af11e71a8c53342af855e28cc52b869d14b61aa452381fd149e14fc9318a4b147614bc48e42af94ae28fc1db8029004e00ac4ca86ab0d3a28dc52d893d14f60abc4798e4912e6274c69b8a630e22269c3d4954114dd29ee192832b1996290a49ec93d147d29de49e802700520ab24cac4a7132924f615d8a3a923b0b4c0148025004e00ac34e8e9514b626d44db89731a7e1a8c69b80ef14ce298c05787111496357c4ca43b794760edc535891d14e61a8c49e8a66923b29dc521891d14ce212452b486f90de26b248ec3b7123929de52b802b00520edc53582cd0d3a296c51f8d0b11de23cc6a489731a6e1a8c5318a670e2220f43398a6f03622ac21dbc3b714b61f3434d8a668f9b210c52b43b794ee1f341db8975908e295a1dbca3703fa293c33e802900561a9c53389751a6e298c1db90992056278464786ee92eb28dc51d8a43059225d447b8d0a8f9b28ec0fe8a4f075629bc3e68a730cfa23b4525815b14a6164c53d8a4314ff33bc52b4a7b875629bc3e780271de628fa476c3ab14de1f3c013853b19d25d5c1598a3f1a16290c77988ef060e163c6a491048f9b07f4527965d14ad07f60fe8a7314d207f453988ed14a612ec013802b14d61a8c354869d14ce291c52d893d0f9a1c9c53d90d10a1214842e78a57267a292a53dca6b0d3a296c3518a6711da294c0fe8a73127a1f343888a63097648a249ec83114ad1f363e68a6f0d3a296c3558a370d52291c3518a6703fa29cc4768a53127a357c525493d8fa613c429091d10b2624e465a8cf1147637249228a4314664934146833b1cd21dac62a8e668f9b1a7452d86a9148e1a8c53381fd14e62094935467fa0d607046da41fd91da294c25d8029004e00ac2e98509127224f44928cb519e225cc4db8d3714c607f453586a30d521a745338a4714b61c446af8a3b149619fc537926b107e471c1668a428cff14843eb84bb004e00ac2c98d9f235e0a643f241fd94ae00ac01488ed14a612ec01385d30a1224f44b981fd0cfe1a2a0fec02b005223b452984bb004e174c284893d12e634dc53184f10cfa1cf43a38a67108629ec52d869f0d42291c51b8557094e33fca0e87cd03fa1ec253dc843019e42643d4849f241e1ba233fc02b11da294c25d80270ba6142465189d309e219fc6e64a77859e29a63088a5694270e4c84c48ed91da295a4f5ca3b0f82266615d8a3e932b1aa452348ed91da29ac00e8a7309e200a4013802b132a299c3548a4713d6292c29084b323a2367c355869d127a28dc52d89731a6e298c0809453133127ae4768a6b0d52291c865869d14b5266652182cd14752656476891d8d4629aa476c67d02b6295c2a685a311da299c34d86a514b6419c52348edabf6056a437cc0b1a151e8658c852116351c1628e8cdd2459183600788fd2212032c65396df19ce43a227ed39b169214ac5ae444b8ce22f321fdc21300fa0474216806286cf418c0659296858b2e2c2af8b8c840b498452241c59e062dfa033c067165503ae1b392930411024604589d119e228bc047c08d28fe2ffcafb408dab0e24b2045ca2f272501de4de932d0dd501a633b838b18d9019e6ed8b20808f184458f8611008d0126300930a808f4fbc2b9807d160a011c167801d19f61dbc62d8b83166e1a3c6b889eb00460ad41df838b07a60e3c5b98b9d068652f425d83071eca1bcc2e78bfd20ee27140518ca30a0201242758ffe808f2c1403e857303c61ff40238b732df235c41ef917115961cf43ae8695057208140e48a2f16c207d48458c2b00ce459c7058b3680cf003c5c18b61096a2e6415c8a0d173a423c8d78749146224ac49a830f0e0e24c466792e52e75011e03382dd008d019e59b8067166e01a45c18573065634ec4e98e4919464b34a018a790a3a3ea41df869503924ec2034c573145e29f45658b050c1a2c7a033c00f09e21ff45068a570b9e3f5c5178a7d2a762b2c9b98b05163e20445ce404789e215cc3fe80470b9e3f5c5178a272a763a3c143823b041229f40204047963e0d1c023806713a6)) (q (ReplayFast.packedGroup 6 0x212c78894e9080219ec3d64f118a3a0acc2b282db1e221f044d78cf11e9248fa7c2c16f06da00740bc80811f0a3e5c34a83d3071613ac05b82db14663c427cbc845223d3e16041801d0cf63e1442296169f0b007442587ad09522674471929d174e2ec43508af29e9b0ce403e8123086e423493b92950426528a7a4c1df0fc133ce6798bb89e2f306ca4791ce842f020494a8217211a13b450f842b267d3c3e09180812b764a54a82908d2bce13b403d842b086e018c10b814b143d3c0e9ff8f0e9dfb1c0437f887a9df33f6457995d316513b8e0638b37169a0caca8c4edd8aaa2b2a6d0c85f111535361678fd72a12274c7248ca31e5e4b3405e8899020600b4b5a8d4d2da219146d04eb790c222ca746cb0109762c0a73cd5f516ed397615a82211c922a7a725ca6310f539065718ac516ba352c5a34e0b974a157c5d44e078656031c2f08bed160538065008ac510222bfa6edc6b11709373652d887a9b431acc5764a37946e2e826c5cbb316fe344c5c78b592d1a2db26a5c3c5039e031c1618e411e2d3516a448d4515861ab455d4d45818e351432287bb1cde23dc49c82ad271e073c5704d4595d61ab45a74d41940a2dfc6108b009a632bb434d8aea8c1b2d445bb8b87159e031c2938ffc804b55642e990411715003e012860c80070094007800297e7003c5f94d29801e4b92691c00f23d50df6012800f06f9342e012800f2ec102ce012800f01653376012800f23213346012800f2229327e007802522910926007802504910cd6012800f0669323e00780251c951cfe012800f0e7d3216007802525bd316e012800f2e713156012800f2b793126007802520c9029e012800f014d2566007802512b130060078025180130f6012800f1db9268e007802513453086012800f2b7d307e012800f1df124ce012800f12652046007802510210556012800f02a906f600781bc983b009400794069833003c012925e9823003c9e24bf1801e3a3255bc0251c012ace012800f2cb12abe0128fec9557003c60f4aa7804a003caf64aa3801e0094b094a9f804a003cb454a9b804a003c6944955801e255254bc025001e54f22efc00f004a177a27cc025001e13e2549c00f183126460078025132108860078025044128d60128a34951f00940078f84951700940079024950f00940078e78950700940078ee2825f0094007812e94ff009480e4a7b804a381a53bc00f004a44fa539c00f225929be012901e94d7009482a4a69801e41d2533c025001e415a44fc025001e227a431c02510c50026012800890c30094430485b804a216a42fc02510bd298e0128c1c94bf00940078bf091170094007888a94b7003c0128efc90cf0094007886691030094007888080e70094007807290cb003c4324883801e220a027c00f009d21fe007887e94af003c610487b801e21ea42bc02510ad294e0078c48949f003c6084a4b93a6328c9c7869f1599291e1e2851f193d290e0078025140a2c045728b3316fe24cc58d4a3f801e009457e8b5913fa2b845978933162d28ee0078025160e2c845088b3915d624cc5d44a3796122bb4a6f8bb29467590480c8aea93d71564a5049dba4f245724e7cc3d23ed05060cd85470282487a4ccc18f01a6043a451c83321a6228a4cad76f0a2d25d6aea8b7a879b24641e6493d9716164c5b448f591ea247657286bd16f523d68e38ae30d7a2da2437c7cf2add07f641a85ef0c790506253932725de00ae2f685f1004500a60cd977e804b295c437802b0a96498c0128141146d0096437802b0a960094535802914ce07f43578a5a83fb21bc931802a805321bc015854b0052290c0fe8a5f051a2124253912b20f6064cb4a88f39f5a1902437ca3b11e621bc4798a47004a29ac47a8a330a621f0247ac8f514ce00ac0128a6b148e1ad452d8e370052290c48e8a37051a0b6c956967b14ad247652380250d8229aa47aca47004a1aec53548f3804a266453548ed8bda5daa451cd8b00451f36b2487fb051636d2335c8410b6e349a0a0ca5b004a1adc5354029828223dc4dc8028828300945358a3f0582342a014c02514d628fc16080291466295c0fe8a5f0f8214742948e93149d00a651d802514d628fc160802b03fa297c6858e4911ee274c4dc866b14ce1f3453987c10a3a00a46b0978d148e4c4435a851514ae296c2e785e5253e49cc69d4029947e0cac0128a6b0582342c72489d3181600ac52791d714ae00a45298a6f107a05023e6c66b123a299a335c02514d628fc1608d0b11ee26e401586af0f82296c28e86bb24c6291a09ac54f104e16dc93290df09c900ae09a8a4b004a29ac0158a33258628ea1dbc5f120f50abe146974a805700ac09ac9ad181628fc0128a7714d500ae525802514d600ac523852b13d500ae0fe8a5f149600945358d61149e24f48e34027936e1f02012ca57055e291c308855726b629cc53780252bf65d4c5338a43004e23cc52d4027855e291cb038025876e293c3088a73004a23f4013802b149612cc28485d3132900961578a47076e293c0128027114604d45218a5713165d4cb138a371476292c51995f9015e148c077413594ae28fc1578a47076e18442ab935b14e629bc51d8029801e0cac3e78a4f11c224044df8029004e276c528861d232e3c7c15a83070cd623d42e9813524ce114414f892520ea) (q (ReplayFast.packedGroup 6 0x2d7c16587c50a9a2e0a165c2cb10862e0a165c2cb22462e3a165cb8b21962c0c1a48b5f170a28243818a7d1592305c4e5887117061844ba982cf166a0b2c58e949d1842037c723514988b21ba289fc53b248229642e4434997060d24a428ac886932c0c50480af069214b42918b4b16e22e0c308898b12be0b3c59a9149171d0d2605790cb170a1ef41a48b4b207a44fc5c786b105890d268b18b8f151a458c5c78b35231a24ac49a8c0b1156333c8b78b71163a0b2c05791ef10fa0d24548518da2c62e3c9228b7122df257c5c15163815e44fc92284d716e21edc72f82b305ba1d241838b34a27f24d47628ccf138a305c31a8b35060e2a4458e4c17a1962e145c58703125a305c1678cfb1669436e19890da87b70e3c1ed50cba196434459a8847170542869f18671082a42846df8736a14319c420a84110e364282868d0e921a20b3a896c0472d4143a61a38a090ffa44b49398b8f21d22b9ca4e913f16062c7466bd19f0e7e20140e48cd6a29f1534777513fa25a43a45738b8f170e2c0c1a38a09163a52740e7873ea1d32c0c89f90e914f144fe89f912d171e2824912914998422c7289fca7d225a2e3c3fe927316062b2458e82bf068e5274504881116e214ec62ad72d18a925b6020896ca24720e45c15115959228244088c2116e2338c91250cba22a2b2458e90d1059e432c59a87c50a3a448c5b88b830a9a2d7c8968e07171d44b661b8b82a2471f142a08b82a22b432c8919115170d448eb188ae721962cd486882cf163a0cac50481cf22462e3c39f8b02a2472b9c3de86a70589446e6d38a5aa22b1f142a4939ca213205c40d87750686261a868c6111705432e3de8cf92e1e43448658b86a1d3156c5c150d1971a2d2c67c86ad15cd0f6e1ed9422a1972e3467c87c70f8a0acc16f851d17062c0c58e8ac915ce438cba98cef16964894a6d959f006e07248b750bf960642d615d8b1ca15f0e4403e4c63810a02043034889911248c45cd4889911220a43fb87f50676119c5cd8d9d0b7a08c400e94a318c60492444c8290fee1fd4444833b24121b8c40c41d79116232c0eb47cda16a1f32846c54f2575420617892ab244201f283acd511daa326c3b395788f9b1c8c41f8e3718de30943e6506f8b9e161c7eb5065a92e415e0ed905580f6008a820c04f12213b9e0bd8ee6a04b46ac88d4f0f9e1e108a80fc91f10f540761098db4a033287c305467f82be15d22e0c5c10cfd3ffe85d891b0cff33f433f4fed80c254da7cbd00d075a3e5c0ee4fdf8ee21bc27cbc08501024f727c2c08503ba488a7b5cefb00f93d361bc807c9e232b2c5b98b1f018e4b324c3c607130e008a520cf110d662902788caf10d422eba787c92114bd3bee1ef8ff49d9b579c2754e09a58e02da6b3cb490d5a2dda679cb4d15d21afc5cc4cd99a762b7a0fdc3b308ce117c0fd906a98071f144b1c843173921a611b92fe8afb01742b08233180912a61d9900c8803345c338436b8d562b82131c0b502a108ae3698cf2842f2b3c2948b76831f2b342948b74821304ec5344035845601f409181090fb616b4304908d0b124c8c2158035042e4aac39587f8821308ac0848f0f278e048c040801d031e0dac2e782630802274467893ed26c6163c7a48b9c88030074167936328b651e4b0a8d930951098e03e822b024602041b5801d031e098c2e782cf26c64f1c78780830aa215545ce8401211a163c26f8f49072226fc1f48ca703ee5854254c1dd19ad1006115807d010615f46d284ed1ace085a1b5c081024608ac0c78263003a0b3c9b18109278e3c3c04185890b1a300c2c785af1b4a0dac5ce81df1e9226fc2008555034a05f4192962d1c1253da200c1df09d6028ca3e436b81ae155407f87ca84c75e546019132831f08ac0848f0f024602040c797950b12300c2c780812f2a00749b18cd90a2602f4069851d06d65a144d789ad19e2302c7a48b111a26098a1b5cb29178a2d0458794691dbd08ae03e8efb086e423494a821311ca08f450f418f803a4f1c7878109173604f49b1807d0246020c0c785cf173a2c7c59b85890b1a163c6d28f49138a3f046968c950f8214745cf8b0509d60cac0518c1e831f2e740ef8b9b027a4d8c0c78b9f027a4d8cb0a947928b6258c39e97171ed64d744548307166d063e4e989d11a5a33c43e08f490a3a4d742c7942482133c3c9e38123003a0ce47a681090b125414601858f0b5a16ac18a94a3046208ac200818f270e14741b5836f10d212a40838b9a933b2ee458582bb164921a64228c3f10d10dae28e82b306d612a416e85512c9221a693d961689534d8c5ce8f49138a34b43e08b9a88030ce47878123021216242d594a3137a54141158f4d003a16b49b180830b1a369418a858f02fa44d41b680bd056603fc9c380d70a3a14e43e1804105d2080c0e48401178a21a459544019e9227147248d2d055a1f0459440ff81fe03e427541099e9a0ce403e812302de10048469323085613b42728217255a528c02e822b016e04241b64401803a17ec03e8f4d02de173c19c812301020d1c78793c70106163c2d692950b5e16ac2be9363062a528c118822b226a0db415984011f0a077416e8ecd10962674530878909521eb439e8f111e9227144df8d2d194e1f04a464f11978a2cac5bf8bc9210248043e04401a6c6163c26f87c30722) (ReplayFast.packedGroup 6 0x2cdc40b81730fa652420aac8171fae086c16a87d11056083440b817302aa2cdc10d8ae90fa23f5c4158b990fa6173c582898f064a3d943538b9485ab205c7eb8b3704362ba43e8882b173205cc3e990bc8453234c52f41558fa2205c7eb882b1732086c57493490fa2205c7eb882b04360554106c58f1d56427c6794155972e1bdc59b821b15d209cc3e888171fae20ac3698dc5138e266c3ca821b15d21afc59b86f71b8a271c4cd827308da272c43889bf12123f04762881702e61f4c3e88fd7105628345b98cf30976175410680dd214a2c1458f82b3060e263c8e68351064e38ec0988155193e15e2106c81702e62dcc2ea821b15d22cdc37b8dc5138e266c139846d139621c43e88fd710561f6c01f8acb05aa450410683b30aa24282106cb73141a2d8499c8e2108920e4c24b8677124e24a40d88a5b14ae0c2410682288437086c582497d8dee1f4c4c089c51ea615ac3f0421b8fa2205c7eb882b02e62e644be8b93166e086c4e2920d2eb644b45b0421b966e0c1c10d8b9516e6205c0b984bb12fa2e4c3e98fd71f822c7c5568899036219345cb8f510ce525f610d8b95102e05cc3e987d11fae20ac59b864517322c145ff89c522962dca10dc7d1102e3f5c58f8047172e20ac369867d03c605cc3e98b3717322c1437b8307241a27144e38fc11c92221c15a8ab10a0e35fc4be8e3d0daa1b6412586530caa086c15681bf013629de53188be92fb06c45cb87d1102e3f5c41586d302e62cdc3ed841d0ad6107c4be86470caa2e4c33b867328a211940318219037e22fc531809b14ed359605480b11c95205e59b87d10fb600744288a2f102e2c7c6b28b95160a364c53e969b03ed364e58282cf166e2ba4adb82b5060e0cac3e78b9303be323c00a90769acb00741678b37163e0cac3e887db10a228bc40b8b971c262c7c59b8b052246467c04482e115d1205e2e790c88fa3173c40b87d1172e35947eb90c9145d1f4640b85cf22121f445178aa58f8e3ed417147d1a22a007416788170d922cdc517803519222a9458f832b0fa202148918ed91c26364c5ca964b22df52bc03e47d1966e2c7c19587d100460a0cb41873d100a448e89189d2a22b205c2e79109a22a3f5a4c3c8632dc5205e8848b370b9e205c00e8a2f059e1f142aa8987172e505c2c7892d22c72714891ce491e21261e40b801d059e2e643a08b1f19da2c1240bc5cf1fae05cc7a0881b102e0d0c4c38775172e2dcc5cc8b950976448c3e2855123fd448e32681730fa63aac75f51098b9e1bcc5cc86f7172e3a3c8848fd6a22b206c40b83430ed6261a864d53b0e2e3a3a85ed2bf17253fbe7a08fd69f3f2d349f38b949c474fd40924dcfa56a331411693e4903f02d46e744799daa0f642fd9250845b207c7f792b50e32594433883b5075a31bc23c8fdd210a08b46da4a7194e22eaa5ebc1710f7a32b494f92d882e305c40f1930117ae1ef40b88bcb1f3e357c7114f9f8f7a2f2c03e8bd7074a147452c81710e66388e35b8b929b9f0b6c7114d0183c245fc3b186ea82e32ba428e8bd70f7a2f2c0b881a1a84a01f20b8cb730f7a2f2c530817105b62c7c0d08dcf0b5a2e0c2b984bb17ae17045c98b370a3a3e7c357869d17322e54144872b1a022e7c7eb957e9f3f0174030803d0c8a191c5ca8b9714463e7cb36917c9f3f00f4860875d1c1e483c9308f9e9b9f2dcc59b858f160a2e747f68573003a37245cf89bf06563bcc653970083431ef45828b7314c205c416d8b370566163c5e58bd70a3a4a546da8b83173a12ec2b983071b92358c4e288990cbe498c5c941718f7a29845eb803d17961474864817100c60ebc88a41718a3a2f5c3de8bcb02e22e649318c0882e305c43de8a6117ae00f428e81a121821e720d0c17117ae1ef45309667080505c628e8bd70f7a2f2c53090c9007a460427191231b9e044c0d0816d02e2458c85e822d2991458e030917c9b9f1ef45308bd7007a14745e590c92302138c891806101462cdc2c78dcf22fa42f614482089b9f02f43de8b05059a2dcc5308bcb17ae06c40e0823b04722e4c8b18b9d054250fc5c184bb11c223f43578b991b9e3e7c7eb90bca2c70b342b983072bca3722891cbd70a3a018c88ac45f0829432605a81491e7d34064128d00a1830f5c24e841282e305a40b881129eeb456c3034c3d935a329c69d8b1c849312cc29091c7135a329c47e8d111e3209246738f75187909268e389ad194e3c644d78cf1112226e443884b30a423444ba085cf049205fc0c2863b116e163cb4b8a56849322446ed84f910f62014124834e9bb70c2403c88a89b8f1d946d492e6982f363c93942c5a6c2127c25290c1004505ce5c182c5171605cc57390cb170a1ae46ba8b4a86930674478927285971d3452f42c582e62b9c86586b3170905ce3de8173058a432c5c1935b0aae376c5a5417382e60b2c847969316062cd40b982cb211e52141a48b8b21962e145c781730596423c3088d0517fe27147e0830716be371c564434982e60b2c8478611059e2e3c5af90cb19fe2c0c56483492862155c5b89577163a178459a4349960605cc165908f19fe210c30882cf171e432458e9115166905ce0618a7d1591030e06e90cb170a2e0c30882cf2bbe210c41c884717162e3c9398b350e062c0c58e949d060e05cc7238c7101865cd466e42cb8692)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3fe878910a22cdc506963115d224cc58f40658b2612d45a68573098a30dc0328b931dee1afca0d96f915d1019661b8593096a2d342b98a0d098a4614a0d8b73041a257c02c8b951ada48748eb8ce70e7a1a3c1df94f500ca24e452f89490cfd30de5828593096a2d342b984c51596422c6158ef709ae28c45c989350de6333c33981b12e762c7a4afcb4d28363abc5b948d585be58fa41cc4c502b605cc2c984b510722e7c3018629905e3c1c314483995962e54262815b02e6164c9e98d931b5a5d445824603803a2e0c25a84c521163aac3018629841a4d7a301cacb003a2e0c25a84c51d5615cc5828c2b2eb2135c59b8ec50c062714a4a41a5828a0692229ca9b06950e7e3148ae08017257c1a381c511aa5d5430882cf1072157c4788f7d001630dc878819d0da61bcc0b98c39040e4c0c2298ba5176e5c845aa8b69073e191c057852d1d05114e195880513a63b147e08c9508a62e8c5a98ad116ce0e7c057852d190d114e19589d31c925bec4ec88711f82087c65389d108a62d8c3588b4688a738cc25a90331cde191c32a8acd169e02fc2298e4a9a4f1504563495f838a235461b855f12be30e65938b210d622c5a4afcc370abe4c0c61b90f1187218441678839001605ccbaa855f12be35bc5aa8b2f15861acc6938ae10b1e0b747148daf0f9135be2af8d910d62460c16e8b3e92bf184441c800b02e630dcbaa82cf1ade257c5ba4c3996c630e45984d6f96722b34693858f1c5133ceb49925c9873157c5b488390d6633e457144538b220e6c24a841b08a5300e49588e1200d23567d881c4857f217c46a41c5857e3a3c0e28b9c92c70d144288f06892f12d444c41c5857e07146018b1113162d0c4b18b6d19e63e240b984b51a0a125c5d48bc91656344c15a8f510c8a3f946b741c592c628bc15f81c51806262c5ce41c599e62f240e28b431c9e274c7248e811872300e6018bc09d0333cc5e4873d29f21a4458881c914a22caa727cb4319e62f244b18d0528bd30e615f896319e62f24b149328857f2e7472782bf0a3a125c4b18b6d299e150461c8ad716562dfc063896319e62f248ef8939196a4fe2727c2bf0ab62e7215fc2bf1c9e29e457a4e4f892e2d6435c8ba89c77393c0c242bf857e2c421f3c74f039a380a15fc963145e125c5ac896316da2cac56b80af1c762d0c15f8cf31a2614b45e494cf1a0a05cc1f384b509b232d48274e3b9d0238ea741c4b521e93a0616e87c9108e2e7271dcb59092e58745d44dc18a763bc24b1c9632bf62e726c5d17122a9258e4b18e3b0a76362c6e08a849c772f0424b8e3b1d01393e44088ba9c772e745bf8d8b12c62b5c24b8cf32ea62c445958d1310fa39244e992990a4e30fa6c5c4971ed9258e53e85550f8a300c4b18bc09807125c7404527abd2168c01a940f00fa0e2c7ce4497980638ec6c58e830a4e29f424b4527973a3a0c727914f1c762dfc6018b5915ae149c5ce8e831c9e57ec5e08cf31792365c5958d13279a031c7248bed13a62e3c8ca810117753a0e5178e831c9e300c5ac8e3b16fe2db428f8d8b168633cc5e481c52532274c7248ca3214e0efca6b86949d07393c6798d129b1733cc7278bc91c76300c741815b1b153a0e6018b5917662e74afd936e9c9f2e74b498af51c9e2ecc601931a9c9f38ec5bf8c0316b22cac7418af5173a5d4cb138b6d1622567c9578ad72bc2393a741d6931739393e0e480c72de538ee71d8c7f173938ee5ce8e3b18063c8c7278c030a8233bc97b8c6d03621f2c1598cf31a0a5cdc5e44e4f98063c8c56b854119e638ec6828b6d17922ecc0ad8173096a4d4c0f197571656344c6b78b43040e2c448278c7113a622646a483031c92396cb7d80bf10ad38ee71d9753173938ee5ce8ce31c761854a224e3b98e602f467482b30a7633cc5958d131d2633cc5e48c0329f23a0c7278804980738ec2a2926319e638ec78385451b26300c4288b431cbe0acc32c8bc9144a2db4682970f03c658a45958d1316223e248748fb5096a16542c88f971202238410f973d10fe230c0df81ab202d3e267c4815a9f6b38ec6018cf32e1e2c445e48b6d2c522b5c05785451b2634145a190e9096a3e5c49588e109b64014b9e4f979792344c6538d6f100a2ecc39e8d50980738ec2a28c029ea353445d94e3bac0e5c3cb148e3b19e62f246898a2f07cd3a3e6ba8b9c9c7b1ccc6af4e3ba1c62e726c9d7572e1d33ce3088b9c924f00743b786910d1e0f5c1e9917b2b250e661ec882b0c2244cc9828399101e3a9401f490580461804b5f48d3905618443b296231b6e1a44620968303e2552a40bc82b19ed17562ea96d9204a51b22eac611003a44fc920806108b257c437494010eea180401180d318e5125e7cb959e85ab0e34338420d841a3f8c0aa85cf22e508360aa85cf041a45cc7eb420d82aa083416e821b0c6a30fc5138a7d008226ac94a85cf2892543a106c01d059e086c0aa8ae92bde2e4c10695dd05931ae45a6421b82aa173cb888fd7059e086c0808e8e84372e4c3fe8fd70b9e28bca9d821304362e5434d90c91731086e03e84371fbe493ca61420d97321a6c5ca87fd1fae07dcb074155902e05cc1068a0d16e617442ea85990b2e05544e28905166e086c57487d11fae20ac5cc82730fa62c1418382c91d5a0d2c43d8a5b064e2c7a106c155138a) (ReplayFast.packedGroup 6 0x27147e08207100a0cacae44bf19b8a52d2493c0fb0c5201942a08c7d1e462fc44938eee97e3019407d86291527150463e924687b7150463e8611019e01f41ed80d48c5355340b98593096a03ec3ed84c500ca184468282cf152649745f88c7d0a3a156c61b85d31baa24e46518cf11292274c8d88629125930de07d954d02e62a4c92e8c239ace2b925f8c0fb2a9a05cc549925d248d2a4e3ed84c500ca184468282cf2d26521429149a18b2602bcb028b2f167e2cf437b852d1461249e6778cf283db1a4434781ed00d103ee262860300ca18442ab80fb098a5c3cb1482cf0fb634146c984430a4715a44938afb16022af457c85231c0d249e4938ac715822afc1959078924f164c05789272eb647344e296dd1635249e5998e29162903ee03290e301f520e6032861102e6164c3ed84c51a0a0b3c74e8839138a24b43818b75164238a456648399f82328c88988390ba62b1c5728b1b03725cea41cc5930e0624b44df84b50d6620e45728e29157503ee3ed84c500ca18442ab80fb1aea28bc0b985931a0a0b3c49389a1011a27144df8ec51f82328c6538bf114f22a4a0b0c0770dd205841044a9380ca18441678173098a2a4c7024bf182e6164c4d080650c221314583870304012a4e1838a93158e2a4458d4a938b261f6c26280650c22341416785d3248a34ec55f49a180ca18441678b7b161a00b45698b3f248a35648cb492780ca184416787db098a03ec6ba8a2f02e6164c68289a112be582c5868927167d263e4c78b009343019430882cf0fb6131407d8d75145e05cc682895f0059263e5ba8ae5265e2cca4afc593011a26fc65387db148628ec2e986b319b22b72493c0650c220b3c8cb8307138a3b147e08927248a38645ba81b915c9249e55d9143159903ee0329285098a019451781730b26184416780fb1316249c2859429232e0c1c4e28fc112bd258e19582b5209d257eb7c91e51522540a493c5571d2503ee3ed84c500ca28bc0b98593096a1844682892703be03ec9a08ebe81f7155c30883d921c6397c97b94fd05c639f407d8fc6924f019449383d921c6397c6a8869505c61dc4ba38e66924f1f6c26280650c22142c5178173096a341416791e5124e34c44af8ba1146e3ef40dc8847138a3e4c7e0973b2a05257e0328611059e1f6c2628a2f02e6164c34d8a3b108e3e4c03e83d101a9249e5d7802d15a62e9457881b90c8a340cb9d49059056235678990d31209234e82083a290e70f4c03d4839994e2424403880319ce15c42ba815f08e60cd233fcafd015e2b0a095c09d0255198e4f082fe8c53089c2ba812d0de615c42238417100e200c673815f0e7a1b3423986e918451576bb8911c8a8b035c0be4369815e02ca0dbd1692361040e3508ade80cb1314506806502062e641b48b05036e0b3cb879629159630ac58f82b918422cdc6c988391cc214746d6820d29f6300c47e94a6836f2c140328573098a007475581b719f658a459b8c2b239a2c7a0dbc1031472019458f8545172e040c5cc86f715d200740b984b5098a3aac58280650ae6283415b86290aba235459b94f121560c1c4c7820d0162358c19383291b3606dc64f4629803a05cc25a84c51d562c140328c2b0c5242ac59b4369972613141b4815b172a05cc75584b502062e6432287030cc50da6aa68173096a13147558103172601943ed8369041a19fc58f90e5187519fe5c984c52a9a3aac0b984b502062e6438180650a8a2e5c32386638ae63afa2a2c047124d0da60818b990e0601943ed8f0712c620bc72f8b37056635846158e1482072c1403281030a8a3acc16792bd166e2c7c1958e5f056615cc5068c210e7e30acb1494d125110b2675b811882072dcc032954d02e6040c28e933713422c1459b8eb3059e5acc83c4103898a553475594fb041a01940818b9f105640ec9af410382062cdcaa68173098a53ec1068b730f1215cc582975910e5040e262954d1d5653ec106806513424d7a032c10305920b7c1b482c90206235403242c9960a131430181030cc6211456580af098a422c5a691af059224d467c8ccf163e5cec0d8867718da45d48804663959602bc262908b020615cc3318065003a20bc0b98eab235e24ac49a8909199e5a0419d8e9b163e173c5488c3b0aea0c04300811722f101965cc84c5059e01943014663898a12d4301ca2f02e50b260208b4d1f0658ca081c573098a2cdc5828103211630ac51784c52d5a05ca081c10317322d34331882b0592180cb1891008593040c5cc8663105658c45c982c915d1198e06e82cf11a6152458f8b05166e15cc506832b056a59d439f8c851f962a4c3318b951726180e0818b99160a2cdc2b98a0d0c06037433f82cf11a65be458f8ae90656335a469c103160a2cdc262941b16e60834a7d8a2f10e70c1c2b98a0d098a05cc75596ad20f202cc60380a9065e0cac196893908ee2fc48ef467f9056234c9ce4603898a422c5658b05166e15cc2628a2f2eb205ca081d13d166e1314081867f145e4342081cb37160a1e24262815b02e6180cbad89c51946040c2a48a791471040e10681028cff2cdc582975b138a44f47e08ec50c06164c2b4867f2d1e1314a0d96c7263119fe53c96f90a3a4c6458f839310e62ac2301c0650c062e7a032c5690ae613140328b37160a19fc565908b2eb119fe58280650b26)) (q (ReplayFast.packedGroup 6 0x25ec35d893c9343296cbb18b1c92f735240578173171a0b4c15081b10d6a2e141f680dd008221241468b1d1ab6080c154897b064a127c1b985230326399a4bdc173171a25ec35a8b8492f70a3442487b30e66066496d91352aaa3d0c011495f861650620fec543033607f2493c82715311dde3bb8600907305bc8af955b0345207641882850f36207241bc3b30a96129c3d28415038200fa3d2c54b07c918a695590852e92594230cc41b0b2215c2301c2db1e8915ae9bd8d9c8abb0a34aa4452d86da1e941b8452390920a34b9f924c892f2bb47ab8aee888702ac03287cb05662d8422184970b9e08349df8512892f019405580c3060e0b3c5b0849713a627447e08cf1232e163c7bf84e8892f02ac061943d059d110e05582cf0186110c0d0858f22c6465a1cec1c120d5030e59b80ab81be57ec0558b15073a2b7c15b8b3b039e184416780df0a9a1f3ca1490451c060c949a690cb018651dc03e8caf075a16e493c86790426539c71186ea873b02ac58a80df0a9a18441678c7d2852148c061934d2195030e59e9045167e2cec4fc839d0ba6030c599439d8dee1f3ca268e511ce6387c4e840c38c9a1f3c2e785d90bae25f4289897111320efc34584c10986293a055c0df0a9a184416780ab01862e8450a8b2318fa30845d780a30e0643ac723827b017a173c63996a48187037cafd80c30c220b3c05580df0a9a14b48f28ebb073a168c24b4557991a3ea2296c611059e15343e791e51d760cac1ce904f0b1e33c48cb40c38c220b3c055830701be15343e78c7d018658a48f29503040e0cac63888050e8e28744088c552ab1030e06f854d18fa030c05591e522aa1844167854d092e168c51e815b005a1a6c5084497859e0cacaac87cf0f7a05cc01284bb0c3a039472e40c38156184416780df0a9a1f3c0ef8f1f137e329c63e8611059e541c19591e481570c1c30882cf01be1f3cafd849714fa148c055852d01862ebc6768b228a4751dc6cb40c38c22037c24b8a7d2bf60c1c16787cf01862b4c59394390a45030e30882cf0f9e0c1c06f95fb092e29f4296864d01561bdc7d08ced138e26fc55f8887194e4d347a9948b018615bc2b58ebe8a5b2c94a238ad10a4731c4a8344af860e1f3c4e289d3232e1f8c0f685991df9125e06f934d0c220b3c06f95fb060e15343e787db219651042c785b50b7249e48cb956719e2173c2e98a430a26258c9308b271c3a41f21cec3070656056c00b8a1d230e27b20add1511841037e30882cf00ca2cc4500815b16ca037c1ce83e3963252dc1cfc32b0e7d0e760328611059e0e7449e87471632019450087cf0fb60cac72e88051e5e5be4b92439d8c220b3c0328c7d19fe31fc4d48e0116b907b6bae8deb14b5037e0328b6502b62cc40f686592a2e18441679197139621c44e28e4900ca28043e78b192d762a7c77991cd06560ad467f80df20c107b630882cf232e26fc653806516ca1f3c0f68b470aae31f45b487472c7907b60328b63073a18441679197137e329c4e28ca316ca056c5af83ed073e31f45b488e90dee2d740f68b66873f18441f182ce873b18441679197138a328c032815b16be2d941cf8b47073a2da463e83e38a3a150449d8b5c873b0194308839d059d0e7e30882cf00ca155c63e8b69073b1d1ca97962c840312cc58040fba34a008a048d31707c5023673191d680d3026c15540678046127c2f694e080cb019403388471fd60194033884719f202340328067068e01a42628091145e33bc41c4091898a0244517883681232af407d8afd0a5a2c3458387db098a01943088d050c523bda046c06700d203ec0329577011a4abca448ada811b55340b98593096a03ec03484c500ca184403395770fb6341404689c5137e3b147e08e49092e02441008acd28f63762100cca7096a184416787890c8e2f84322839f1e1206e45418c7d2e76174c6934091960e2bf435c8ada811b019430882cf2a9a05cc8c786f30fb6131468280690b263d2403380fb2aee211c2ae8cea80cf03ec3ed84c500ca184468282cf011a019c42180910f8a1504291817302b61f1c3ae902305c60bec74593c10c320e74969409180ca5a44033c09100d203ec3ed84c500ca184468282cf2516019c2ad8f23145e05cc53c895e80cf1f6c0328611098a4a2c51780fb0fb6131403286111a0a0b3c0b9808f096a164c29189c519e21504762972b12c62c5c55f852d00cd024603480fb0fb6131403286111a0a2c1c57e86032516024455e852d145e05cc41b84ae812301a458387db00ca1844262860325161c0c07d8f23145e0802046c06900ca0234048969101f64c0a048c08d00d203ec3ed84c500ca184468282cf0c063c8c94580ab0121180e0329691011b1f6c26280650c223414167808d0a46180a046c06900ca13142a08c7d011a18a62c98602811b03ec98187db00ca1844262928b059e34140468cf101f615044bd8963187101a607d87db098a01943088d05059e55340b985930c52150463e8f23124e5a4c945820700d2273c5f889bf194e541ca1b971713421a9456149cf80d203ec31480650a8231f40f6cf2307b501a63ed80650c52150463e8611098a249cb49928b0f9603ec791954d02e6341416792f725da07b4034873d0d1a06c461b807b139d30de1038593098a2fc461b8af913422afa61bc9bf194e) (q (ReplayFast.packedGroup 6 0x2e34504895b100e173c320863f0a3a49e43e08b5f135e26b465a8cf118163ab440495631e12228270ac173171a2e2c1aac6bd15cd0c7e18f82592c1a00ac5b885cf051a2b9c1928173171a0d5435b8b849c0f48f45c74355972248f493988071952359a18fc28d15ce0d6c1aa835d02e62e3458186410c7e147418f858f171e0cec5c8900f135e33c449686f30f5137d65af8d6f02e62e345048b711e5e37d41e581e69c0b2e14700c69d170d37760b98b8d0d821aac35b8b4b170e07bc5c24dd9833231da6d7c157030d36b641a95c51bba56e43bc80229b27219445d4d858b1e11a26b7c173217e2e326b6c28d2cf5359e0b98b8d15ce359c1688b029acf05cc5c687c1238e14945af86ab169607bc5c34d2782e62e345b88d4f0f82471c1f2852516be1c9c6934d4f82e62e341668b0287cb05cc5c68b710f82471c28e81710a4a2d7c1f28b4a9a632dc43d987a904b634c4b068b829a631ecc3d4825b091a008c0b7817b0b9e1cf45c88c07060234c469cc7dd166934c60b98b8d051a0dc457382b3238e1b045af8d279abe2d2a46acb9110622352682c32914bd2156b0688549a0706a41074cf982e61a8c5c647dd860e2c0a153c65110bd01fe5c389af1a9233c45c887dd00fe0c3414e82251f1501fe59a8cf903a607245048173171a2e443ed92730d562b9c4d68ca718165d8c59a89af19e220244db8d3f098a1a8c35486830d022e2c5a58f05126239a41538a6f244a2b2403f80ec99f328240b98b8d17221f6c93986ab15ce26b46538c0b00b65d8c4d78cf1101226d44b98cb5055a228465984750d3a1a8c3548b831a6e2e145c58b4b10922e241468711239522862628a5b14be220443d8a1711425d044969047089e3b5c06847dd82e62e3459a8b870fba1aac57347dd935a329c0b98b8d17221f6c9398c0b2ec6016c2908cdd064a14bc5648b83033614ac5a5851d170e26bc67888091a9228240f182db212e332c79f80bd1716028c1568bd91f7a3ab415081d30fb926960b98b8d14121f042958b4b1ac22e1c3518b8b2cb60f5467c8b91163a33fc59a89a51cd133fe6858fc11c92141c2648a9e99f3129c41885ef1e1636140c8802299e71a745c24cd98a42166c1668ca10f82113cb5c89ae99af2fec5a54c8d82e61abc5c64c8993862e3a601cbb5003a2e1a52acb85003a2eaa49ec0cd0556059c68e41e78f8226b43e78d112e823732077c7cf0f8226b46058ca700b626bc6a48cf11cde431c40482ad055603bc56397411b3e29cc68e40ef8f8226dc69f89af1a9202bcb9d8e5501de079c49e40fd83de2dbc52a80fd209a300a07ec0fd1aa20f6434a82652f2a5352643c52f124a009a601cb2d15b22e040638b13015e0b3c5e3852f020e300c60588fd1911295658981ef16de2b6405782cf178e14bc596810714aa321c60188fd191a2e040638c89855a32242824c8d83de2dbc1678bc70a5e02bc6438d5107b21a540e48265055a02f45cf93251a71321e6058c0298ab31541a18d4e98ab48dc1a18d8291d701940e241ef83de01f2254c7e3137e329c401822b020e22a20f7c3b3095223ac33b83d318aa07bc34a48eb9cf612a41d986771abe1a3c34a879911d531b683d8d828db7173c7eb92950db5315698983b31abe39b4a74847b2cd131263ae87ac98770bbc82a447f88fe30ec09b8b1e98772c5c1638b290d762c9a61cc4770e8a297a61bc82511a9305e414885c97eb579c84c4bf1abce236223fc54b163d0b1e58f8af9058e305c23f8b2b2ea602aa23fc7db17e10b1e16392f308fe2c9c58b82c70d7e2b72437c5cf279511fe2af8b2b00ca11fc58c42c7858e2c7a293d64b17ea01f2163cc370016019458c95fb058e30e48b8800b186e019458c95fb164e2be4ba98b1510de0b1c5908bff137e329c3088b2d0a4e27cc61c4527aea64e4c29381f6858f30dc00580651632153416392630082365c61d940b20ca21a493c94449877002c0328b192ea62be43088b2d162a21bc6cb86f317fa26fc65389c51f820c1cafd8c3b0b4649e49c9871d0da530ee2a69104986f305c58f800b0a9a5d5c0558af8858f305c2aa82c70f95305e58c806517e3002c58f42c785c22b7457c82df162a2fc4595886f058e2c9c99795ef16412fc6baa8b1e97c34eac03e42c78abe2cac0328b190aaa0b1c3e24a4f9a2a04aa51ecb6b096a00ca000c0070002234a50bca170b2e164c5008a56942f28245af859b14ad273e4dc8871135a302c1948157069926a63ed92731ede20c43af8c1692f72d7c2ce859b19e228247378d290fc524f62ce859b1a9232d426c82a1053e134c0d5830d0fbb46b443f437f82e62e345af82d31a92396c0b98b8d16be14bc0578cb509ae28241698d490fba13641bf80af0a5e32d426b859d0b3633c41698d490fba3ab443f890f118614bc05782d31a9232d426b87dd0b36136473784d303560e8c36081be8fbb1f7414f447392fe35245af8173171a02bc35a8b8505a61edc3dc84b7097246847d782a1061a25ec5c58473196a05cc5c682d316be14ac49e87c088e706c45048393073619d443f804f0de61c4442f8923171206a436b86dd08e6285a4bdc1730d762e3249ec9ad181635240b98b8d05a62d7c057852b0fb6282426c84dd096e12e48d0858f211e166c2ce8e9f05420c04186947f189221fc573885f034e) (ReplayFast.packedGroup 6 0x8a1b2c35b00e205cc5c6819903261ccc83d8e0486b721240388b0302e62e341ad8b4b28a62b9c16885230b1e1aac6ee8b8716be41ec0c9856b06ca549438292251ca90d960b98b8d06ca2e3c038835b1696514c57386ab170e1d945c886b7170a148c2c789a9094e212439e85cf2f22200c6548d308ad73cbcbc88bfa8a470d6c5a584a7109259cc5648365171e26a4a298ae700e21cf45818173171a1aac6ee8b8716be1d9483d852f1722064c31f8e531d290d96424809906b62d2c253884920e636721adc84900e205cc5c686c10d522b9c5c3828d154109661468d5a80e309640388b8b06ca15ac291835b17121c4437589e100fa2fac33c435b84b201c45c583650ad6148c5738173171a0d6c31086ab170d198e25387a88c4309640388b8b06ca15ac29188490a1e1ea43d584a50516018c08e86630ce50d6e12c807117160d942b5852315ce0d6c5c789a91ade21240b98b8d160628243798733024e06641b9881d17221b043558ddd16962e1c5af8d511a322dc42908d672e8222a44d789ad061a33c44bf8ca711fa5b7c43d8a57125a16ee6e88a8f14be200c402824d0c6115ae5c28071171605cc5c686b50d6e2d2c8958ae686cb01c45c58f27060201c45c583650de615ac5c283170e6515ae0388b8b06b62e3c4d48d6f04b205cc5c6856b15ce332c8958ac9169614c4454456b80e22e2c1ad8b8f135235bc58181b91f8627143f1436580e22e2c42487a886b70d6c4e18b8486b709640388b8b06b6212418c8365205e18843d3837286cb0c640388b8b109209640b98b8d0ad61fec67a819906e60a3435b8ae686b721241ad8c6f0b761294394863f06ca1eba1adc84906b640bc67a87a71f190d6e424856b0ff64b6c67a407182e62e343c48071171e270c81840ed82e642d45c6407196061f6c0768b9124e60d6c4d78cf11a9222847568070914335bc18787e310121bcc3818b5f17e22e12076ce8901d901c6076835b135e26d44d6899b194e302c03886f30e062e1437483fb85aa01f21f2c21504260fec011925900f9091e4ad8b1c80e333c43ed927102e62e343c483470fc201c43a3874d0e9e2e1c1f2859b048e2d7a1f2c7db24e205cc5c68b031412268443d40718fb649c40b98b8d1412200c78283e514ae2284494807124925d0a1f2c173171a1e242cd8b5f19f22e1c123c6bb07ca40c2076c173171a1f6c3c48b03068e28245c48cbb0dee091c1ad958b135e26d44d68cf112fe266c6538ead1f4637148ca8df7061e18c412688a10b362d7c35d8b4b0b1e152c07648a182ce21ec52b8a5b11be11b435e82748c631b5c36c8653088a11c480f8420848f387c5c840ed971205cc5c6824716060d6c35189af135a26dc5c38ca71a7e37dc2e7863b02fe066c07686af170a1aec1f2c1ef169503b65648d6f02e62e345af922506fe14bc076958f1a31091e3c48173171a2c0c1a3849111422e3c70f8b9124e60d6c4d789b5135a091c678899b194e18c43158ead07ca2e24ac586f71f46371435787950d7a0c3c5c286bb04ea2d2c46f9067142d0f9658188a1171e387c5c88173171a0d6c1f29273135e33c475689ad11fa329c3c48e230fc61f8418786bb20622d2c6a881ef16e22d7c50b8f2f163a343c2908dd112b6297a6fac47306fd0f960b98895171901fe03f8b1c86b705cc5c68d6f0f121a8c1f242479142387c9398b9102e62e345c784910f122c0c1a389af136a26b4678899b194e3ab467c8b8706b62e24ac586f7232a37dc3ca86bd0b9e059c35d824704ea2d2c5fd911b11b90d6e67c8b871c3e22845c789af19e249cc12c8e230fc60c041ad8199032637d424c84612a8537d603182132d890d6e0b98b8d11422e3c5818e1f24e626bc67887e3060233e45c38ead135a23f44da899b196a2e44248878904b20dcc1b8826b06b61e543a786bd0d762b9c5a582db1aa207bc56494091be9388e37987030dd22e1423d920f0ce1387e41a8d8e863f05cc5c687890d460c7c35e8c89970e076c5734a658d5e2e12450c78907e122563518b8687e3270c1ad435d908231bc758836f03320fc212cc173171a2c0c85a825906ba2e2c24f8e1486bb09640b98b8d1c2a126c47f4259912a0cec1ae9273172205cc5c6825917161a8c45083e587ca2e1a44ac173171a0cec5c8835d171e49cc1928b03141221245c586a3170e0f944d789ad194e302c7829195100e34843a78b1d1e12558c154888b14be337406584fb1cde06bc5358f4d11290f965c58173171a1af43e086bb20622b9c28e8b4b1aa20f949319667281122860b98b8d171e0c9458189ad194e302c78288071a421d3c2e78b1d1e12558c66e8a65033618fc45086410a9e520a12cc2590f610d7612c884119120d743d88b8a86bb0cec5c88259064a0c640b98b8d0f1221043518b8706ba26b435e87c10d7640c4573851d16963544aa4926328110d76420835c9913322470ac33723e532260b98b8d093e126c5c588ff8d762d2a18fc173171a2e2c3518691170d09660b98b8d063e23fc5c582590d762d2c24d91f291ff096424f91f286b705cc8188b8c863f05cc5c6831f06b640c21aecca7232a23fc5c4435b99120cec18f8b8b0fb60d6c12c835d064a2c0c5c892731c2a0a1c19c8173171a2c74011846b1142274c7248d2d2ac61f041f280bd0a3a00ac28a48a182e6))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc2f78b9124e201c459a806b0b9e2c74a4e8d3b13a2276467888710fba1f8c1a586f304d6042e3d5861f0f5903b691e8b1d00e22cd40b98b8d0bde2e442e782c1036607240768e5880ff0d6c5c3406b891a0d540b98b8d00d62e44b06876d0ef622545c5406b80e205cc5c6806b163a5274123810b171e269c03f8b850eba3802085c5cf0e7a01c459a8173171a202c4ec887113a634b47e0810b170e1d741ad9030848f01ac58e85cf0e7a01c459a8173171a527440589d313b221c44e8897f19e23f042468b892542091c1248b8f06b62e14a7590311bfe191c36b907b0602082c8b0435b82e62e3433e82c114121964581825b860e4e9439f424982e62e3454c923d2061091e3fe8b870b8e1e1c12d8071166a05cc5c686a9169648f48e58b8f0de63c7c581410b82e62e340388b350d461a745c58b850ec600ac693406b901e01ac939883d172203b6950807f971605cc5c686bd0d7640c4573862916961c64794406b901e2e4430d861f0e7a173c0388b3502e62e34504880313a627446968cf112fe01fc41e8b8f1ade03b45c2869d2a5a1ad45c3907b0eba01ac2f88b891e921f8c5b88c5f088a0424bb689b3049103b60b98b8d107a2e3c6b787c10c2a01c459a8d2700561da45c386a90d562d2c57390bb16be14bc56489a5160501fe5c5873d02e62e344078b910b9e200c4e98d2d0c2a186c0388b35048e2dc435d8b4b1a9e471c818906716bd01c60b98b8d160601c439e835b171601fc2e7810b172203b4420861b0c2a2e3c9388d6f1006274c35e86bb206234b45738b4b20ce2d7c96191c7159226945b8435584ce5372076c35b171605cc5c6810b172201c403f848d0b9e1cf4581835516e2341c3c183651006274c69680ed0d5e1f0435d91c7170a14745a5926316bd0d963c6927286ab0d6c03f8071048f00ac13281b3971605cc5c686bb0d462d2c63d8b86821701fc1ad8b8b00e205cc5c6960d0ef6225203fc07f1e422e4203fc35b171601c439e8173171a2c0c50483f10b7a2e3c9388d6f0a461c0c37b87090e0e2e145c483650746066c085807f03662e1c3b88b1d06aa295c1238f0513a6392469695630f821af405e851d0d762b9c4718b4a86ab049c18780631ac623940d8920f0ce9091e038835b0b7a2e3c5c585230e062e1437b8b8902e62e349388d6f07e20d941d181b3170e1dc458e83310ee6008c0a98a5f0d7a1aec5738b4b212e357c6b080bd16be2dc46d38d1c83670d6c67c8b8a80ff0fc42de8b8f24e2148c1b283a3160601c41ad8b8b1ade1bdc5c4873d0e062e1438387090ffa0d1c504835516be06cc4d789ad19e2329c4048f0514ae091c2398459280201fc39e877100462c74198845e848f0d6c5c589ad194e01c439e8543048d11ce0b98b8d06b62e2c2de9271171e148c1f883650746066c31d84a111fd117e7518e9686ab018402f908c82170fc42de8b8f24e2148c1b283a306b62e2c3818b850dee2e2438387091412163c08584c50a9e29a4657812706aa018495d4355aa563f72085c3f10b7a2e3c938852306ca0e8c5af81b306aa042a123c2471d2d0d560b98b8d06b62e2c2de9271171e148c1f8836507460b6c1aa41b39ade0d6c5c58173171a1a8c35d91c7170e2d2c5fd8b7082170d6c5c587070e1228245af859d10f61f7c5818d6f0dee2e244d78d49053e13345af8b031ade352414f80a901460a740cd8071141239bc4bd81b314c6078c1bc864f02162e1c03d92ea874701c41ad8b8b0dee2e2438186790e0e1c241d18ac900e22c0c2c786270e0a11cc93c821311ca0bfc243920f1eb10d96581807106b62e2c2de9271171e148c37b8b890e062e1433c87070e120fc41b2858f08be2b24382847324f216e42da821311ca0bfc243920f024a56cc814808103264b5489a4473959235bc0b98b8d14122d7c91292c30a5e39544d784b708e632d467884dd1012234a382c58f02e62e345818301255a1f942da89c516be34b4961445f86ca05cc5c6807106b62e2c2de8b8f0a461bdc5c48703170a19e41f8819b0e0a4ab422f86bb0c8215645a5470586e60dc412d82db13ee4b544728487241e40a21b2c07106b62e2c2de9271171e148c37b8b890cf20d941d1819b0c7a18fc1b983710ab2120416d84ab00c227da1d1c173171a2c0c1ad8b8b0e062e14383870914122b243828b5f244a4b0c29789af196a33c46a4837f1bea202425b91a1009e1f7c48883a309b91c161ad8b8b02e62e3468f88fe8cf305cc5c68e150d461dc45c3462180be0ed44cf4365a55a16f45c7835b1716148c3818b8507e22c0c0b98b8d0d761a8c5a58b871abe2fec250967306c916f64208f7707e31bcc2918b8f06b60fc2291c35b171605cc5c68b03141235bc3e786bd0d761a8c8188ae716962e1c5fd81ef163a2dc47978b5f06ca471c290819b0ab200f484b82db24a626b445480bd02a6302c187830d2252079a1b2cb5f1e5e2c746b78173171a2824a6d93b701dd0d6e038884906b61e642de8b8f0a46163c31083650c7d1886038862117221db4b06462180e20d6c2de8b8f0a46163c4d48d6f109205cc5c683651d2116f63cc879b10921ca467a8c6f0b7a06641b9863f0ad7099c0bd848d0045148e4d48d6f00e20d6c3cc879b0de621240b98b8d0fc2271469687c10a3a0d943218be30c8201447d6837304ce) (ReplayFast.packedGroup 6 0xacc5b984bb1baa0be44a088f725120ab21abd2b506ae19e62728a5d08ce45221abcef110b10be62a680c71db90bae25d95e30a05081610a8213006a4a5401182fd22b5068e0d196a700f9068e10281a3020a01f4378838d09ca15544b042058346028c0018105058e163c90484e305f2018c375823d144631dc80482ff038a1724bb790890c221bc410290ff1b020b3c3c691e10f31068e17581a305f3119c22c86ec83470414175920903450bae27484ed0aa2579c73a41a380c601f4940941310b213b4275854d0b91041617c867906ae01f417b81050a763c7438286f1071a0e3c219924114b213ac8998517016e0d04305861501f21f22082c2f705d60d5c33c8003064a041487896d51ec23f5c16787d7100e27444a481a30ec2163c3f586ef082e15c43dfc4bb16e51d868788f61059e1f5c40389d31c9255c41318f10834705b4ab085550345041603e82f706ae19e40018325038a1f4c3df86f10dde1cf438286f3020a020c0b6817b06860b3c3b0939313a233c4b16858f09ca0e941d484ab0e52566a3dfc1c500fa0d5c33c8003064a0b1c216838d08660d04167876109ca297452c84eb0b1e028c3cc47af81862bea3ccc41700061f4c3c68b011d1a174cb2a91d68f1b105c3e991cd2bf65b6c59c8b3f16661c0c25d85d31b351d8616781c50fa615342aa821b2246201a1a0c3430682014a2b5d1cd01850d5e03e8e1508660bdc37886ef1fbe15ac3b08481019e585c2a6884706ad1db629d958c8e53153431d4705a8da468a33cc6791c2a320c21a92950b1a15acad84679806a00748d196ef263a4a52314c1c50abe2904b688e0a86473edc19182fe8c4f57ec6c545c7a43a27446788f1f2c0116f60558afe8aaf155c8eb429b802a005c14d452389ca2a042764473859e2f1a20fc41f0836392a22fcdb5034108fe144823e860b0c1414f43f1853a386c26a43a3921a297a035ccc9272a01aa1bfc82525450d6eb6a87eb06b50d963fc835ba03a1baa001c00317050d569198600869f20a49198d532cf90cee41f83190676475440c96211f5a1e6c6fc431f8676589474d42cd9102255a138c829193905ce3748ff90f5905a69b6802e82b30cc448a4097956e22fa03fc83300fe5694300407f906648d4451407182d20dca035c82519ed000e038800300d605cc5c686a30d76335c5c3407196062c740388b3502e62e34166807f012e000c5b88521238e26bc65a89b910e227944d68c0b194e05645c78df310fa455c138844125560d548988827172227bc8ca8c19171218a4573427180fe05cc5c68071166a000c5b882cd238e26bc6a489b910e2025c10f89ad181621f46f98521196a27946538159171e1e245048a57116e06141a78a9b13de2e444138a992061056604b8173171a01fc5b885211a3201c459a8003098a28246b787c1135e26b44dc8cb5181621c44f28271163a2c0cb7d8cd906fe4bd4076cd932b11025e0ac80030f1205cc03880ed109a2e3c03f8b8d166a2dc404b91c7135e33c4192806b0d462e1c7b29581171103b60388159104e03b20acc32500d6206c03880eda93a2e42001cb1d16062e2c7038071166a05cc5c682c1171601fc0358a09000614842958b71169623541958d0b19fe39245c396392df5000e5c589a900e22cd41838173171a0b0403f84c50f8246fc45489af0b3a166c6a48507155a1334112800312f501fe03f8b9101da04dc5c540ed82e62e3407688fe812f01c46a78b3480ff2c740768b4b02e62e3435d8b8b1c0e2e2c0388b35065605cc5c682c101da2d2c5af8a0900fe49e41b28173171a1f0435a851d28822e1203fc15900fe163c10c89a902e62e340388b3506560b040768b4b16be282435a8b85012e1f0428e9440812f26bc04b8cf128e629a20acc0711a7101fe4d48071166a03b45a587dd02e62e3419587e5138a272c35a86a91f8221c403f8b8481db2d7c0358071166a05cc5c68a0901da2e1c67c8b8b02b22e3c18f8b91293a0d6c1b2cd2d12b22c0a1adc071166a05cc5c6835b0d3a37745c28ae71a3e246c399839d24f10c7e0358173171a20c499e976719e503b65af831f02e603b45c64355991a2e1218fcb5f0493152c123c4a717c106ce25388311b8d03b65c581ef14c901ae0388b3502e62e342e780ed16e201ac0d98b911a0e091c6b789a9063e129c1aa8b8706ca2e1412487c1238e26cc35b851d16be2b24573965b007a2c0c24495fd082a0c1c901920f293a553c3df962e849301c459a85cf00d606cc5c88249048d0d9661e8d2686ab01ac12389a900e206cc5c880ed0b9e0d521adc173171a349c6794355966a05cc5c68b1d1a76274c34e8d2d1a4e2e1218fc071166a06cc5c8824702e62e346b780ed16e22d2c29287c10b9e01ac124c9a91879091e5c7923d00d506ce09b806b83662e2c5c8960d00d60c7a0d9cb8b02e62e3444a8071166a353c0d98b8f171605cc5c68071166a03b45b8806b0b9e091c4d68ca7181637dc5c4824916be058c1df8b1d06a6346a124c07100d656546ce80ed16e21e3430d8b1d293a49a49548ac8848f05cc5c68b71238e1abc3e08b5f17ae2e120d9c173171a2e2c0768b711ade06cc8e386bb16be2d2c989903083671f3c03885cf048d03b601580ed0365091e4d68ca7293a201a0d9cb8b02e62e3435e86a3191206ca076c0ed171e)) (q (ReplayFast.packedGroup 6 0xb1c25d81c50fa61ef4b0a89d313a239cc6038ca31132252411393750a1215d432580e5019604b4725420585fe1bbc63c838d09c90696b6a912703471fbc7aa8db4828b033c5b940f9819e009439e82c70c2243c446490ff01af0b3c39480d5800643c43089273059e174c06a88e1194e200a06ac555058e035406b8a792dfd035e06a80030c220b3c87f800b0aaa0b1c28380d714f2310a06bc611059e002cafd8a7d080e57bc52685c681ab43fc1638afb14fa57bc56f8e7f1671011e082802500fa033c39e82c700be011c0a5814d016a051417f919d0ff2035c10a86e7000607143e980d5074a0eb41c584e101f2184416780ff004605f42e78c7d284612ac32188471006081c4e98e4902de06260e4869482df346c1569515166503fe24684810c7503e607c81c50436000c3e9873d058e0b3c302817d29fe014c3b888030c1a55645258ce081ab041401280cf215e2964245854d0aa20fa4011876f0961011e082802500fa011c1c686e7241213b2023c05d020a009403e80cf058e1bbca00820505e2000c06a854d0aa2155402080ff1ec252f4a36875f0eea07141f487d304363fd41c889bd09be05440b7818b10362e6414987c30412011a07fc0cf020a009403e80d50aaa035c2a686ef040a000c17894010e7a0b1c16786051fae03fc3fc815109da0eb40c4818b224658520c4c2cf0fae147439e94ff00a61dc4aac816185f23ff207fc4df029242bc0be848b00a50356082802500fa1bbc102940100ba033c52c84e91d9a0e946da92790292035407f860502fa53fc02987712c2d03fea3684190f8903560678025017a035c06a80f9a97a3e7a06ac1c504361cf43e582cf05be4cccb0a40cf804a033c06a807d0a76296402e838d07162a14a0085170a26591405a92d11fa6034c246860a81ab01f406780d500c61db41d4842d215e19c405b83d107be5be467540d5819e14ec06a84e501eb52a403e40d5820a14ec06780f50636084c030807d11ca306c44d838f0b92145c28980d501fe18543e440f584260bfc03e88e518360e3c4ca40cf8a76009408282c7019e1b8c3708f0d00fa0bfc03b8063144631dc8048237038a03d42c780f9215e13ac1e883df014642248aa85d51fda0b3c285857f0f9e31cc2b580ff284103e629d83a507164554289857f1fd903d629d84e51c4e0e941c5908922aa145c28980f901ea1ddcaf587c880ef0174904862e804b068c109821500fa009429d8077019e018c52c83a5075a0e2c28b8513150a05e4b7c925719d5033e233877e80ef1ba45f5842d14b2018a012c1a305fa0bc403e8105040a08541098357004a1ba45f58671085a0e3c219807700c6014c52c854d0aa2155406b8365038a086c067860502fa05240a284ec819f000c0e287d300820b1c40c882b0f860a4c5cc82090d1e011e4c7826f097635145ca402583460bf403e8105040a0854012805302c20e2c02390f1181e0d6c511860509da033c0a28544808f01f40b0838b03460854012805306ae0bf408282050426062427684e50a9a15442aa83e901ae02dc0d2817d00be181440b80471d9e1cea0c4c07d02c20e2c0d18215004a014c17e8105040a084c93c84670cf2018c2a8855502920fa406b817d0c0a205c0238ecf2be105860d18215004a014c37286f306ae0bf4178807d020a08141098ff507220e941d4806302c20714b6c81890b1e053493c84df0292086c24780d70f8a05f44158604891f0b1c53e81dd00861a64a02811502f20acc41082cf1fe2030c6214189891e0624131448f8006035c24787c518fa13a44158145096318140be448f8fa6153427081511072208416791632b35058603e81a30dca3fd410983910752018c1d28215004a014c1ab82fd020a08143ed855f21e2303cb6a835b0c0a033c06b804102fa051427487c302c249ec31440cf8aaa449a012c0250de60d5c03e81a30426041416380cf071612241ee84ed1042163c6da9279059e071410d8ff10f5d033e0d186e506ae01f408282051fea0e441d283a9019e1f6cb6c95fb091e20ac40c448f859e000c3e986f30c0a123cacd87a3138a1f1472485551e21033e0e2800b0abe303c302939e804b068c372835700fa04141028215042600943ed855f21e2303cb6a835b0e32288c38f82930c0a01dc05a80cf0722123c1d284b0819f0f3c1c583dd008213948bf87c303fe18a2012c1a30dca1bcc1ab807d020a081416381c50dda21647c390af10420f7416780cf004a09ee13d850a8ddb071405186f300060b1c707814d028a1c1424486ed10422e04394cd4116651c161c884e10f8a31f441587a30c0a123a376c7d3077e0e2c244847d09ca2084394851d059e3ea47ca959a86af068c17e807d020a081410a92b52d025d4c30283570aa2155406b86ed09c202dc02f814502fa008c21986e9215e0f74067870514891bb608281a30426081403e975306ae155406b96810c0a0bf410a86ed09da1d84374842d0866018cb1580528ec3041437684ed0346084c102807d2ea60d5c2aa80d70aa25a0430292b505fa08543728467215e018c0a4817d00460f7406795f10e0b18d467546ed820a068c109820500fa0bc4ba983570aaa154428e96810c0a4ad40e2821b05fa000c10a82c70752137c42c838d07162fac0318635108a05440ee818b0d32008c24787a706de) (q (ReplayFast.packedGroup 6 0x2bfc39f81c90d221cf488e880516d22744678808e81db156c5ae8f7117d902e6023800b00ca00945b18ae3145e03b45b280b90d662da205cc75d108647ec34780b90d2103b6023800b00ca0094a158b62808f009402380e5838a033e0328b60817345ec93086f080ef08548f6818d249d01c644c857903560e2442f4047804a28bc001804700ee0b3c3eb80cf00e23b042af80b901da1fe40fa80e513a601f4a798a2f0abe392400182cf0fae0b1c3de8111166e000c04f8a51096a52dcb0c40ed80e24202072d509100647b439e807d03ba4bc203bc823052a01dc3bb881a81731ef42e780e5017211ca072c04700e2157c0128b9901ca1fe40fa8ae90d4e4d445ca40e5858e01c47608025145e000c59b832b160a0ad450685d90bae157c5cc8b610fae0c04955844101ca20144e989d91f8221c4819845281cb0c7407240cf80e23b040128a2f00060b1c2c78b370ff25184180831d2556208c22082cf0fae0cac067880501cb1cf41789280819f2cdc19589d313b23f04724887116c22c1450692cd1522165415a821f01da0d32023c0711d82157c0128a2f00060b1c06780470b1e1fe4a30830110460b3c3eb8b37065634ec5cc89d910e2035cb7f834b04e62ba206bc2cf00061f5c1638b371a76276443889d31c923f041958b051e224ec455682b505c207240d88ea90695011e067802500e23b0402381f528c2208c16780d5945e3cbc00182c70f7a2cdc04f8b04808f01c40128a2f008e03544118b95297a315c80040d5960a033c0128a2f1e5e000c16387bd059e027c0388ec1166d027e3eb82b51a761874b4c8e5913a6274407281af1f8225242ba8571013e05741c4885f116204ac1828118808f033c0128a2f00e23b0402340cf804a28bc2e78fd701733b0c41180771035011e2af8047104602e2023c67d00060b3c02387d7202a2744a8440b98cfa1f6c801862880e3288c05c946102861c64436855f00e21b8c17f826700ee033c06a8083091a122c50340d58dc61b8403e8025145e1e1480c80f4819f0094517800300e2288c05c9461028621b437182ff00ee0b3c13383250dc201f41bc814903ea163c3908719058e3cbc7eb80cf1a5e4be406b8b73077e155a067ca2f1fae3cbc00182cf0fae1cf42af82c70f7a011c3c2829105be11ac774880d05664ce473c95c113a641a4543941e80ef1dd41a0407180fa0de405c9461004a07d42af8a2f00ee01c4067804710323b0c17b94c70681033e03e87f105ee385421986f080e301dc03e886d004a02e4a3081f51446050c067855f145e1a641c786f105ee35e4607807080ef01f44368025017251840fa8a230286033c14a92f100ed033e8bd930905fd01de03e8025017251840fa87c700ee0e3c37887c505ee152496282e280ef1c642af8025145e033c06a8f0100ed03563058a06819f157c0128719145e01f421986f105ee01de96280768173033c03e8379004a28bc411883b0e3221b42af86e10dc6035480c80b900ee03d61ef90a32d3e0e4205cc025145e157c411883b00fa0de406a86e30dc21cf400182cf0fae1fac4368a230e32011c045877313a6014c651811d05fe05b40a880b901ae0efc1e9941b0349035e1c8969f2c5249ea06ac083091a122c3b88a07008d033e38c802500fa20ec411855f145e01c46b8807780060b3c3eb82c720422d845c98b37172a12d4195864521cd01c61bc82cf0006011c163868f077e0f4ca0d8b7329de155a023cfd71e5e000c16787d7058e3534a849339040e274c4538e4919462e549c88b7302de140c1e48a52804b01f4023810505fa01c4377838d004a48248434025808e0bf403886ef071a10b420b8f17022e01dc2918003019e009439e858f0b923d841678fd70fae15dc921880280ef011c17e80710dde0e342a684eb014603e405b4071808e0bcc17e80cf004a1cf408286f300ee48242338a2300c608dc06a80d701ea557442380710249035e0e2858f01ea1844aae82cf1ce63054b1640d5820a011c17e80772412288c0e284670b1e1bcc06780250e7a0b1c05180b709c6035407a86112bd2035a07ac1c50b1e086c2e48e730c49035647d90ff059e086c7394077808e01dc27684e5027e2a0203bc6f307520e941d6932d00ee288c63b8063046e03d427480a3016e1f148d981c5019e009439e82c7028a1844167872901aa00d4a0b940f0046173c3b9827a828b21443b78f9e81eb071402382f3019e009439e81050a9a155410d8de301ea0dcc0a280352c42505a0a2c1c5000604943e981752b36206c4df82cf194e585207ac0410f8608246c84077804a1b8402382fd019e1cf4082805d22a601dc08e80030a9a1554a3694ff059e3f5c39d87d7256a448c4014047804a041403e80470dc61b8417f823d00a221b407a83a9075a018ca51873b038e052c63287630f2e1e6c27481e10f8e101490d40f589da13940a58a80808f041403e8047028a03d427584ed0346153410241a383465b5207ac3a901ea018a102c5510a3a3c5c00181c50fa6033c10d80250e7a137c2e4842d215e0efc24583e90ede0b3c40189d3194606967d48b72828b0414012807d1e2e000c0238379019e0b1c05180b70aaa03e40d281c5043605143e9820504261b9c0318441075242bc27286710b1e089c3af876f11f600b42b582f4844f0efc39e91b3059e) (ReplayFast.packedGroup 6 0xb45ca8065038a002c0fa8a2f005a00940239341033a0b1c029882322d61fdc1808b05000612d416c8aca80a70b1c03281c5001607d48b38025145e000c25a802d268206741678e6f13a237b459b4047808e014c04580d9075623aa045c04701160304047808b99de014e016805301162a4c0458047011e03062af80e4811f00b451c408b808e00b40454053808e00b4029808b875607140328aff01be2d82029ce5f05c6011c029854914f2184463e81cb1e45014e029854914f20226016855f1471014e0e280cf008f01f41d6920b14fa4032016c02d0de6014c974804680a700b4045802503be07142af800b27c100b604580472bde01f402380c101ea023c0018035005a009404580531f0a041467486070abe0714044907b033a45d434894430392163c06b87e0820b011c04580c1005a014c5528035058e03d4167855f038a1f0c03e8db122ea4d2c10694e909ca163c51d8ff1147e1ae456f4053808e00d483d808b2bba211402987b12d0611f48594053808e00d404582850516077402992952f36521a07ace3101e9023e060855f038a00b40458047058e2e4c5068b0515d206e415b808f0aaa46cc7598b37059e0cac642408f8ad200b4060855f038a2e4c582808b15d206e41638025172e191c023819d046a2cdc4228ef119c6023c28e8b7305f20baa07fd0891ee90306016808b27c100b6023808b2bde011c31380c1000618441678025008e57ec369800b0a9a022c3e5975305c6260c01685c7228a2b7a060c0472bf6184401285a32bd24e2403e85e7071653f2045c04714fa00940459753151a0b7431a8cfb19d2289c3e582cf00820304b4489ab01aa149c3a140d5804a1b4c0018b730a3a00940ce8161058d0306023808b05ba33a467d82cf004a0674ba986350da61f2c28e82c703ee000c0b08b728117022c06a80c122e2011c07f95fb22a903fe0238ce30a7621446668e3704be592c52e40c1808e0354671808b038a29f41038025033a184407a83990182077cacd89c51f822c1407f80a30a0e2cda07fc53b0eda13ac1dc838b15090356023802501aa1f142a680ff03ee041207fc04714fa0b1c04581c501aa1f142a681550a3a081c012819d01fe03d4167811101ea0b3c0aa804714fa00940ce82c7027e274c750413f9c92328c0b781c90d221a5483d83bf006a3ea4001411196022ccc5448ac681ff022c0e2804701aa1f142a681550a3a324453e8025033a0b1c08882cf28d603fc4e88b7916022ccc5bd8cf11f41044602387c50a9a00947708f412c964e5479d86070ce205d419140ff8082081c3fe946b13a63924651816f03921a5488f8ff71c220efc63188691f525304a76800281ab022c0238a7d040e00940ce82c701aa18442a695fb059e1b4c088939313a6392407f81ef1b2e0104a2892bb027e21a207fc0d50c220b3c01280472bf61b4c0ce811127262744678808b038a3d242c789d31c92153453e8207058e13a42728145236e01f41c5868f01fe3e720a2c081223e04fe0e4816e8223011c012934d03ed03560458047004a035400e803503ee2144b258e0d22dd035606a8105858e011c53e808b038a00940ce800303be566c08881c9138a328c0aa8b7309761a541df81050a110446012819d058e07140ef959b138a081c72482ad020b500c5b940d7938a392410382c702de0b3a06ac003008e29f416381ef018220ac1678b731dc62b2a060c08b008e29f4012964b0ce252cc23386208117011c53e90f12456022c41182cf004a157c3698609033a448c9c9408b804a1824023922b21e229f442e87c50a3a022a047c5cf1fdd022e0018025033a0b1c5cb8b9316e62b2c32380c714060bac19285cf10363f5a023c2c7008e01940e2800b011642544118f410b9e023c0fa96310fee0c045828bf916e5023e045804700ca0714411909528ae157c04796e12d9d022e0238065038a157c0058b9901164f6c060935124b9022e16382cf004a011c03281c50abe1b4c0058a2f000612d40ce8a8d020a0eac0458fd713a6274406a8e49166e035c2c8859516e62e5c5068b05259a032c7a383032072392a082c04700ca0714546800b166e011c03281c5151a0b1c012855f0da6002c0ce832b100a274c724970d276258a40e48c7b1e21011e02380f980162d82047d39d2d9d011e047804681eb1d94b1a882b28b2544412892e72c461ec424481f10d25011e5b082c7008e2cc41678a2f000603b463e82c7008e2cc40128b670da62da46768afe817311cc047c61116c1011e5b0804718fe011c0478b4701b22b8c35f8b68811f3c1c4228344808f011c0478d7516c1023e06c804715c62da4359970f16c5011e5a380d915c6497435c8b62804b009451780470016019404780b900ee03d406c90e319de590a07ac025008e002c0328b31058e00945178003008e03b405c8e93011e02e41638025145e000c02380ed0f960acc30882cf0656002c33e865900ca28045ae91d713a627647e0887104b62bfa076c611059e0cac00580650a3a150407640b981720094023800b00ca2d940478611145e0b1c57f80df108e03d4b87962707b61df207ac00b00ca31f463f90e10ab63cbc72040b9808e002c032802501b216f2047c0470016019401280b901b216f416380470c220b3c0058065004a02e406c8b3106562804517834911e2)))) (q (q (ReplayFast.packedGroup 6 0x2ca34425f801652fa128c00b17a108d60058bce8453002ca04422780164cea10dc00b14d908360058f32840f002c530420580162bca0fdc00b144107de0058b4083eb002c42941f180162ee20eec00b05cd072e00582e4838b002c17441bd80162ca20d2c00b177d068e005884a833b002c427418d80162f120b7c00b16ad0586005856482ab002c5be414580162f2a09fc00b0acd04ee0058be48223002c5b5410580162c3a081c00b15a904060058bb081ab002c5d3407780162f32013c20305b6010200ec0d5026e007420180f4803b1d7c00e8027189601da048c0910d1d03fe25d8ebe81cb1a745d9402781ea04dc072875f003a000c34783bf221e566441085cf068e009a07ccfa716e5009e005817116e612ec2808925027a009a07ac00b026e2e6a03bc0771b6e008a076c8db127e15c2072c137115e2cda06fc6490c96307206bc03d0ab20faa06ad0990e2252c403e40c380162e6a055c1df2b350196250840e801b003465d801d26c50036005800d00061f4c93980650ede2ecc5e2875f0d4649ba032c0ab00c902e637583e50dd101960068065104249ca032c065275d02ae006927300ca1bac10a92fa80cb003493980030fa6019479880ab001a49cc00187d300ca3cc4388926f00162f1435d86bd00ee2d6457a8c55012d0196005800d00061f4c5e280652c9902ae6d68572812f002c40c88551041022e005917710aa3d92044c867132501960069273026e000c3e98b9c801b01f400e800d0ad201940458089011f309c23940898016003403281210f9e2f1404491cf18ee5932045cba90f9e2952006c07d0116334c21b800c811701f421b858b278215ca006d547091a084c472823d05fe287c133800c811304842c0807d00ca02247078c288113002c03e806502462f14a7f964c80cb048c090843702023874a008063084a008a023c00b16fa44647154035833e1fea016c355069d009600e8002801700d40448047038a0194012800b005a2e545b08ae92bba1ab45a64089801600940474047804a002c04440358016022c59b40258016022c59b800b004a07d406c916711d5009600580b9011600b40238025015615542a8804101ae071406182dd0c6a025c16780d5006a30fc4d595e7252a13b407f950e81af02ac2aa800b01162cdc16e883b22ce55cc76040ab8016022c05581c5166e0b7465e40ab8172022c01697570185002e05c802d001602ac032884701ae036416e90d481af00b400580b901565d4c06b800b00ca00b41638047145e3cbc5b28e411aea4a9206bc0b9001600b4b1380aa8173022c57d8b0500160194ba98afe812f011c0168025105e0c7a045c0b9011601940e2855f00162e6434d80968117022c06b87db01f1035e045802d012e1964a8b8025012e19640e281df011600b45b38a2f0006011c77f82c701ae0b3c3cf837b1ce2423c0768c7c81af07140238a2f1e5e00940ce8611211e3afa045c09701721a7c04580d70f7a037c23992b71699037e04580470abe071406b820d004a025c32c81df058e0cacb1783071609035eafd808b812e19641a3802d0116025caaf80b8818308a410740b9805a2e5404b802d017219641a3808b8116002a05cc02d068e157c0e280df01562c2204bc02d0f7a025c2398611172a03042af81c5008e0d1c3de809708e6184441587d101724adc00e8003005a0094759851d0aaa035c25d8dd5019e24e206bc0470c222dca060c7bd012e11cc00e8611017203045c980d72be6154484f8a27076607ec52e40d78f7a025c2398611011d0306308882310ba2e4a05cc7bd012e11cc30880c101722e4c03281c50c2200b441184ad147102e63de8097017103063de809708e618440604097808e025c0058b73012e002c06b80df805a2e5206bc2c7004a067404b81c50c12000c016800b0656157c9b389d10976033e0198b96812f0b1c1958347004a067406b89d313a227647e08e4919e221c406780df01ca372415a8307233e455c6bf8ab1043e096c2c78c7103a62a7c0df815b012e41b2072c025235257ec58240df80ca0b1c023802d145e28045b28f2f153e2bfa067c2c7065601940168047004a033c012819d068e0b1c19580d713a233c45fe8b07068e0b1c19580d713a200940ce8cf117fa037c01680e52bf63ad44ee962c81cb0d1c163832b01ae2744012819d19e2503206fc02d004a44ea06bc0650ffa00b40238025033a541c9dc94792bf60832067ca2f16be2d749ab8d4680a7554c69b4047804a0b1c0238053019e157c48281c5059e077c06f853b01ae039459c8aeb057a3f2c58340e581ae011c067855f120a0b3c029802d146e014c01280cf120a0b3c01680e50d42513a072c0d700a6039408180e5019e157c0e280df0a76009402381df005a2414167805326820674163832b0d425c14b168805299627b42c789d313a21114920815b12d233c44bf83931f1654b436b866d027606a40de40e5819e157c06b8047005a24141678053146d035e06b80df808e033c2af81c500ca00b402991b881af3704067c053005a011c52096d280a7035c016804700a6033c58240d780a648ac0e2853b005a035c31a8a7d120a110a06bc053005a011cb0b80cfa456071429d8c7d22aa262c045c0ab0a15014e016805301b2022c2de800a81172d84029c02500ca002c5cb80650016) (ReplayFast.packedGroup 6 0x18cc330ce1506e5149e3b583b5018621243b086f30eda1ddc239878d0cc2149c34b80228f1b2124145828524f2018cb0681990c791dde3bb877f02dd1e16424855d051a493402095c304ca080a3bfc7fd076a21243bf828d249a484cae182671f191dfe080877d8d5a08123bbc3ad00f6143a3b6c76b076a4ab23b5c0c30de61daa3b0c0c30de61d843b5c2b7240a19e23b0c0c30a2e1834656818c8aff3ce48054463872657fa22ac3570b1211647724027851a009c22a41898312380a1fdc25f04f6024a130c7b32b861eac133826105fe04846df9212847f1ff43af81f508c617ec2bf83fb0b6616c43f780630382084411f43fb87f6000a2bfc57f2de201f2231c761024201f416a86712426118c2c247618b120d5c2d985b105aa10ecae3806308f6158614485608ebf4a9c3fa85b125551d0e1028101037a073c00581f10faa0c8c701473f839e5742060c24d01811c869c6807c8e3f07d442e4705984206f237ac301060e1fe40c646e189f2384a286c5b30dc105a628a850d02d11bb637d86f910f51b9e28e82e320ce0832372c4170b091b8e2e783048dc316c40314099907e0262359c83f06321acc91387fb0ece5e2a2fdc5fb0bee008a369c7f50fe616c463746b3907e493234dc105027a0a7a34cc5531a651a4e9fb8af10d822d5233cc1f1034a1bd406a460f904e3a1a306c1f10dee06922c1cb7f031a058c5b643dd841e188c5868adb0d7a0412107c10500fa189410783d315fa188c307420f867a189403e8695027a188c586810507ba072457c820f0d5e2c1c3bd87c10d76147457e83651fa607bc114420f8c4a1dec3bc802302a600943b78b0b0fb21cf43118b05067a2bec4f889af135a33c44bf8c0b2b323a1c4138b110b0646a49dd830b0612165c44188d705520ab419380bd193e183436c8f47041d0f76312868f0c46189403e8b05067a0f7433c88270d22076cacc80968cf3363c582408ba7de022a31ac5ef11da312c7cc80228c5f072415680bd1bc9183630680248c532c2434e8b068c4f107c2bd45178c4e145c71e4627906e1e94393906a8c4b0e94311c1371609188629b851300fa32bc1c785cb24f118662c984b519e225243ff433d867a2c1219fc0cb10b5027632a8653196a252470b8e210aa2443404e8018867b20d4082833d067e186456d853b15fa1aa4584876528951866082833d067e20d436086ab15fa2c242538da92c1a4b8a308c10719960c8a19fcdad07490cf6082833d067e42a43088b0d074a1aec3bc8d8315f9184619e90a9067e20d4082876b093e1ec41468adb0d821aac57e8c6d1611183e35d8b0c8c1b12d425d8aff19b62c0216bc5ef1e4106de25a81b6857b0b5c0de82bd04090bbe64c96aa838f2ccc0fb851d085a05c429481ef094e2b04b2d803d082a0ebc305927900c6065c281863b2bfa0a0c0e382ee8c17596c1eb84a727560a2461d823b28aa1eb213cc1970b5218ea06fc7b901bd09d613a82788c1312d4a6c43e587ca49d2303d3fd01a9181602e949e8aa31f642a8433b80fe0cea2e5c05d1c3915a62b4860e8b9315a42e445c58ad2172a2c5c5690b8904962b48124887b15a421e44398ad210e221fc569087d000e2c580028b0b161400145898b12000a218c431000516ae2d580028b5f16bc00145b38b66000a2c0c5810005047e08f80028aff15fc00141218242000a091c123000516b62d68002885710ac00145b18b62000a2fdc5fb000517ae2f580028bcf179c00145e58bca000a2d4c5a90005169e2d380028b4b169400145a38b46000a21ac435000517de2fb8002884f109c0014437886e000a217c42f000517a63ed800d17fd17563ed800d0fc9171e3ed800d1b9116f63eb8c0086fb00541be458d8b26350a2c3c32b1cb915e63e9959a8aef0aec02d456b8572321a1f3c33107cd0d8e2a9938281d70d8c07545678f6a431a2b2c7d519a1158e3e98d9a8abf021462041ed8fae07b223cc4792021156e42496468aaf14bcba245559bf606322a8c4b50c31153600a8d64881727ac20545498fae5d722a0c7d71ff9006600c8aae867748f419d45078aa6207a15ac2b50a0d005e00b8d288a7720cca5d4527906a5aa2291c0512759145e2a988148a1721049a345098a963d72281c54f240509f619b827c8a0301849a1418f831e0352275cd7303f5085e10b810089c724740aa44b18f4206f2256c2252095123eb5e81bc88fb49f40d24031803a00c2233cdbd0221114e998810488974a3c0614443985e030a219ca7502a910b631181f6884b59340c64419ab420632207d50d02dd101e9ea80d4880b3c9408843fda6ee07c21f4d42702010f96a08847287b74c0406143b9a47e06321d5cbd503790ea65ed8110874b2f7c082439987160ff21bdcfd904090de668481fa86cb0e9c892435b8b0e000a1abc58d00050d566af83b30aa6296439943498f5a1ea4142819c8017002c8384345801628f21a0c00b133904f6005813c8647002c77c431f8016476218ec00b11110c16005905885fb002c5f942f9801651d217bc00b08950bd6005909085e7002c2b14031801600c2178c00b1d090ba600593e485cf002c96c42e5801648b2171c00b24b50b860058db885bf002c2f442dd80164ea2167c00b242d0b1e0059106856f002cb3c42958016572a149c00b2b990a4600594cc84f7)) (q (ReplayFast.packedGroup 6 0x3b406180650262270c0c6860d0de600dc2d285a9255a0af6031828b10923ce43d98e15297100de0de810500ca009423980ed018604c44e1818d057a07c4380860d0faa00dc08881fb0de60afc33c81031522239c4b988870bfe143c080864d05b212cc0aa85e50b120adc8978cab1a6d19e6424819b058619e40cd88490d870a146ad95548587127c2f3863e857f01940128473037a0afc1998331064a041407680c30262270c0c6860d109207c40fd86f306020c3c77e8a5b08d60b0c0cd94810cf3008c2ffc1230bd61622161c8490586008c3b0819309c307141b842c3804a0a141b781c51c1a098215fc6f3018603b40988065138606343068527037a04140128473057a07c438087d5006e04440fd82c309c20c041878ed91c063bf44e98e4920720aac05e82bf02065cec05f81a714c50afe424802508e6066c2ae87430a1e048c2f582be8a4f041442481bd06460ae414681031e72385466544e19092270c0c686ff0e02009423987d50de60b0c548829f0206066c27090e709660be40aa85e50c79138632985268587009423987d503f6239c4708887194e302c40682a90556173c05e82b712621934080850f0246064c15fc33902f90ade3dc84b9096e161420b86df228e06b415f413181da019406186f3056e19e42d3809881db030c07682b7247a19e2076c1bd020a04f4032802504f607dc0f884730faa00dc08880c303f61bcc32c80ed031a169c91e86f5034a08ac8ca86fb0df2380c4e98fc1207240cc27040ed820a07dc3ea81fb0e021bfc12f8221073e30847e09039237a02c45594065806e04440de80c303e207ec3798065031a03b40fb8131034a3fa4239827b020a07968ca89d910e212d43ec89d11e8e274c7248fc10df21bec1288a512df639bc71990330a9a1bb452b82a114c622dc00b81e5019202fc79a413180ca063491e80c281db01940c680c30de60c6442087f4814f52040114065806e044425a81bd018607c437981df0c1a1db423980ed040a04c442480650332064c2878101039e00cc4b78d370d5a0efc0b784a70f66102c145965e80cb07c401b8111096a077c30687010b261db423980ed00ca07ec77e88ad02621f6406186f30586143c0a986c3196a25247a380a7020617fc0aa85d30aea15c408c86cf237517fe28787db2f221b32053c11103f617fc053816e8d87030c0328131068e07c437f81fb0e02295c45b860d037a00dc088876d08e603b41028efd0de60af4161850f02a6061c3ed87d9114a24e44e886c302de1b2c0aa97910d9a040c6ca81048d9b0ce4040884929c2150c252863d0c0a1712365c4b50ba6147c40683c30662296a361c131018618340f8803702221db4076806503f61bcc161867d1822254437e86f707da1b0a2ffc4a701ba0fee01f830b9cda01f2161c1f1037a12d423982051092040416181cf00664ab44b794811a6e1ab40b783230cc61e1c2468be32a4e147429f810302aa174c4f140658eda04c430680c301da081401b81110b26077c25a81bd0de6049c18583fb00c60194161c4a50202212410287b30f520a1433d8023091a122c22e840b015b1ab40b74065894a2124102811102fe064c0cd8103007e0b0c05685ff0762198c3d98065050a122c01143fb9092044425a806105160fec0bf819b02060b0c05691cb0bff040c088816f05ca47721fdc849198d0c2e093860d018604c442486f30a1e064c185946300c50c2e0ef86f32c0619c215ec60d018621240f881fb0de61cf4005850f0f561ea40a9828b094a2a3c03181271df904c6076876d08e600dc088859303e2077c25a87d903f61bcc0fb827b057a0fec3668671072617fc77e8891061627146bd8ec50262136a2ffc7550fb22a3c2b285d92ca90fee13d81f708e6164c38084b50fb206f40fd86f301263b6418589d313a219c477e8ec51c9225247a38393115a136c034841f1dd903b63b684730c1a077c01b8111096a06f406181f103f603b40aa83fb00161b2c7068db7020a008c551876103ed0fee07681550c1a077c3b68473006e04442c980c30bfe38346db802307f61d86424828d0326356c89a45ff8c1a077c3b68037022212d406181f10de604043b08849051a514c6ad95c3255a52043c281990bfd1d86239827b1db200cc4e840ed8c1a077c3b68473006e07c406185d301da1d823bbc32519951d8623985d30222164c25a87d9037a041471481030ec215c43678ee9064a332c13d47618222164c37f8701096a1f64379894d1d8a40e444c86550a9a1d82076c0370222164c25a81f10fb21b2c36680ec8edb03d4306476b8a3e05ba3b0c11118a6136a34bc2b902050e3e1c7909a8a4f19542a644e1a37a2aca01bc6f301861dac01b84e1240a06340fb8105027a149c09b84728a4f06f40fd86f30656404c64244e18ed61bcc01b860d031a030c2db81f1256211cc0d2827b232a274c0de8e4909c213941da955089c314dc2a78155020621f408240378ed6030c01b860d1386063201bc6f30ed600dc33844df8c9a0f1449740378ed61d8406181f10de60ed4612818d0e021bfc29392ad02de153c081853702aa137c270851d076a06f40fd8697051a0a2c1028063058600dc093819902a2295c45b876d08e6009445e84bb1a9604023b6c127037a031c1a3877f0a1e054c08f818721f91a5e4248f390f66) (q (ReplayFast.packedGroup 6 0xd7470a813c86bb04f4396832305660d74061431d81a6151c4714293827a0184149832305660c741468725106636ea18ec13d00c20a4c0f081050572040c19182b3063a030a190c03d15290c760cd883506ea148c14080232c1a598431f8461095501860f08323027a1ebc03083dd05760ae4081831d064217cc0cd88350f8a568c2f987750902530431f47c5850e08f4aa4432183c20f7415d80c2863b33f4190831c83e700f40428d6107aa151c0808ab91e7e104c7e8826b1b86124423d879506b60d144cb40618f5e07841918061020e0aecab28b0503e61e5c804819f0f451e5e02e941483e70acc09e832303c2018415d8b05020e066c3d7956503e60d0480484990f45126e21a8584893300f424d85591e7e3f447d241f3880a078403082bb027a2c144e18b11020e17f43d795650d9251443cb81f300c6530424c96b70f4507ce0838323027a599c3d140618bfa1ebc0f08323027a0acc0d2810501860ae4081819b03e633f4804818d068208ac3e281010f8e10143cb806100c6530424c96b70f69018632686f300c20a1c37f962d2996163c2c986e48f8f040480481a5033e1ed23e2c5fd0f5e4024115834119fa0634006813d03c2041415c810303360694379832305661f1403082871ee61bfc0e488052c5a274c4e8858f1c9233c41588fa3061e593c0f081050572040c0fd85fd080a166c3d281550e8601f23e2d009068233f40c687af027a078408282b90206066c0d285fd00c6530424c845b08ca074420287970c76150c3e1c1a502aa17b42c247a58966032c152880513a6274481c8cf11e8e298c756887a8f3312cc6fb8f9113a627442ce8ca3207233c47a390371d5a032c72545ed8ba617b23cbc5cf0bce17b62c98f9083e7030c09e81e1020a0ae4081819b0f5e06942fe80830de60c8c159805f00ba1e5c13589c3001a1cdc0c685ed02aa07cc929851d0a9e1564202816f0f4a04043b88799054a1e342e991df0c3224e23d2ceaf0b52179c21a87a483e700f40f9816f24461ef635281008bdb04f406189c3031a00340f081050572040c0cd85fd08d613c42a185ed0f7a04043a387c306620ccc44589450f1a1db420284b5231e164c4e28ebf1d8a194432782fd0d4a14d483147c3900a58b44ea858f133618ec24887948f7b0f84bc6479783c2041415c8103064604f43cb88410c070c84301479780be01743d781a50de61cdc0c682b3027a078402f81050572040c0cd85fd0dfe021419187970f7a1e6679d877102aa078408282b902061f0c2a78559080a02343cc47c38ee2055409e81e1020a0ae4081819b01060c8c1599253007a1f0c4e891d70f311f0e3b8813d03c2041415c8103033633c4496858f1ed218ea3cbc0850bda1ef43b887968f7b2ae408087b58d4a05ba3d7c1e1064604f4159828d0f5e041406182b90ab6040a3d7c323027a0a340f082b3020e0aec2ad8b048f4b04841ad46ff864a55a20f0c1bd06461bfc0f08b27027a0a3408382b3163e59ec07692ac83c306f40f087a38d76103a3d0c1210b111e660488a0b05b216123cbc5431ae252b23c6c2d9086a1e1e2f385848eff0184ab5476da57602d44ed4767862a0c5c95d47438a864bda37fc1e1081e06f435a84068df74b84bc641138226481c31e46f586423912376c4350dd11b9e18b836c8dc339a4146826515721d9c3ce4411851a021424e9787157107860de8107163e06f4370849b064600f409e85591b0e0acc0f0841101a63174011441183c206f423f8323027a156401e8d8708221a548f28365005d1046191803d0ab20acc09e819b24a606f423f95650d4621cc59141e1864604f415981bd08fe00f42ac8d8703361b9c0f08323007a04f42ac8d87037a1b8424d82b3033611fc3738023082201ec1d3848e8dcf00f437346e1820e1b8419146e78102076c9298b23005e4fcc1e8836483c307842ac819b007a35841e9807b24a51b862ac803d0826462420a45c190823674321447f820e0c8c09e86112a4e596c7738e68873b0484001437b8d4e1a8c10242d18b46347a103c2d106f5067e0cf8cad01860e740cf85c1156a0ecc33b81b10146595c4098cad160a081c660439d9026041c409810502060ae40de419f83de595c409819f156a422423f8d1f173e1b9c00683b31abe52cc22d906f289a274c69686e1073a030a370c7c10185067e0cf9262873b0e9474a86ed159d067e23f81ef2cae204c1d9851d0a96030c0cf839d0dea1b843e046f5973e26b465386db27d11b861d286ed1729067e2c780c303461bcca608051046e1b843e0813d0566067a370d3d9173d11fe01281ef2cae1b8423f86f50dfe1bec25d92b88dff07bcb2b8813175a085c5d787c1135e2e546788f371a3d1bee37a847f2cae204c0128ec700661a8c4d793810f811bd60f7965710261b84012800d03e200dc08081a50206055432684bb037a031c01988991d7e24e44be858f1fb6347c373447f87ba204c37a8103057211fa37ad3ff07b91bb616986a315a511fe23f92628dc339940c646cd8b4e1612365c64d08ea3f521c6c42b071a59940314679938a274c370448d80c201742e2439187be0e42243c62b0f550fae2e98c0685b316942d48062857f104c24583ea857b064c83d4259893e12343d441319092127c24392db29a503b6424825880cb16942d482bc806f) (ReplayFast.packedGroup 6 0x1b5232bc07b020a06342fe8107027a15040cd816f034a018419182b30d4a0ba435881010cae0d0401b8dc51f2258b44e385cf064a266c3ca826b06da1bfc18b86970b4a0e362c2838d00f9195e080818d001a07ec364860323da1a5c40182f11ce6274c4e8830d061e1c1c4a48865009e22cc49181010d2e18fc0aa84bb0ae215d444c83890846195c03786e7800a046231fc543005618fa34bc5cf0ba605542a1863f8e8652b2308c287062a084cae746038336170470a877f05b217cc217811700c517cea0080230bd616122e0c4350b961e322a0c07b018514b637482cb886e01f215dc74f059501ee0f082bb00f62c12107c7710dd907ae2e7858480f70acc09e8323020e01ec1808d6d03d6078415d8323041e0184083813d08222c1422982938336156414944118f3a020c2084523908255243fd82871b39083e0f082bb074a0c8c0f082bb00f60c041598107027a0a3410744ef8dd2504c217806288ff494c0bc81770a12018c1b180eb2b59103e01589cc80f701ec0f082bb00c24e84974840708a61ad423f840e8173048ca7f80b889031b84926407b83c20aec582807b090112ae65396df1e36297a240c107027a066c19181e10576559435d840f0ab20e94149845288c3066c22dc5591e7e02ec24c811480f70c8c0f082bb020e04f4159828d00f6083eb3d8b0480f7078415d8b05080a078415d8323041e2c4c0308107027a1844424819b064a0c640068b1100f646c43f2858f06cb0b0c70a407b937e329ca1d8f0480c3041c191813d05660184203807b051a01d41b286b5081d0d960618365027a0c8c083807b0476063400682b300c20a34424819b199659ec0288433080a116c28e82f908c231dc17a8e152bfe164c1614461820e0acc09e832300f60a3418b967a88b70a34b3d80510336444495644338336153c640436585660c8c083806100f604f4146807507260b7c0618849033659ec2a787c518d60144277806281ff03fc0aa435da6e25e321a9cdb72a2508ee1468cf5107e180a03ac03d00ea08ec104410783c2041c34b8104863b033406582fc80f7018403d82e88573174c25d86c9031a00340d287e11ce63afc2b189bf0e7a1d3c3a68649082e329c5228f1b08823c3a158c88f10b501ee191807b00c204f415982b90ab2068c7f382b10469068e0cd81a30e610ae603d80c28563358401e819b0ab2425c92995af02f20ac402895ad2be10ac631e863b01d61284ad6873a834721043e2873508c2170208bc12100fa10dc001407b83c20aec22980618646078408b82bb041e2c4c03d81a30e22417cab281072012018415887a3007a1564b34830a85630c8c09e8107032a07ac149c8e3005e0f4c1b241eb8f4655920d1c07b0646078408b82bb041e041c030813d0566283c70a8240823b4c44bc6407b822e041c191807b080a068c08e840f06aa067a08ec07b080a078408b82bb020e07ac08e873283d70fb40f081170576068c03d8405020e018409e8b050336153c0f5872f0e5a12ac2e041eb8a9e5144add92ba834701ec20281e1022e0aec0839009023b1e5c582407b83c2045c15d8323041e2c4c08380610de604f415984c500f61c4438d90090e3255940ca8b110d76103c01e81151602148408e8325054a1504956837117de068c2408022823b2c0401e820f162658b4046858f160a156484b9253265605e42c4407b80f607ac08e840e83d7045c159813d020e0c940f582418e66065418b852c83d71aecab2411d822e0c8c0838061027a0acc08e803d051a1ccc3ce8ab9032a0c5c5f7411d822e04f419181072cce00f40f082bb160a156441689c30e6d01ee19181e1022e0aec107835906822c4c0838061027a0acc08e9565232a274c72486bb081e00f40f5864d161232940118783048202f403d82b107a60d4a120d097160907aeab281e105761aec2078107113212cc2198d61074904562a3803d063a045401180bb02962fba08ec20f16261bcc146872316223c144e88cf1160a1f8c180967a822f045c0828061027a0c8c0f082b90e660acc0818e15032a0a34373411781860d740c68293001a06942fe81e1020a0ae408180610de60c8c09e82b30336047401182810a46274408b836d064a07aa08bc29306ba17f4379818d06023e2c4e489bf138a0144159813d020a00340f082b90206066c030811d00460c8c140852313a209040d28317255a4024230845b068246546fb82a50666173c31d851d0a9e150c17c840502aa344444c90390bda19541ad82fd022e02a4446452399e21f8c180833706d907ae402873d0e8e48dc080411d827a04740f5871b255907ae149835d0bfa1bcc0c6811d06023e2c4df8ca7047a01440f081050572040c09e819b034a0d0439b8df708c2116c2e7863b0a9e150c3e18404823b04f419181e100c2041415c8103052617f40d2835d031a38540cd86f3056656b408e900900c60d04a60846108ca07ac4e88cf10bfe463c0e8811083d737dc2e785ff0c7647a42a18154823b04f415981e1020a0ae4081819b0646018414985fd034a0d740c68e1506da0204379811d13a207ac2a1802b063a4b1c4cc41eb82aa07ac90e84818b5217fa08ec1e1020a0ae4081813d033633c4496858f023a17fc131918f080907ae3a381010e7a01f4347869107a64dfc0f58676823f047c2c4435d80c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55443e80c71c922fb44e99195053207c20c0c5b70a0e0d540c08de70a6e13942a090850e3232bc1da814b00c608bc377959d0871150690a84e50ff20e2e908838b27f506061aa85070b6e0ba48428181054756145ad418180be0b9c3e089b71a7e4e444dc8871135a329c18092ab10da11040c096f5243a1cf4aba86e883031f5c15191d7092634840c08b3286ab141c17483550a6b16dc29b8527995e3dea1aac05f05ce1f044d68ca708ae0d52283c5b70a0e0a6629382992109149e14c85070b6e1fdcab8839d0242431497e85888a0f0a6417485b70fee1fe467e81210b1211fc97e42998b6e4aac14c8c5721be430c00144998b6e379c2f290890b110d365858ad1164a2ef406394472ac506061a5818106990a8e56391d715b106060c082a289272f0c8eb8b7a890b48745b9447f8006409c2c444058fee10143fc445788fe115c5994391872210f404184851da110c6218878688ff1f5c2e9946a88af2de458d8b7b08430cac8ca4407a3ae2dca202ccf503e90e168b6847286cb066c2a78c6a86c73d6c5fe8bc886ab2f0c23983418d762d6a191c16714590ace18092ab06960d3422082a383062a6a14cc2992112000c2c4845725f90a6627484ed0c36115c2c242818ce25bb41da8db526a907f61938d0483e73674395883d1eed05e6218807c829b5294289412d8b2659fc30441158b263142083d2ad109216941b2407b9996156c70a406197c60b1202fc07b00be04f40308527018503aeb33835500c6065408a405f88420acc09e8323020e017c03d80eb08e604b40618113804a00f40cd8559106a3cfc0bc811324a605342e285f5094243620bcc55903363cfc0bc81fc825b01ec075847300be041c191813d056615040cd883506c62fa4140967681d701ec02f8107064604f4159812d046a03ac08880c303c3154c2838d61007a066c23f909681d701ec083832300be108409682351ac2055407582f5006e0d040c681a5001a00f409e82b30b0217b475f80c30b1e066c2ac81e0825b01ec075822b006e0d04210818d034a041c191805f027a0acc0cf84052cce00f40968155018617b40cd855905b207862ff9252825b151c061819b1e7e04b40bcc14d092504b60f9811481d701ec210818d020e0c8c02f8061027a0acc09680eb1abe10142c98603018503ae096858f01d6173c03d81070646017c09e82351ac2055406185d3212e4cac2c4412d81d6173c03d8421031a0694006805f020a07ec08381e1064604f41598179080e08d43818d61125a055406189bf0ba6176c2ee819b0ab2425c6538f3f017a4cac86d80a314be04b408885a30b1104b668a892d138a3f0476289bf09663afc26d8a6b0cca2214151812d023505e6075842100be01ec030810703c20c8c09e8d5f080a05e414980c282f319640c681a5001a0fb408281fb056604043a381790186357cb33803d03361564416860300c623a424c811502a905e64e989d112e233c4756880917b21f9443d887f0532244c4878535070a1ee453781d30d1503ae03d8421031a0694006805f07da04140fd8061020e0c8c09e82b301d613c46b08547046a04049318747080a200c4e989d11d8a33c4756880917b221ec43288ad123e251c0bc80c28a6b3b1444c95b509b505e64a486c901ba180c29a84b50b2640542c684d681d701ec210818d020e0c8c02f803d027a0acc2a0819b0ab2425c929817702f217f42c796610c76128432b80eb2b5a018c28384050b26045a32bc05f020e156403d8421031a0184191813d0566498c20285930c0517f602f81070a821564191803d056604f40cd925300f610840c681a50ffa003403085fd0e060354149926302024fd420287471006274430c86028bfb150403d8155084206340d2805f03c201840838323027a39cc39e874702020a4c20382b90a59160625981551ac201da24ad59d07e5124e2a3803d1bd1108609e8323020e018402f854107f3210429196a32ce61284637405f80f601840838323027a017c06183190a450fce10988e51c2a1604a51438d886a38521b6cdad0f79017e03d816f034a1ef402f807b027a36b406142a594fe43e442f405f80f6018408383230bfa150402f873d054a08aa17cc543081d0a9617481d18dd219c49cb82f92dda49e202fc5410bfa01ec0c6800d02de069408281fb00c2041c0f08323027a0acc210858f05d2017c17c84050b3a164c2cd8a57054a124c0e88804854b0c8c083806105f2101403d818d001a05bc08281fb03c204f415989d70c060a941a085cf0bca055428f87a52af507460c685930b3a00340d281fb03c60d1c198833303a2173c40189d113aa33c44cd8bd91556180c01b879485f3153c27496ed016a4aea0e8c58f033607ec24a82a50b2616640888a5714be153c0e8846b21ae18ea152d2e92b4e161202fc6a50202066c0c6800d05663ab438489c5138e26fc651899b194e200c40285cf064a0a9417c879504d61bfc1b6869700be0e3217cc49107f20fcc31d82f90a8614140aa44958b1e166cb2781108927436c4018a7b100910862a0807b02de069432b82dd00f606342fe81a5020e1084352879102021a5c7394421892a124c03d81e1031a041c09e800d00c20c8c1598603068200dc6e28f912c5a27144e382a506620ccc651888710ce177c49183f907e60f0428284210f72) (ReplayFast.packedGroup 6 0x18ec0518491054243ec3ca434d813e062454c812f0fb6169c2a08cfd0fda049c090865d0f6e1f541ac8a1916ce2de4a238521238e26bc4d689b9196a35246058871043e0d340cb81510146279c26c8699889a255232ec189013e15042d383830cfa04bc30784f50cba2c9458d91c7135a329c6fb85cf0a7115067a585408cbb169c097832b100a274c7e08e491a5a39348e387c111ea2b1c580851d007a558c41680bd13f6065c08680a320ba0a8227aca0116ce2d7457f8b190656380c40286bd13a627444ec8e491a5a12f4438887d2ac61f0406584f51e8e261c42f88b90265183e3a587410e9a1d3c5078b79164a511ca8e91c7019a26bc4d689b9111635246058871119640cc43e8a51183209422adc43b06b50e0e0978bb716d22dec9ac87d5238e0e0c4d6446f8fae175c237857089275c5453543cd8bca144a04fc09f0d2e06221d0c18500f1027e04f869a826709b4b6681332b1109460d781d8813f01dc1e681550926183c4e98fc1194e04140978111096603540fb86990ab61f5c2e98251206a197c32e827b037a0a841d084cf013d183e3768698892704bc1e6811102aa12cc06a81a503ee07ec34c87470e9e04042ad87d70ba6124c4e98fc1020a44e4128821b206a192432f81bd1cb25c544c3449384f6475a1e6c3cd0c1e2cfa1e6c699079a1bbc2498b750a4204f43e089ad194e1bb2249c6af092511a621784688ddf04bc23343cd89261a640c483ed0e8e1d343a786ef0d5e2dd45d08521096604f42ad87c10fae174c4d789ad02c62524653854923ae219c00383cc8ddf04bc6d144938d3204bc5b48b7b26b2148409e87c1135a329c24986eda43a156c03b449396f614843e089ad11fa329c23b80770ab6152424946dbaebe471a249c6c90cfa156c044832d09251b361ec8ea500562fea34dca7108e51a660c486090d2f199403b442188422742332c53f1d251826097860903e211cc08882f502aa1f5481a89d308e6069413d91948c13182453846578d5e2eaa304c60923822dea307c6af1671182630486af16c6148409e87c1135a329c09a4609976e2da45d287d50c8e16fe09e89fe83130624174812f0b7e4e5c30445bf8e321bbc2e585be8c131c6433843a18c92192c25a892b1202238426c83a1043e15322fac69f0201156e2d3855b0bea17ac2f38023042a0b2c37845fd8966003a2fac7730b6f1dc42db85e38bd6008a2a9c8050fae154a2dfcd9d153916de3b987710b03008c0918588874312d41d090ce819b17740668d1c8ab70b2c36645538e3217042d385410be610bc955408981121d6a2a0c5a70ff110864bf83451ea6105c2a34189884215040f8816f08e6069411587d50d4a040403e805f04f606f41ef81888a8f179436645418a82151c35d8b528a8f15041a0854108421f543a08c610d762cbc09e807d162e0f7c19581888a8310840978bc316aa2edc5b487d50a5604f43e089ad194e302c630807d263e51ac1ef80bd196110860978421006e07c40b7847302aa069408887d50966147c02c84b308e61d043ea810503ee07ec02f827b037a20144e989d113aa276425e8ec51f8239246518f47133621c44f2821f1be65bec60e831d08923e043ca442188420a8a24cc7d90f8226e443889ad11fa302c4d78d4908123d1c719821f1839108609784fd00be1f044d68ca709321aec5978b5308422c5a24cc12f09fa017c3e08bb70faa126229cc7a119f912664d6812f176e2dec5b4935907075b7c1bfc9ad194e2cfc78c8a1d161a302c4d78b27263e15dc7a380cb097a368209acb3917462eac5d28421164104be09a812f01850bdeb258670825f0e0c09784990a720dfc0f7871907660bda29cc12f07060dfc24c819f03de04d429acb950a0f1aac5744499826a0e0c5a6837f0d762e62202c171198612121c1c383025e1c8c9744383826a1c7c097431b85065a0a166c2cd06520594ab142cd859a178a097c135025e030a14cc6af173104be09a812f06fe30ca097c135173e04d4061812f026a141c5c986af0d3a2e6483a8b94825f0a6409a813d02e21262003c007070604ba14cc507026a16b429a8405063614e485b829909d10c6e09a8507027a05c43e089ad194e0c6a202c5530d3213a495580b508090c6e09a831b0a8114d62d696d503ea1c4c29a87f88a8304d42b9845e8a6b10ac955431b8b5a173c2c48121080a0c6c95583af0db5141e09a80c3026a13b65a686b51725137e3e089ad194e117a24cccc308ff101c3eb84851002117ea198b36885710bc05c8002871711a4215807c831f048423f84ed09ca02d40b0418183021abc0c787c083032c3456993811d2904d60c08827056648f409a42b38a6e4a1a09ac18112ba04d42a5845e826b06042db91f924ca017c15981bd10da16dc09a815502de209c1738103254e031c01281f10fb212ec17a84df24aa0404192860e856716dc0c091f924ca21b40c085b7104e4a9c0c0926506020f742db91f912ba017c39a84652641068605e81910219060615981810a9e0682159d23d05650d56b8b85be856706042a785b728820ba20c0c1810a9606862db81a08533422423f4181a47a16dc0c0827b08e60a646f38537093214d427287d7014604140d28103037a07dc0fd805f07161fe41808c710d3615246908d4912060aca14cc105037a069408185b705ce)) (q (ReplayFast.packedGroup 6 0x27c0368825025e2a645b0406d80d60ea4221406b813e01ac1d48b37013e00941d4822f163e01b45cb87190ede52f47b382d502a101b604f83dd075200942b9813d0f8226bc65a845f19ca0edc25a89b910e226b447e8c0b129235243fe8f4708d201b4037832908120b34155821f02ba0324313446987522e6404f80250ae6117c1ee813d0f8226b4605867d04862dcc1ed86bb14922d34300862f18f5090e25a87c1135e3d1c7198e6f196a33941db89ad11fa252435d824288bf04bc5b083a9813e209c54c822f845e0ea406142a7a02a0a9c73743f18a9a197c15043a9845e100c04f822f00d630ca117c22f247a01da117cd35013d07d61df840a813f027c061809f173e027c59b822f08be0fc40fa87130d921e2404f812f0752546ca3243a980be1f044d789ad16c212d46058ca70fae017c58f8b05065629444028e6f0d0e0ea222fc3f103ea08bc04f812f01862e7c02f845f08d251940a29199080511a63eb84de88bf017c36487890ba62cdc5b08b93163e2dcc25a845f0f82100c8cc946488bf0cac3eb89af135a39bc32283a887e307d4117871308be08bc0fa8713017211a41f893651a490fc695582ff04260fc43fc44698e2602e42a0445f8b6210aa1f8c5b300c50b063ae852c845f08bc27a423f896a32d42a9422f847e027c097822f05c651940a28b9f172e35845b087d7096a2cdc58f9053172a0cac402864d1fc908be11f8469135e352465a809f025e2d8425a81f5045e1c8c04f90930ce206c41c984d50b1e2cdc3fc8b1f1bde2c1211fc09f173e07d41178723013e04bc16082e3028a51946b08b95047e141a160c2c1013e2e5a160c2c108ee08bc0fa809f027a1f044d78cb51a922c143dc8723212619c40d8839307e10b0604f8b9f08ee1f5404f8b37163e0cac16087c1135a329c605845f100a34843aa8b052a3a5d8c2ef422f89ea027c1178b9e8aa7252426b812b221908be117809f080515465cb8f57172908be117809f166d08be11781f5013e04bc2b98b61163e117c16089d31a5a393409d8acb258213b2117c09f17263f3c117809f025e2e5c5c985d3166e1f5c58f8b7316c20b042a88e4d0f8212845654551896a43722a3c0bd060908be04f8b931f9e08bc04f812f16c22e5c59b85cf027a15444d68ca7166e151cb598ed88a8f13c43a987550bbe05942a345519c9a1f04565851d06b9151e4d68c0b259908be04f8b97013e2dcc0978b930c8e15cc2df8b6083eb027c0fa80c2829f1c643f98c93029e1bac374822f18ae018a2a0c2cb06ad126627589f086f30de450241f58932027c0fa89a7013e30ca27ac09f0185126604f80c3013e110c04f8499025e13d425082e289eb2cdc09e87c1173e2e644d68ca7172e5acc8ca44a19ac2519224cc09f173e05c424c813d0f8226b465390510909126604f81f50c121246953875f0b6633f223bc09f025e2d82234c13d0f81115e057929113463d7a224cd492e3239ba210cb752bb648721dbc4b50b2a58421d8c753113d0ea66538c0b0a920e3e02d899086b31cf43318d6886432fec1db86cc83132d9c3238b62813f48f404f41339662565c59e8b3916662c54a988afa813f06240d284730266027c097827b089204043a3810500be1a9c10283210e32154cb28849113a606c41808fc2864300dc0f887d508424652164cb651612313456742b796d22c346268ad283130b2402f844903120ec40c48449056e079635192dc831311241938449056e3a9c15b844927be0624099809f025e0ea43518a990a7e2eb45918a15161250dc3ea88051c06274c4ea81c91f823924696899b2df64b0c05e8acf007a20b4955838f03ca12441ac861f00fa0e9c190438f8bca151c1c78518856f11249ef8133025e2cfc50e8bb716d250e45938baf161a1f54326880513a627444ec8e031f8222644bf8871043e12d42d385e5056d11260c4866502650ec65da83838d562bda1bfc6ab15bd054698b84388267017c0a8813302a90d3625083b108d104ce16481bd04f604bc08881a508e607dc0fd81f1020a46544ec887109661f544e88f4713a639247e08df32df6294443e84bd113240cc0658a6310c6193445a88cd0266061477581d8864f2ed43518bc286173a9c59f415182a20b2604f87192a3606220a8c09f031204bc0a88b31168a2cf459f8b33238e26b465391e91bee169c2e785390a8105461858bc302a21a8c5da4151825e0c2c5b78b81238e26b447e89af1292352465a8521165a41345e18bbd145206241f6867d02a21f642048f47162654748198e3304870dfc1218327083a17448f8857b01960b22193c327069a07f2121d1c7135e352481987d91e8e26b447e8409137221c460589b5133625fc4a48cb50a42558c24c821f01961be420d85510b22112436c85d114ce090c3ca437f8e8a11dc61c834d9116216c48b80cb070e14120a8c09f031204bc5b78a990b4e150467e87ed162603f4090819702a2028c803430b825e0c2c9ef83a906fe1a8c1a6437f975a2ddca1b886b1db10d365db8b6916f64d645d787d50a42471c1e4837e8617027c54c8189025e19f41c1834d08ae1f5c4e989d51f823924696899b0f8223d428e8229096200f4195882d0c1e4aac27a91c716f2281458081e514a2558c0e480bd09220d6430f830a89231fe4b768d9c86b333f43f58197021a) (q (ReplayFast.packedGroup 6 0x2e7c036923d00d601b466280d9005a052410f87d701322e4c5cb864700da2c145c9805f027e00b40b8806b1afa30ac11d82db006a13b20a4c16100d902660358fe700d601b46628713027e0a3441f841f013213b46ae8f390b160524138403580d60a3441f8d5d090231bc01a416180d620fc1cd413f80d601b441f802d02aa0d840f882f50faa04fc08884b30186142c16f810511b632fc86681030632157209fc06d198a01aa036c06d00de01ac4e180c280db01b403b40db8fae036a036c06f018601b41748559034501b603781bd00be01ac6d68473020a0354016822f006e07c417a822b00da04be3ea81550206031c0888229015e12cc73787bb24aa057449c8ccf064647c4043829f043a030206dc5d305d500b6035812f107e0a3461b802d0e46269c913816103e6120409f80da83e701ac41f87230afd04fe097802d02c21c8c0359227107e0a3479c924d0f9a41ecb76900b0dea04fa0b0c06b107e0aba06dc06b051a20fc6ae8c6f249a570c3fd867b04ce036a016c3f9005a0584201414f8bea05ba016c06b025e33140b0812f00d60a3441f802d1ac20f646ae8c6f027e41ec3d88ea5093a008a09fcd8d1f5a0c12016c06b01b205841fc806b025e0fcca32806b029e00b409f81fd03e645b20fec14f069d07ce5c981f3160a1f5c02f84b50d6a07f21fcc16101850fce11d86b287371b4c3958cf50a1a36621a7ce0d029a17ec1ef8305225e1152138c06b063219820fec67f1af907ce32381fc82c301ac09781f3107e48ea0a7c06b107e1d74389924c825f01ac09789c300ee04bc33282e8825f01bc06140a594d6295c05281bb054101be035816113862e640b0806b138601bc61640cf819e2e52037c06b025e05844e1802d00be05c43e0812f004a0f740358161182e270c138858f005a1ff4826834f0b9e053c4d688fd135e05c458f8a0d0ae62e5c5b98b611e8e38cc204806e829f01ac414876f029d089e2a5841482c301dc097816100d636b45cc416180ee04bc0358dad181100660008018825f05840978b9e82c304bc5cc816107f1088e1cd84dc82c30fcc02f850709ea058423b812f00d62e5c21a96670a1a12444d68ca70446089a248c6a3027635845ca4223892237dc2e7822287e713d423b871907e601aa283c4f502c211dc2d6907f09ea11dc283812f02c216b4113944119fa14f40c744f5825e2e6402f84f502c204bc8288405185e358426f44f588ee1c64a8d8435825e137a1fcc12f07b50ea6169910282c30ea4097816107b50fce1fc850d0b620a061f984350b9508b610687c0833f07bc3494161825e1f6c27a822d02c2067a111c7eb0a71067e0b8805f0f8226bc6a48cb509322c7c5659051160a2dcc7c78b61080a02bc548973b13ce277c111869882c308b409784f508ee067c0b0847700d60a04397928d0a4d141e38c806b1abe373a27ac12f160a2b2c1168b9700be11dc27a82e316c21f0461589af135a32d46a48ca71cb637dc0d885cf0ce619dc1c984dd09b2163c25a853889eb11dc0978fff09bf1aec5a6422d88ee04bc0358b1f15962c1411684df05c635244d78e9489bf1c6403582812ca25d3c5b044d78bf611a224dc0c50669125658f8acb1b662dca23bc12f186511a624d858088bf2c8435a8b1680ab16142c4805527a1107e1fc806b0b6616c45118063042612521fcc06b0632045cab843a9825e2e620d1c06b07f23f9c0d1412f80d6270c097439796d214ac5aa412f80ee0c7c0358fe7025e01b41d48396876f2b346b08b4e87531474035831901b214bc1d486af15990ea603581a30a450e5e036837d92ea0c465b4847d0a5635845aa412f80d6270c09742d59116297c42f8a570b22418a166c05f0f8104be0358fe7025d08fe34b82e8825f29c403b806d025e017c24c87c1135e26b465a8d49194e08fc5b18b21160e410c5d18ed90faa37dc1988333059a175c1db8a5f11f20b5425a8e331e8e216a16ac06b068e1f6c0549715053e088c18842cd80d60c6442085a70fed08fe357812e83fb1ad45a9412f825e01b40358b69176e017c58681fd096a17945fd82e883fb2e940fe82e8847337dc9da85cf0dc908061008afe825f29c4036812f0b4e01ac7f3805f04722e945d18b750ba638e211cc21f00be1abc5b48b0d176e07f49e4422f9fce01aa10fc4b51f7107f63ea86b70c8e2bc46be80a3015e2b4c0cd9314839b032c8ef400f8fae2bfc58085d3001d04beac1806a813f23b429b8ed51c1101b6335806b80da48f404f806d00d604bc61b814480db01b4035812f07525194617806b025e0ea40a28d6105c50576b3186d6819312d465a84d709aa418c4a487d901920e5c1be415194ae220c0fe8a5f118a0aa40e681be81931f6425a8cb51292418c26b885f083e22c4776406f996a08fc8318eb680d701ac036c22f013e249c061406b845e027c1ee8025025e04f4035806d003a3a6463a87230602163c0378b3116762cf425a87d90c9a57fc3dd8393199e2362037c22f013e01b463a858f0e463a6400e802500de12d40648151163e2c946ce87d90c9a08e4aff83930ce90546036806f019208bc04f8c750b1e3a641808723003a20941ee80250d521aac0a88b9716a62bbc6ce84a72ed1054625a87d90c9a57fc3dd8393199e58dc33a40c9813e08bc036882500d62a645ca406f845e) (ReplayFast.packedGroup 6 0x33c46a48ca718165b7c1e585670aee51ba047c00d011e0b34036805f006a1d7400784990f8226bc4d68cb519e2302c47e913710120dc45c0904d165a0114a8e893d01bd0dc600687c1135e33c440491371a5a26b419d88491466157492683011fc10d8600687c1135a23f46538dd103cd023e166806d00be00d400780dd0f120d840478a1117562bac590900f05f634b40fe8d0b16710d86253800f069f15643ae8270811f0374006805f0f1212643e082fb135e26b469681fd19e244dc404808f06770c64190cb331a162c6a18cc00d11fa302c65384b32e825b7c6e88a57152e297c2bb8b14859b00b45d482af006a1d740078559094e04b4138c03d2cb610541e98c671e560eea096c02d077101b6007806d005a2c4458389f1006a003c06e8789059a26bc4d680b3025a08ee2a18132825b00b400688fd194e1e244f880dd16222c4c0598b010402374457c85fd0b9e08ec3ae8559094e09e463b84ee806b00b4006800f006a04b428e852b04e24b045ac8b4f07fa077c323978d26220c1608a822e84e300b400685210a3a13f49d9841916ea2e0481f86fd0d6e2b9401e90c10f3a10b45fe89c5137e392465384b12ec615dc195811519b904b6007805f025a09c42a180dd0f125e34988822f05f71f0424c80b3135d09c60168ba91ac20aba117c5e50a2904ce2f28d54825b003409681df006a003c06e8789026628445d18bab16ea12ccba087c1115226bc4d6830d061e33c44bf80b3194e23f4b6f8a5710f616ec7a44133825a00d4007822f026628ca03dc28d05b601ea099c00d03be22a4180830702660b6c6b6422f801a077c007822f2cb60f5c3ce88a9060e04ca117c00d03be1f0445489af060e33c47a4858f005259c2096c02d006a2dfca85800d005a54745954035801e2c4c01a806d8a4214ac58092c115f900d600782cd135e33c41178b01040200b40068b1116162c1c4f889af135a33c465388fd2dbe01b47a48dd115fa163c0148afb2a5a316a007c137001e04fc01680350222041408180af08e606340fd800f037a30840fb812d0a3a0b941ec84a725ee35ac20983bb007e1194a29412d801a00b401a81030222035401b8105001e063417a827102de02bc0f8812d0bca0bec2c78c311ab240f217dc5850bfe4d2c03e42cf801a33c46a491bb1cde0bb404384b71c9509c600683d90a7e129c1e68d6b096a164c2314035801e017c138803516c60b3c8cc82f38d6a2d1a167cb630d6e2b8c167832105c90b3e0168b6d16c61adc57182cf060e036459842eb85b217941658584806b003c01a813fa5c2408a01ac02d001a09c402f803514222ea45d18bab159a2c840ef852f015e1f044548a31135e26b4186830f19e235244bf8ca718163d24176973b2ec615dc441887b151e235c4018d030c6100d6006827100be003c17581df006a1474172852f07b22b441e68647022900d6006805f006a2ef456c8647027e12d42f28bfb070900d6006805f05d6077c24c87c1115226bc186830f19e23d248c7859b0bca21ec5fd80350d6a2b0a175c00d005a542c56b813f096a17945fd82af8d6a2d62138c05f001e2c1c5898aff157a14bc3e089af19e208bc8cc823b8d6a2bf2117c02d1622077c036918f15fa03be2f28bfa80db1ad4583400f805a017c007818d01aa0414088810308e605540de85e103ee2124077875d00da081410ec28d249a1ec463b81f3893e068e0cc812f862e1982036c02d031a06e435c806d02de164c0fe40ef801a04440aa84b302060354114803703e20bd40978e6f24aa2004764400f805a003c0778a0116c62dbc5628b6d16ba2c644088b3101b2058635b8ae281df00b4007805f045205845088ba901de2eaa0b0c1a302c200c47df4161805a003400781a30eba017c11481f309321f044d789ad19e2352460588fd101244dc11780af043a0584b9d87290cbe27fa0b0c00d0f8226bc67888091a9232d458a955702c108be0068ac7157e5d0406680df2a39087600688490452017c3e089af19e244dc40489ad11fa302c6538cb509321d748d781fd1466493437986b50fc2117c5a4859b2a3a5d8c06f41fd90921d742538f2d23f60bec142806305b2066496d82c30bc507ce016822916fe2cac56b80c703e6344c609968483e700b435b86b515ea44ac5ac400f8346017c11489f1160e2c4c57f8abd1602080457c80c71b3e1f040668d1d077e26b400785cf181607cc57d971723ea07246e941f38eba504c16c88490a5a376417941a3805a068c0f98a0116c62dbc5628b6d16ba2c6435b8ae31022036409941f3801a017c11481f303fa2eac5de904d15b2191c09f41fd801a077c02f88a909321f04186830f135e33c47a4859b10f607f4077cacd16ea2c8425980c701dd07f6006803515a22b1ca988abe806b1f044d78d49196a02bc0438a6f09b2134c01a41f3805a00345d4950b15ae4ef409f41a3801a017c6278aff13fe2c020b0c30708ad01ae016800d16722ea40ef8bfc806b04fc006c00d005b01ac01a89c3005901b665c8e5a805b01b4016831e829327041b9413f8a5e02bc6be406f9c2a008c0c9837080db48f401ac0c300d601bc41f806d0e4600d204cc2e325825192036c02d23262e4a01acdf900d500b6035802d138601ac036802d0e46489c41f828d03e63574ab6402d80da48f4036806b0676)))) (q (q (ReplayFast.packedGroup 6 0x59e006814f93fe2dca0a5c02d001e2e72022c649008a0fc205dc02d173900660168b2a801f017c0a7801901aa003c08086450222059c0f4800d02220404172851d0c8a041442486a1040a332c2ae83250602112447781f5029602ea0fad2cb017a0aac0de4167801e053c00c80d502021914088816703d300b40068105031a07dc12f818b053e1d2447084c71261062e00684cf09925a720b3c019001e040406a86a1040a129c0a7851d022221240b0822902ce12d42f286410313064c9e541678d420814322818882c301d4a29414f80320354007814f026e017c016800d001e006406a81010c8a0444082818d02c21c3418681bb053a239c4708fc1188e24c44e2866d09961f9a0b0c019001e058406a4075851a0b6c03a4161805a0404350820508e619140888105031a07ec0b08189096a059c0fb8705005a00340fb84b509e211cc0c684cd232e27144df81bd04f639246538f09298a33720b3c02d001a17940c6884928a644aca93951f0de61cf4081858f05b202bc496962d0e2e27144e381f11f82221c7388c5f052e021c0b3847101810626016800d022204140c68931137e23840c4825f0fc6199c14e4189801a2124a2986f3022a3afc2f2858f2a3d0586016800d031a02c423983ed020219140fd8155052a12cc1e489d31cde24c4452893912de24ac6e8804514ae004c54b8a5f03ee1d6467388050b9e093ca93868b020613fc88140b1801a0c3c2ce80b10e9102e6187859d016232da00cc019001e2d8c34e8b64803300b4006800f0032009400e934101722ea40ef8114817300340078019003a4d0401284b502c2164c0ef8ebe8033003c00c922e811f048463b80b880730c040374019805a023c5d48bab001e2e845088039094e4a7400c853f031214bc566803d2cb610541e88dab077600a42328b39031623bc5908a9f03731324610418b805a2ce45d48cf100d65d6c46384d6831300b400c853f001e00e40478bab253a129c5d48ba114221e240c580dd031200f4b2d87c1082a0f444d78dab077633c4059802908ca10ac035418b805a00345d48acd136202bc4d78cb519e246bc0c5858f237e3d2401a8b38803300b40078039011e2eac94e84a707da2ea45d08a110f122dd4290801901ba15640c4803d2cb64d3c3e082bf082a120c7e883cf135e44ac6d583bb19e202cc035835b08ca02e200cc02d16ea14842598ba9159a26c41698557135e5d0465a8cf11a9243340dc864f0ca200620dcc00d2a662dd20c5c5e50a7e129ca8f863b0b122124a9040198ace0062047c00f011e48ba06fc00d1cdd023e0068039001e129c06f85590312062c047929d0d3a1adc01e965b176a28540dc841507a22c8c7e08d2d1b561f040148b3b15620ad432f84c9113106e62ac84a715da00f4b2d841507a22c8c6d58d0b00522cea0c5c03901be06242ac84a7001e058494e869d007a596c9a78b77082a0afc7e883cf0a420eec8958dab0f82119459d863b13721eb4183817f10e210320c4c13d040e549cb2d8e691dce332a0b0c02d001e039206fc039001e017c047929d0d3a2b3c5da8a15164602bc61092c3189a2cec4d7830d061e00d49a082cf1759023e01680e480db14fc253951f0c863af40154039801e18a201ac84928a60a3489586f318ee1cf4a7f818b1bad003e09b800d005a00d4088818d001e00e42a1806d2f1a037c988803705ea0c12036c06d01a901ee35c816e80db4b040b786b9040900e601a84730222041406a800f02aa12cc01c851d0a3e05bc253805f037a01b43ae8271005a06f408881550a3e05bc239818d03f6081403d842d04f6323a03dc75d1e5a0a14824406d805a003406a818d03f600dc17a8aa3126207dc4b289bf11c22124014858f0fce0c042ae8205037213443364039805a003401a811102aa12cc239810501aa06340fd800f0072017c0de808f040a01ec13d81f7183e08845518c851d8a44e432481bb008a153201cc06d006a041406a800f02c2017c01c820482c3129c1a74039805a06f40aa8473022206340fd803904f6323c0fb4039805a06e4253855907da1d7436480dd109200a4a9381fd1e5a47ec2c785cf06ce09ac2e28127020e192c3248a350012218443a8923116600e40b088cf127207a46ab8fa882c312cc65a8949008a163470b4107801a12cc9648de12bfd01b6016800d006a0bd401b811102aa12cc239810501aa06340fd800f00da0b7c0478205037a2a8caff81f70b2621240cd8ccb020e1572047c16f0d720352036c02d02aa12cc239818d03f61564036803d037a4304551879d03ed01b6016800d094e05542598473031a07ec10281b9037a2a8c44b81f7188e549c33685cf072607d471f4035826e003c01a8b6300da4b04179406d80da147401a8aff16de2d8c00784fd094e023c3ae827102c1023e0168b5d09fa14745b68b63140206240ef86b715c600f458c90c10f3a10b4183832b154613ccb17406d806a2dbc57f805f16c61f046968161005a2db450080d91632342c5984035801e00d4047852b00da4b0406f9499169d01b6016800d011e1484036805f006a1d7427e841916ea2e0450286b715ca44ac258842d0e520c1c68584cf0992358c32f8898811f003c04792c1006a28cc06fd3ef0c7d023e006806d00be0b340478bab16ea2c84ba0951d019a1f044d789ad196a) (ReplayFast.packedGroup 6 0x3f0414d89cb10e224244e388870c8e0b4c45a88dd025225ac026841b030a317c36e80e70eaa1d4c04382770182466a1cac22703be0d6e3ae909c837709243e0822703060a9c00781bb02e2147423c86fb041906ee3e0851d0d6a003c0dd82e903c20604182d2f7005e326a0f0c1e1001d06ee006802d0a3a003c1468849051e0d6c476813f037626fc3f183011c2a0dcc0c9907b0a1e008c7cd802104221ce20ddc00d001e091c09f8b530c8e2c5c4fe828f194e2f9c60589310aee5d8c18289c519e23f04827832519962b0c7d7837d0ada327c18681bb1ac50df6006864710920a3462f86dd0e7a082c7cd8021255a0e52182c00d1816329c89b830486b70b7c4df8ca706b62d24173877723ad0d6e424828d2256514c14f873d20f6014478281931db50b7e00688490fc21f8c2c78301053e15741734249805a003411382a7001e26bc4d68d2d19e2329c16f835b049206742bc80ab0de61d743d4847f20ea0dc67fc86e886b728741a7cb3f28720882124c00f0d6a09244fe831086430c44022832086232cbc6858b1685bf089c153818305be2e6416f800f0d6a0c44191d07509d90c464d688fd194e12142038801092a01d45a642df801a26bc6789137135a302c65386b5060a0ba434b800d135a26bc5bd82df09763fca182c00d1f66003c1468849051e1f843f1858f0b2e0c0414f89fd162e295c43d85772ec6297c23585d71c2a200c1b9873d151e066488b8c7716a50b7e33e800f16f601140448b552702078616d81e08113003447e8ca70976174c90e8d111ba2339c044428f8de6077c3ae9116844f00b40c182a7001e2f041478b4305be1f0435a8b59173a00b4006851d048e2dfc2e9852915ae00f43058b2b044e18741d780bd0a06018a16fc02d135a0b7c5bf802d173a0bce29b8e9285bf00b46538d1323ad0a3e0168bc10306003c14787c10d6a2d6403a8ad7173a14a41238b7e851f00b45e08183001e26b465386b516b202ec016912b048e1cf490e8b7e848f152c25393ab28aa1b320c1c02d054e003c0c18ba917560a3c16f937514662e4c006802d175222a428e824717490b7e5d28a33172600b45d48849049e0b342c7927900a224b414589bf1e5a329c39e907b243a363464d8b7484a723f465385250976094c19191d6851f00b40068ba51752284433e800f0de6077c3648a3323322dd425d85d317260b342538b3926ea0a3c16f8451088e43dc2e3428f989208648f6828e85bf00342e984bb1a461c3c7d98599130a26fc1f5898d2dfa2a0a0c1c00f063e1adc519824915d104a600688dd128621ec4b58599030604a429984bb0ba615d2169c5490aca2a3c1968f04859f34b43e08d5102e10b36424824f094e41cc93c4227894e089a153cb070d5e0a9a15fc54b094e00f43058415075e505403142bd864a3e32153cb0d160e003c35a8afd04922c1214fd687057a44aa14cc6f30582077a129cca7008a2a3c90e424f8a9600a49f5803f20f64304796823f850a008a022c00d11fa329c29284bb23ae48746e883c304a60222007c00f008a08d402280c300be00b4006804501aa063400781a50e060444082823f004a164c3f089c51d8a3f041748dad03ee093c0818d61037a0554558865f20690a5e00682f5126108fe007804508e6044411f8104849f164c25a80af1c3219a426d423f801a03540d282e9052e274412789c51f8223bc0fd823f01de05542598d0f037a3c2486d889914be197c249423f801a00b406a818d034a1c0c2c981bd022a0bd411f82b902a9093e016800d031a1c0c0fd8809231e093c0778155037a3c6c68790db14bd0a5e016800d031a1c0c0fd8cf11a92202489b8bd9231e21ec0778155096639bc51a865f2e2909c60068ef484d706ec7e1424f801a44dc5ec8a5683fb003425a82a6808b01140fe8b92840f0da44d741fd801e011414c41e985c612840a24045808a003c2334045801e01140f48b07027a01dc016800d16722e945d481fd14aa164c8df86bb0a5e148410341fd974a1aec127802d001a0ba459c8ba5175228444d789ad1a5a33c465382211d5a2f6427c86971a1e2dd20f4c00f00ee0034022800f03fa00941ee81e90b261abc59f837d237d07f6007804503fa04f413582e90d5e2cfc50e8bc3060e09c46b08b2712ea17e46854271801a1abc569847d015e22a43338f5e84d700b4007842483fb003c3578b0c808b003c0228dad00ed05a62f78168808b003c022807682970034bb24045801e0ba4016814b001e0fb402f804517522e945d58b21016207f4127d2c3238e081e1db8b7483fb00b40068ba9142226bc4d68cf1194e302c7568bd912b65d8c52b84ab28de0aec5ba88030bae03ba022c00f008a07f4357831083fb011400786af12e901160a5800f0d2e01120f4c02d08490116006800f0f8226bc6a48cf1196a07a489b848f0d5e0114a8e8b7a83d300b43578bc08297114c007c14b001e030a03ac0750821059e06f89ae8297003c276805f001e052c5b0414f9a162c620a5c00f1726003c0a582e3028a4b047e7414b801e3f3c006800f02ce1f044d78d4919e232d4582814b266a44840ef9199008a053a0b3c00f1f9e003c0b382e3258205120b3ce31001a003c58287c1135e32d46788d49192a052c0589121008a39bc0b391991e922e7c5cb84cd059d01163dc864b0089)) (q (ReplayFast.packedGroup 6 0xf74012800f023a0ba409a818316f612ec0d9966b0ede4fbc5e9808b0d1e5834041816d07a6142421c8a44836700345db86471b5a5b020c1c5ef1da904d601680250de6077ca5e966b0ede4fbc5e9931701161a3cb06816d07a6142421c411d826e006a073c0270036039c18f8a330eca02ac16789c48157003400e8e310155039e00d831f146636b40d94027805a006c5e081370175006e00d8657004e2e4c357801a804f009c08e801b01ce0b7400785a30305039e013811d00361e2415386af05ba03bc07389d313a234b467881c700d5039e016800d001e0a9c00d811d01ce009c357878920860b740778b7517464dac2d18df7232a343c2e785dd0b0a105c09a89af19e225fc36a86d90caa3ab4060413580361e240e3813481f701f421b84310b0a17ac8fe80fa823b006c604801b0f120ba400d800f0a96039c357811d060a003459c8a11054e19f45ba85d31642519c685832b13b23f04438825a823b003c00d86af004e152c3c481e1159a2c841828b75038e38b404d40e7805a587c00d409b8ba636ca043ca7f1cdd009e163801b804e2e7c0138bab229a003c00d85a3004e2f0c043829f0375021e7e280278036009c043809b174a2e4c016800d17524dd40dd8b4f01ce0a6445440e78a3a14942988b75159a0474117409b81362e6407382e8841f083caa140e7801e006c2d1808701de039c0c1c5ff17a5039e016800d16f62f041538027167e0c1c9b59379115227144df8e49194e51ac27b931e813700b4043802700360a9c00781830136067412480e70eba089c63b85af04d6157c26b426b82e21f0424c82559a5a04fa113c3710f51039e007824901ce089c28e820d2f1a0d741f085fb0ed20c6a124d07506b6039a09fcb37163e0cac11040e782e21f044d78cf103be039a04dc00f054e168c2ff907b0376026c160813f18ee091e048839c8137077c113851d1d2600341d582e701ba091c1838bfd1c8e41dc4e289bf013639240b2cca7001a0cac69d88051a42059427b889e848f517459742278f82126469686b5062106ee00785a30bfe41ec15f854b094e06ec2f3802303b60a0c3d6932d05c106ee2d1863b2a4216220c1c02d173a00b40138087001e0abc01682bf20ea2b5c5bf85290f8226b46058129805a344c9e64087805a0034013801b054e19f40438a1117522e9459c812917fa27144e58fc110e22c84096c32b04b504a601682991751021e18f80270036021c8c940e79e3e2cda043c00f02520034153812d05321adc56f8ae5060e2b74454832b2316391a03ac75d0dd6129c33187ad04aa3d3a013c01b054e021c03a8ba51726003c2d18849037600b4006800f0b460a7c5a78ba9051e2124590828d142213145ba85250f8222a44d789ad06020c346788c0b2a9224b45668bdd0212031c1928441055a17fc1b981c90a1e06644dd802680eb021c00d82a701ce060c5cc80e7001e0c8c00680e702e21f044d78cf105321f8c4969137135a302c653897f12ce126400784c5163e2dcc0849763088a11342768b1f00ea2b2c62280c7044e0ab47b18b96830700b4153801b010e2e74073c00f01ce04a629b813281cf00340c18a1d01ce003c2d184c516f6071c4d789ad12ce33c44bf8ca7181644dc0948b27125a1f8cbb18109088a113417481e115a631142ff822717a62eda113c00d0c8e317c33686dd0ea606d406041c783020784174418381ce003c2d18849051e060c0ddc5e511da14dc09f92f7045e0d7431c912f094a156a0c1c00d0b460a7c42484c50d6a2d2458b81830f820b9c16f8ccb21de26fc1928d0c830700344fe8849051a26bc4d68cf112fe302c89b892d0fc60c04084855d088a2b0c622832506fa0dcc2ff8b53033231dc28740e7805a003c2d18bc1053e0aba043c00f0036039c5d28087172504a6379812903bd039e8c9801b01ce0c7a0bdc0b709cd04a629691ed0b6d039e00780878b46093c519401b854e060c00d8bab010e2e4c0068b39174a003c0738537027e01ac67889631641039e0168ba926ea2ce45ba84bb0ba6039c3e081290a4a2d3a094c02d175228440f1867d07da1b144bc88c116420cac551962f095a3212073c00d2a69021e0c1801b174a2eac1538b93005a2c845d4800f051e021c5ba8537048e04fc5a78ba301ce1f042988acd19960d740bd835281cf00b40068ba9135e26b46788ca718163ecc3f083130aee5d8c2cb946f0bae1d4c4014087805a00344248ba9051e2c842e98087169e14943e088a9135a0c0447e855d1b662b32043c07522562b3439e9798803700b40068183054e003c00d8bc300622ef43238b9f010e2d141b189c5113212ec073408780622ef4323800f010e039e5c082472299021e016800d179200c40ef800f070a12ec14f858f1d7d006e00782490f821ad400d8b4d08f205c200dc1bb044e0a9c00d82e90d2e003459f830716f612ec2e99439164e58bc32d957e803700340dd82490f821ad4113818303c60a9c00784c50036091c09f8b2f03be2d4c1838bfd009b013413589c4803706ec12486b50f82089c153801b169227f459784bb0ba60c1c043962f06560eaa043c65b15460eaa00dc00d037609243e086b5044e060c0f182a7001e13140e38307072a2ff44e289bf1f82329c00d804d06b600345bc85d328b501360068bfd137e329c2a48307138a) (q (ReplayFast.packedGroup 6 0x16a220c00d2ec510e60068d7a886b003466e4433801a3742215c00d1da510960068d628843003478c441f801a5cd220ec02d2db1106e00696de883300349974415805a5cc2208c02d1a251036006901485e300b41784409801a339a203c02d29350f9601683e4880700b49de43fd801a12f21fcc00d17b10fce006951c87e300348df43eb805a15521f0c00d0e910f4e006947887a300348e643cf801a380a1e6c00d2bfd0f2601695aa878700b420c4295801a0a52148c02d05210eee0068df08773003440443b7805a4df21d7c02d27090eae01693f8873b0034545439b801a3afa1cac00d13fd0e3e0068890871b00347124385801a34421bec00d20ed0dc60068f0886c70034756435d801a478a1adc00d11510166006805886a700348864343801a2ff2191c00d20710c7e00683c8863700348164305801a226216fc00d0f750b760068930859f003478d42cd801a3b7a162c00d19650b060068d3a857f00b451242af801a200a14ec00d10090a660068574850700342b84277805a2eea135c00d10190676016819c831b00b40c6424f805a2d0a125c02d162109260168ad6847f00b45b6423d805a2f0211bc02d176508be0168bc8842700b45ac41eb805a2dfa0efc02d0b99071e0068c688377003436f417f805a1ce20bdc00d0fc1047600686d4810f00343f14079801a1f9a035c02d15e900d600d803500ed01361658078806b00d4026813717250136016800d003600d45d08b071752003c5d58087009a05ec08e95db26822e8c0ef806b138e26fc4438ca70daa10847ab84170b4607aa03cc5a30b09012e0068cf10b8e3c7c22889491a9226b44dc8d2d194e23f4438895923c63c647698a5f14b624844a5894f116a1c3c0258079044a167c0c28aa90a5216f20bdc02d001a00d45d4804d26ea2ce45d5801b17422c1c278811d2bb64d045d181df00d6271c4df89cb110e329c43886d51da63d5c13884710bbe15bc498411d805a003401a8ba9009a2ce45d5801b17422c1c508811d13a22c841958d2b073d047601686c9006a013459c8bab0f122c1c5d48a1119e235242e38f1f08a22c843038ab102720894691404d805a00d45d48bab0036013408e817b2bb64d045d1842102d627420bdc087006a006c5d0800f253a476ca2992b303010476016804d010e00d45d48bab00362e840078537023a576c9a08ba3253a476c89581610cf605ac4e8886f1ead05ae00681df19e225fc7a486d50ada39ba08ec087003600d45d0800f253a01b48ed40e59092071a026c087109200d45d5801b1742003c2d180e516ea4a748ed8161030248e45668ba30b9e26cc6548f568007023c026838d000503962d188490a6e06ec2f2863d0c7243bc91c8199093e345c0bd4087806a2e4a026c04d011e528c109807d00c610dc2d78002806b006c01a8fce809b16ac38a842a806b006c007803507ba1a7403b802d001a2ecc00e883103be013459d8307253a22a428e922f094e3c2cb06933d0c820a246c48023032205ac66d8216809b4a7429d922e806b006c03b869d006a039408e801b001e2c245da8b3b010e240c4d787c1245e1474253804d0b4608bc2f2817e845f168c253851d1676085c9a785e702ff18eca1b817f25e90136006801b006a03945da8087135e1ad459d890316120c1c4e882710f8223bc3c4811d03c6003c02686c9164650dc1c7404d860e13140ef8bad009a3c7a043c00d00362c2459d8307142a003c2628cf11bfe44dc78f9197175a1bcc385858f010e29a42ff812729fe13ba043c01b16122cec0068cf1226e285478f870b1f6621fc6a4830722ca3eec0da8086806b1a7401a41c780ae0b1209ac525127500d6072801b176a071c424811d001e48bc09a8035045d089e3548b5a8157212405540b7805a003c2a5945302c2139c8ac80b6838f1a740e388490036003c11385a30bca48e49174227801a006c5d68bb516122854007811d051a2124072822711de27449178f2d02c21cf456788030b9e176491c933d0b1e086461889c5138e2c8c7e0888700b6317c7d78c9e844f00349a08cf112fe3d249178f2d0e7a317c2b680de838f1a7408e828d01ca006c00784c5142a2c245da8bad16ee08bc4d781c7044d08be00d87c1245e058410b4227801a077c678897f226e3d247c5922f02123cb4222873d18bd071e9a084bb01be274490e922f0e7a3cb20ddc53707990396016801b01c901b6424806d2566514a0d9c8fd18163f34400887c8303152c89593eb29fd05b642494ff0f521eac24f823e828f126c8eb413580da49e42da8717051604d44e0913529fd04d62538d7700d9047600d929c804f152c01340ab88661572013c4a7049e0b3493c823d046e1ec483d819311e5006e0138b93004e006c055801d0ede2e9408e82dd0d1e21cc5e9411d803a0b1c5d240ab805a00340138ba900360f74012800f03be2e8c09b8ba5058e02ac47789af05ba060c5ba8181038e12ec59c937500d6123c6f99077138a271c0518fc11132221c14e8655023a1a3c34883d307ae415a08ec1e3004a19f439e87790ef6008c0c8814701cf02f415691290496076436c88cd083a01ca055ccf11b5a01aa013c6af004d01260168bd30686022a013c02701ce04745cc801b001e1d9405589c51a5a1f0428e81711b9608347068048823b00b407380270036) (ReplayFast.packedGroup 6 0x168c29b85e500a9043e2d185370bca593c02a4003804e00842d1800300f621242d185ff021e008c14281a31c2a1cccb2781c506ea0dbc3b392ad0c660ed41c5410f8b46127c2f392db0b0a1ccc213813081331f0461183e90a4a0daa03dc28d01da212495682610e660664161812e808b1c440b6402781860084013867d0cb2011458280bb141a2e7c59b807b01322d84bad89c513963f04438812d163d0266010802700f601145cf8a0d01762c14087809880f702ec5828045173e2834013807b04aa073a03dcb9f008a0674013802103de2d3403d86c115d101ee0108e3701762c14506921300f602660b881ce80f716bc01081ef1b6e157c08f4045804e00843c48b05017628345cf807b008a08545cb81df16c202640a2813b16e6081e04289ae8133081c04c87c0840f2d8405d8a0d135e26b46788ca71816463c24782071df9077e0108027173e01ec0228215172e283405d8b0503be1f044d789ad19e2329c605848f0626063c103cb1f039b11dc2208a8f14b606562eb82ae831f3bf443d815d8b2e05ea022ca0d01762c143c4804516c207a405ac593096a1f041038e54808b283458280210cfa1e2471b81ef24262d3405a8b1f0f8226bc4d68ca7181623f423b8441021e2dcc02284bb070a07341fe84671b41043e71b8db717ea10f47b5407b973e283405d8b050042009c03d825516c21f044d789ad19e2329c60588fd0772043c10a9351172e2dcca7d83130866079c23b8b1e821f02ec12a87c1135e2d8467883b9135a302c6538a0d021e2e5c0ca8b1f06262dcca7d847706c101ee5cf80270042090401081ef1c6e0a34909807b016a16bc3e089ad194e04840c785890b9e0572131c467067d065670685fb0329090610a8240823f17ec08f802284ab02640a2424183de335497487330b5e063a10ad0ad13c240aa0efc1ef02e20834b25806c832b36dc70a802302460d5c2c4860508b2077a087c75d0e2214b203dc75d00f502d628e8171041a053416d8195016a4c440874027804e030a02bc057042a0a142fd4027804e14d210ec0af03731aac55d4027804e030a02bc711042a17dc2fd8d011c2a1d8c1344027973e009c02b8b95160a02ec50681b9039f09543e041b9966e283405d8b61163e06260dc858680af009c06c8057028a1f044d78cb506f22e5458280bb16e653ec58f80b38f8226b447e8ca7086626bc67883b91a9205641f9856703cd021665a8593248a02ca02bc027051a008402b89d31a5a1f0422582e3010a0cdc55c4057804e036402b8b9720a6283405d8b05172a00842a88f05064a02143e089af136a33c44b983b905da0c4c43d8b1f02b246d453980eb94de074c69b4085851a519417182db15721b8412080850692128c075405781b2283405d8b05172a00843c4871100ae1f044d68ca718162c7c22081890b2612d417d8deb208e0e720c4c52d0ec617ec10a4057851a51941718ab90dc2015a0c0c1cf073d009e01380c282ff37b400c41739616511c4ac8b3c804f009c29a413f8d562b7205bc711055e1cf4a0981c30e41009e58280b702e21f044d78cf1004e008409f822f168a0d0c0b0c6f325d104fe05d80b702e21f04696802709d604fa05bcb05016e02ea013c027160903feb2b8020804f009c05d407b8e2205ca013c0212bce02dc0138021173e01ec16d909902e21f044d694f7064a090497440b78042579c013802100da01ee10687c1135e352467880210ce219dc37981b102f6163c64b406d8a7a2964b8e4027973e0084b2b81710f8226bc6a483b32132009c8298404804f0ecc6af86770e6606c42d782a101462ad2010c021026e076a010c06d006a11cc0ed8105031a003c010825f03f6063423981f7037a09ec1318221006e0bd418283431c8e58bc67884fb02aa14dc22b402183b600d406a818d001e2124013828f037a087405584a105ea0084081815501fe031c2c780db053e0b9a013c849040a009c03d406d806a0404239810501aa06340fd81bd00da07dc13d839f190a1a0c333829d1a7a0d0a036c035031a11cc08081db001e035434f816f0a961a841028645109244aca2981610e7a01b40f880b70cf605ac4e882af1c2648742e7832502aa05fc0c4933c80db514c379818d095201b40c0858f01fd098e0fd818d1ec60e7a118d27903360d9495680630a064cac13141898f02185c9e54125824a0bfa0bfc1890c7900860ed800f0b460a342ff907b0a1e3e6c3d8817f093e08c470a8021004502de00785a32c3602da18ad21d059e0aea07dc5a301f508763ae884904390526424927905160c540a444a98b46000a250c2f3001d12762c78424842b023c2a041db806a030a00fc1db0ee60cdc10a801e89372a3c52d83310539057687982ae801b00340ae4243801a090a224c00d0891125600684aa8927003486d4115801a0452003c00d000d12360068798854b0034152402d805a1232248c00d0d950ae601682b881ff003407f4113805a044a247c00d1f65022e016808a813b003404e41b7801a06da242c00d0c31120601685c888ff00b42e24479805a160a1a4c02d0691025e016809680e300340384477801a15da233c00d1e8d0f9e00683e688cb00343184463801a12a222fc00d1a1d115e006896288ab00346ed4453805a3502223c02d148509d60068274879700341e5405b801a))))) (q (q (q (ReplayFast.packedGroup 6 0x1512053c84920f6029c0cc812e82e721240cd80a70bfe1694a3182d8814f212483d80a7025f1ccc3d487ab094a5dca053c8490b520c5c16180a6821f212407692ad0ab902b69a880ad1b6e17940778e0d0046048c2ff83570b520b649cb87332ded02b62d185372c961392032c5a32c9d014e3e089ad194e302c22084770869000e0018053031a07ec08284730202044403281f7015a055425980d78b0e06f2056c053031a019412f81f7020211cc082802709e2179409781f1006e002c3268343011e271c48189d1110e09c414e82af023a0cb40ce40658006014c0808027004209040328205015a044410280d702aa09040f8818d04aa040c60688ef0e7e06f206bc10f0159023e678897f02f604742c786e480a7000c013802100a62ed45b7822f1626035c5a28307011e2e048268521238e0fc41ad89af0b1e05cc8da8bbc82e71bcc2e082cb0be5023e58980270042179404789af0d521f0496186ab16b6147456c8af7094e09e4b2d803d0e660f544168063051207043d682e104ca0be2047c5e5045e2c4c5a28cf10b8e163c2c4808f177a352411783e5099a46d206bcbb5048201941c140538006009c010805313e22bfc1258b0901ae2c041008521238e26bc4d689b9196a33c465388fd10e20f2c219817315f610ac0f3830906b65c5c933417396120904032813f8d562b6a06bc0531612000c57f802701ae2bec097913b027e1aa472686ab15fa2af41348ada827f26b465397170539035e58480270042043c02bc6a915f9014e00180270042015c09f805301ae285411b8bad16762d945bb83072e8214848e3835b135e26b4696870119e2106c27c895881af035c11f81eb039e09da06bc6590f1205fc12681730f82098428e822901ae13f20b9c307135e26d44d689b91a5a32d46788d4912fe25cc653887106f20ee41a185c7085609c422881730ea20c4c7ab8efd0cf223442484173a7662de469181730836115406e8e3a849b2ccc59e81cf8c9a0e520bfca0116622d745b3817f0f821aac28e822915c64e6c06bc4a701ae596c01e85e7091620b413c856100c505fe18389af19e235241a185c7062611447d58a6880a7015c00180210cb2014c5b28b3b046e285408fc11f0f8250dc591822118423f04267812d2386171a08fc237142a34b46858b2280a704fc02b800300a608fc1db827700f6009c2f28021094e14fc08f92c30d5609240358279007a104400c882d00c6073c1e7411f849e26b4653817e80a7009c09f80570006093408f80530d521f045978b53060e1934a1a844913a105ce5688d23044a386208fc0270006015c09f824d0bca129c29f81730f824b0c3558281060e0a3c56887512d92047a147c3070a7e129c2f281890ea2047c195826915b9062650c818916490a065608adf04d318dcb2d4173804e000c02b813f049a014e27889af19e20ee44dc8871135a329c4da897312fe352469683d301d60c1c1a1842b04e20a6c21a85df02e6200423884750c9a0c4c77e8053037503ae4d68ca707a626bc67883b9181626d44b989f9162a2cf49c5847705da0c4c8da8a7301d621ea126cb310f3e2d9c18381d70bca129c29f952f023f047c049413f80ae000c01380210e22170409794e3004604fc5bb823716762d9429083f10433163c2ff413f804e008438885c129c6008c0a98057025e000c09f824f047e07ac20183c3238e0c7c4d789ad136e32d46538d3f0856220452d895310ea01ec12780270042170414883ed078608fc0f180d7007609241e483ab20b611342d0413f8b821b2432c8269027e13f43e089af19e20ee465a83791a5a26b427e87110b82538c01185eb011e162416c8219067504fe32c86c90b8209a4126813e84d31e245008b3116ba012c3e086ab04524e6c06b8ae2827f04fc130d1c704bb1aac572413f935e34b465a837906fe342c09f424d894e1c442e088c7004617ac06b82290f8226bc65a8cf1049a171c2c78468849b2ccc5608a132199035e25380d68097012c4d7412f811e17942a040578006009c010824100ca015c50a8237175a2bb45b2812f16ee12ccba08521238e26bc4d68cf1194e23f420d83b9062610cc43d849b164504be08786c116a1015e01080270482019409d8021004e0904032805701671aac03540578042009c120806504aa000c02b822907da0d1c1228659025e32d44bf821d0d561f044d68ca7048a0de424b944f15ca43b457785dd0bb63c1405984d90c9a0cd4485824d037509564249527033600a42f385eb05b2140401142458d562b8a120c7110a5a53fc2ff85a503bf0a0416c4057804e0084087805700ca04ea03dc6a904250196076807b255a16a4399806483af1aa45a341cf83820a240e4825c833b11c42ef412f9092129c4d789d10f8208a4a9380290b9e16a416c82af0e661cf4885411f986a163c9cc410f90921794a8f810f0b521cca087c8490bca547c8e5828b05b1000e01380210a2e000c08f818d020a11cc080816f03ee097c087812f02aa07c401b800b078a021c4e289bf13963f044b88ca710e234dc3568271053a0d7412291bd0656075a08fc0270042145c08f816d844e2ed208fc003004e047c010413b8d561aa4570412f8b4617fc38894ff0a59043e28b810e823f168c28b964f00aa0b9c3e089ad194e2fd49748733024216242e783d280ab) (ReplayFast.packedGroup 6 0xf94326818a802b00540ab805780ae2c220abc01502ae06245a886c115d906260ab80150275055e00a80670006009c0ab8a15046e2cec5a88189159e14c4a1b87c11a5a08820c4c23700421e2406e80eb16ca524c17d4157802a019c001802700f61e24098815702cf0b943e089af136e34fc9c8824103ad055e29b8135029f1aa40a4c9fd162e0cac183815b073e163c3418092827f1aa456141358d522cba098c0210f12037407581d7096a0bec29589fd165e161c58b40ebac9e02662da85b92425005600a8b09027e009c010801500ce2c240488b0b0006009c010851715fe12d412597172c75005601380210a2e019c0018015016e026414880270042145c072c0e50b2612d472b81b881cb2cc450083e2816f08dc5b28b3b159e164c29783f08133024428b8099049e08fc12482771c9a12d43268166813302642c984b51cae2b04059c9e90b0e2afa04cc0910a2e2cc45628b67060e2c641958c711bd9024629f84a70e2240aca7f88c70dd21eb4011848303f2104a00ac0270042145c0338003002a024450a823716ca2cec576859312662c8a048c021004e000c033801505220084013800300ce005428b8245096a1aac56f89ed0b0e2b7200ac0dd0a2e129c1f684f12cb60f540118091002a2eb450a823716ca2ceca1b8b230b260c1c1108c210872024c72480a902ae0ec200ac015047e104413b84b51c26193418289d2802b02643e080b30b2602dc00a89f507a227e205bc4b5016e5d6c0c489c50c9a0c1205bc4b5167a2c5432680b1060a0b7c08a89d311ee073477e40b39662280458c85330b0e0e7c4a184c30982074c5314099935e34b467880852eb603aa048c711118d02165988a01029d019e00180270042019c5da8b13010a02443b0838281232ed41138b81097608bc28b804516de2ef42c9864d01223b2c16e892a8123043c1c1408580ce2ed40018027004200fc11340678006009c010806704962c243548afd03860242033c003004e00843c480b300ce029c0728761013226bc4d688fd016e13f41238131026a27f40428b46826328141208b5c816f029c0108761013226bc678848f136e34fc4d68ca700861e240d182e7272204c419c87610326212438880b7029208746ef41a3832621241b294630461039600180b300ce029c013878901ca13f43e089af048e068c06e8206848f28545b2808516ed081e05384fd0042081c3c482fb0489039600180b300ce029c013802101da008403082e70f121f044d789ad136e33c46538d3f091e4e44072813182762ddc5a88bad04a60c4c0c740e58e2253fc05b80e528261ba42e79279085204c2076c84901da2fd414692ad049a16e40cc9555048d0936076873300c607043c24247851a03b442480232426127c7a192da80c321242a780ab03360d9402192ad04625204393828b00c2008a033c0b30006009c0338339039e05f405382e500421d843c487c1135e26dc69f9391048209145b24241996a0da48d7421d8672064c42484a504074ab4270417d8be2064c424854301a6538431e817d094a050c23f41cf8be2064c424853718d65e4c31e40678166029c0598003004e0084101806705ca1f044d78cb503462b3c8e48b6483470b940108207039d0396a7f884900460a140d1873301c9073e3e089af196a073c10e91ae80cf21240cd86c300cd081e3c480d9021e164c25a82e50f8239544d7801506d1080e0138849004205ce0b98c58828307141bb40b3804e000c0108141046e080c38894530165080e010803f03d6174c11b80b3109203b4a29810f051a4ab4399819906e60c941d7419da38e32a4157403f82fe00fa0a0c0270042145c0018789033a05fc0a081c3804e05fc19c80210ec2064c424820304c226bc67891b1231e0c043798373051601f40e183a70ce9080e28b8244833b145c3c4803f0122050650a8b65033a2dda048c03f008a145c1f68849039e164c0488261135e26b46788ca7231e1bcc1ac921d04b9024642480ed28a60a3489592ad0de61ccc39e82bd2c5900fe42480910406090401f8141040e4ab41af96088483024429f8517094e2124209882d07aa11fc01182850345081e4249527033652040154203812214fc28b884901da0a34895847f03322f8c0d141cf81b209120bfc1931092129c0bf419d8a42081c8e3417f8be214fc32041738a6e49e414585b90e6601143d987ab1e72570c0b9862d1cce099c02083752bae080c0e2417380da38443d98f39005e184c68b8518824716e4602410b863e0f1c1d140a780f608da048c53f094e212490f8639033200ac3998285239501d60aa81f7020620440de40038042000c0138173012217ac09180750bfe0d5c2d1824680eb048c2f580830042029c25385ff0b4a16a416c873306ae042c01f80751cda10ea085c289038231246d28674812305cc83d817f012216a416c8733033a073c011409182fe41ec048810a815b16242c28121260d024605685e7012105fe83d84a702fe129c1fd9789086201f20b9c065048217ac09181730bfe0d5c123c5a9272e5b6a120d07b02e60674011810b0b520b6439981cf84fe1eac31587ac821741ec01180ad0122091c399952902150676056849f0bce02440bfc57d05b10246048858482e7129c2ac93d700f904beb2d83d72f11029e0568173014e064c2f583390246)) (q (ReplayFast.packedGroup 6 0x87c5ae803913a2487439e86630de6158c368839a807333c44a480df125a00c63678282805b087c0aa81eb16022b1c5ae80158b26395a008c00d0042002c33e8003004e1e240f780110062072c00a802d024e00e2016c02d08e62d6c3608af680731ccc974401583de010c00a40318022008400581ef1c6e003433e8003004e19643c49213024e16e4b2782e7093200b4117847316262d145c08b2d15b200c43e083f1060e12ec0638bbd135e26b42cb835b08ce273c7818c0b11fa1c048f88150805b0b9c24c802d031a01d4082402d85ce1264b4289af135a34b46788ca718160d54094831106420c4c0c782d304a62cca00ac0151c6e41ec2a79253032e1ccc6028063046615f4243964e8023008471b800d004e21240088193007e1d8419c8202802b02040f796428023009c4248021001638dc00680030022005495692e90e6616e40cc94810282008c3d38f3b25b50056010800b004e41ec4248e37051a484c0f987b0802341ec3478011091215a2008c54f0336212499389070022127c17795d6801b002c66a80270016003417997a1002a17c45fd82e5005a126413d818d020a11cc0fb8103154e0442016c021004e002c001800d05e65e8400a85f117f601040ee82e50f8226bc6968cf11a9200b438887252f3e1e6c03e82090cde0e42016d79f0eba01f41ef8f010a3644bcb7686731e2a06c417f8415060246c457f808516dd0046339812324950036010800b1b6e000c0138849001a0044040817f002a00b4088810305ca06340828593015e46bc3b08ec5042a271401b81c5007201e2016c0270006002c01080110be205fc0c98081001a21246db8e150ec205f46d88215087e07140378301062e4ab4252845d005a1ccc6c2402d85ca00b410986c100d500b67e485d4802b02046db82f8802300344248db700463e746d48e0d07324032006c8491b6e38dc006907b0046544c34882851c1a095c4c481c51b75003629b8849032617c431e851524f2048c0bb95d68017000c0138021002204142398101001607dc00681fb03ee0634082847302aa12ec06b400d820207ec0c6800d022212d406b400d83f6063429b81bd0302056c04c8204801700440808473020a06340018027004200540aa85d3009604442c9800b02de291c057802d0205002e0888849020a002c0818229015e015c388804528a6064c048400b894e055425d8849020211cc01495270336043c033833902ea02440f88037001619ec32687a900a20032048c3390e224e9cb85867480cf549c0148155097611cc2e98849020201142b481f1006e002c12c864d0e6601440a1834513a209ac192800d85fe082c00640619cc60aba025c003002200540aa84bb0202009c010851702de00fc08180610ec2012a030c51702de04040aa803f020612ec076804b840a352c0de403f8a2e02ac0308043034500560138011020204140018021007e05bc00a81110096040c17280af00ae01143b0877c80af06348d7892b096a04040f8864d05b9012e01f816f005b043c3be40158042009c001803f1092073c0b940118006009c01086590f12019c008802d014e015c04884fd002a1f041f889af0b26091c0258b6e812305b43c48091060e02d450a8b7716a20fa43e083f106b626b42cc808904a63bf205ac091098a19643c4804b01ca0b9a025c7c1135a26dc69680b5194e34fc071842b095e012c3548b4881cb02442a7814e816b0c1c4d789ad137233c46a48ca710e2123c2e383430536152421581ed0b2e22d41d0887a812304d459d402d8022019c0018027004219641f68517043e00b4589824b16122bec57f8b010b26174cba086db0a4232840b1832d065e042a016c517005a08bc03dcb45170201ec5b7402d8a2e00b411b81eb047e174c23c819d0d0a0e52016c5170f1200540168b7716ca01ee29080b2805b1e2428b80150a2e087c01685932eb60fc44e285211c92281454f8b1a805b145c10f8a010b0e2c6200ac9f9085a02d459840118006009c010801500222ed45898227045e129c28b8b6f0b2612d472b86ab15b200b457b40118022015c048801100ce000c03d823716762d94a4980b38b260fc203dc0910022019c001802700f604ec3c4813102cd02460088057004e14dc01080670122285411b8b3b286e2c8c6108c85014606c409184e88123004409d8027002a14dc00885f10106019c01080eb00f6008409a8307027e052429883f106b6163c3798caf080252aa008c01500ce000c01380210a2e02445848011016d024601380210a2e129c00a806700060244125824f052208fc25a82bf02a600b412492c30a5e395c4d789ad0b2a313406f840d196a329c18186511bd610ac16a4091804e008428b84a7002a019c001878901222bec059801104dd02ce57f84b50b2627c432c802d157a2be4726852f0aae26bc4d68cb519e2329c26a85d5125a37b422783091a45024601380210a2e129c00a80670006055c04880e5002317c406980108123145c253802d0122164c25a8e57016502461838ac514022c641cf832b0d0631c4782402d8a7e17c40c880d3007a18ec016809082af14fc2f88407166212d472b8ac10322034c31d802d012200f41bf4091905a5514086401580ce00545da8227045e2c4c5a28003004e008428b8b6f0b265d6c1f889c50d563f0457b8091177a) (q (ReplayFast.packedGroup 6 0x13e012851d28ca01f477d83ad195e296422c8480801300e419e80250ffa000c00083ed00be006c32c81ef1ac205c482687c1093226bc65a8cf10012123c1b18b1f16e62d841fc83f30b26135402783812e4d00260048b688073017c582800307b6000c01c84df173100e601c817100061f044d68ca7135e3524678800100362e7c0f780d91afe2e6458f8b73006e256c24a403980be000400d8b9f00aa00e43e0822d03de07a201cc001003626b46538c0b00722c7c26f81ef18f635440e4873d055a0abc05e86e280ab00046b0804b89be00e60018b98801b000c006400180060004006402985b64c4c089400180be000c1d2800103ca00e400e803500522ed402580011e7a4c4c5b28015159e0b6c0894029809600a401c8b77000200742e9805500720004014804b16ee174c39e800327be00d402b8b65003a019e9898c6080af3ae424289ae809700040f2801d000200d401c8b2300da300c0148b770006015c02a85dd0bb6019c0258e430e120c341ad837d0a3a0fa410b80a3007a28aa036c0b116ca0b4479e404b980600d4001974100962d92033c95b0662274c7248d2d2ac613dc3e0405798062ddc9ef874f0e9a01145678217143626bc4d68cf11a92329c0d983631f5e0b3c1df8e432e822d9403e84371fe9015601a819d1e7a4c4c5b24029800200e496e801d000200a401c8f3d0a7e00d49318b650082005456740338a6e066c16d95ad0ed900a600081e5007200945da8a15006a000400e834703c600a40198acf05922d9429780af061e4b0c4d789ad136e33c46538d3f006e21dc45b814b01e61aec01d4029807200d4000801d05b6150c014804127e100e63518000802b12d400a403786c60fe41dc8a568067168c68f80548003000c5d7930d00be078c0198003175e0d1c01c803701b2000c5868a1d0f8226bc1208025178633c456980350cb22c9c01086a90f8226bc6a4973b135a329c605844102b233c41dc80af136e34fc4da897300a20b143ab847500021ee425c84b70d16074c53b81be80031f044d78cf1077202bc65a8e5709b2037c2cd800110ad0146440888b117621e46d783fe806f00e400180330f8226b447e8035003a00dc5e18025106a0acc5bd84bb2626322a01bc00300722b4c01987c1135a23f46538035175e0d1c01b8b7b06ba014404d81470eb25e62028c003003a012e2d18d1f18c100de0018035003a14dc01b403980062c3401987c1135e00d450e8baf003a00e406c8241008a2edc8da93590006007401c804118c1011616d860300871c7480482d9022d010616d84608073000c01a801d0a9e00da019c003175e4c3402f8003006a00cc013c02716f625d4292881316a900ce001801d006a14740198037a4c63182019c003004e0b6c0cd845b072d00a62f2819b0b461db42ff863b0b0a09f423d8022804f1474569847d0a62498c5aa4021861a021c1128f02803b000c2214011861a06fa006c2370d4608f2005c59302f626fc48482988007017c0014009996a0de41204003800603d4005800300121d9404a868f03920efc00681710f8226b447e8c0b004a2c7c15483251042173c07c400d8012000c3b2979e8013000c00e8025001205c43e089af16e612ec0674009817600340018623004a1e2400482e30f8226bc4db8d3f272209045b04009801a00240108003004a03fc10687c1135e33c40b08578801b02ec5ca80090006188c00e8025001a2e5c3268b37060e06dc5b0400d8042579c0364009800603d4004800b826e000a004c0031c622e54001801d00122e5c0b887c1004a26bc3df8032801301fc001c003001a0044004800b045e11cc03d8b1280170024008800d0006002c0c6810503ee04440aa827b20f1002e0048011001a002c33e8003004e008432c8789007200c401b8593045200a401683f12e2e1b6a01cc1eb047e104436d403781ba19f401086590f1200c42c982fb0a3a10b427e84b10a420cac2298b01088e0b34051812f007a0682018c21f15fe2d745988a01163202142e9839f15460cac7e082c1035e3fec841400980060034008821f00160084004822f08e62c4c5c08b6f165a14842c9803101fa2b647658b5b018e15ac49a850511560fd41d4403180122c4c001800d0022087c5968b6f08e62e04010800b0cfa009c087821515ee2ef401885cf2a4e1b045ad403195ee08bc23985210172164c514803112723f6c7d386c101960efc5ad84a708160e4c71083cd125619544848e35050500c62c9894901be00c401c4009868e0044006800b0cfa000c3c480090053001c0c68105020604440aa971b0379001e114821f005a1f0424c85d3135e26b44a48ca711fa0e14044843323ae10248ef8fa9000e0cd41318a5e8013000c0068011043e002c0138021021e08540048111006e00a40f840398b2633c423387e9019100a60c681550ba6164c2b181150da239ca004c21f004219f432c8039057e092c0f583c3047e0064035827700121b0410940098ba60fb425385590052163c08383670ca6195404e8009127224647d48387077e11bc205894d0726406a01cc0dd0f1200e43e0849905f626bc4d68aff16ce2c646788ca7181600fe189848f039a063a01cc19b1092087c28e84fd09624ecc90f95270b1e173c01f8521140a2c0401c80b111de274415781cd1dfa158c3688114807f) (ReplayFast.packedGroup 6 0xb408180330c1a07c43da864d015e078c27884730e8e07ec0c68347004206f42f2808f016200bc1be88ef12de265c4e8830d1c5e0abc2ef846d08ea09d45558d3711ba166c0e98a6f073500ce088810300260bac3da8021896a02bc0f184730e8e07ec0c6834707da06f405880210bae176401788811116297c45d8879006e061c01d89c5137e229c1ce80bf01d100be0ea8331079d00b6000801b00060694080800700821ed2010c18d0b2612d405884730e8e07ec15782f100c2274c4e8830d0e0e3f04182887f002e5c540fe401b800e00040018235034a040498987b480271c743084009837a14dc3b3819b05b61db40198287038209f41928e1500560a741e789d3039239240ff81f501ee0ef428c40078186000600080091b5a017c0038003047a004c35e806a8027000400d8007045e000c11e80090cfa078c00c802103d600b41e1823f0f820e5406689af135a35246538c0b0836124c03988cd005e0a4c009402f882a0fac0d581d8805b000c003823d0002009e0f780128043001c0008009000608f433280138d76084a003c05f0006001c01f8007000642c401780070042000c02588f5135e26b44db8cf1194e302c69f8013004e117c114939100f21104249802c8027000c0098b268097001c000801b0006067a010c007000642c40038003007e00840038001003600bc001804b009a07bc47a89af135a33c46a48ca706c6123c6bf807900ea138a026c0030d25012e0038001003600bc0018b27033e004a010c007000642c40038003004200fe5e186bd15ed008600380030d2600840038001003600bc00181ef11ea26bc4d68cf11a92329c6058d7f00f21104249802708be00b652f80370d7a2b8a013c00309c5008600480070002006c0178003164e0194009c00316f628744ba935911ea2da405c89af135a0fcc0668cf11a92329c605856700b6079a003c02f00060d1c01f8007161a2c4c5808abd0a5226cc4d68ca711fa117c00992830ba6031404d84090669004e0018b0d16022af44d989ad194e117c4db8d3f11fa302c4d7897f19e232d429480010036078c004867d068e2be424982cf018e01cc43388cd1246004c57e83c1188a0ab40e481d91ef206bc0d68937072a0eec2e78aff009a2c2a009c003161a124c22f82cf14b622d443a80c707da07bc01d8aff01e20f2c0a54007807e000400d8003000e01ec5e14007807e000400d802f0006004c00381ef05ce1f044d688fd00421aec58b8ac301362d22010cb7b15a6026c59340078002004c33e8347045200b410f84990f82174c4d789ad000e03646788ca711fa0e1401b84090866297a009c001001200840098027009603ec036404b85ce1f044d68c0b194e11044d78cf106c625fc6a4849900061aec5618b4916a654fc063887d1f5e117c37b8df71b8a119415681ad0181009e01093cf0027000400d802103c60d1c1f681ef045212643e089af135a26dc6788ca71a7e0d8c06c803707f20ee445b801302965ca455f804b158d0086000801b03c6002433e8003143a009c5bd8ad30f8226bc4d68cf11a9225fc6538c0b11fa2c9c063844110fa11dc7d78021055a07247bc82af0bb6222c0398a5f1196235c52b81d9228e5d040d78b69063603ec5db403f8002006c0018009052600fc02b8b0c807f000400d80090526000c1518001005e006c0048293007e014c04084fd01b212643e086bb00de2c5a040c0010036002414982db0336000c2a7876700fe593c2c792792dda56b437983252c5a1aeca9f407fac9e49e438e96ec80eb487418a878b02ba295a029c03f0002006c004829300ca13f424c87c1135e26b46788ca701b200dc35d8b171692012e2498494807f000400d867d000628740138b7b0f8226bc4d68cf1194e302c593804b007e0222025c0030002006c01387c1135a329c6058b2708ee26bc6788cb516f628740048045176e0c4c0328b6926b20f2c1b0402f80be014c01780010012199402b402f809600bc03a805280f703f41a040798d7a2b7203ac0010012199435d8ac3002a0bcc5a3404b80a6000400480ef00ae0004004802f009603bc029834100061a4c036c2e50f8226bc6788363136e34fc4d68ca71a9212641a381e30d762b0c5a3867f1f5e00dc1fc88b70026052c07940578d762bf2017c0011ac201b40298341000600040048d6100ae1a4c2a1874301b21aec03a89bf194e18fc91b873d005e337c15740758b2635846e28b53003e18fa037c9af135a33c46538c0b006e463c24984410f16065452f40578012000402b801a80db00242a181330001014e000800300122c345938bc300a601b4569801516d214dcac8406d80062c9c5e180530002006c00480dd00ae2da402ec2fb1ac20e5a02bc54311da1db43b38e15081e017410880810249014e0018b0d143a000400d865909e200241a380ef16aa08ec569804b0a622da415b87c100a602bc058830d135e26b44db8331066632d46a4897f194e34fcb9d806d14ae297c360979f0e7a0abc238805680db166c11140578e7a287443f8865118622ec0df814b035606a407981bb07ee2edc26e821923f9012e2f280030b46027c8ae4009801202ea01cc1a703b100260008039067a0024025805f003600940f78acb002a2d8202ac1ef1aa20f64987877b0d2a18040e493c30a8e0ab2004c0090095)))) (q (q (ReplayFast.packedGroup 6 0x1aec59781ef166202c44fc8025168a002c599842d238e26bc4d68d2d19e20d8c18c400b800200140018b3f0d762cbc0778b36800b000c0008005004a189409e800b031a07ec0fb825f034a04040de800d02225d6c2c981b7016227144e583d1084a19447248871015202bc15288b90d4e1a0442b82ad2b1237f2006c00b0202000c0d280770d4a05bc98980c280170034008800b000204f40028625004a000c0098baf16ca02dcbad8593138a0fc46968f3d0a3a3ae40b4844280271a8c0058011002613c40028625060e000409e8025000628745b48b272eb6164c00a89c507a206dc72480a90c9e1944340885b05520ab444e832901a1004e0018005004a1894351800796d225d405940058006000400e8005031a07ec08281f704be06940808473046a1d1c0de827b0b0e308414e8093099a31c42c781112c9e040a002c003064e001400980050022000409e800d000e00d432c86a3142a047c5b2401b9a16308474f8fc11c9234b4054812d2df61f040b289008027000475340058022000409e800d000e000c5d78a1d167e2da459380050b0e308469684c90f810046000813d006a0074001806680170004001830a801311541128a5b1c3239aa003c00317bd00160008003069d000602f8005000236b4003400180020404002802500060694082818d0012001c16b8155097606f4353820506da05bc01493130016164c088400b822205540818229248a031c4958c0b11fa1a2416e4009800601da002c003000211cc0d2810503f60634009867d00361964010801102aa174c00481110bda07c40de80050162002a004c00100120102008c00100120814009800700060694332803a80171b242c984b50cfa018415787070e12274c4e8888310ca0c144a4848511660d4c14191fd0712054c3738892800b02c42c984b50e9a1d3c3a0873d090a23bc4e88371057601cc68a8037138a26fc182890906a60a0c08c8389000a224a004c0210036004c0038003000211cc0d28105031a06f400481550976174c008816f001648744e989d1194633c40238103003e0444b27807f0b1e37140f8401fa43a274c6518ec50ba606342c9851f214e0fbc710400b82de05542e984bb03c619f400181a5031a1cf4115874f0e9a007c0e886f300fe044428f800b011a28c40af8a4f0575007e0b781550ba612ec08182e7018e011c5f680db12820ccc47b8073055a23341284011831a07bc14981112e36040a004c001020a004c0de81e30042006c32c8007000611cc0d2818d21e6007c30681f10056175c2ec80090222164c8c781152c5a2714329865506623f0417e8a5f01525c54460801107c1002600084730006001c009801b0042063408281a5003e183401585cf21e614dc4768009013e1d9c28a8e1513b644bc73b96ec80570004879818d00c20bcc088401f8cca078c0c6801f005618fc310810302220b9425a80b1015e46bc518892b126a1c1c16e8ccf002e0a82010c001008604440178205005a05540018473004207c40d28105031a00cc2ee85db037a0f9c058803e80670004016815500860444259800308e600840f881a5020a07ec0c68df71f22274c4e8859d0b363924678836310f621fc45681bd0066119c19184cf10be032c05082ab02be046a021c001005e010610280130036000c0d281ef00771afc0b7402f800200b40aa80070026006c0018473004208ac0f8818d0c1a069408281fb037a00bc08884b3016200ec0b7851f00b200cc2ee803f09260cc44e989d12c5a3924651832319e2119c2cd8363183900fe25981fb031a297c68a8037023627144e58323060a195418e82b08077063408880b103c6055432c867d03f60d1c1f68293020608a405780c7006617742ed803b13a6229c724912900a100ee24d89770d8d00ce7c8859b091900be00084c503de01942d1816f05ce00bc2e7858502f202b2017c103037a000c11581f1031a18340d2810503f637dc7c8846313a627441868ca312fe042402384450f720472016c0070026000c01085e517ee020c96b807c8043006c0098007005a010c10781df0bfd006e009800700060004239818d05d2006c01081f104560bd40b589d1243a0abc0aa85cf17f5008600d800103f6063400181a5058e001c2398013020a0ba40de80d503c2040c381821b0942055415c80c7097616642cb89f3243a274c7e08e49060a44a415680a50b85006e00081fb031a000c0d282c7001e001c2398013020a0ba40de80d503c2040c358821b0cfa0d1c07785a301f605540f8822b05ea031c00d845f055e0b3c24d823910ea22d44c0803b114e3f0472483051f5e36bc27980f08037274c4e88e49060a25fc1fe9129055a12fc0e381ad130d004e001800108e6069408281fb031a04043a3801b022200840aa84b3002623a42f685d30b2627440f8806105e2252437987070e120c3c141887b082e247ca11846b081a108a009c0010006069408080130f6900b62d2871b085e17042f940138002041400181a508e6006c0888021031a004c30681f1037a04043268155096607ec0c680b1236a0a541cd8e5113a227142cd85dd0bb6126c1b1887a8027000400181a50036040411a800706f6011400982d9005a4ab40318199024259ba016c71b069900860008003034a04041bd80010036044400181a5020208d40038105031a) (ReplayFast.packedGroup 5 0x1c0fb810503f60634002867d037a09ec1cf822103923f0472496fb017a002c32c8691025a1cf44808ca70539002e0028003001e326c17440098e0e04e46e6400780be001c1ee8b1300062c340008afb049627c400282a70d762bf40f78aff00122c0410091c70a4226bc4d6838d19e2329c1c7841f06c100260038005000600041ee82a7161a1aec57e81ef15fe2c4c57d824b1aa23584b8b873d157a3c146548e4c800f001433e8003000204f4003824f047a002411f800b03d60f0c8e389ad18161af435d806b04260034117802518aa00640458df3048609da006c007000608f435e8009047e000409e800b03d6471c4d68c0b194e093c00c83f31be6001433e845f083e29448d3888a8017001c001823d000a1aec1098665017500260018007047a000409e8035004e0012003c001027a00d432c80050cfa000c005830700220034004904d000e1af435d8013004a005447789af0f8223d428e8229096213f40a28a4918aa00f404593b30dee3e8c1be89c5138e028c7e08305110e2ac432a80970e7a1de401181530322039c0864015804a0014001800119e23e84bad8b6715c601245a34013860e2dbc5c08b2d0a42471c66c83f306b626bc0588d49002e2ac2003c00726d1002600680110016000409e80090026240c4d789d10f8212c41958f050f1e466a009c00d002200240058001027a00d432c80050cfa33c46a485c706860d8c383878b002a004c2c98030802b003400880090016000467883430f2604f46a48d7f06c6171c3e089ad137234b4438808512be0cea009cd7f09620cac15a8511099e29a2006c0110016000409e8035000a000c006801300361aec3498b5b168e292401280150b262b0c1f8863f009d006e009800b000a000409e803507b2006c3e0851d0299006e0028003135e26b46788c0b0686358407e866500a9004e00680110016000409e80350cb2001433e80130d762d1c58b89fd0656006a009c0050016000409e8d5107b21cf434a81c90026199458f401386560f3a006c01100160c1c000813d000a000c5b4800d17863a7c15b805d004900460058307000a000409e80352c9619dc0d8849d264100363fe800b060e000409e80350cb2001433e8003143a50e4593822118420e7c7e08e491a5a46f484196fb00d21f0448080e102c900260058307000204f40018a1d16d22dec4ba91c719b20fc41ad89af135a26e4696859d1a92329c20d8871044209c454b832d0011002e000813d006a00140018b3f13f21af435d8adf165e07bc5988b150016101c00a8ac11ac22ccc8e389af00de33c45a28dc500922cf2005c003000204f401a8005167e)) (q (ReplayFast.packedGroup 4 0x22b40958070800b001c0c6800908e6009400681110002097c001800f036e05548d889c51d8a164c00281e300160c8c1c081f11c4201243b5400b800e04140de818d0002097c0048473004a00340888593084a003c0db81ab03ee46c44e28e4902aa37cc1e880a9015e272c43880b1001619640fd885b14c622dc45f81851bfa06fa007c00f000e00340888105000206f40c681f7001211cc012859307a202bc08180050bde3e6431f400f800e030a006c0070186002c0028105031a000412f82f70de6592c1be93e32171002e0038105037a00140048473004a000c0d2818d0002097c0fb800f03b6035438184190bd20df410289c5137e272c0518fc11c9221c455881b5001a055425d8297060a1dbc024841d0c92363c0058821064a56641a596fb08d609b418e400d800e00040fb8105000606940c680d5083208140ed800f001211cc0028cdb030614dc2f788ed0c6a4b3c28980d30d1a07744b6400b8c3618542734009801a1964003800b02aa1ff400181a5000207dc08281fb031a001433e81bd04f630841108fc11c92096c6f98903120233c465383430b8e0d8c22f841f00110036003800b02aa000c0d2800103ee04140fd818d000a19f406a821b0bd227144df8fc1194e108422f841f1116232c0de839f00722ac2005c7fd0002) (q (ReplayFast.packedGroup 1 0x4140fd800908e600940de800d022212d48d88593016227144df89cb07a21094724890910e202bc054800f02aa37cc002820504e60d440c288b51172) (ReplayFast.packedGroup 0 0x17c0018007034a0634000825f03ee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h48 h52 h58 h59 h64 h89 h93
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z999 u116 116),Z3917,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1830,Z2425⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1194,(R Z3984 u90 90),Z1194,Z1194⟩,(R u71 Z1994 71),(R u52 Z2598 52)⟩,⟨⟨Z564,Z3614,Z564,Z564⟩,⟨Z1481,(R Z4053 u90 90),Z1481,Z1481⟩,(R Z2191 u59 59),Z2762⟩,⟨⟨Z745,Z3805,Z745,Z745⟩,⟨(R u1 Z1650 1),Z4131,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2311,Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1073 6),Z3933,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1874 u5 5),Z2470⟩,⟨⟨(R Z391 u25 25),Z3427,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4002,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2048,(R u52 Z2651 52)⟩,⟨⟨(R u93 Z616 93),Z3663,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1523,(R Z4070 u91 91),Z1523,Z1523⟩,Z2226,Z2788⟩,⟨⟨Z789,Z3835,Z789,Z789⟩,⟨Z1710,Z4147,Z1710,Z1710⟩,(R Z2353 u48 48),Z2895⟩⟩,⟨⟨⟨Z189,Z3306,Z189,Z189⟩,⟨Z1110,(R Z3950 u91 91),Z1110,Z1110⟩,Z1905,Z2486⟩,⟨⟨Z478,Z3489,Z478,Z478⟩,⟨Z1382,Z4019,Z1382,Z1382⟩,(R u57 Z2081 57),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z667 70),Z3724,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u93 Z1575 93),Z4099,(R u93 Z1575 93),(R u93 Z1575 93)⟩,Z2255,Z2808⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,⟨Z1748,Z4163,Z1748,Z1748⟩,Z2374,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z3968,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1947 70),Z2547⟩,⟨⟨Z531,Z3563,Z531,Z531⟩,⟨Z1421,Z4036,Z1421,Z1421⟩,Z2158,Z2729⟩,⟨⟨(R u7 Z701 7),Z3773,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1625,(R Z4115 u48 48),Z1625,Z1625⟩,Z2272,Z2835⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3898,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1789,(R Z2406 u48 48),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3235 u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1003 u116 116),Z3921,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1840,Z2431⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,⟨Z1202,Z3990,Z1202,Z1202⟩,(R u71 Z2002 71),Z2610⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,⟨Z1496,(R Z4057 u90 90),Z1496,Z1496⟩,(R Z2196 u59 59),Z2768⟩,⟨⟨Z766,Z3816,Z766,Z766⟩,⟨(R u1 Z1659 1),Z4135,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R (R Z2325 u105 105) u125 125),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3294,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z3937,Z1079,Z1079⟩,Z1881,Z2474⟩,⟨⟨Z431,Z3437,Z431,Z431⟩,⟨(R (R Z1344 u25 25) u59 59),Z4006,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2059,(R u52 Z2655 52)⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1540,(R Z4074 u91 91),Z1540,Z1540⟩,Z2233,Z2793⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1724,Z4151,Z1724,Z1724⟩,Z2359,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3310,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1120 7),Z3956,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨Z486,Z3500,Z486,Z486⟩,⟨Z1386,Z4023,Z1386,Z1386⟩,Z2121,Z2700⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1590,Z4103,Z1590,Z1590⟩,Z2259,Z2812⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,⟨Z1763,Z4167,Z1763,Z1763⟩,Z2379,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1158,Z3972,Z1158,Z1158⟩,Z1952,(R u52 Z2557 52)⟩,⟨⟨Z548,Z3569,Z548,Z548⟩,⟨(R (R Z1425 u90 90) u91 91),(R Z4040 u48 48),(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,(R (R Z2166 u105 105) u122 122),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1629,Z4119,Z1629,Z1629⟩,Z2276,Z2839⟩,⟨⟨Z972,Z3903,Z972,Z972⟩,Z1797,Z2411,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3246,Z35,Z35⟩,⟨(R u93 Z1032 93),Z3925,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R Z1849 u116 116),Z2462⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z3994,Z1212,Z1212⟩,Z2011,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,⟨(R Z1505 u29 29),(R Z4061 u90 90),(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2214,Z2780⟩,⟨⟨Z772,Z3824,Z772,Z772⟩,⟨(R (R Z1687 u105 105) u113 113),Z4139,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2334,(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3298,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,Z2478⟩,⟨⟨Z440,Z3445,Z440,Z440⟩,⟨(R (R Z1348 u25 25) u59 59),Z4010,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2063,(R u52 Z2659 52)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1552,Z4091,Z1552,Z1552⟩,Z2243,Z2800⟩,⟨⟨Z845,Z3860,Z845,Z845⟩,⟨Z1731,Z4155,Z1731,Z1731⟩,Z2363,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3314,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1129 7),Z3960,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1925 6),(R u57 Z2503 57)⟩,⟨⟨Z496,Z3517,Z496,Z496⟩,⟨Z1390,Z4027,Z1390,Z1390⟩,Z2132,Z2712⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,⟨(R Z1613 u64 64),Z4107,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2263,Z2817⟩,⟨⟨Z909,Z3882,Z909,Z909⟩,Z1774,Z2393,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1178,Z3976,Z1178,Z1178⟩,(R u7 Z1973 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z552,Z3575,Z552,Z552⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4044,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2170,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1636,Z4123,Z1636,Z1636⟩,Z2297,Z2844⟩,⟨⟨Z982,(R Z3907 u90 90),Z982,Z982⟩,Z1803,Z2415,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z3929,Z1057,Z1057⟩,Z1855,Z2466⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3410,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1281,Z3998,Z1281,Z1281⟩,Z2039,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3651,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R u93 Z1511 93),(R Z4066 u91 91),(R u93 Z1511 93),(R u93 Z1511 93)⟩,(R Z2221 u123 123),Z2784⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,⟨Z1701,(R Z4143 u48 48),Z1701,Z1701⟩,Z2339,Z2888⟩⟩,⟨⟨⟨Z163,Z3302,Z163,Z163⟩,⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3471,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨Z1378,Z4014,Z1378,Z1378⟩,(R u57 Z2074 57),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u93 Z1563 93),Z4095,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2251,Z2804⟩,⟨⟨Z860,Z3864,Z860,Z860⟩,⟨Z1742,Z4159,Z1742,Z1742⟩,Z2368,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1144 71),(R Z3964 u48 48),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1940 70),Z2541⟩,⟨⟨(R Z525 u91 91),Z3528,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1394,Z4031,Z1394,Z1394⟩,(R Z2141 u58 58),Z2723⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1620,Z4111,Z1620,Z1620⟩,Z2267,Z2824⟩,⟨⟨Z921,Z3886,Z921,Z921⟩,Z1780,Z2398,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1189,Z3980,Z1189,Z1189⟩,(R u7 Z1978 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z556,Z3599,Z556,Z556⟩,⟨(R u93 (R u89 Z1466 89) 93),(R (R Z4048 u90 90) u91 91),(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2181,Z2756⟩,⟨⟨(R u71 Z730 71),Z3794,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1640,Z4127,Z1640,Z1640⟩,Z2301,Z2849⟩,⟨⟨Z989,Z3913,Z989,Z989⟩,(R u52 Z1816 52),Z2420,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3232 u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1000 u116 116),Z3918,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1832,Z2427⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,(R Z3985 u91 91),Z1196,Z1196⟩,(R u71 Z1997 71),(R u52 Z2601 52)⟩,⟨⟨Z566,Z3615,Z566,Z566⟩,⟨Z1492,(R Z4054 u90 90),Z1492,Z1492⟩,(R Z2193 u59 59),Z2764⟩,⟨⟨Z751,Z3806,Z751,Z751⟩,⟨(R u1 Z1653 1),(R Z4132 u48 48),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2317,Z2856⟩⟩,⟨⟨⟨Z88,Z3291,Z88,Z88⟩,⟨(R u6 Z1074 6),Z3934,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),Z2471⟩,⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R (R Z1294 u25 25) u58 58),Z4003,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2049,(R u52 Z2652 52)⟩,⟨⟨(R u93 Z622 93),Z3670,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨(R Z1533 u90 90),(R Z4071 u91 91),(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2227,Z2790⟩,⟨⟨Z790,Z3837,Z790,Z790⟩,⟨Z1716,Z4148,Z1716,Z1716⟩,Z2356,Z2899⟩⟩,⟨⟨⟨Z190,Z3307,Z190,Z190⟩,⟨(R u7 Z1113 7),Z3953,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨Z480,Z3491,Z480,Z480⟩,⟨Z1383,Z4020,Z1383,Z1383⟩,(R u57 Z2083 57),(R u52 Z2668 52)⟩,⟨⟨(R u70 Z668 70),Z3725,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u93 Z1576 93),Z4100,(R u93 Z1576 93),(R u93 Z1576 93)⟩,Z2256,Z2809⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3875,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,⟨Z1751,Z4164,Z1751,Z1751⟩,Z2376,Z3097⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),Z3969,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1949 70),Z2548⟩,⟨⟨Z534,Z3564,Z534,Z534⟩,⟨(R (R Z1422 u90 90) u91 91),Z4037,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,Z2161,Z2730⟩,⟨⟨(R u7 Z703 7),Z3774,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1626,Z4116,Z1626,Z1626⟩,Z2273,Z2836⟩,⟨⟨Z951,Z3900,Z951,Z951⟩,Z1794,(R Z2407 u48 48),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3236 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z3922,Z1004,Z1004⟩,(R Z1846 u116 116),Z2432⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z3991,Z1204,Z1204⟩,(R u71 Z2003 71),(R Z2620 u59 59)⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨Z1497,(R Z4058 u90 90),Z1497,Z1497⟩,Z2201,Z2770⟩,⟨⟨Z768,Z3817,Z768,Z768⟩,⟨(R u65 Z1670 65),Z4136,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R (R Z2327 u105 105) u125 125),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3295,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z3938,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,Z2475⟩,⟨⟨Z433,Z3439,Z433,Z433⟩,⟨(R (R Z1345 u25 25) u59 59),Z4007,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2060,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1541,(R Z4075 u91 91),Z1541,Z1541⟩,Z2237,Z2794⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1725,Z4152,Z1725,Z1725⟩,Z2360,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3311,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1122 7),Z3957,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),(R u57 Z2497 57)⟩,⟨⟨Z490,Z3501,Z490,Z490⟩,⟨Z1387,(R Z4024 u48 48),Z1387,Z1387⟩,Z2122,Z2701⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1609 u64 64),Z4104,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2260,Z2813⟩,⟨⟨Z900,Z3879,Z900,Z900⟩,Z1768,Z2380,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3333,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1163,Z3973,Z1163,Z1163⟩,Z1958,Z2560⟩,⟨⟨Z549,Z3570,Z549,Z549⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4041,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3780,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1632,Z4120,Z1632,Z1632⟩,Z2278,Z2840⟩,⟨⟨Z978,Z3904,Z978,Z978⟩,Z1798,Z2412,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3247,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u93 Z1039 93),Z3926,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1850 u116 116),Z2463⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3401,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z3995,Z1213,Z1213⟩,Z2017,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨(R Z1506 u29 29),(R Z4062 u90 90),(R Z1506 u29 29),(R Z1506 u29 29)⟩,(R (R Z2217 u105 105) u123 123),Z2781⟩,⟨⟨Z775,Z3825,Z775,Z775⟩,⟨Z1693,(R Z4140 u48 48),Z1693,Z1693⟩,Z2335,(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3299,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,Z2479⟩,⟨⟨Z442,Z3446,Z442,Z442⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u57 Z2067 57),(R u52 Z2660 52)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1553,Z4092,Z1553,Z1553⟩,(R Z2245 u48 48),Z2801⟩,⟨⟨Z847,Z3861,Z847,Z847⟩,⟨Z1733,Z4156,Z1733,Z1733⟩,Z2365,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3315,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1130 7),Z3961,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1926,(R u57 Z2505 57)⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,⟨Z1391,Z4028,Z1391,Z1391⟩,Z2135,Z2713⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨Z1614,Z4108,Z1614,Z1614⟩,Z2264,Z2820⟩,⟨⟨Z913,Z3883,Z913,Z913⟩,Z1775,Z2394,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1181,Z3977,Z1181,Z1181⟩,(R u7 Z1974 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z553,Z3577,Z553,Z553⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4045,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2171,Z2753⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1637,(R Z4124 u48 48),Z1637,Z1637⟩,Z2298,Z2845⟩,⟨⟨Z983,(R Z3908 u90 90),Z983,Z983⟩,(R u52 Z1805 52),Z2416,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1063 6),Z3930,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1860,Z2467⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1290 u25 25),(R Z3999 u48 48),(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2042,(R u52 Z2648 52)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3656,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R u93 Z1516 93),(R Z4067 u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R (R Z2222 u105 105) u123 123),Z2785⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,⟨Z1704,(R Z4144 u48 48),Z1704,Z1704⟩,Z2346,Z2889⟩⟩,⟨⟨⟨Z164,Z3303,Z164,Z164⟩,⟨(R u70 Z1102 70),(R Z3947 u90 90),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3472,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨Z1379,Z4015,Z1379,Z1379⟩,(R u57 Z2076 57),(R u52 Z2664 52)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u93 Z1564 93),Z4096,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2252,Z2805⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,⟨Z1744,Z4160,Z1744,Z1744⟩,Z2369,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),Z3965,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1941 70),(R u52 Z2542 52)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3531,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨Z1418,(R Z4032 u90 90),Z1418,Z1418⟩,(R Z2142 u58 58),Z2724⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1621,Z4112,Z1621,Z1621⟩,Z2268,Z2829⟩,⟨⟨Z931,Z3895,Z931,Z931⟩,Z1783,Z2399,Z3158⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1190,Z3981,Z1190,Z1190⟩,(R u71 Z1988 71),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z561,Z3602,Z561,Z561⟩,⟨(R u93 Z1468 93),(R Z4050 u90 90),(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2183,Z2757⟩,⟨⟨(R u71 Z732 71),Z3795,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u1 Z1644 1),Z4128,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2302,Z2850⟩,⟨⟨Z991,Z3914,Z991,Z991⟩,Z1821,Z2421,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3233 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1001 u116 116),Z3919,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1834,Z2429⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1198,(R Z3986 u91 91),Z1198,Z1198⟩,(R u71 Z1999 71),Z2606⟩,⟨⟨Z567,Z3616,Z567,Z567⟩,⟨Z1493,(R (R Z4055 u48 48) u90 90),Z1493,Z1493⟩,(R Z2194 u59 59),Z2766⟩,⟨⟨(R Z761 u48 48),Z3810,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R u1 Z1655 1),Z4133,(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R (R Z2323 u105 105) u125 125),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3292,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1076 6),Z3935,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1879,Z2472⟩,⟨⟨Z424,Z3433,Z424,Z424⟩,⟨Z1328,Z4004,Z1328,Z1328⟩,Z2051,(R u52 Z2653 52)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3671,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1534,(R Z4072 u91 91),Z1534,Z1534⟩,Z2231,Z2791⟩,⟨⟨Z791,Z3839,Z791,Z791⟩,⟨Z1721,Z4149,Z1721,Z1721⟩,Z2357,Z2900⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3308,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1116 7),Z3954,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1914 6),(R u57 Z2490 57)⟩,⟨⟨Z481,Z3495,Z481,Z481⟩,⟨Z1384,Z4021,Z1384,Z1384⟩,Z2117,(R u52 Z2670 52)⟩,⟨⟨(R u70 Z670 70),Z3727,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1585 u91 91),Z4101,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2257,Z2810⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3876,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,⟨Z1754,Z4165,Z1754,Z1754⟩,Z2377,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),Z3970,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1950 70),Z2551⟩,⟨⟨Z537,Z3566,Z537,Z537⟩,⟨(R (R Z1423 u90 90) u91 91),Z4038,(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,(R (R Z2164 u105 105) u122 122),Z2736⟩,⟨⟨(R u7 Z704 7),Z3775,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1627,Z4117,Z1627,Z1627⟩,Z2274,Z2837⟩,⟨⟨Z952,Z3901,Z952,Z952⟩,Z1795,Z2409,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3237 u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z3923 u48 48),Z1008,Z1008⟩,Z1847,Z2433⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z3992,Z1207,Z1207⟩,(R u71 Z2004 71),Z2639⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,⟨Z1499,(R Z4059 u90 90),Z1499,Z1499⟩,Z2203,Z2771⟩,⟨⟨Z769,Z3818,Z769,Z769⟩,⟨(R u65 Z1673 65),Z4137,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R (R Z2328 u105 105) u125 125),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,Z2476⟩,⟨⟨Z434,Z3441,Z434,Z434⟩,⟨(R (R Z1346 u25 25) u59 59),Z4008,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2061,(R u52 Z2657 52)⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1543,(R Z4076 u91 91),Z1543,Z1543⟩,Z2238,Z2796⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1727,Z4153,Z1727,Z1727⟩,Z2361,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3312,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1124 7),Z3958,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1923 6),(R u57 Z2499 57)⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,⟨Z1388,Z4025,Z1388,Z1388⟩,Z2124,Z2703⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1610 u64 64),(R Z4105 u48 48),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2261,Z2814⟩,⟨⟨Z903,Z3880,Z903,Z903⟩,Z1769,Z2381,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1172,Z3974,Z1172,Z1172⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩,⟨⟨Z550,Z3572,Z550,Z550⟩,⟨(R u93 Z1456 93),Z4042,(R u93 Z1456 93),(R u93 Z1456 93)⟩,(R (R Z2168 u105 105) u122 122),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3783,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1634,Z4121,Z1634,Z1634⟩,Z2281,Z2841⟩,⟨⟨Z979,Z3905,Z979,Z979⟩,Z1799,Z2413,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u93 Z1045 93),Z3927,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1851 u116 116),Z2464⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3403,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z3996,Z1214,Z1214⟩,Z2023,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨(R u93 Z1509 93),(R Z4064 u91 91),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R (R Z2219 u105 105) u123 123),Z2782⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,⟨Z1695,(R Z4141 u48 48),Z1695,Z1695⟩,Z2336,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z141,Z3300,Z141,Z141⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,Z2480⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨Z1376,Z4012,Z1376,Z1376⟩,(R u57 Z2070 57),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1555 u29 29),Z4093,(R Z1555 u29 29),(R Z1555 u29 29)⟩,(R Z2248 u48 48),Z2802⟩,⟨⟨Z854,Z3862,Z854,Z854⟩,⟨Z1736,Z4157,Z1736,Z1736⟩,Z2366,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3316,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),Z3962,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1935 70),(R u57 Z2506 57)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3521,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨Z1392,Z4029,Z1392,Z1392⟩,(R Z2138 u58 58),Z2721⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1618,Z4109,Z1618,Z1618⟩,Z2265,Z2821⟩,⟨⟨Z916,Z3884,Z916,Z916⟩,Z1777,Z2395,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1184,Z3978,Z1184,Z1184⟩,(R u7 Z1976 7),(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z554,Z3578,Z554,Z554⟩,⟨(R u93 Z1462 93),Z4046,(R u93 Z1462 93),(R u93 Z1462 93)⟩,Z2174,Z2754⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1638,Z4125,Z1638,Z1638⟩,Z2299,Z2846⟩,⟨⟨Z985,(R Z3909 u91 91),Z985,Z985⟩,(R u52 Z1809 52),Z2418,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1065 6),Z3931,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1866,Z2468⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4000 u48 48),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2043,(R u52 Z2649 52)⟩,⟨⟨(R u93 Z609 93),Z3660,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨(R u93 Z1517 93),(R Z4068 u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,Z2223,Z2786⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,⟨Z1705,(R Z4145 u48 48),Z1705,Z1705⟩,Z2348,Z2893⟩⟩,⟨⟨⟨Z187,Z3304,Z187,Z187⟩,⟨(R u70 Z1103 70),(R Z3948 u90 90),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1902 u69 69),Z2484⟩,⟨⟨Z474,Z3473,Z474,Z474⟩,⟨Z1380,(R Z4016 u90 90),Z1380,Z1380⟩,(R u57 Z2078 57),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1569,Z4097,Z1569,Z1569⟩,Z2253,Z2806⟩,⟨⟨Z866,Z3868,Z866,Z866⟩,⟨Z1745,Z4161,Z1745,Z1745⟩,Z2371,Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),Z3966,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),(R u52 Z2544 52)⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1419,(R Z4033 u91 91),Z1419,Z1419⟩,(R Z2143 u58 58),Z2725⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1622,Z4113,Z1622,Z1622⟩,Z2269,Z2833⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3896,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1784,Z2401,Z3168⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,Z3982,Z1191,Z1191⟩,(R u71 Z1991 71),Z2594⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,⟨(R u93 (R u89 Z1471 89) 93),(R Z4051 u90 90),(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2185,Z2758⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,⟨(R u1 Z1647 1),Z4129,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2304,Z2853⟩,⟨⟨Z994,Z3915,Z994,Z994⟩,Z1826,Z2422,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3234 u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1002 u116 116),Z3920,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1836,Z2430⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z3989,Z1200,Z1200⟩,(R u71 Z2000 71),Z2607⟩,⟨⟨Z568,Z3619,Z568,Z568⟩,⟨Z1494,(R Z4056 u90 90),Z1494,Z1494⟩,(R Z2195 u59 59),Z2767⟩,⟨⟨(R Z763 u48 48),Z3811,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R u1 Z1656 1),Z4134,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R Z2324 u105 105),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3293,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1077 6),Z3936,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1880,Z2473⟩,⟨⟨Z425,Z3434,Z425,Z425⟩,⟨Z1339,Z4005,Z1339,Z1339⟩,Z2054,(R u52 Z2654 52)⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,⟨Z1539,(R Z4073 u91 91),Z1539,Z1539⟩,Z2232,Z2792⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1722,Z4150,Z1722,Z1722⟩,Z2358,Z2901⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3309,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1118 7),Z3955,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),(R u57 Z2493 57)⟩,⟨⟨Z484,Z3498,Z484,Z484⟩,⟨Z1385,Z4022,Z1385,Z1385⟩,Z2118,(R u52 Z2671 52)⟩,⟨⟨(R u70 Z673 70),Z3729,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1587,Z4102,Z1587,Z1587⟩,Z2258,Z2811⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3877,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,⟨Z1760,Z4166,Z1760,Z1760⟩,Z2378,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),Z3971,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1951 70),(R u52 Z2554 52)⟩,⟨⟨Z540,Z3568,Z540,Z540⟩,⟨(R (R Z1424 u90 90) u91 91),Z4039,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,(R Z2165 u105 105),Z2742⟩,⟨⟨(R u7 Z706 7),Z3776,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1628,Z4118,Z1628,Z1628⟩,Z2275,Z2838⟩,⟨⟨Z954,Z3902,Z954,Z954⟩,Z1796,Z2410,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3245,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z3924 u48 48),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1848 u116 116),Z2434⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z3993,Z1210,Z1210⟩,Z2005,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,⟨Z1500,(R Z4060 u90 90),Z1500,Z1500⟩,Z2205,Z2776⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,⟨(R u65 Z1679 65),Z4138,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2329,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3297,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,Z2477⟩,⟨⟨Z437,Z3443,Z437,Z437⟩,⟨(R Z1347 u59 59),Z4009,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2062,(R u52 Z2658 52)⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1544,Z4090,Z1544,Z1544⟩,Z2239,Z2797⟩,⟨⟨(R u1 Z808 1),Z3859,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1730,Z4154,Z1730,Z1730⟩,Z2362,Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3313,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R u57 Z2502 57)⟩,⟨⟨Z495,Z3509,Z495,Z495⟩,⟨Z1389,Z4026,Z1389,Z1389⟩,Z2130,Z2706⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1612 u64 64),Z4106,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2262,Z2815⟩,⟨⟨Z907,Z3881,Z907,Z907⟩,Z1773,Z2382,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3337,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1174,Z3975,Z1174,Z1174⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨Z551,Z3574,Z551,Z551⟩,⟨(R u93 Z1457 93),Z4043,(R u93 Z1457 93),(R u93 Z1457 93)⟩,(R Z2169 u122 122),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1635,Z4122,Z1635,Z1635⟩,Z2287,Z2843⟩,⟨⟨Z980,Z3906,Z980,Z980⟩,(R u52 Z1802 52),Z2414,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3928,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1852,Z2465⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3408,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1215,Z3997,Z1215,Z1215⟩,(R Z2033 u48 48),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨(R u93 Z1510 93),(R Z4065 u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R (R Z2220 u105 105) u123 123),Z2783⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,⟨Z1698,(R Z4142 u48 48),Z1698,Z1698⟩,Z2337,Z2887⟩⟩,⟨⟨⟨Z161,Z3301,Z161,Z161⟩,⟨(R u70 Z1099 70),Z3945,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1895,Z2481⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3470,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨Z1377,Z4013,Z1377,Z1377⟩,(R u57 Z2072 57),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u93 Z1562 93),(R Z4094 u48 48),(R u93 Z1562 93),(R u93 Z1562 93)⟩,Z2250,Z2803⟩,⟨⟨Z856,Z3863,Z856,Z856⟩,⟨Z1741,Z4158,Z1741,Z1741⟩,Z2367,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1142 71),(R Z3963 u48 48),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1938 70),Z2511⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3524,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨Z1393,Z4030,Z1393,Z1393⟩,(R Z2140 u58 58),Z2722⟩,⟨⟨(R u7 Z691 7),Z3754,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1619,Z4110,Z1619,Z1619⟩,Z2266,Z2823⟩,⟨⟨Z919,Z3885,Z919,Z919⟩,Z1778,Z2396,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1186,Z3979,Z1186,Z1186⟩,(R u7 Z1977 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z555,Z3579,Z555,Z555⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4047,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,Z2177,Z2755⟩,⟨⟨(R u71 Z729 71),Z3793,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1639,Z4126,Z1639,Z1639⟩,Z2300,Z2847⟩,⟨⟨Z988,(R Z3910 u91 91),Z988,Z988⟩,(R u52 Z1815 52),Z2419,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1069 6),Z3932,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1869,Z2469⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4001,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2045,(R u52 Z2650 52)⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨Z1522,(R (R Z4069 u48 48) u91 91),Z1522,Z1522⟩,Z2225,Z2787⟩,⟨⟨Z787,Z3833,Z787,Z787⟩,⟨Z1707,(R Z4146 u48 48),Z1707,Z1707⟩,(R Z2351 u48 48),Z2894⟩⟩,⟨⟨⟨Z188,Z3305,Z188,Z188⟩,⟨Z1105,(R Z3949 u91 91),Z1105,Z1105⟩,(R Z1904 u69 69),Z2485⟩,⟨⟨Z477,Z3488,Z477,Z477⟩,⟨Z1381,(R Z4017 u91 91),Z1381,Z1381⟩,(R u57 Z2080 57),(R u52 Z2666 52)⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1570,Z4098,Z1570,Z1570⟩,Z2254,Z2807⟩,⟨⟨Z868,Z3873,Z868,Z868⟩,⟨Z1746,Z4162,Z1746,Z1746⟩,Z2372,(R u52 Z3072 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),Z3967,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1946 70),(R u52 Z2545 52)⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,⟨Z1420,Z4035,Z1420,Z1420⟩,Z2154,Z2726⟩,⟨⟨(R u7 Z700 7),Z3769,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1624,Z4114,Z1624,Z1624⟩,Z2271,Z2834⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3897,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1786,(R Z2404 u48 48),Z3178⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1193,(R Z3983 u90 90),Z1193,Z1193⟩,(R u71 Z1993 71),(R u52 Z2595 52)⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨(R (R u93 Z1478 93) u125 125),(R Z4052 u90 90),(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2188,Z2761⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,⟨(R u1 Z1649 1),Z4130,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2306,Z2854⟩,⟨⟨Z998,Z3916,Z998,Z998⟩,Z1827,Z2424,Z3227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
