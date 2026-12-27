import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1864535 : Store4 := (node (node (node (node (node (lf 548883) (lf 1581121) (lf 208915598770268) (lf 548883)) (node (lf 117108525703317) (lf 15906513101) (lf 3211601) (lf 117108525703317)) (node (lf 55528357437477) (lf 136904298930389) (lf 123155503644696) (lf 55528357437477)) (node (lf 1387141674337476644) (lf 62129454243941) (lf 125358553464916) (lf 1387141674337476644))) (node (node (lf 188423) (lf 1613893) (lf 3195149) (lf 188423)) (node (lf 84628054252196339615170568) (lf 53331750412361) (lf 3424613) (lf 84628054252196339615170568)) (node (lf 783718705347707014) (lf 68725987057693) (lf 131952670539816) (lf 783718705347707014)) (node (lf 35737953558581) (lf 1080992018976014504) (lf 1015898) (lf 35737953558581))) (node (node (lf 918828892453732484) (lf 7822338331541218279556) (lf 3309861) (lf 918828892453732484)) (node (lf 10805813397) (lf 121510330671253) (lf 3473789) (lf 10805813397)) (node (lf 7315234859) (lf 69825364451359) (lf 109963377180726) (lf 7315234859)) (node (lf 136901614297241) (lf 69826572574823) (lf 16644030584) (lf 136901614297241))) (node (node (lf 1187977) (lf 8560262138234951729288) (lf 3350935) (lf 1187977)) (node (lf 35736342732825) (lf 48934106603545) (lf 10200743953) (lf 35736342732825)) (node (lf 11879702695) (lf 1876069) (lf 125357211287616) (lf 11879702695)) (node (lf 68723839311925) (lf 1040487) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1597575) (lf 141300197744829) (lf 141303956250849) (lf 1597575)) (node (lf 7822122132367603810436) (lf 8707854109071898132676) (lf 3473749) (lf 7822122132367603810436)) (node (lf 125905424130211) (lf 136904298930377) (lf 10201563160) (lf 125905424130211)) (node (lf 11363464596172608667668) (lf 62129454243881) (lf 14228111444) (lf 11363464596172608667668))) (node (node (lf 1630343) (lf 55530505183301) (lf 3162383) (lf 1630343)) (node (lf 7969822190145161576584) (lf 132505178579145) (lf 3285391) (lf 7969822190145161576584)) (node (lf 89464347826477860678582280) (lf 123160135106764) (lf 105565196386356) (lf 89464347826477860678582280)) (node (lf 31339772715033) (lf 68727060930661) (lf 15033401440) (lf 31339772715033))) (node (node (lf 385055) (lf 118210990497987) (lf 3506473) (lf 385055)) (node (lf 14832345237) (lf 990910679573102740) (lf 3383707) (lf 14832345237)) (node (lf 11611234469) (lf 1843297) (lf 131953610063926) (lf 11611234469)) (node (lf 136901614280857) (lf 69826572574767) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1543675923) (lf 13893198019) (lf 3473729) (lf 1543675923)) (node (lf 106113677893785) (lf 53332287332425) (lf 835601) (lf 106113677893785)) (node (lf 12819226791) (lf 13134568226422339960868) (lf 12885934144) (lf 12819226791)) (node (lf 105565801316524) (lf 843831) (lf 105565801316524) (lf 105565801316524)))) (node (node (node (lf 873787397950718084) (lf 9445602264933595545760) (lf 3162371) (lf 873787397950718084)) (node (lf 100615985504407) (lf 6375989319) (lf 3440987) (lf 100615985504407)) (node (lf 125905692598437) (lf 1558297154291458122) (lf 105564391079976) (lf 125905692598437)) (node (lf 101167217803412) (lf 57731139051561) (lf 14362132566) (lf 101167217803412))) (node (node (lf 7379454313395251101828) (lf 97926681115943859833552900) (lf 3211543) (lf 7379454313395251101828)) (node (lf 50031738724379) (lf 8855446076609906933904) (lf 3482023) (lf 50031738724379)) (node (lf 8560118005452542083208) (lf 53332690034775) (lf 12080332852) (lf 8560118005452542083208)) (node (lf 35737953443865) (lf 68726792429613) (lf 15301836900) (lf 35737953443865))) (node (node (lf 1695879) (lf 1646665) (lf 3211569) (lf 1695879)) (node (lf 10805829783) (lf 122060287959238) (lf 1089638) (lf 10805829783)) (node (lf 12684992677) (lf 12986944727638820388896) (lf 15301640250) (lf 12684992677)) (node (lf 1414164371881812010) (lf 13577312605488510992464) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 46731190542357) (lf 5167996997) (lf 3227973) (lf 46731190542357)) (node (lf 8265006124671624773776) (lf 123709622509781) (lf 92369177608216) (lf 8265006124671624773776)) (node (lf 62125695672361) (lf 130307497435301) (lf 123158724870216) (lf 62125695672361)) (node (lf 35738356244535) (lf 141303956185273) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 1122437) (lf 13356277955) (lf 3482023) (lf 1122437)) (node (lf 6715326495144419672198) (lf 14966972619) (lf 3473761) (lf 6715326495144419672198)) (node (lf 1368103) (lf 53332555817045) (lf 11275026472) (lf 1368103)) (node (lf 104465954168982) (lf 136904835899561) (lf 15033172058) (lf 104465954168982))) (node (node (lf 9887797121271134814212) (lf 117111747322053) (lf 3490073) (lf 9887797121271134814212)) (node (lf 1286173) (lf 1531272257522401300) (lf 3375485) (lf 1286173)) (node (lf 11611234467) (lf 69825498701911) (lf 131953475846196) (lf 11611234467)) (node (lf 136901614297269) (lf 15906676909) (lf 1015910) (lf 136901614297269))) (node (node (lf 927837191354318982) (lf 128106595147973) (lf 3506485) (lf 927837191354318982)) (node (lf 14966579351) (lf 122060220711062) (lf 835591) (lf 14966579351)) (node (lf 1433647) (lf 8302034753247350751392) (lf 109964048269376) (lf 1433647)) (node (lf 35738222026805) (lf 9445818464107210014896) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 99516339626131) (lf 13758980293) (lf 3539273) (lf 99516339626131)) (node (lf 11476983971) (lf 136904298930391) (lf 109961363914776) (lf 11476983971)) (node (lf 8855234388183685070992) (lf 129757741613220) (lf 13422805064) (lf 8855234388183685070992)) (node (lf 69823216705567) (lf 140754200363192) (lf 69823216705567) (lf 69823216705567))))) (node (node (node (node (lf 9518817198302440767492) (lf 11806208975238779568176) (lf 208915598770236) (lf 9518817198302440767492)) (node (lf 117110136316053) (lf 14832738501) (lf 3375445) (lf 117110136316053)) (node (lf 55528894308389) (lf 136903762026697) (lf 125354526933016) (lf 55528894308389)) (node (lf 1387141674337476628) (lf 57731273498697) (lf 14227914836) (lf 1387141674337476628))) (node (node (lf 1122439) (lf 55530236715075) (lf 3244301) (lf 1122439)) (node (lf 84628054252200188107210760) (lf 53331750395977) (lf 3457381) (lf 84628054252200188107210760)) (node (lf 819750800901554310) (lf 68725718556749) (lf 11275321384) (lf 819750800901554310)) (node (lf 31339772813337) (lf 1941707) (lf 1032282) (lf 31339772813337))) (node (node (lf 253969) (lf 8412634141899923931268) (lf 3408169) (lf 253969)) (node (lf 12684894365) (lf 120960776315076) (lf 3506557) (lf 12684894365)) (node (lf 3288703013) (lf 123710025162959) (lf 117659958689846) (lf 3288703013)) (node (lf 106115288703129) (lf 62129856897103) (lf 1032316) (lf 106115288703129))) (node (node (lf 1319057) (lf 8560262142083443753096) (lf 3375425) (lf 1319057)) (node (lf 53328528777241) (lf 53332287348809) (lf 12080021521) (lf 53328528777241)) (node (lf 12819243183) (lf 1603340847951945796) (lf 12885737536) (lf 12819243183)) (node (lf 68723839311917) (lf 1040471) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1335443) (lf 141300197744801) (lf 141303956250817) (lf 1335443)) (node (lf 7822230220957683957892) (lf 5436465227) (lf 3490133) (lf 7822230220957683957892)) (node (lf 125905692565667) (lf 136904298930329) (lf 10201579544) (lf 125905692565667)) (node (lf 103916265447573) (lf 57731273269289) (lf 14362034262) (lf 103916265447573))) (node (node (lf 40134926082057) (lf 55531042054213) (lf 3211535) (lf 40134926082057)) (node (lf 7969822190145161560200) (lf 8265082710607389065360) (lf 3408241) (lf 7969822190145161560200)) (node (lf 89464347826477860678565896) (lf 123160135106716) (lf 109963242962996) (lf 89464347826477860678565896)) (node (lf 35737953542185) (lf 68727060930637) (lf 15033417824) (lf 35737953542185))) (node (node (lf 9961593105864873607174) (lf 118211393167559) (lf 3162411) (lf 9961593105864873607174)) (node (lf 14832607389) (lf 1761367) (lf 10200743941) (lf 14832607389)) (node (lf 11879686309) (lf 12986944728738600517712) (lf 12214845494) (lf 11879686309)) (node (lf 136902151184553) (lf 131957436039342) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1812111379) (lf 113263389532354) (lf 3522881) (lf 1812111379)) (node (lf 123705863938201) (lf 53332287332377) (lf 1187942) (lf 123705863938201)) (node (lf 16040452263) (lf 130307766132933) (lf 116561655005256) (lf 16040452263)) (node (lf 105565801316508) (lf 712759) (lf 105565801316508) (lf 105565801316508)))) (node (node (node (lf 172037) (lf 9445602264933327044768) (lf 3219847) (lf 172037)) (node (lf 118209782161559) (lf 14027448519) (lf 3318163) (lf 118209782161559)) (node (lf 125906229469349) (lf 1558297154291458074) (lf 109962437656616) (lf 125906229469349)) (node (lf 1499191) (lf 62129453998121) (lf 131955757547606) (lf 1499191))) (node (node (lf 237585) (lf 125907571876035) (lf 3277079) (lf 237585)) (node (lf 50031738707987) (lf 1744981) (lf 3252619) (lf 50031738707987)) (node (lf 8560118009301034123400) (lf 53332690034767) (lf 123157382692916) (lf 8560118009301034123400)) (node (lf 106115288719541) (lf 13429734148748914294828) (lf 15301853284) (lf 106115288719541))) (node (node (lf 1433759) (lf 99135754527523827993837576) (lf 3391797) (lf 1433759)) (node (lf 12819112095) (lf 122060287959190) (lf 1032197) (lf 12819112095)) (node (lf 15906218149) (lf 141302345490653) (lf 835642) (lf 15906218149)) (node (lf 1414164371881811994) (lf 13577312605488510992432) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 46732801155093) (lf 5436448837) (lf 3408201) (lf 46732801155093)) (node (lf 2885984291) (lf 119311441764553) (lf 98966247473176) (lf 2885984291)) (node (lf 62126769446953) (lf 129757943210180) (lf 13422608456) (lf 62126769446953)) (node (lf 35738356244511) (lf 141303956054201) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 1220741) (lf 13624713411) (lf 3547567) (lf 1220741)) (node (lf 7895918115861830975622) (lf 14966972615) (lf 3490145) (lf 7895918115861830975622)) (node (lf 100616656707747) (lf 68725987057755) (lf 123156577386536) (lf 100616656707747)) (node (lf 101167352037526) (lf 136905372803273) (lf 15301640282) (lf 101167352037526))) (node (node (lf 1417373) (lf 125907840344261) (lf 3522841) (lf 1417373)) (node (lf 4093878299) (lf 1531274456545656852) (lf 3391869) (lf 4093878299)) (node (lf 11745452195) (lf 69825498701855) (lf 12080627764) (lf 11745452195)) (node (lf 136902151184567) (lf 132507057823949) (lf 1032294) (lf 136902151184567))) (node (node (lf 270353) (lf 128106595147913) (lf 3522869) (lf 270353)) (node (lf 14966841503) (lf 1777753) (lf 1106022) (lf 14966841503)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 116561118134336) (lf 7449485359)) (node (lf 68723839311931) (lf 9445818463007429755056) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 117108525670547) (lf 15906480331) (lf 3162443) (lf 117108525670547)) (node (lf 93469629776035) (lf 123709622509721) (lf 116558433779736) (lf 93469629776035)) (node (lf 8855301943827497320592) (lf 1062977070777794724) (lf 117661971955796) (lf 8855301943827497320592)) (node (lf 106115691372719) (lf 140754200232120) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1204359) (lf 11806208975238779568160) (lf 208915598639164) (lf 1204359)) (node (lf 117110136348821) (lf 15906480325) (lf 3391829) (lf 117110136348821)) (node (lf 88255274378863047984037892) (lf 119311307448473) (lf 10201382936) (lf 88255274378863047984037892)) (node (lf 1387139475112755220) (lf 57731273498665) (lf 131955623329876) (lf 1387139475112755220))) (node (node (lf 1237127) (lf 55531042021443) (lf 3293453) (lf 1237127)) (node (lf 84628054252200188107194376) (lf 62128917192777) (lf 3539301) (lf 84628054252200188107194376)) (node (lf 1384489) (lf 123709890928845) (lf 100067638165556) (lf 1384489)) (node (lf 35737953558569) (lf 130857723052202) (lf 15033221216) (lf 35737953558569))) (node (node (lf 385041) (lf 1630279) (lf 3424553) (lf 385041)) (node (lf 14832378013) (lf 120960776315028) (lf 3539325) (lf 14832378013)) (node (lf 7315365933) (lf 123710025162911) (lf 123157516910646) (lf 7315365933)) (node (lf 136902151184565) (lf 62129856897071) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1450129) (lf 1663051) (lf 3408193) (lf 1450129)) (node (lf 53330676293657) (lf 53332287348761) (lf 13422362641) (lf 53330676293657)) (node (lf 16040468655) (lf 1603340847951945764) (lf 131954281152576) (lf 16040468655)) (node (lf 106115557138605) (lf 1040439) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1597587) (lf 141300197728433) (lf 141303956119745) (lf 1597587)) (node (lf 1237015) (lf 7449747535) (lf 3359067) (lf 1237015)) (node (lf 125906229436579) (lf 136903761928345) (lf 98967321215016) (lf 125906229436579)) (node (lf 103366442524836) (lf 62129454227529) (lf 123159664394326) (lf 103366442524836))) (node (node (lf 6198790635083801870468) (lf 55531042086981) (lf 3260687) (lf 6198790635083801870468)) (node (lf 32437673631771) (lf 8855378520966094717072) (lf 3441009) (lf 32437673631771)) (node (lf 128104447402121) (lf 123160135041180) (lf 116560312827956) (lf 128104447402121)) (node (lf 35737953542169) (lf 68727060930605) (lf 15301656676) (lf 35737953542169))) (node (node (lf 1302663) (lf 118211393151171) (lf 3309867) (lf 1302663)) (node (lf 4228128799) (lf 119311441649815) (lf 13422362629) (lf 4228128799)) (node (lf 12685025453) (lf 12986944728738600517664) (lf 12885426234) (lf 12685025453)) (node (lf 136902151184537) (lf 1974385) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 10134659219) (lf 1679437) (lf 3547567) (lf 10134659219)) (node (lf 7084274890716363292816) (lf 48933972287513) (lf 1032209) (lf 7084274890716363292816)) (node (lf 62126769446959) (lf 130307766132901) (lf 117661166649416) (lf 62126769446959)) (node (lf 105565801250972) (lf 2039929) (lf 105565801250972) (lf 105565801250972)))) (node (node (node (lf 303109) (lf 9445602263833815416992) (lf 3416479) (lf 303109)) (node (lf 118209782145171) (lf 16040730831) (lf 3408225) (lf 118209782145171)) (node (lf 125906229502117) (lf 12765570287955624935450) (lf 116559507521576) (lf 125906229502117)) (node (lf 101717107859607) (lf 136905372803301) (lf 14362312790) (lf 101717107859607))) (node (node (lf 368657) (lf 117111747289283) (lf 3408153) (lf 368657)) (node (lf 10404224882845128286226) (lf 1531274456747122756) (lf 3449251) (lf 10404224882845128286226)) (node (lf 8560118009301034107016) (lf 69825498701915) (lf 125356405981236) (lf 8560118009301034107016)) (node (lf 101717107974313) (lf 16175177957) (lf 16107044966) (lf 101717107974313))) (node (node (lf 1695903) (lf 99135754527527676485877768) (lf 3424565) (lf 1695903)) (node (lf 14966595743) (lf 118761685827734) (lf 1089662) (lf 14966595743)) (node (lf 15906349229) (lf 141302345490649) (lf 16107044922) (lf 15906349229)) (node (lf 11584834534455803985946) (lf 13577312605488242360368) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 83418980732527781374738436) (lf 6241755205) (lf 3424585) (lf 83418980732527781374738436)) (node (lf 11208532131) (lf 136903762043093) (lf 100065759117336) (lf 11208532131)) (node (lf 91880723694654925561987088) (lf 129757943210148) (lf 131954818023496) (lf 91880723694654925561987088)) (node (lf 69823350956091) (lf 136904835801273) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1351813) (lf 13624729795) (lf 3383707) (lf 1351813)) (node (lf 1253401) (lf 16040845519) (lf 3514795) (lf 1253401)) (node (lf 100617059377319) (lf 68725718605909) (lf 125355600674856) (lf 100617059377319)) (node (lf 855785096552431766) (lf 136905372803241) (lf 835674) (lf 855785096552431766))) (node (node (lf 1679517) (lf 125908377215173) (lf 3162395) (lf 1679517)) (node (lf 6241361947) (lf 12544200349672429617172) (lf 3416479) (lf 6241361947)) (node (lf 95669055742114) (lf 69825364451415) (lf 12214288438) (lf 95669055742114)) (node (lf 101717107875993) (lf 132507057823917) (lf 16107143280) (lf 101717107875993))) (node (node (lf 401425) (lf 128106595131529) (lf 3359035) (lf 401425)) (node (lf 1318945) (lf 53332287348821) (lf 1032199) (lf 1318945)) (node (lf 4228243495) (lf 9445746397716005126304) (lf 117660629778496) (lf 4228243495)) (node (lf 68723570860085) (lf 1040505) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 117110136283283) (lf 14027432133) (lf 3342667) (lf 117110136283283)) (node (lf 1351717) (lf 136903762043081) (lf 117657945423896) (lf 1351717)) (node (lf 8855301943827497287824) (lf 61029808136231) (lf 14227816532) (lf 8855301943827497287824)) (node (lf 106115691372703) (lf 136904768684216) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 1335431) (lf 11806208974138999439392) (lf 1720444884026638398) (lf 1335431)) (node (lf 6641530511650192507012) (lf 15906611405) (lf 3424597) (lf 6641530511650192507012)) (node (lf 99517145063587) (lf 136903762026649) (lf 131951596797976) (lf 99517145063587)) (node (lf 1387141674136010772) (lf 62129454243913) (lf 14228095060) (lf 1387141674136010772))) (node (node (lf 1368199) (lf 46734412161093) (lf 3326221) (lf 1368199)) (node (lf 7969822186296669536392) (lf 101553310987325458780586000) (lf 3309933) (lf 7969822186296669536392)) (node (lf 89464347826477860678582308) (lf 123709890928797) (lf 12080070708) (lf 89464347826477860678582308)) (node (lf 35737953558553) (lf 1941613) (lf 131956428636256) (lf 35737953558553))) (node (node (lf 647185) (lf 47834058006599) (lf 3457321) (lf 647185)) (node (lf 12684861589) (lf 118761551593620) (lf 3359103) (lf 12684861589)) (node (lf 11879686315) (lf 123160269275294) (lf 12214648886) (lf 11879686315)) (node (lf 136901614280873) (lf 69826572574799) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1712273) (lf 1486230763086635074) (lf 3440961) (lf 1712273)) (node (lf 87046200935750735069642768) (lf 48934106505241) (lf 14227767313) (lf 87046200935750735069642768)) (node (lf 11745452199) (lf 1603338648727093284) (lf 12885917760) (lf 11745452199)) (node (lf 106115557138589) (lf 843863) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1597603) (lf 7121298999747529801888) (lf 141303352131776) (lf 1597603)) (node (lf 84023517546408279781031942) (lf 5302214727) (lf 3391835) (lf 84023517546408279781031942)) (node (lf 99517413531813) (lf 52233044189211) (lf 100066832859176) (lf 99517413531813)) (node (lf 103366442524820) (lf 62129454227497) (lf 125358687682646) (lf 103366442524820))) (node (node (lf 7379382255801213173892) (lf 97926681079912863791333380) (lf 3227925) (lf 7379382255801213173892)) (node (lf 50029859676187) (lf 8855446076609906966672) (lf 3457393) (lf 50029859676187)) (node (lf 6789194545579406164104) (lf 1826911) (lf 117659824472116) (lf 6789194545579406164104)) (node (lf 31339638497305) (lf 68726792429645) (lf 131956697071716) (lf 31339638497305))) (node (node (lf 1433735) (lf 927851487757353094) (lf 3178801) (lf 1433735)) (node (lf 6375596055) (lf 122609976533143) (lf 835589) (lf 6375596055)) (node (lf 15906250925) (lf 12986944728738600452128) (lf 737338) (lf 15906250925)) (node (lf 136901614182553) (lf 62129856946257) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1220629) (lf 5436448843) (lf 3178821) (lf 1220629)) (node (lf 8264866511433774596240) (lf 53332287234073) (lf 1187966) (lf 8264866511433774596240)) (node (lf 35737416605737) (lf 128108474179749) (lf 13422510152) (lf 35737416605737)) (node (lf 1564735) (lf 141303956185305) (lf 1564735) (lf 1564735)))) (node (node (node (lf 565253) (lf 5033730115) (lf 3449251) (lf 565253)) (node (lf 118209782210711) (lf 13893198023) (lf 3440993) (lf 118209782210711)) (node (lf 8412526040113556504708) (lf 1810525) (lf 117659019165736) (lf 8412526040113556504708)) (node (lf 104465954168998) (lf 136904835899593) (lf 14362329174) (lf 104465954168998))) (node (node (lf 630801) (lf 125908377182403) (lf 3424537) (lf 630801)) (node (lf 10404368998033204142098) (lf 1531274456747122708) (lf 3187075) (lf 10404368998033204142098)) (node (lf 1342097980676988962) (lf 53332690034719) (lf 12080431156) (lf 1342097980676988962)) (node (lf 101717107974297) (lf 15906676941) (lf 16643981414) (lf 101717107974297))) (node (node (lf 1695919) (lf 99135754527527676485861384) (lf 3473717) (lf 1695919)) (node (lf 12819095703) (lf 999917878962077846) (lf 13422362631) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 141302345474257) (lf 1032250) (lf 8707709976289488486564)) (node (lf 1548349) (lf 13577312604388730732592) (lf 1548349) (lf 1548349))) (node (node (lf 117108257235091) (lf 7315628109) (lf 3457353) (lf 117108257235091)) (node (lf 11476967587) (lf 119311441764505) (lf 105563317338136) (lf 11476967587)) (node (lf 132504104607913) (lf 127558718357668) (lf 13422788680) (lf 132504104607913)) (node (lf 69823216705583) (lf 140754200363224) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 1613957) (lf 111063963566275) (lf 3178765) (lf 1613957)) (node (lf 84628054252200188107210772) (lf 1712209) (lf 3391845) (lf 84628054252200188107210772)) (node (lf 100617059360931) (lf 68725987057749) (lf 11275124776) (lf 100617059360931)) (node (lf 1515577) (lf 136904835670185) (lf 16107044954) (lf 1515577))) (node (node (lf 1679533) (lf 125908377247941) (lf 3277089) (lf 1679533)) (node (lf 4093911069) (lf 121510599237829) (lf 3441021) (lf 4093911069)) (node (lf 3020251173) (lf 69825364451407) (lf 105565330604086) (lf 3020251173)) (node (lf 136901614297257) (lf 1080994217999302828) (lf 16107159664) (lf 136901614297257))) (node (node (lf 663569) (lf 7969930299079227113608) (lf 3391803) (lf 663569)) (node (lf 53328528793625) (lf 48934106603593) (lf 1106046) (lf 53328528793625)) (node (lf 11879702699) (lf 9445746396616225063072) (lf 12885639232) (lf 11879702699)) (node (lf 68723570860077) (lf 991335) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 99516339658901) (lf 14832771277) (lf 3178833) (lf 99516339658901)) (node (lf 55528088969251) (lf 136903762043033) (lf 10201284632) (lf 55528088969251)) (node (lf 1482805) (lf 1908841) (lf 123159530176596) (lf 1482805)) (node (lf 105565935485086) (lf 1153058409375531192) (lf 105565935485086) (lf 105565935485086))))))
set_option maxRecDepth 524288 in
private def p1864535 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19b2238c4b70b350bce0d8867a84f308c423881048437086c13c824283bf0bcc161405b83be016a0afc30d02bd007e1ba8379072e007a342c60109751a0e16d83fc894f0dfc1fe43b3894e0eca340c2a507820f4231ec09305fe18f233fc1f508f7076423d467d860619d2332c3b506e50a8615282a0887f07d41d8c1d90cc90a861c9825683bf012c21f414183be100c0a081d0848f0a84123825480cb0ec4032467b83ea08160ed80e50409114618f84508cf30e141b3413f81e604fc09b4677872a117233ac23d058519ce11b82c280e301c405240f981f204f2338c2ff01650da611583688cdf0f042b1466d872e0fda335c1cd0cd5095e01582568cd70bfc1fd418580e6061430546698722173a331c6190a0d183615282ef0695182e1758628884313a426c84208b170bdc2a0c09305a514be07e83748a1f05cc10144ef812606620a3c173028d137e2ac81bb0a81136e30682b485bf136c2bf82df0ae1136e16e82e30ad511ee0b981ab040507e61cb857283ef07e40fb8420816707041fd40038166000a117c22f08df11ec23744c987c614ba25ec5b307c6163a25bc1d908590cf625b83390b320cf42c64339866a0ce42c544b78b56165c19885a2896716ac18d85a2895300a401282d4891f0f94246c3e10a8d11b62dd829d87d2152a030c29d068e014c1e5401980c20062230c4610a1e069c27844618362069427a445f858e0324161444b812a066221dc601080510be08185d0885b06ac0818180884f07c40d2820288470c0c0afc39707f9051e07281b1040d0196080836480231354008405989a2108a00ec01d028d008e0af806480330064011402d803200b2017c019005d00260048058800f001c02c4005800a0162008c4df0021108e26d8010809f013c008404d809a0042014c029002101460288010804b0094008403988c200e2025c4a900950ac6259842e855f12dc22542ad897a123a155c4bd08bd0a9e264848c82eb11b421d404b885a012a01cc42700710416211803881cf0e1c277405b80b6039a03ac01300e9017602e8174811f005408240218042023a117c017045d08c600b823080bf017c153424f872e18e20a3c1490cc501960328146848300a4305406780ce0ac2018c029049d008e011803082fb019c155417b80ce0aba043c0670559006e00d80868117006c045417980ca05e2076c06502f9018e03180ec805b008c016402f804600ba077c06301dd026601280988137009404d401f803e0902091c06502f503c603180f0804f009c0914121804e0482121c01f0485045e00e81168ccf0e641fe4147828e05ea332c0e5035a08121ecc3d9052a0f6a25ac1cb0cbd115625a8454885310a4025449381ba0d42212c03909261092228c31b0af910460ba803908221142238c4b308e1198e07b81168cc30c6c200465f87320fe232ec3e10b05196e1d486528cb30e7c1ff465787c2162232ac269043d194e1e98403077b17ac25543bb877a0eea2a1c54307ca0fac2cb45438a860f8c2a546518b760c861f1859081b7035c06d85cc817f12fc24b8321080a02fc1a640898322063406380888b97172c00f837688d70e7423545fd804e17f2319c2e90c65193e17e85f486f70e541bd464d85ea0b12214c4b70851128e15a84a306cd192e0b983d6890f12d4243441587a2105425544a1896a128221bc4b5086d192620585f68c8f12fc25a86468c4f0e541fe4475896a11d2277c3a90c4d12c617184ee895f07bc0cb448b896212ba22cc2b7091611640c1449d83b2060a23dc4b708f6099a24dc49d0935191e22a81828c8b0ea41b144bb83ba101220ac41509761002321c4c508b60602320c34d080a18fe2f584948c7b0704054461b8126186a31dc10306c918e617e83fc8c6f0bac31b461985d213be152834a89d713bc1f084ea890b1864242412982e604a231bc0e5069918d60b983d28c6708ac15a446b838e0fe220dc41b08d5105e20b84a08c6306e40c6462f854a0f42316c2a507ad1086210804a8c570c6415a441f883e00e2314c073056d189e11583628c4b0784202462380e6060a310c1f5080d07ae25b847a83d307ac01d81e88c3f15e41c885b28c3b165c17a85888c370bdc16a4619882a185e24a834c88ef12c423b461585fe0ff2309c4bf080118460b9812a8c1f0ed41ba41d383ba074a306c485097a1252305c219049d18260dc83fc87770eec0204445896a11120ffc0db02d207fa303c601080918162f185ce8c0708f41b94601882e11522ffc417090d17f60b480588bf706e41fd45f988a611922fbc1c507f5114e25e8452893f12f424f4439893a10e22fac39b07ed10f625b843c8be70e7c2ef45f187520e041b245ef847e01022f6c1b90331111e0ed84048833106422345eb897a12ea2f4c2f507f9179e17a83fa8bcb0bd41fb445b8836116a099c1cb02ee04ca2f1c2b90947128c2588488830b06142458459893a11622f0c4bd0909177e0e383fc898f132426345dd8636101222ec1bb07f1107620e845c8bb7005400981848bb306ec1fd45d786060fda2eac1c508160fe22e9c40907ed17460ee81808b9f08ac1b345cd85ea0b4a2e5c37706ea0a14120453380e614ca215c4190945108621584138072104620984208007000c01c8411096e107a2e4c3a90b8f078420145c58856012a20bc417097d) (ReplayFast.packedGroup 6 0x105e18580b2875f08ac0c7818d00de03f43024099801a02620b6c16d078a196a182c1130e65092e08781b48493154420084050e020ea40ed8564829b05440a6812e819b02c412480cd0e2d030e06080c3031d092618286cc83c70ebc39f84170dbd027e046809e80b306cc12582490d92112c02c416f82de078a39fc22d075e0d8a1efc03f07bd0f4e0ed83d283a30db41db8154838707740e8407f838601fa397c57f054a15aa350c6a1097d16de2ec83e10aa6077429b459587ce165a2bdc5fb0e5915362d6851f0ac612dc29b42df85be15b42db857a89a315341f384d10b05153639a859489a313442dc4527880a1cbc29386250a991cde39787370a4d1cf627786d48e770a6c01847398aa607d42b1466f8cde15920dac1b50319051e27d8515028e156a39bc1e10a991cd62c6831f0af515262b281f10a910096036802489a30c7c2d243bb8752100a0ccc10f0319065e16a806d077501660cc8197004a047c268400580b20012399c1b503211cc60db81908e5f07740ed85288aa31544223856080b30f8402c45d98b860f842dc42f185e200a2169c40b0bb100a616982d109a2025412680288b6f0ba42c643dd87ba16dc1f085c083db00f401f81ec8e5b123c236454787ca151a045c0a70152030404543b18b4a154c2b1853707621412395c3670b2d1ca638f81b303190b8617086a68e2f070c352465187ba17022b3c1c703190d9e1f385ba85cb0f8432842e187ce194216ec36705ba13ec172857e85bb0b74170850086cf16342bd82eb09f9037e2dc831d0b39033e06f834d019e028a003c34506860016003800485ef09f4141835e80ff010438f807e819b0a0c38f40b181060bda001c0b10005016e066805a86ab10ac1b3401b858e117c00d419d86aa0d4c16141798cea0b140bc801a812302440ce40e180e6153434c856680130d7c1a18086800b0014004801080e3038403846c983fa17f40d981fb09a2066a329c6c909890f4e0b98652840b076c102871708c90ef61de83d28dbb06d436e4727808208fc1614179807a030404383588297052c0bc4725863a111a391c10d03210f7e08a815506f10f761ef83dd0b751c860b0817880ff01fc0c7471f83ce0794020471d840617e40c0464f8816193a38dc2f505a11c660df83fc8e2f17ac2ee413b8276001a353c59107c2165a275c4eb0d4d055627581548d8f13ac36345ef89d617ba254c4eb0951001e2758006800b13ac002400989d600220a4c4eb029100b6275802c805f13ac017404189d6010238ac3e90b750bde17b82c68e27030c35247118812193a387c151019607b2386c2d30d2701b404c467589d60c941938040852f13ac11e867506e60ddc22f828702a60102135c1cb08161a4a10ec297043a09aa385c0c100c51c26382853a8e0f0f94292470587c214da26dc22b05d2136c30c470385f20b42380c5550752154229ac3a90a6a18942b044d189d6001426846e588a215fc18e8598890b0bac24246dd823a065a195c09705a50ca6194803d065510861c686e4848f133c210416785c6091a032c38500c903e60b380f8827b0a5c36e40f781ee04f202cc4eb000e001400480588bfb13ac2fe46ff8382057a37ec31f03091bee04a81688113002c08680888df307840d081808def0cd418d834a8deb024c0db819a8de7002c00d46d581121b5400581688c27121c309443b83ba10ea378c0730346060a377c3990ddd190e0f086428807077420146ef860e1bb60e783fc884f1af421346eb88a60602374c5e105691b9e00580f501111b96115831f0d9d1b8e03781d7031d1b86006801a8dbf0c7c2004459835a116236ec21d00611b6e0e083fc825703f4222812a831301cc0c446d98726184601581b10c2117fe2ff86b88daf076c20141e383c6080a36ac19100da0222369c0df06991b3e1d486cf06c51b4618e84008c5f0e1c31746cf8856130420046cd81060b12365c39d037e0fe2364c41b040505a60cd8169033105560c8818d018e0552363c191031a0dd41bb80c7050a05560aa80408d4f071c0e4802c89c30bd416144cb8996138421246978a6e0fa429244d189a21a5a2f7c4d10d4d12a626885ee809f1344027404d89a20132012c4d100490146268805087771344254402989a200a20a4c4d107750226268808880831344020413d829204f2362c39b0d870c241fb44b180e612c2349c39d07fd1a1620686928bc71a142e844b18456178c258412782de0404093416982d204820b5c16b02411b060b981e10ca51afe0b9820308061af62f584648d770c7420246b9863a0ada1eac2a507a91ade18f84ba8d6b11942f5862488b30784039831f05d61162334c40b07360ffa258c1030cd10c8e191840086630cc425846b385f21ac620685f689ab073c1fd44d189aa0f8426846af83c205cc1e086528c530d741f78358887710ec0c1442782e6109a242c0e5090a18a2356c22b09451aae1cf83fc8d530bc416246a787720edc02046a58106063a305c3190c151a8e17086288d43040c34fc4a106c91a7608c84ae8d3706e40cb469983ba0c7422c4677881619da2f7c2c5058e032c2f74697800e0024012469585aa0a6c120469386021762348c06d00351a3e20685d88d1b10941d9468b89720a9c1884623835a188a344c64d058e0c9412cc2590d0f0864121466d8612)) (q (ReplayFast.packedGroup 6 0x15de00785ca852b01e4026406786520a240338057052a03de07b83a4837b15dc24b4091837a024236fc3010ba519ce1ce81bf07fa0bd417046618b8616ac2d185b10cc218fe31f833080230a5c2bc855705660fdc277852300220e9c1da85ef0772170c2df845f03ba100c1c98221097e115423a8077058a19d42d5840f054a19cc28582ef04ad01de03780810e2e060a008c5c306ea03f427785230aae0acc36f850b0ce615a40d585e3062e0b14040807700211b7e2ab81dd06ea03f4277852307ee0a5c2bc81af0302178c22b84190b621b26204840d0b7e1b642b444ef87aa1cb214bc303052d07fe1fe83fb0736103a0a7c1c109de1bd40ff814e8d171a2c20046838612103a0c4c1e1031119ce2c48307039a0ff2008c2c30ce608fc2f78775002115f624b8495090e17ac15c86e30d75136e19a83f587c216721d1c3e10b6a15cc26d85ac85af0f842b942cd8b5615a42df8269854a0b5a03dc3010e4e0b14339807b0099084e2d484be822716242bf857d0e5e1bda04dc37303721b1c08980d702d2182404d804d059a0e8c10f41218bfe1b4206bc1b902d2014c06b812081df0bfc1fa82f501120fbc0da86d50dbe05a4026811506de0b3410f80c304d21a6c39082128187030c077426984d21b220c5c06f03161a0c15b47278cea1c9a3bdc37506e6045411f80408ae3021419382c480a30f8c27e404f8ae20cd42bc404d809a014402780048edf10042e14769836e13ba031c0c300c515761f1855c8cfb0a9418d841486af0e5c211823d0bae13ac13183570cf91d6617c85428e8f14fc39dc3e90ac51a5631186f10a7d11c62af84710a310a1614282c28ca306e40c743198752198216bc0e505de0d420a7c75905fe034c37a8093025a1dec16b4123829e048a0c2c319030904ce1ce81328c8b0c0c2d0460f872a183a26ac64507f5073e0e784d50c8b0ff41ce840e803b0074011812e8c5719142c440d3839218f427780d30edd15862d585b105de0df21eac1bf0ccd0e1e20683090ac10df60b98387054a00ac0728351092e12642228475091604a412a837d07a917f6183871301621b34141832c8b9f00ec19645b18966170a2bbc47504ad0ae635c82b90aee08ac2d8454588121d1a29ec39d0bbd0906036824100aa1a4a06dc1c10b1613bc049861b0536036c2fe443f85ea10fc03782c5062e149c2a284c4893b0f9429f443f887e119c1f284550a4a14fc24e853c8a8b106c21fc3e5087d006e00d8692887f151429284f50a7e10fc29e40d9862e1382036c2f50d2a173200dc05501b2090438d400d858e006c036800d0b9a1cec16a40e78ca2121c2c482510cb6039c2e7862b0b55191618f85c28b9f173c128865b0b6612842df87690c8a170a315c62b0b45039e250877f01ce170a3bfc58905d216ac2e7c2510cb616cc2e785ba81cf16242d985bf01ce16ea2e7c589090e12841c185cf0206148c3a6850b00e60bb415c420b8c7a082c27747758eea010234fc115008117d6081838f07521a7a2d4c4550c4616222d0c40b0be9161e37285a10b520c642c3477d8eb615c417685008ef7096c00c40cb8ef211b404281b90c1206440c7836f01960b223bcc2b306ce1872389c08503920c1c38980aa89271254249863c8ecf071c29d8589037e152c0e7850b00e6072c2b485a30b86078418e87668d6b07840b986b50405196e2c4865b0b650c8e1d583228eef01cc323442783b6109a397c72f0b0916362c685a484eb09d4139834a8eeb042c1ba4773835613c2078c4a10be1031607880c1018a0b123b8c38f0d9d154e18185f287cf158c1f3855c8a9b15342a945d7872e175a3b7c0c301e1051e2bf81470b091db6205845c8ed316fc2d9838d0af10fae2c483eb0b2d143e2b4850f0a4512c62c485790a76148c28584b10b650a061ec82808e9b10241ce874c82a7054c08b43818702165a302c6050aa509ee3b4837304f601023b5c3e10a091da61bb815306e51236246854a8ecf06843234765839e199a3b1c1cb08160e741fc476185fa1aaa3afc093038217f4277475d873a1d523adc75b0ad60bac27c475b85d20bbc27d4759839218523abc39f0eab073c30a47538732071c0984751837e1aaa3a7c3e10b491d161f085628a4314842da851f072615ca399c1bf0cbd1bee37d85688bfb17f40cd46478c8e10121d7c383075d057e0e6815e8acf044c2b346578cae160a38ac3990e9d0f561c383d485bf0b7c37f82dc8df71ccc2e146ed874e14ba35ec5790dfe152a332c3950cc919ee1868659873e1bb2098c1130d8e04d40988161004d15860e586588a07158431185028cd30734186866887d71a8c285438187d6152a140c1ad09e905ee140817a836b002c37d41b3836606d20b6c38102d912c617684b087b70f9438a43d984021d120bec3db07b205f2106c4470d7a19ea0dac113036a083409a45218ea20e2c1c385208ea315d41c485128d8f0434363474d86161d323a7c113038e1b1a36dc30b0db51d360e783fe8e8b1d140d384f28b1b0f9c2c645cb821a172a3a5c1c902bd1d260dc83f88e8f0be41fb40d181a2018a3a2c1a1034613da3a1c1b90e591d062d283e10b551cfe2b4853b0e6711642854717835e142a380c5bd0782170a36fc05303fa0486090869a8cb708ac2bc460587c2155a2a8c3090d61112e07e806f0321) (q (ReplayFast.packedGroup 6 0xff40df870907b201542ec8745021e14742d7817300621812087c717020f0f842fa851e80ab170c2b485b306d616fa00ec02f07e20e8408e812f003a05941d240318e8a07640fa81ad030617e4101402781b60be4018870305aa0d1402a80270d2607f202ac2f90bca01541fd40998dc21bcc0cb405381b60be427086a90e160d7c17b808680630be41fd85e500a600c402ac1bf0741014e17c86888063036c12082f90046036c006402385f2008c2f283fb038e0e82013c2f90e060b541a286930132090c163402385f215c406d802f00461c0c16a8343068a0d4c0ce80050d521a4c0dc86090742047436e8163025e043c0838041046a0252011c2f900461824396402385f2036c01783f104b2067416382c30cea008c19083a10332053408e811b05e1008e192821d05f219d41f886b1005e1c3402a8053074200c4087800f004e04bc1e5812300460e9212cc0db04b20864192827d01a20d0c01840d185f215c435885cd01a218a21b8c5c30b66196c2d1831d0d9d036e17c83db091a0c8406d83430ebd0dae2fa852286bb024c396433b882e1cb2195c2f90d1d036624f85eb06c6100411080d886430d1419541b7836e1a9217dc2f5038206e400642df85ea0ff430481c100190a5e17a8648851b03f436a40ef85ea1c6407741fd864a19320fdc1fb03fa0012140c09700b108460f086ba840f0dd43bd8115021a01ea0cac24f05c1062620486c481170bfc0454157872e180a076c13902ae03ec0b080ec82f70e542e94179812a01b209dc17b0c05048611e866481df0bd43ae853d0ec60e741408545087d03ae18383fc81d30cec3694087810e0a4c1a182d081b70bec2a040c18d6603ba03ec5210181013603e804c812b025402640c18a3e14142b985b50c22158a05cc1b106f902ce27d84ff0d761422055c519063a145204ec5ff0d75002619386a90182002203cc07905c1026e2d1854b0b1215a418e81a10c8501e602d800b073201e41da83a70eaa026c2c385d90e5a0f5416d82fd080212fc26084c3090e122c24d811300fe027435c85330c161c2204ec09d0b4501fe03f850a813b167c2ce85990ade0f04317409b80160be4277405b80160e6403c85ef076a016c170875505ea00341ea806d02fa0c9c35482410d260d1438d405b87320a5a005c05b08c20ed42f7872d00b6026c03c83b905c201ec055800b06020c9c354809d01b61c6c0bc80c105260d72055c72d0bde016c04d832705c20274270834506860dc4036813b032a03ea04dc0ab076a17bc02d840f013502ae2f7872d00b606ec170809d85ea117c1b583fc8137026c170405b8bb2004403c870500221cb403c83a700b61bfc1cb865707c2167428f82110a0a1b4403981af097e0484243845505b60aec3ba82210d1e0ddc2b180fd0311016e32b83b50a420064008872d0bde0e9c02d809d07c21414075863d064102761d383b50bde1cb400880190a42016c03c80730156048404e40ab8a420b6c176868f0aea15cc28986af0ab1027628c81af0875016e2c38401097e1304243848b00b6027403984f70d7202ac2cf405b8b0e1004261849b0982122c03f877300b602ae2ce85310b3101fe27c850100fe198a02dc4bf090e070402d80b3081e03a431e80ab05be01bc35c405b85fe0b82008c72d00f217bc05c83b5074e170c2dd853b0b4600441f58589063a016c16d8401097e121c35c80730a16055617f872a80b7168c2e1831d0af214ec2dd85bf080212fc26184870936016c2d585950c32182c19785410a15016e2e18401098a106c260848b0b7e16ec291838909da13741a4868f0ad205540f086c1035605cc35a828d078a157c02d820687d714ec0088579076a17bc1d383eb06d6117c15985490b7d0fae159853b002215e41da85bf074e0fac1fe85498602198430e43eb8a7600442bc8523076a16fc0cf81c10376142c2b481b506021582008c5a3074e0e5c1f5830300210fae37f850b0b86162418e83eb0ad210040f0821287d71bfc0dd824f0c260faa298c6810add13de3ad877d0afd10ee298843b0a9d11861cb829680f70c9c03d441583e208120d4c46109ee14440d4853e87e716f42d385550a0e15942a482050b3d0ede08680fa86bb0d641f9835c82ab0e2432584150cde15a204dc2f50bca0dac22f407f8a020cd427f4079877217bc1db83b50e8607440aa83710f021c7c03f818f00f2026c39647818e860fe417042158d92142a108c0df0b05052e10a814b04211dfe31585aa836b004429d414b82c6052a045c093038200640da80d301151c4e38980408e63020c39846078c0e0602321c6430c4918061108678885b0784312860108591dce38b85be8e8f0c0c0ff417d85ea17941fe81cb081d054e0a98117007e05f2356c10305d21ab22fac5c90bea12fa38bc3e10b6906162d585890b46061428546f588ca19fa2afc0730c4a12fc24382b705da1c5a1adc4f30bb2195c07083d906b6149c25f84550e1214960f0862289e7149427b877309e5149629281af035a1442292c529036214321ecc50507c2142a1adc31d0dea037a070c55b09ee156417680e085031d1c1ec82810a4903862ad84f70a5203842af400980120d6a3bac5050b3a169430585368e4310dc05147178ae60f842bc46f587c2168a371c3e10b59172e242850487f30ff41fc82f9081d) (ReplayFast.packedGroup 6 0xbbc17a846d00120b5438d808d065e007c2b480e5001a10dc24b85b10699007e38d82f505aa025c0dd82d30bd2170c00385ab0af216fc152837f065e0bbc29183a1002212cc1a5849708ea095c110834700c20de402b829901ed002623682f50a4615e4285802b000e16ac1778245001208842dd806d07160234129847308f217ac0ba800d0ad206ec16985e90b860e84259823f06de1814394800f897614ea006c0e50362028a004c2f5058e01bc270831708da148c2bc850b0056001c2d582ef05be003400783a10012170c2b480e50362029421a85eb088e1812007c2f505f615e429185bb07160b7c270831708be091401580070b560bbc27684d309ba0e541ef85bf0b86010415280110b4609b412a837908ee11d40868499095a035c0b4860d06a202fc16783370666038c209802902b21712004c2f5052e0032003c0070b7e102400483010b76003c2fd829c801f0b84291853b000e16fc00486df072a16cc08185c30b760c04204805507f6067c007800d044219e4252845b085e1812007c0070b7e102420b846c8013003c00385bf0012102402a817b067612c2007c0070b7e102400485fb08d9002617c82e0800f001c17c872a800f001c0078009081a01542dd835b01b61652007c0650b66170c004840d0ad2001c29d81e10a4606ac01181730022003c07e80f508da06d438e83f1095d003e0118009081a01942d983cd06ea11b400381e90c0a0fc42e185690a76078429181ab00aa15e41c980ed0e4e19d4162808100ee142c22b84530056106423281290d3a11ea003c023001210342b483cd00ca16cc02a85790a460e4c08e810d06ea0de41f88723031a01bc0eb80c7001e08fc04182c10e4e142c2368139005606c41db8119023e04a42248419087211a428781ef0bda023405082e70b2e021c00380d0801f003c0f6801e8047002403285b30046047408d80cb040e1c9c1f88115007a0de411b804c8237168c0118523001210342b481730b8601542bc83930b120c7408d83f1013a142c01581b10c0a11b439286d5025612fa08dc589023a002403285b300aa15e4291860906e60dd411080fd0236142c10a82ed0dd2110a08ec065002216ca011c0650b660044011809d81b60b82011c0650b66170c004840d0ad214ec0f08523035601542bc850b00460de407e86c90dd6110a011c0230a15014e2c4807305da02742d140238b86002420685690a76148c0d580550af21814011858900e60bb434c85a28047015403285b3046e1cb40bc82e080130b8403285b3023a0f3402a872d06020fec34782fb0bf60c8411b823f02f2014c00480230ce904762e180550b120cec28582e105f2168c18e872d0d1e17ec2b4855f0a75046e06d854280cb01542bc852307260d8403280ad86e21622032c3cd00aa0d8400e872a80ab16ec08d80550812103426e84d309da148c1a482510b66170c2b485bf02e60ea41c2860503b61b5c1e9816d097e130425c83c30942122c20e85f100ca0d8c1eb80ff04e6017c23f8481055e10a4209813703e602b40ea4055861201542bd853a80ab046c361839b00aa0c24347846c823719b4184840d0b8615a400881570b12168c18e846d072e182437f853b0a1607841098624822f041c3714113861a05ec334856902261d2c29d41138b5606840f086650c1e08f407e862b0c0d009e2eb802702be103a087c1c70ccd009e2eb8423081e072c016802681d3070407540c183ae159a05fc39302e20eb431640bb84560bb415a40b586021ac2027c7010b710006000803987ea168a000c2ff07b21dcc16d82f505fa0bfc17c810b021e000403f8221054a00e42c4865b044e08ac00b832f009e125c25f8351059a101420080dd0376075c1d3837906e60fbc0a5404f8a460e4c01582f50b120a9417f82db090e111423a860b0d72095429d806f048a06e40448651032203f416c86d9012a15a410f80c103ce09ea00bc60d092e125424384750bd60ab42028401028a005a01cc2a5066a1bdc24b8495090e11d42f582ad080a100418c81450756005e0eb801706260c4405d82170072139c13c4039854a182c35c806f0ca2138c286803900560e4c23e8255051e099a000c3290aea013c2bc85130ad613e400080b5092e125424385eb0c161ae4202852b013301bc04c40b583260d3405a80e509bd02d61a680e50ab20d2c14f8221016a121c30586b90a5601bc328819103ae1c7c07e86bb09720a9c188826505120e9c05a84a1022e0e3c1b240b5892212fc18c8116800301fc26b8575009e133427285790ad613e415a84830bc2121c26382a7092a12fc05f831306220d2c074840508020c8c14583cf028a107c203843d03d607dc1338001016901fe03f84fb0e5e161428a8113072606f203fc2b50912178423b849500fe046c29182a10b7d046e19a860d0ee5045e19a83110dee183413a8217051608ba087c2f90e81042e17c82f50dc902660eb8650807b064408a84a9031d00c61e883d70286056c2084027847a0e5c181826304c20a4c09d402581fa19e2011c10b03d217bc076401d81b60be40118027003a0d4c19283270b9a1c6c3488687058d007601180db09c21aa400e8219048600f4379802500d9007606d80230d5201bc270821b004e103417c870305aa02641a18345007a00ec0028693077e090c0078117003a)))) (q (q (ReplayFast.packedGroup 6 0x11e2c4817f0b561cfc2e1400f85b6003c170854b0efe16241cc87550a1601cc0d185a3030a1ae407e848706ea12fc1d3876e801f1dfc2c482db02fe0e640df82e10c2a142c03982b7090e12fc007401387ba011c01980130bd607742d98007080600441d485bf073a1b7a023c0130bd607742d186bb0b1101161ce80438ece0ffa019c033002617ac0ee85a300221aec18085888067114c2f5803307fa067c20186ed0ba100ce0098399000d00560e586668027004c3a28033002a00de342848e806b0c040bd40338e9e07742f585dd07e900562f581dd07c2160c35d859c8027004c00a83610066197400a8201006a0d84229817f07c2153201ac01305ca0e7407740338402114c2f581dd05661adc31186bb08a617ac0ee84710b321d34059401580260f342f58625055607d40e980bd0b8e09dc0a0803308a600542ed868c802b004c2f58625040205fc0cf81ab002a00d428a84f30a3a0c1c31340358bd618942e38013035a067c1e682ab03ea074c05e827702820e7401a874d0c2a03ac268403589960eca00ac1ad0342080422985eb03ba0acc35b8015006a13d4281850108121cca01ac74d0b0d00560d5820102fe13cc28e851b061605ea009c5eb0c4a0aac0fa81d3017a171c13b81c3028200cc22981dd002a004c0358425020a107c220844d056210f401a87730b9200dc0c0819f035606b403a872507c602ac02187350a8612f427e830b07a9010e08586670b3500de079808f0c4a02f40fa871708f604fc23180490792131c05b830f0c4100d62f585c70c4a09dc15581f503a602f40a0803303ba114c0e1801500de0c5c32682e0802b060c0c381ab002a03cc3b984250b920132019c047008a010c01b8033006a091c1f084ec807b0b0415f803c809b110404740118b6210142e1400f801e155a001c003009a103c00882fd0af501361a480030016094400387450cae01543b9804d07c2176428f85ad02e60e3c1d483bd003d013632b804f078e0f0406f851f0b3a16b41c783a9003e1a2c260848b0c9609bc02f847f0d9e07ac02640558ee6002c32b800700061d141a482510bb2015406f851f0b3a13a426c85ad071e0d0419f83a9003e130424586350c960f24214847f00be08b43b8405587c2001a001c5510005007e1f083a901be1002001c00b000e007c1bf86570e82161c01185d90ee61b8c1f083a90a3e167426784e909b2100425f84b909420a9c18981e30d9e0d9411280ff0202000c302404d844a099a011c4db0e81007e0e2863900230b94003400b8012001c24781bb032900261cb800700120044279800b0bb20dd407e86050cae1c142f183e101bd00461cb872d0e921a0c30440098dfe1cb2003c02300120e5c00f801106ea03f400380270a46170c3bf804d0a76015428581af0bc6181202ac0270b860e5c1ba80fd0dfe057c04d404d8012008c02686ff08d9013600380090046007c01385890b56142c175839700220dcc119823b06ea0454020810d052a170c3bf8221056a121c25f840503ae194439640118022008a00fc00900460e5c026853b003e0c0c11e8423019613ac0a4826306f60aa434f401f800e0024011804d0a7601542b483970b561dfc39686ff03721824285824f05b6039419e801f0c2d01561cb85d4809b008c004804d0ad219dc3278380809b170c011800904a2001c0f081210efe189425f85a90a16044c35e40238a4616cc011853b020616ec02680550ad206ac2e186050ba2178c1708457062e10ac30084e080ab170c00480230a76013418185a10b7e16ec29185b30206001c2d580210b45013600385b30a46008c29d80090b8616ac2d185bb0206008402685be8043008418c404d8b1216ac315842d0ad2040c334850b035e1bf2011c0230012001c39682e103720bf40ff40238b6616ec00480070b56148c0e282e105fa193c2fb85bf0b861cb42d185b106321dc425f8221094217c407e818d0e5208242f687690e7a025c01682c300b209fc12f402181e212fa004c00905c1005e041803c8013006400482ff002e1624236861b0c7a150406a829b0ebd005e00480070566005c00481cd056619ac20580070b5615e42df82a50efe170c174801905fe168c01086b900de0d7405340218bc2124c396401781161cb2004c72d0012001c3bf85c3004216242d585790a160bbc29181bb0046088432d822b044e19dc2df804d0a7602242d18001002e0ff419781d10daa035c0b482d10186025409e824d00ce00140fd871f0d360584107404d8b86142c0d7804b80e618140ee8646805303f425140238012001c3bf85c30b1215e428585ab05de00a4011853a805301cc15e8025890e12fc25d8604804700840dd8009000e1dfc2e185890b5615e428582ef0a46168c03f82b50cee12242d985bb0daa10ac01240218012162400385ab0af2142c17782cb0a4613b426984dd0ad2008c2e1877f0e5a064c01485b30c3e196c00f80208053001c29181b10b5603942c4857900560bbc1ca801f086a0034052808d00e614ec0dc857702d1008e28585690af216fc2d582ef0efe02e42dd40218362039401582ef086a110c2328473092a01c400680a5019e094c12b834d00d2008414882a3086210cc209804b024e05740b7401f8b8616242f085eb08b214ec2d186bb01321ae2004c5230af2142c01580070b56) (q (ReplayFast.packedGroup 6 0x9415c4029813a0002005c72d05c2002c1cc805f00060004159832b01b613cc38480e1072a0c740018211097e121c01485070aea01cc17682b680530844262841b097e11541cc80070c0a149433f84f08017017c18e8001000e002c01482f90a8a0fe41ea819f00861434294853902e61814293873703ea194a021c0010a8a002c1fc819f0db60c7400383e100961412014c00100161b6c003807f005215740d680508053017c18e800707c60f9c27e81e10eed002e206845c8007017c0008309005200540bd82b300060c742938001000e0acc014830902f6002c00a8751000619ec38384bf08aa0f9429f84f503c21a52014c0010052010c2a183090d1d010e1598001061200a40c4800300be0c7402b8773008612fc24387090cb2017c353831d000e1a8c3b540578002001c15981890612000c02b8708800717cc001402980520624000402985660004014805f063a0c24003805d070e1c243a2862503c212fc22a87510eae123437883d880bb0acc0008029000e1c24396832b00af1d1408b877280530c242f987110005007e1f48504802313c420a85108003023c18f80070e5a00041f0801f002200a417285630b3a14dc28f8335090a10b428280650b5900a6008808f063e001c3968001003e0e741f082e50ac6167429b8755066a172a008c08f063e001c3968001003e0f840dc82e50ac6167419a8011073a14f43b0875505b6141431b80e50afa03043204011811e001c1f082b30e5a00042ce8335063e007c2b182e50372147c014839500ca093c363875b0a0a15cc0b4863701ca06c4015808d002100a6047800707c21cb4000859d066a0c7c00f856305ca06e42d680290c12185431c82db0a0a15f431b402983720acc1bf839b0ae6022c174822b00521b5200fc3e105660b4c3b681bb0cee102c3b182db06fe0e6c2d6851f0ae60b94115801f0ce2128c1468536803f0e44356400180ee1cb4047800705660c7c00f81b900be0cd400087610e2a0e8a000c1b90006000400c86090bf60e84207820b01121b5408a836d06de008e0dc805701ae01c40fd83470d360b4409e805c803f008c261849b097e121c250801f0e5a023c003831f00be1dcc19a8619012a001c0e0861506fe0f8428f853703f216b41d4863a8047023c003831f0b6e101200fc72d011e001c18f81bf0ec2008c00f82d7011e001c02f8335063e1dcc30c8497090e02561f08774803f001c3b982ff003e1d943714023800e130c24d877305ae008c30c408f8e9e001a040c1f1034e08142ec407f8992001a03dc3030d55011e17a857103721c9c02b823707bd00561cb807b0b420054023407b881a1b0a006c02b001901e6020871f0192063a03bc2e5000d01d62c68339000d01c6126865480df1acc170406d87521a841dd406b87521afa00dc4e100361932034c2f509c2117c196406787c2001a032c6ff05fe0f5400c800f011500262048461001101861f1800680bf0fd4003405d81f205ac1d24049842e09c423780488037006c0364059860210242fd4057812a05a202ac64d09c201bc04f806c802f0c1c0e4801680a70724075823904ba1c4a027c03f0b9d00be37781cb084600bc25a81b30ea5013634f8728809309c41184047804e002a022c3e10a3d00161a18345000900f608a803d06f1010e29a840080430bd426a40118e42125a007c3070b1618f406a80c4800f003c00883090042001c1c385690b86010c0f085890b461aec25f85a90cb2142a010c00700220e7c0104043800e004400783090be614ea008c007008a004438a853a802301140078043081a004400383990b86011c28586db013601e42974047801e010c20685690b86078400880530af1010e02280070e66003c1cc80110eb2010a022c011001e0d9c2cb82f9008a011c2df40438086001a022c00f000e102402240478b6615e42dd8383002202b2018c37306ea08fc084811100f60102008c00f009210342b485c3008e16fc18080070062177c29d80110b9206d42d94011800e003c180803107fa06fc2a585df0a76012420685690b86011c00884bf08aa1be407e8375001e001c180803107fa06fc023801d0a8500c600780470062001a024c00f008e0c0400383f700630e64018401180220d840078031803a0b82010c00f0602001c1fe81bf0e59004603c85b2801f0b842dd80490b7e16ac003804d02fa0e7c2bc82a5073216cc2e183a906fe003c09284d309ba13b42d185b10632008433e86cf01b212e41e283c30452088c24a84ab054e18b4018820104d20042018c1430062017422781eb0852099c057833706290136026800f000e1d9c1fe404d809a01242df85ab000e0e641cf85b30af2039c2d184bf0632170a026c589009216fc00780070a76177c2f9810f06fe0dc2024c00f0b56001c13580470b12012437d853d0a7501260238007073a1d9c30a82e0808f001c339872c8023073c285400f8ef2003c17e82e0801f055401780070022072c2c485c3008e0e64007865f0a7606cc09840478b8615e42d580070b66011c21085be808f072c2058177073a04cc235813501ea054a008c569008e004424a85eb0b861dfc2238556808f055402340118af20b6c39681550a1614ec2c485ab000e16ec31582cd073a01240eb8011097e121c319818b060a16ca024c0070a76071c1d785670b65) (ReplayFast.packedGroup 5 0x7c246860501020082008c605002200e40148021000a00c43ad85d90b0e00042ad84fb03b603943208335000d00c60dc80110052001430285d90b0e00042ad81db088e131420d80310ec218e41cd81468063001400086050ab6111c261849b004213ec07282dd00ea0d32008c057002200140dc874680230b84018802905ea179c2fd81c70012001c24e8011007100c6002840f0e860b8400e800880530b840038005029e123a008c5d900420c6c0d4848d000a18141f98011084e111a012c5a507c200d2010c005011d00760028020801b004c2ec40098bb200241ca8067000e1ce439680010b060bd4002860500ca182429b800b8762004c23240098bb2000400c80050c0a00242ad857f0a2a160c2b5858108a2111c25f843708aa12dc1f4852d091a034c0dc803309f6023400640098bb2006400283ed001217f403385630b4a147c282857305de00d407281b10c0a0bcc1068467062e10dc02a40098e12176400c80050c0a00c40098465000e07d41f0848f001e0ec2002c003000a00a402c872c800b001403080290602154c087801d0d4d001600280310ee60024012850c801318142ec8031000e00f40058704800b00f4004872d05c2036c18085710e4e00fc0438004807b002400e83e70ee600f4004801d0c0a176400381f503b60f8c28b806b0b1d00f60048301033e0e841fe40098602001c01480090e8a01140d281b1091a0f6439881b701061c3c0a880530591002600486050bb2001c3a2877303b607d4022806b0dc500a602585d880130c042ec83570052002434b400585f215c43938115064206e430481d100c6011c01e813901f60d6408f800480af123c0034051850e0a12025c0290e110036177800c8007000c2ec404380ce160a01ac0070b8100ce0cd86e702d1009601285d880631d142b44029800e00943a2400986020f5400485d6804b001c247802500ce16b40018301000e00a43a88107031216d2014c067004a16b40038003060205fc1f18591003a151420486cb06fe0fec2a6851f05f6115c081822106a9009600180250732016c0184025800e0f840018035000e16d428f8605001700cc37a4003800e1974000c00b000201bc02f80010086036c0148007004a12fc24386e30006001c18e876b01760b5a012c31d004a00a412440438052009400580030a8606e403085930b1e15b41d4838d0456017c368831d097e1284243836908960aea014c72d00020274003874500be00a42f587250c0900a600582b30372000c01287150daa03f4003844307c201f2012c00b0002102417082f90af5002e00180290016001c02f876b05ae1c2418e807305da))) (q (ReplayFast.packedGroup 4 0x2d40048251007e00ec0f2804f0d9a006c026824b074100460028001038a0044141807880230014000800305ea176405a80670b4a0c6c00685b500160024366864d0a0a02143068041092a08fc2f583190b59002e00584db000d003e1cc802e801b00140008003052e0b82000c00100860fb401a82e500160d2401c800904a2001430282f5000e0cd402b81bb05a617a42ec831b00ce14dc2da8013054a1254306834f0a0a0374049861b0b1602a414d8019025a07ec048834680170fb4012800100ce160c00380370009002600180090016001c35383e1000a19142da800d0bb202d401385ad0752015c3a0800f0856130418c8038801f00140e285e906fe003c066802d060617dc1b2836301fa0884394863103be09fc104825f050217b2006c00f000a19141818005002a0032007c005039601ea006c7090bb2001c00286050e2e123c1f08045037616b4253806c80170b5c003400985960b82002c0570002019c2c1806705c2002400280070e72003407480650382002c00e83a0801b004429b80050c0a0ec4006846480170b8400280e9001e096c30d400180021762004c0030012001c39682e5037e0072004c005000e000c2ec80110c0a00241f0872d0e7214dc074800a8013001c1cd800905c90046008848d0e7600a401c8011091a) (q (ReplayFast.packedGroup 2 0x16d4152800b056609441b08017001e1414290851f0bb200ac18d8331092e125423a82ad04ae059c0248310800f019c00685b5000a000400180b50b4a0bd42ec80070016002412880390636004c00880b100d21414028860d092a17ac18c85470b5a003c1bc810d0045004e002800100060bd40e285e9001a) (ReplayFast.packedGroup 1 0x1ee80390bb2019c00585ad000e164400685b5000a000400180b50b4a002418d863f0631002e03380070b2200140008003016a169400482e3001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1864535 : (runProg 5 (evenMask 217) (s1864535,get4 s1864535 0) p1864535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h115 h117 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1864535 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1587,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z16 1)⟩,⟨Z460,(R u70 Z1947 70),Z3690,Z460⟩,⟨Z858,Z2261,Z4024,Z858⟩,⟨(R (R Z1291 u25 25) u58 58),Z2648,Z4116,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1693,Z3373,(R u7 (R u1 Z99 1) 7)⟩,⟨Z551,Z2016,Z3778,Z551⟩,⟨(R Z947 u115 115),Z2345,Z4044,(R Z947 u115 115)⟩,⟨Z1376,(R Z2696 u115 115),(R (R Z4138 u109 109) u126 126),Z1376⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1741,Z3495,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z670 70),Z2161,Z3877,(R u70 Z670 70)⟩,⟨(R u6 Z1067 6),Z2398,Z4065,(R u6 Z1067 6)⟩,⟨Z1411,Z2811,(R Z4166 u127 127),Z1411⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1849,Z3613,(R u71 (R u70 Z342 70) 71)⟩,⟨Z751,Z2227,Z3979,Z751⟩,⟨(R u71 Z1142 71),Z2541,Z4095,(R u71 Z1142 71)⟩,⟨Z1494,(R u59 (R u57 Z3010 57) 59),Z1494,Z1494⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1617,Z3307,(R u65 Z27 65)⟩,⟨Z469,Z1952,Z3712,Z469⟩,⟨Z875,Z2266,(R Z4030 u126 126),Z875⟩,⟨(R Z1295 u58 58),Z2654,(R Z4122 u127 127),(R Z1295 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1705,Z3382,(R u71 (R u65 Z127 65) 71)⟩,⟨Z578,Z2049,Z3823,Z578⟩,⟨Z976,(R (R Z2376 u109 109) u126 126),Z4050,Z976⟩,⟨Z1383,Z2764,(R Z4145 u126 126),Z1383⟩⟩,⟨⟨(R u7 Z295 7),Z1774,Z3514,(R u7 Z295 7)⟩,⟨(R u70 Z677 70),(R Z2169 u122 122),Z3881,(R u70 Z677 70)⟩,⟨(R u70 Z1089 70),Z2435,Z4073,(R u70 Z1089 70)⟩,⟨Z1417,Z2815,Z1417,Z1417⟩⟩,⟨⟨(R u1 Z370 1),(R u117 Z1890 117),Z3617,(R u1 Z370 1)⟩,⟨Z777,Z2234,(R Z4003 u115 115),Z777⟩,⟨(R u71 Z1153 71),(R Z2567 u58 58),(R Z4101 u127 127),(R u71 Z1153 71)⟩,⟨(R (R Z1529 u93 93) u126 126),(R u59 (R u57 Z3014 57) 59),(R (R Z1529 u93 93) u126 126),(R (R Z1529 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1636,Z3317,(R (R u65 Z34 65) u69 69)⟩,⟨Z506,(R u7 Z1976 7),Z3737,Z506⟩,⟨Z884,(R (R Z2297 u41 41) u61 61),Z4035,Z884⟩,⟨(R (R Z1319 u89 89) u122 122),Z2663,(R Z4126 u115 115),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z190,Z1718,Z3424,Z190⟩,⟨Z590,Z2062,Z3830,Z590⟩,⟨Z1001,Z2383,(R Z4054 u109 109),Z1001⟩,⟨Z1392,Z2771,(R Z4151 u126 126),Z1392⟩⟩,⟨⟨(R u71 Z310 71),Z1799,Z3546,(R u71 Z310 71)⟩,⟨(R u71 Z717 71),(R (R Z2217 u105 105) u123 123),(R Z3928 u115 115),(R u71 Z717 71)⟩,⟨(R u70 Z1100 70),(R Z2461 u64 64),(R Z4083 u93 93),(R u70 Z1100 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z2880 u64 64),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z434,(R u6 Z1912 6),Z3635,Z434⟩,⟨Z789,Z2250,Z4015,Z789⟩,⟨Z1176,Z2586,Z4105,Z1176⟩,⟨Z1535,Z3096,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u65 Z1670 65),Z3335,(R u70 (R u65 Z62 65) 70)⟩,⟨Z521,(R u71 Z1999 71),Z3761,Z521⟩,⟨Z898,Z2330,(R Z4039 u109 109),Z898⟩,⟨(R (R Z1371 u89 89) u123 123),Z2688,(R Z4132 u109 109),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1730,Z3437,(R u6 (R Z264 u5 5) 6)⟩,⟨Z633,(R (R Z2141 u41 41) u58 58),Z3873,Z633⟩,⟨(R u117 Z1037 117),Z2388,Z4059,(R u117 Z1037 117)⟩,⟨Z1405,(R u117 Z2786 117),(R (R Z4156 u115 115) u126 126),Z1405⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1828,Z3569,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z730 71),(R (R Z2222 u105 105) u123 123),(R Z3967 u115 115),(R u71 Z730 71)⟩,⟨Z1110,Z2483,Z4090,Z1110⟩,⟨Z1482,Z2907,Z1482,Z1482⟩⟩,⟨⟨Z453,(R u70 Z1938 70),Z3660,Z453⟩,⟨(R u65 Z830 65),Z2255,Z4020,(R u65 Z830 65)⟩,⟨Z1212,(R (R Z2592 u113 113) u122 122),(R Z4112 u127 127),Z1212⟩,⟨Z1550,(R (R Z3100 u122 122) u123 123),Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1609 u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨Z463,(R u70 Z1949 70),Z3707,Z463⟩,⟨Z860,Z2263,Z4025,Z860⟩,⟨(R (R Z1292 u25 25) u58 58),Z2650,(R Z4117 u115 115),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1696,Z3375,(R u71 (R u65 Z115 65) 71)⟩,⟨Z552,Z2022,Z3780,Z552⟩,⟨(R Z950 u115 115),Z2346,(R Z4047 u127 127),(R Z950 u115 115)⟩,⟨Z1378,(R u125 (R u117 Z2734 117) 125),(R (R Z4139 u109 109) u127 127),Z1378⟩⟩,⟨⟨(R u7 Z285 7),Z1742,Z3509,(R u7 Z285 7)⟩,⟨(R u70 Z673 70),(R (R Z2164 u105 105) u122 122),Z3878,(R u70 Z673 70)⟩,⟨(R u6 Z1069 6),Z2413,Z4067,(R u6 Z1069 6)⟩,⟨Z1413,Z2812,(R (R Z4167 u126 126) u127 127),Z1413⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1851,Z3614,(R u71 (R u70 Z343 70) 71)⟩,⟨Z752,Z2228,Z3983,Z752⟩,⟨(R u71 Z1144 71),(R (R Z2562 u49 49) u58 58),(R Z4096 u115 115),(R u71 Z1144 71)⟩,⟨Z1496,(R u59 (R u57 Z3011 57) 59),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1623,Z3308,(R u65 Z31 65)⟩,⟨Z472,(R u7 Z1962 7),Z3713,Z472⟩,⟨Z878,Z2268,(R Z4031 u127 127),Z878⟩,⟨Z1307,Z2657,(R Z4123 u109 109),Z1307⟩⟩,⟨⟨Z161,Z1707,Z3384,Z161⟩,⟨Z579,Z2059,Z3827,Z579⟩,⟨Z977,(R (R Z2378 u109 109) u126 126),Z4051,Z977⟩,⟨Z1386,Z2767,(R Z4146 u127 127),Z1386⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1777,Z3517,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z679 70),Z2170,Z3903,(R u70 Z679 70)⟩,⟨(R u70 Z1095 70),(R Z2456 u64 64),(R Z4076 u127 127),(R u70 Z1095 70)⟩,⟨Z1419,(R (R Z2857 u115 115) u127 127),Z1419,Z1419⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1900 u69 69) u109 109),Z3619,(R u1 Z373 1)⟩,⟨Z778,Z2236,(R Z4004 u115 115),Z778⟩,⟨(R u71 Z1155 71),Z2579,Z4102,(R u71 Z1155 71)⟩,⟨(R (R Z1530 u93 93) u126 126),(R u59 (R u57 Z3015 57) 59),(R (R Z1530 u93 93) u126 126),(R (R Z1530 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1638,Z3320,(R u6 (R u1 Z40 1) 6)⟩,⟨Z510,(R u71 Z1991 71),Z3756,Z510⟩,⟨Z886,(R (R Z2299 u41 41) u61 61),Z4036,Z886⟩,⟨Z1322,Z2666,Z4128,Z1322⟩⟩,⟨⟨(R u6 Z255 6),Z1722,Z3427,(R u6 Z255 6)⟩,⟨Z599,Z2117,Z3854,Z599⟩,⟨Z1002,Z2384,Z4055,Z1002⟩,⟨Z1402,(R Z2776 u53 53),(R Z4152 u127 127),Z1402⟩⟩,⟨⟨(R u71 Z311 71),Z1823,Z3564,(R u71 Z311 71)⟩,⟨(R u71 Z720 71),(R (R Z2219 u105 105) u123 123),(R Z3937 u127 127),(R u71 Z720 71)⟩,⟨(R u70 Z1102 70),Z2464,(R (R Z4084 u93 93) u115 115),(R u70 Z1102 70)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z2881 u64 64),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z437,(R u6 Z1918 6),Z3653,Z437⟩,⟨(R u1 Z798 1),Z2251,Z4016,(R u1 Z798 1)⟩,⟨Z1181,(R (R Z2588 u113 113) u122 122),(R Z4107 u115 115),Z1181⟩,⟨Z1537,Z3097,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u65 Z1673 65),Z3339,(R u70 (R u65 Z66 65) 70)⟩,⟨Z522,(R u71 Z2002 71),Z3762,Z522⟩,⟨Z926,Z2332,Z4040,Z926⟩,⟨(R (R Z1372 u89 89) u123 123),Z2690,(R Z4133 u109 109),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u70 Z277 70),Z1731,Z3439,(R u70 Z277 70)⟩,⟨(R u6 Z641 6),(R (R Z2142 u41 41) u58 58),Z3874,(R u6 Z641 6)⟩,⟨(R u117 Z1043 117),Z2392,(R Z4062 u127 127),(R u117 Z1043 117)⟩,⟨Z1408,Z2791,(R (R Z4157 u115 115) u127 127),Z1408⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1835,Z3570,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z732 71),Z2223,(R Z3968 u115 115),(R u71 Z732 71)⟩,⟨(R u7 Z1120 7),Z2484,Z4091,(R u7 Z1120 7)⟩,⟨Z1485,Z2911,Z1485,Z1485⟩⟩,⟨⟨Z454,(R u70 Z1941 70),Z3661,Z454⟩,⟨(R (R Z840 u89 89) u113 113),Z2256,Z4021,(R (R Z840 u89 89) u113 113)⟩,⟨Z1213,(R Z2593 u122 122),Z4113,Z1213⟩,⟨Z1565,(R (R Z3101 u122 122) u123 123),Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1610 u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z25 65)⟩,⟨Z466,(R u70 Z1950 70),Z3708,Z466⟩,⟨Z868,Z2264,(R Z4026 u115 115),Z868⟩,⟨(R (R Z1293 u25 25) u58 58),Z2651,Z4119,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1701,Z3378,(R u71 (R u65 Z125 65) 71)⟩,⟨Z553,Z2028,Z3783,Z553⟩,⟨Z951,Z2366,Z4048,Z951⟩,⟨Z1380,(R u117 (R Z2749 u113 113) 117),(R Z4141 u115 115),Z1380⟩⟩,⟨⟨(R u7 Z286 7),Z1746,Z3510,(R u7 Z286 7)⟩,⟨(R u70 Z674 70),(R (R Z2166 u105 105) u122 122),Z3879,(R u70 Z674 70)⟩,⟨(R u6 Z1077 6),Z2415,Z4069,(R u6 Z1077 6)⟩,⟨Z1414,Z2813,Z1414,Z1414⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1852,Z3615,(R u71 (R u70 Z344 70) 71)⟩,⟨Z758,Z2230,Z3991,Z758⟩,⟨(R u71 Z1146 71),(R (R Z2563 u49 49) u58 58),Z4098,(R u71 Z1146 71)⟩,⟨Z1518,(R u59 (R u57 Z3012 57) 59),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1628,Z3309,(R u65 Z32 65)⟩,⟨Z474,(R u7 Z1968 7),Z3733,Z474⟩,⟨Z880,Z2269,Z4032,Z880⟩,⟨(R (R Z1317 u89 89) u122 122),Z2659,Z4124,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z188,Z1710,Z3386,Z188⟩,⟨Z583,Z2060,Z3828,Z583⟩,⟨Z987,(R (R Z2379 u109 109) u126 126),Z4052,Z987⟩,⟨Z1387,Z2768,(R Z4147 u115 115),Z1387⟩⟩,⟨⟨(R u71 Z308 71),Z1783,Z3524,(R u71 Z308 71)⟩,⟨(R u7 Z694 7),Z2205,Z3915,(R u7 Z694 7)⟩,⟨(R u70 Z1097 70),(R Z2458 u64 64),(R Z4077 u93 93),(R u70 Z1097 70)⟩,⟨Z1420,Z2859,Z1420,Z1420⟩⟩,⟨⟨(R u65 Z396 65),Z1905,Z3620,(R u65 Z396 65)⟩,⟨Z786,Z2238,(R Z4013 u127 127),Z786⟩,⟨Z1172,Z2580,Z4103,Z1172⟩,⟨(R (R Z1531 u93 93) u126 126),Z3052,(R (R Z1531 u93 93) u126 126),(R (R Z1531 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1639,Z3331,(R u6 (R u1 Z41 1) 6)⟩,⟨Z516,(R u71 Z1994 71),Z3759,Z516⟩,⟨Z889,(R Z2300 u61 61),Z4037,Z889⟩,⟨Z1356,Z2684,(R Z4130 u126 126),Z1356⟩⟩,⟨⟨(R u6 Z256 6),Z1724,Z3433,(R u6 Z256 6)⟩,⟨(R Z601 u5 5),(R (R Z2138 u41 41) u58 58),Z3861,(R Z601 u5 5)⟩,⟨Z1003,Z2385,Z4056,Z1003⟩,⟨Z1403,(R u117 Z2780 117),(R Z4154 u115 115),Z1403⟩⟩,⟨⟨(R u71 Z312 71),Z1824,Z3566,(R u71 Z312 71)⟩,⟨(R u71 Z721 71),(R (R Z2220 u105 105) u123 123),(R Z3938 u127 127),(R u71 Z721 71)⟩,⟨(R u70 Z1103 70),Z2467,(R Z4086 u93 93),(R u70 Z1103 70)⟩,⟨(R Z1452 u61 61),(R Z2884 u64 64),(R Z1452 u61 61),(R Z1452 u61 61)⟩⟩,⟨⟨Z443,(R u6 Z1923 6),Z3654,Z443⟩,⟨(R u65 Z821 65),Z2252,Z4017,(R u65 Z821 65)⟩,⟨Z1184,(R (R Z2589 u113 113) u122 122),Z4109,Z1184⟩,⟨Z1538,Z3098,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u65 Z1679 65),Z3341,(R u70 (R u65 Z67 65) 70)⟩,⟨Z527,(R u71 Z2004 71),Z3763,Z527⟩,⟨Z929,Z2335,Z4041,Z929⟩,⟨(R Z1373 u123 123),Z2691,(R (R Z4134 u109 109) u115 115),(R Z1373 u123 123)⟩⟩,⟨⟨(R u70 Z278 70),Z1733,Z3441,(R u70 Z278 70)⟩,⟨(R u6 Z642 6),(R Z2143 u58 58),Z3875,(R u6 Z642 6)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2394,(R Z4063 u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1409,Z2792,(R Z4163 u126 126),Z1409⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1841,Z3589,(R u7 (R u6 Z318 6) 7)⟩,⟨Z739,Z2224,(R Z3977 u127 127),Z739⟩,⟨(R u7 Z1127 7),Z2485,Z4092,(R u7 Z1127 7)⟩,⟨Z1488,(R u59 (R u57 Z3000 57) 59),Z1488,Z1488⟩⟩,⟨⟨Z457,(R u70 Z1944 70),Z3670,Z457⟩,⟨Z845,Z2257,Z4022,Z845⟩,⟨Z1214,Z2613,(R Z4114 u109 109),Z1214⟩,⟨Z1566,(R (R Z3102 u122 122) u123 123),Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1613 u64 64),(R (R Z3235 u61 61) u64 64),(R u65 Z26 65)⟩,⟨Z468,(R u70 Z1951 70),Z3710,Z468⟩,⟨Z873,Z2265,Z4028,Z873⟩,⟨(R (R Z1294 u25 25) u58 58),Z2653,(R Z4121 u126 126),(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1704,Z3380,(R u71 (R u65 Z126 65) 71)⟩,⟨Z577,Z2033,Z3816,Z577⟩,⟨Z973,Z2368,(R Z4049 u93 93),Z973⟩,⟨Z1381,Z2753,Z4143,Z1381⟩⟩,⟨⟨(R u7 Z287 7),Z1751,Z3512,(R u7 Z287 7)⟩,⟨(R u70 Z676 70),(R (R Z2167 u105 105) u122 122),Z3880,(R u70 Z676 70)⟩,⟨(R u70 Z1086 70),(R (R Z2432 u109 109) u127 127),(R Z4071 u115 115),(R u70 Z1086 70)⟩,⟨Z1416,Z2814,Z1416,Z1416⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1875 u5 5) u53 53),Z3616,(R u71 (R u70 Z345 70) 71)⟩,⟨Z761,Z2232,Z3993,Z761⟩,⟨(R u71 Z1148 71),(R (R Z2565 u49 49) u58 58),(R Z4100 u126 126),(R u71 Z1148 71)⟩,⟨Z1519,(R u59 (R u57 Z3013 57) 59),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1634,(R (R Z3314 u126 126) u127 127),(R u65 Z33 65)⟩,⟨Z500,(R u7 Z1971 7),Z3735,Z500⟩,⟨Z882,Z2280,Z4033,Z882⟩,⟨(R (R Z1318 u89 89) u122 122),Z2660,Z4125,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z189,Z1716,Z3415,Z189⟩,⟨Z584,Z2061,Z3829,Z584⟩,⟨Z998,Z2382,Z4053,Z998⟩,⟨Z1389,Z2770,Z4149,Z1389⟩⟩,⟨⟨(R u71 Z309 71),(R Z1795 u115 115),Z3545,(R u71 Z309 71)⟩,⟨(R u7 Z704 7),Z2214,(R Z3927 u115 115),(R u7 Z704 7)⟩,⟨(R u70 Z1099 70),(R Z2459 u64 64),(R (R Z4081 u93 93) u109 109),(R u70 Z1099 70)⟩,⟨Z1421,Z2862,Z1421,Z1421⟩⟩,⟨⟨Z421,(R u6 Z1909 6),Z3632,Z421⟩,⟨Z787,Z2241,(R Z4014 u127 127),Z787⟩,⟨Z1174,Z2583,(R Z4104 u109 109),Z1174⟩,⟨Z1534,Z3095,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u1 Z1647 1),Z3333,(R u6 (R u1 Z42 1) 6)⟩,⟨Z519,(R u71 Z1997 71),Z3760,Z519⟩,⟨Z896,Z2329,Z4038,Z896⟩,⟨(R (R Z1370 u89 89) u123 123),Z2687,(R Z4131 u127 127),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u6 Z257 6),Z1727,Z3434,(R u6 Z257 6)⟩,⟨(R Z602 u5 5),(R (R Z2140 u41 41) u58 58),Z3866,(R Z602 u5 5)⟩,⟨(R (R Z1027 u5 5) u53 53),Z2386,(R Z4057 u115 115),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1404,(R u117 Z2785 117),(R Z4155 u115 115),Z1404⟩⟩,⟨⟨(R u71 Z313 71),Z1825,Z3568,(R u71 Z313 71)⟩,⟨(R u71 Z729 71),(R Z2221 u123 123),Z3955,(R u71 Z729 71)⟩,⟨Z1105,Z2475,(R (R Z4089 u93 93) u127 127),Z1105⟩,⟨Z1481,(R Z2885 u64 64),Z1481,Z1481⟩⟩,⟨⟨Z451,(R u6 Z1925 6),Z3656,Z451⟩,⟨(R u65 Z824 65),Z2253,Z4019,(R u65 Z824 65)⟩,⟨Z1207,(R (R Z2591 u113 113) u122 122),(R Z4111 u126 126),Z1207⟩,⟨Z1549,(R (R Z3099 u122 122) u123 123),Z1549,Z1549⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1687 u105 105) u113 113),Z3372,(R u70 (R u65 Z68 65) 70)⟩,⟨Z550,Z2011,Z3776,Z550⟩,⟨Z935,Z2341,(R Z4042 u115 115),Z935⟩,⟨Z1375,Z2693,(R Z4136 u109 109),Z1375⟩⟩,⟨⟨(R u70 Z279 70),Z1736,Z3472,(R u70 Z279 70)⟩,⟨(R u6 Z647 6),Z2154,Z3876,(R u6 Z647 6)⟩,⟨(R u6 Z1063 6),Z2396,Z4064,(R u6 Z1063 6)⟩,⟨Z1410,(R Z2805 u126 126),(R Z4164 u127 127),Z1410⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1847,Z3591,(R u7 (R u6 Z319 6) 7)⟩,⟨Z746,Z2225,(R Z3978 u127 127),Z746⟩,⟨(R u71 Z1139 71),Z2487,(R Z4093 u109 109),(R u71 Z1139 71)⟩,⟨Z1490,(R u59 (R u57 Z3001 57) 59),Z1490,Z1490⟩⟩,⟨⟨Z459,(R u70 Z1946 70),Z3689,Z459⟩,⟨Z849,Z2259,(R Z4023 u109 109),Z849⟩,⟨Z1269,Z2647,Z4115,Z1269⟩,⟨(R (R Z1584 u93 93) u127 127),(R Z3103 u123 123),(R (R Z1584 u93 93) u127 127),(R (R Z1584 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864535 ok1864535)
