import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438390 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 11879702695) (lf 118211393151171) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 109963645616186) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168982) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 14966579355) (lf 1917034) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 999917878962077846) (lf 958515)) (node (lf 819750800968704162) (lf 106115691421873) (lf 122610245099727) (lf 17249050845))) (node (node (node (lf 13691617436) (lf 138548666662936) (lf 13691617436) (lf 13691617436)) (lf 11216124835161333678124) (lf 3837319128084159971336) (lf 136905372803301)) (node (node (lf 119307817394327) (lf 1572928) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542169) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 2617548835) (lf 131957099724906) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 136903762043081) (lf 7852564533)) (node (lf 101716168335525) (lf 9445602264933595545776) (lf 57731139018789) (lf 17249067231))) (node (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 87421711769747) (lf 136352864600136) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 1744981) (lf 9372026984762366017742)) (node (lf 99517145063587) (lf 35738356211743) (lf 14832853147) (lf 4464643554372395663416)) (node (lf 8560081976655523119240) (lf 55530505183301) (lf 61029942616163) (lf 1157564759124410560))) (node (node (node (lf 954862087250813074) (lf 139650057355316) (lf 954862087250813074) (lf 954862087250813074)) (lf 103366442524836) (lf 1053962173263995074) (lf 68726792429645)) (node (node (lf 10805813397) (lf 126458199326806) (lf 10805813397) (lf 10805813397)) (lf 9150418326558640242840) (lf 1761367) (lf 141303419347177)) (node (lf 56627600613411) (lf 105015911309487) (lf 139103053717709) (lf 2072763)) (node (lf 11611234469) (lf 1026937276964839618) (lf 130857387475110) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 963883583378350274) (lf 62129453998121)) (node (node (lf 819742003801809042) (lf 1523770) (lf 819742003801809042) (lf 819742003801809042)) (lf 1515577) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 2080894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 66526426882133) (lf 811091)) (node (lf 1035927981531652258) (lf 106115691389089) (lf 1144036915530088654) (lf 141304224653533))) (node (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 131954281152576) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 132505178595533) (lf 69826438291503)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 119311307448473) (lf 8121147479)) (node (lf 128104984289447) (lf 9445602263833815416992) (lf 4280113054993776934948) (lf 17114587327))) (node (node (node (lf 86321931657363) (lf 105565196386356) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 119860995244116) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 4280059004650550607892) (lf 9372022478413690945710)) (node (lf 125906229436579) (lf 69823216705591) (lf 999920078253801626) (lf 141303956185273)) (node (lf 58827831894059) (lf 117111478853827) (lf 4353927054535982596134) (lf 3162371))) (node (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 7315529805) (lf 132507057873069)) (node (node (lf 14832345237) (lf 138552827412566) (lf 14832345237) (lf 14832345237)) (lf 279256166205636650) (lf 4353854988144777773126) (lf 141303419347121)) (node (lf 56628540137507) (lf 140200551833759) (lf 1135028616763703452) (lf 1925339)) (node (lf 12685025453) (lf 56629748359235) (lf 57731273498697) (lf 3195173)))) (node (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 1035945575865442498) (lf 128108608659657)) (node (node (lf 963870386419851410) (lf 131953878499386) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524279136309) (lf 14966989007) (lf 62129856929895)) (node (node (lf 88521357631641) (lf 136354743648356) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 66526426882073) (lf 8389599349)) (node (lf 31339370061861) (lf 141300197744801) (lf 1144036915261587614) (lf 2089087))) (node (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 119307280490633) (lf 116561655005256) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 131955422773452) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 139654620758136) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 977398781112287384) (lf 8523800631)) (node (lf 101716705222821) (lf 13624729795) (lf 128108474179749) (lf 141304358969585))) (node (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (lf 4279914871868140961828) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 128657088397396) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 121510599237781) (lf 508967238281003056)) (node (lf 125906229502117) (lf 106115691405495) (lf 68725718605901) (lf 140754200363192)) (node (lf 837765199746654370) (lf 125908377182403) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 4353710855362368126998) (lf 14832738507) (lf 139104127639757)) (node (node (lf 4228112407) (lf 126458467762266) (lf 4228112407) (lf 4228112407)) (lf 12685107371) (lf 4353854987594686316566) (lf 9445818464107210014896)) (node (lf 127004935774371) (lf 9371810785588751483038) (lf 52232909938767) (lf 2072701)) (node (lf 15906349229) (lf 56630687948871) (lf 62129454243881) (lf 3342663)))) (node (node (node (node (lf 147339658756124) (lf 126454038577176) (lf 147339658756124) (lf 147339658756124)) (lf 62125695688745) (lf 40136939708425) (lf 132506789404841)) (node (node (lf 84122774184073) (lf 109964048269376) (lf 84122774184073) (lf 84122774184073)) (lf 31339772715033) (lf 16040714443) (lf 69826572574823)) (node (node (lf 88521290514584) (lf 131956831289446) (lf 88521290514584) (lf 88521290514584)) (lf 103916399665309) (lf 66526426767385) (lf 8389566565)) (node (lf 3837174991453258285064) (lf 141300197728433) (lf 6778806307) (lf 69826371108926))) (node (node (node (lf 15944596496403) (lf 126455112319016) (lf 15944596496403) (lf 15944596496403)) (lf 1080969475564880040) (lf 114912455598217) (lf 8855486620552901755048)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 6107603027) (lf 131407411994831)) (node (lf 55528894341157) (lf 9298023808193998979228) (lf 1794139) (lf 2039929)) (node (lf 128104447385737) (lf 55530236715075) (lf 127558718357668) (lf 141304224751809))) (node (node (node (lf 117110136316053) (lf 128654940913716) (lf 117110136316053) (lf 117110136316053)) (lf 4279914871868140847124) (lf 129207314768067) (lf 68726792478765)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 120960776315028) (lf 132507192107185)) (node (lf 1026919682631049378) (lf 106115691372703) (lf 12839352759550854397980) (lf 1153058409375531192)) (node (lf 1053944579064422562) (lf 125908377247941) (lf 130857454854342) (lf 3260685))) (node (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 15906513101) (lf 132507057823917)) (node (node (lf 12819112095) (lf 138553095848026) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 122609976533143) (lf 9445818463007429755056)) (node (lf 100617059360931) (lf 292768064666533936) (lf 69825364451359) (lf 68726725247036)) (node (lf 7449468971) (lf 127007083520195) (lf 66528037642341) (lf 3342687))))) (node (node (node (node (node (lf 141841429446674) (lf 92369177608216) (lf 141841429446674) (lf 141841429446674)) (lf 12819243183) (lf 127007486173379) (lf 57731139051561)) (node (node (lf 118208171532435) (lf 116560715481146) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 5436465223) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 1966192) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 122060220711062) (lf 974947)) (node (lf 1035923583082487970) (lf 106115691421857) (lf 122610245099679) (lf 17249050813))) (node (node (node (lf 148439304618014) (lf 139648178307096) (lf 148439304618014) (lf 148439304618014)) (lf 106114751783085) (lf 3837319128084159954952) (lf 132506789388489)) (node (node (lf 101715094462601) (lf 125357211287616) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 1513254010252525640) (lf 61030076833839)) (node (node (lf 3422871587) (lf 136355146301546) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 119311441666201) (lf 7852433461)) (node (lf 92919941079177) (lf 9445602264933595545760) (lf 4280131071041755430980) (lf 17249067199))) (node (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 102815008792731) (lf 138551887888456) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 48933972369429) (lf 9372026984762366017710)) (node (lf 125905424130211) (lf 69823350956087) (lf 14967070923) (lf 545000433077911608)) (node (lf 8560118005452542083208) (lf 55531042054213) (lf 61029942616103) (lf 1157564759124345024))) (node (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366442524820) (lf 1679437) (lf 68726792429613)) (node (node (lf 12684894365) (lf 128657222615126) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433495704) (lf 52232775721031) (lf 132507057856721)) (node (lf 30239724216359) (lf 105015911309471) (lf 139103053717661) (lf 2089195)) (node (lf 12684992683) (lf 1026937276964864197) (lf 1908841) (lf 3326223)))) (node (node (node (node (lf 13020446866) (lf 105563317338136) (lf 13020446866) (lf 13020446866)) (lf 16040452267) (lf 1035941177416278210) (lf 66527500509225)) (node (node (lf 963857191877664914) (lf 125356808634426) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953558581) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 48934106603545) (lf 811059)) (node (lf 1384489) (lf 141300197744825) (lf 1004422578034032798) (lf 141304224653501))) (node (node (node (lf 13825851550) (lf 105564391079976) (lf 13825851550) (lf 13825851550)) (lf 106114751766697) (lf 110514274869385) (lf 128108474212521)) (node (node (lf 101715631349909) (lf 136352327729216) (lf 101715631349909) (lf 101715631349909)) (lf 35737953443865) (lf 132505178595529) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 138554572243056) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 136903762026649) (lf 8121147447)) (node (lf 101716168335497) (lf 1597507) (lf 4280131071041755185188) (lf 1153061708313116862))) (node (node (node (lf 99516071190675) (lf 109963242962996) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 102815008776339) (lf 1736788) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 4280040988602572242964) (lf 1974385)) (node (lf 99517413531813) (lf 69823216705583) (lf 1810525) (lf 141303956054201)) (node (lf 96218878664867) (lf 125907571876035) (lf 4353900032388126785574) (lf 3195139))) (node (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 7315628109) (lf 139104127639781)) (node (node (lf 14832607389) (lf 139652339056726) (lf 14832607389) (lf 14832607389)) (lf 279256166205636634) (lf 4353854988144777773078) (lf 132507057660081)) (node (lf 10847144907794660253730) (lf 7084410014100092207262) (lf 1135028616763637916) (lf 1925307)) (node (lf 15906250925) (lf 47834058006599) (lf 57731273498665) (lf 3162407)))) (node (node (node (node (lf 11275534473) (lf 119856968712216) (lf 11275534473) (lf 11275534473)) (lf 8781505959783715651750) (lf 1646665) (lf 128108608659625)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 16040730831) (lf 69826572574827)) (node (node (lf 106113677910173) (lf 138553766936676) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 66526426865737) (lf 8121131109)) (node (lf 57727649128485) (lf 106115557171377) (lf 6913040483) (lf 69826908110942))) (node (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 119309428007061) (lf 117661166649416) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 131955422773448) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 1117012018962530456) (lf 7986798679)) (node (lf 97318121808009) (lf 111063963566275) (lf 130307497435301) (lf 141304358969537))) (node (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (lf 4279914871868140961812) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 119311307415701) (lf 132507192107241)) (node (lf 810742502202319010) (lf 106115691405487) (lf 68725718605853) (lf 140754200232120)) (node (lf 1053937981860438178) (lf 117111747322053) (lf 131407277777063) (lf 3178765))) (node (node (node (lf 10256632915856673923090) (lf 126456051843126) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4353683833214512447510) (lf 15906480331) (lf 139104127639725)) (node (node (lf 6375858207) (lf 128657491050586) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 122610110881991) (lf 8892402629997261095088)) (node (lf 100617059377319) (lf 9371810785588483047582) (lf 69825364451415) (lf 68727262249052)) (node (lf 8707709976289488486564) (lf 12027736546106405347394) (lf 66527500755017) (lf 3178833)))) (node (node (node (node (lf 1417373) (lf 128653061865496) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 48933703852103) (lf 136904835915977)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136297) (lf 14966972615) (lf 62129856897103)) (node (node (lf 105563922088092) (lf 136354877866086) (lf 105563922088092) (lf 105563922088092)) (lf 139100906021045) (lf 119311441764553) (lf 8389566549)) (node (lf 3837174995301750325256) (lf 141300197728417) (lf 7181492323) (lf 572022031244836926))) (node (node (node (lf 29138736029715) (lf 128654135607336) (lf 29138736029715) (lf 29138736029715)) (lf 1080969475564863656) (lf 128107668906181) (lf 9150634525732254580904)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 6107619411) (lf 131407411994799)) (node (lf 10773348923201055662114) (lf 1564735) (lf 52233044189211) (lf 545000433883349080)) (node (lf 128105521225897) (lf 55530505150531) (lf 129757741613220) (lf 141304224686273))) (node (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447589) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 10537361557) (lf 119861129461846) (lf 10537361557) (lf 10537361557)) (lf 7084382990303170461848) (lf 118761551593620) (lf 132507192074417)) (node (lf 1026919682631073957) (lf 140200686117047) (lf 121510733455565) (lf 2089213)) (node (lf 1417261) (lf 954875284611965122) (lf 130857454854310) (lf 3162383))) (node (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 14832738501) (lf 139104396091597)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 122060287959238) (lf 974965)) (node (lf 127005338427555) (lf 292768064666533920) (lf 69825364418639) (lf 563013732344234044)) (node (lf 4228243495) (lf 118211393167559) (lf 62129454227529) (lf 3285391))))) (node (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 127008023044291) (lf 66528037642313)) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 6376005711) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 2031736) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 1777753) (lf 974931)) (node (lf 1035927981128999074) (lf 141300197744829) (lf 140202699579599) (lf 16980484285))) (node (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 31339638497305) (lf 1513271052884099148) (lf 69826438324271)) (node (node (lf 11208532131) (lf 138554169589866) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 136903762043033) (lf 8523817079)) (node (lf 128104447402149) (lf 9445602264933595480224) (lf 4280131071041755430948) (lf 17114718431))) (node (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 8560226109437932765320) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 139651399532616) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 51133264076821) (lf 8855513644349823500462)) (node (lf 99517413499043) (lf 69823350956079) (lf 14967070875) (lf 544999333566283832)) (node (lf 8560118009301034123400) (lf 55531042086981) (lf 61029808365607) (lf 1157564758855909568))) (node (node (node (lf 954862087519273109) (lf 105565330604086) (lf 954862087519273109) (lf 954862087519273109)) (lf 101167217803412) (lf 5436448837) (lf 132507057873125)) (node (node (lf 14832378013) (lf 131955757547606) (lf 14832378013) (lf 14832378013)) (lf 9150449853405299277976) (lf 52232641470535) (lf 132507057856689)) (node (lf 56628003282983) (lf 140200551866551) (lf 1135028616763703500) (lf 2089179)) (node (lf 15906218155) (lf 1630279) (lf 62129454243941) (lf 3277079)))) (node (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1035945575462789314) (lf 132506789404901)) (node (node (lf 963870386017198226) (lf 126456320278586) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772813353) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 35736342749209) (lf 128658162139236) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 66526426882121) (lf 679987)) (node (lf 26940786663461) (lf 106115691323553) (lf 1144036915530088606) (lf 141304224522429))) (node (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 119311039013063) (lf 136905372803273)) (node (node (lf 119307817394325) (lf 138551351017536) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023593) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 136903761928345) (lf 8523800679)) (node (lf 128105521160359) (lf 13356277955) (lf 130307766132933) (lf 141304359002361))) (node (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 113813212455107) (lf 62129722712165)) (node (node (lf 120407194820755) (lf 125358553464916) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 4280059003001081724948) (lf 62129856913457)) (node (lf 125905692598437) (lf 69823216705567) (lf 51133398294605) (lf 136904835801273)) (node (lf 102815948431523) (lf 117111747289283) (lf 4353927054535982366758) (lf 3219847))) (node (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 2287648496959042666518) (lf 14027432139) (lf 130307900350669)) (node (node (lf 8117414157133615939732) (lf 1785946) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279255615845777434) (lf 4353827965996922093590) (lf 141303419314353)) (node (lf 96218610196643) (lf 9371810785588751548590) (lf 1135028616360984732) (lf 1794235)) (node (lf 12684992677) (lf 56630151028807) (lf 66528037642343) (lf 3211569)))) (node (node (node (node (lf 13423018121) (lf 1245208) (lf 13423018121) (lf 13423018121)) (lf 1450033) (lf 44535120453701) (lf 136905372803303)) (node (node (lf 3246879172297385738248) (lf 138550948364346) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953558553) (lf 13893198023) (lf 62129856929871)) (node (node (lf 106113677910169) (lf 139653278580836) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 48933972287513) (lf 8121131093)) (node (lf 3837174995301750325284) (lf 141300197728441) (lf 7181475939) (lf 69826908110910))) (node (node (node (lf 84672462880915) (lf 1376296) (lf 84672462880915) (lf 84672462880915)) (lf 1080961229026328744) (lf 119311039013061) (lf 9150666052579048063176)) (node (node (lf 6789122479188201341064) (lf 119860189937736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 131955422757064) (lf 140203907735727)) (node (lf 55528357437477) (lf 9298023808194401632412) (lf 1117012018962432152) (lf 7986798647)) (node (lf 128104984289445) (lf 1613893) (lf 129757943210180) (lf 141304358904001))) (node (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 4279896855820162596884) (lf 120410416439491) (lf 59930565189677)) (node (node (lf 6241361947) (lf 136353669906516) (lf 6241361947) (lf 6241361947)) (lf 136902151184553) (lf 121510330671253) (lf 141303419363565)) (node (lf 1026915284316102818) (lf 106115691405471) (lf 68725718556749) (lf 136904768684216)) (node (lf 1053944579064430763) (lf 125907840344261) (lf 128108608413863) (lf 3195149))) (node (node (node (lf 87421443301523) (lf 128655075131446) (lf 87421443301523) (lf 87421443301523)) (lf 4353710855362368028694) (lf 14027432133) (lf 139104396091621)) (node (node (lf 10805829787) (lf 131956025983066) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 122610110881943) (lf 9445818464107209818288)) (node (lf 127005338443943) (lf 9371806279240076607646) (lf 52232909938719) (lf 68727262249020)) (node (lf 3288719399) (lf 113812943986883) (lf 66527500754985) (lf 3342673)))) (node (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 48933166964745) (lf 136904835915945)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 16040714439) (lf 69826572574799)) (node (node (lf 105563922088088) (lf 138553901154406) (lf 105563922088088) (lf 105563922088088)) (lf 139100906021037) (lf 136903762043093) (lf 8389566517)) (node (lf 3837174995301750308872) (lf 141300197630113) (lf 6913024035) (lf 572022031244836926))) (node (node (node (lf 46730922074131) (lf 131952670539816) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 119310502109321) (lf 9150666052579047833768)) (node (node (lf 7969822190145161576584) (lf 128656283091016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 5839151171) (lf 140203773452495)) (node (lf 10773348927599370608674) (lf 35738356244535) (lf 14967087323) (lf 545000433883349048)) (node (lf 6789194545579406164104) (lf 55531042021443) (lf 1062977070777794724) (lf 141303956250817))) (node (node (node (lf 810733705035423890) (lf 136351522422836) (lf 810733705035423890) (lf 810733705035423890)) (lf 101716973625493) (lf 1053955576194228418) (lf 68727060930637)) (node (node (lf 12684861595) (lf 1753174) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433594024) (lf 120960574849172) (lf 141303419363537)) (node (lf 1368103) (lf 140200686117039) (lf 139103053766869) (lf 2072811)) (node (lf 3288703013) (lf 1026932878649893058) (lf 127558852591782) (lf 3211535))) (node (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 15906480325) (lf 139104396091565)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 122060287959190) (lf 958563)) (node (lf 127005875298467) (lf 292768064398032928) (lf 69825364418591) (lf 563013732344234044)) (node (lf 7449600047) (lf 127007486189767) (lf 62129454227497) (lf 3252619))))) (node (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 118209782210711) (lf 119859250413626) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 14966841503) (lf 2064508) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 48934106603593) (lf 974899)) (node (lf 1035927981531660455) (lf 106115691389105) (lf 140202699579551) (lf 16980353213))) (node (node (node (lf 1695903) (lf 100066832859176) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 119309428007063) (lf 128655746220096) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 11476967587) (lf 139653681234026) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 136903762026697) (lf 8121147495)) (node (lf 101716705222823) (lf 9445602264933327044768) (lf 3984965149814424109092) (lf 17114718399))) (node (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 4280059004650550607940) (lf 9372026984762365821102)) (node (lf 125905692565667) (lf 69823350956063) (lf 14698504347) (lf 141303956185305)) (node (lf 8560118009301034107016) (lf 112713432342723) (lf 4353927054535982596166) (lf 1157563659344281792))) (node (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 6241787981) (lf 132507057873101)) (node (node (lf 12684861589) (lf 136353804124246) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 52232641372183) (lf 141303419347153)) (node (lf 56628540153895) (lf 140200551833775) (lf 995415378645057692) (lf 2089147)) (node (lf 11879686309) (lf 47833655337027) (lf 66527500755045) (lf 3178789)))) (node (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 1035945575865450695) (lf 136904835916005)) (node (node (lf 963870386419859607) (lf 128655343566906) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772813337) (lf 14027448519) (lf 1957999)) (node (node (lf 35736342732825) (lf 131956697071716) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 48934106505241) (lf 531488534281470002)) (node (lf 31338833174565) (lf 141300197744817) (lf 1144036915530023070) (lf 1153060608667254972))) (node (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023577) (lf 114912791199944) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 138555109113976) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 1117012018962530504) (lf 8523800663)) (node (lf 128104447402121) (lf 13624713411) (lf 130307766132901) (lf 141304359002305))) (node (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 2213861519564692815892) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 126458065109076) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 121510599237829) (lf 508967238281003088)) (node (lf 125906229469349) (lf 69823216672799) (lf 68725718605909) (lf 140754200363224)) (node (lf 129204227498147) (lf 125907840311491) (lf 4353927053985891008550) (lf 3227907))) (node (node (node (lf 47832447000599) (lf 1490998) (lf 47832447000599) (lf 47832447000599)) (lf 4353710855362368127014) (lf 13758980293) (lf 130307900350637)) (node (node (lf 6375596059) (lf 125358956118106) (lf 6375596059) (lf 6375596059)) (lf 12819341499) (lf 4353854988144777674774) (lf 9445818464107210014928)) (node (lf 100616656707747) (lf 9371810785588751548574) (lf 1826911) (lf 1144052859522465978)) (node (lf 15906218149) (lf 56630687899719) (lf 62129454243913) (lf 3277117)))) (node (node (node (node (lf 13423149193) (lf 125354526933016) (lf 13423149193) (lf 13423149193)) (lf 35737416622121) (lf 48933166964805) (lf 132506789404873)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023607) (lf 14966972619) (lf 62129856929839)) (node (node (lf 106113677893785) (lf 128658296356966) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 66526426865689) (lf 8121131061)) (node (lf 3837138962656239321096) (lf 106115557105825) (lf 6778806339) (lf 69826907979838))) (node (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 1080969475564880044) (lf 128107132035269) (lf 9150666052579048063144)) (node (node (lf 7969714099905612644488) (lf 1638472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 5839167571) (lf 140203773485287)) (node (lf 55528894308389) (lf 9298010295745849426076) (lf 1117012018828214424) (lf 7986667575)) (node (lf 128105521160357) (lf 46734143692867) (lf 129757943210148) (lf 141304224751857))) (node (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 4279914870218672078868) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 4093878293) (lf 138552693194836) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 120960776315076) (lf 132507192107217)) (node (lf 1026919682362613922) (lf 106115691372719) (lf 68725718556701) (lf 1153058409375531192)) (node (lf 1053944578930204834) (lf 125908377215173) (lf 131407143297191) (lf 3244301))) (node (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 14832771277) (lf 132507057823949)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 119311441649815) (lf 9445818464106941382832)) (node (lf 127005875314855) (lf 1581121) (lf 69825364451407) (lf 68727262117948)) (node (lf 4228259887) (lf 118210990497987) (lf 57731273269289) (lf 3277149)))) (node (node (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (lf 11215908654132681343016) (lf 3837319124235667931144) (lf 128108608430249)) (node (node (lf 88520954929289) (lf 119859653066816) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542185) (lf 16040845519) (lf 69826572574767)) (node (node (lf 105563922071704) (lf 139653412798566) (lf 105563922071704) (lf 105563922071704)) (lf 139100906021021) (lf 119311441764505) (lf 7852564565)) (node (lf 97318121824421) (lf 7121298999747529801888) (lf 1876069) (lf 17249067247))) (node (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 7969822190145161560200) (lf 131954818023496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 5839151123) (lf 140203773452463)) (node (lf 95119098552483) (lf 69823350956091) (lf 14832853195) (lf 545000433883217976)) (node (lf 8560118009301034123428) (lf 46734412161093) (lf 1892455) (lf 1157564759124410608))) (node (node (node (lf 954848893111279762) (lf 138550545711156) (lf 954848893111279762) (lf 954848893111279762)) (lf 103915996881045) (lf 1053962173398221003) (lf 68727060930605)) (node (node (lf 14832345243) (lf 125358687682646) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594008) (lf 990910679573102740) (lf 141303419363505)) (node (lf 30239321546787) (lf 140200686117023) (lf 121510733455517) (lf 2072795)) (node (lf 11879686315) (lf 1026937276696404162) (lf 1071984270166769830) (lf 3244303))) (node (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168998) (lf 15906611405) (lf 139104127590605)) (node (node (lf 12819095707) (lf 1884262) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 118761685827734) (lf 958547)) (node (lf 127005875364007) (lf 106115691421881) (lf 12913148743045081579550) (lf 17249050861)) (node (lf 11879702699) (lf 127008023060679) (lf 66527500738633) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2438390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc582498d8e6e26325adc21d03352c26285872316112d6610e86d096af19442d24b55896e131a5a9c6930f252d462ca864d0b492d3e1da84ca969b0b3c3a84b4b896e13225a4c5f90e852d1e25b870e968b05f42f04b4382fa17725a0c4b909912cfe1f78b3d8d42171a594c71916512cee1e184ca96730bd459bc2b904c12cd63898b338e4e179c39d4b318d421722597c2b307512cb6158874287cf0f042d143b987720f9c20f4b2b867a09c2594c6510ee92c9e30a87b70ea12c9617a826096471c4c590c5950c9a17e42d147cb90021f2a58fc0590a5d1f763ee8022963b0f942764b1b80de09ca58cc23d04e12c5e3508b158686268a589c04104a52c460228a14961f1c9c3a0497f854608fc17b897e961b187c2ec47d38fa60062585c2f50eed2c2625b804509912c1e157873e960b0fbc2744b03808a094a580c64f0ee52bfe1e185a2931301fc4c44afd867e1e6257dc59515f319442d14333875e11bc1f043318666006c1984af7824a09ec1324af585762bce0bb81c493db0ca44f64af188f211d42da4aef8d6205ec2ed4aed857609fa558c40715612bae062854895d311ec1ed4ae7880a2b8c2ec85030d621abc572c08700552b8e004840515c3176456fc5dd0d62060256ec8b715b7148446e4ad988f60f82568cad115b220b42fe88b895b318242fd883695af1ac437b4ad195a2243a56ac8eb0a3a2362569c23d047e218c3b3887c95a322fc301883c959f2b3c45d860310712b3e2f485eb10592b3607b810307492b2e1ae86b50f552b2635984ab0ded2b1e1928262958b0ff42ec4ac38d5a1762560c60b055a1d0a55fc51f09fd269635889a4957b185c2ed4a578a1a295a55dc50d14352ae611883a0956f050455ac16d03852ace0b7828295631abc2ec4aaf8e2e1cf2556c5e30e792aae3478792955314143a14aa782fa0a0a552c72b0e792a8e394873c9543182c3a14a9f82ba09ba54ec6010e792a6e1a187949533181c39e4a9785a21d4254ac15d05052a4e292875495230d0c1374a8f8e622a2a546c2d10ea52a2e1a187969513053c31285b6950f0cfc3cb4a858e52166c2f68a8387de171a540c2a9145129fe392873a94fb1c9439f4a1d858e28724f9c2c713e529ee2f6874294f30c441304a77858e08c41cf4a75853a1fe6395873e8fc71fe43e8c0230fa21f8a4e0c71d138129ce19d879694e30a243a94a6f875a102a531c72d14c529b615c875494d719dc0104a698bea1cf2533c56f14cb1c943cb4a638d4e1e4a530c72d14bf1a643c94a5d864a098252dc3d70b69296633d86f894af1ca439d4a3b8cf628ea52ac35b13ed294e34c8a518b26171a2d5c5930b95169e2d386fd0b55293e1a88280949b05dc2ed4a4b843a0672524c49d0ded291e1ff85d8948b08340154a438c2a1d3a520c2b90ea528fe1658752947b15bc3c94a3b8cfa008251cc71112c128de34c8794946b18b43a74a33848a09ba518c56f0f2d28be31989e4945b1cac5114a2b8f2e122c3ca4a298e2e1cfa513c3d1144b11341d94a238e221cfa510c69d0f25287e19282b30745287611883a694371ca439f4a198ae61e5a50bc3d90041285625b84ca94270ae41404a1185f21dda507c3cd09ad2836340802094171874504c2d50ea1281e09381d2940b10142814a038a3a1d52500c51d0ea527fe0bb828293fb0b2c3a849fb8a421d3a4fcc56f09f927de159828093eb160c28149f384620ea24f8c68f0bb527be16a8231038927b6193802093d70ad414149e98f721d4a4f3c3e509fd2796167875493c7053c13049e18f72277e15f875084b31c8c12a424f849e1c0412c49dd8f72276e15f875293b30ffc4e449d78c1e1d3a4eac5270e9d274e1f284e893a30b2c4e7c7bd0ea127361ff85dc93971ccc25d857107e213a24e4c51b09fd271e15c8282938b0ffc30d85dc93871c5c3a049c1847e0bfc12849bf8e3e0f0c2d449bd8b2616924ddc3d909a626e613389b7864626d61908020936712e438749b18a3a13f24d7c5b90b6e11f433c8020935b16e42db847d07b5268624e89a093571afc24e802a93531c5439d49a782e218742ee49a58d5e00aa4d1c7250f292686108802a92eb1c744ba499f8d2223fa4cec1670b91266e4b088fe933319342d149978992265640a804510a525ae4b58002932700dc12a499180de09c24c7c16704dd263603784ea92b7256c482498b8b7616d431481528f93000c09c87c89313148c27f47dd8fba1f5600c87cd8f9a1f524c3c6910b912616151895c9307000c3e4c0190f921ffc3e949818fb61ffc3f946738a0a1cea338c6730ce200824bfc71704a125f62f6873a92f71cc44bcc3490f2925de32d8975860a1dd24b9c3ff09f525c61e188b692df1ccc2e3496d88aa0eca4b5c0230f9620043ee49698fba008a4b3c2970e792596122870e8e8b0b0405e47438e8a1bec3a1496380fe13fa4b0c5ed0e4e1cf24afc1770bb9257638985f90e79256e49c88cb12b31c5439f4957828209924aac05909b5254e1eb8951829e16e24a7c8570bda216a4a6c2a310c9252e43282ad104d252646785ed11a5251e46e89458a1a22da4a1c8670a1a21aa4a0c93f10ca0a8c422493f85220a5c424493d9276244448d85e5125124ee49d890b0bda243a49dc5e70bf2246249cc905119624de28488dc926b1cec38987151199) (q (ReplayFast.packedGroup 6 0x23b468dc57311b933ae61e8cea9a33136c1d684fe9a2f16142c3802a9a2b124424d84489a270cf417c83789a231cf447e86011069343e21a843b0de5343602d832304c5342e68588270562201a685c29d0536200a684c8750ca221c2683c73b0e4a1cac43e4d0587b216ea681c20b041e04aa680c17b0bc133fe30b85d8987330e439d4cfd8936125c1d94cfb820a023a67cc50f13192cc62cd872d166133de6758c3d17421cb44394cf5867e0d244324c3d8f2e2e8461e4cef99de33ce4938651122933c65d0887716a621d2677c92719d22452676cbf115f133ae43f8a8f10c533a62ca85a299bb33744908651121d2e863988ba08b1b00942c845898b1a009c2c44ce7820a022a672c90519c722dc28c881499c30f242214cd999b224124cfc99f1201337e66f8827052a200a66fc2ab0526201a66ec64f0cb6243266dc81300de21b266cc8dd0a222052668ccd11111335e66a856b09ad335626d80e909ad334e042828099a31dd4667c2ff10a5331e0028cc6999b007406749b3824e26ca551c6071545332e40282c51089332609b89c0998f014c662c26504c607b40aa4cc38a4e330630d875496d308fc14f8b68997f0cf4149837888b311641d94cbd8a4e32ee3138754981f1cd440049b383c2054a400c245067a0a4c4c747ff826a26f23fec71f13651fee38f8c0e8fd7141c5ae47e98e2232ca3e7c7fb0f9d000e3fe80028fb320043f447d78ffe1faa00cc7d700311f3e3ec801880071f3c0014cb98bda178c2fa883d029e17cc45f8cb787ae16e24d9c5951365303e2f48c0e96c30aa45b049778e3225da020c71d008132d639b8c2c950b1a445424cb38e4a1cf23abc2d90ead31162f28c44986318446184c1b857a306a5bec5eb16f92b2e3da8aca9963189c5b84caf859629e2623c2c7188d2fae2378bea982f306460b4b1d84ea09c40ae870d163a177a656c011017932ae2fc873a9953129c2214ca7880e1782652c3ef0ae612ec5f34ca3822e0ea2650c49f09221bda64fc6f109261be264ec98d101d326e19d89a299330b543de8c54992f068c2224c95802202fa649c5730f25324616a8c54991f0f542dc4c8d8d0a1bca645c14d0b6d322606c83a2990f0f2c1d94c8587aa16f23edc4bb118d19a633386690041008e3ed802299070fbc5c2404180820c341294c818ae631fe25d84e898fb193c3ba4c7b81f60e9a63ac23d0e6e01bc63a4c798c521d523e5c7cb00051f3600c87cd0fd91d5e319852d0ead31de00880b498eb0a3c1394c73825a0942638c00500660bcc3b581d298df0e7c636c2f50ee931ae07d811882d31cd40b4859d0b9131a62398688930326040114c6787ee13fa632c6330ea9318e1e585b498c315bc27d4c5f876a16a262ec3f709f5316e148895c98b303d406c811898af24e439d4c558c521d42629c65b0ee931461d383a101c60462627c63316e1313631987569897115c1d94c4989762322623c14f14f129ae1ea85b489cf139c13946858cf229aa341c683003e1a12622c5930e5a1a642e44c4382ee09fa620c5fd16b130fe4bd8795187b0cfc4324c3b98761cc439b88ea987721ac397887c98731ca4395886a986f247c39788e0986b05f41434c33803a006c3434c3187fa1772617c6ff0df630b21b7c103020e26c21b6c36f004a0db2616c06f0a1e13b2615c83512062424444821d067e0de2614c095106a003c45b4c278812123c24e86f2984b0d8c4d04c238ac615840104c21872a0e1413f4c1f820e0dc260ec26504c2039c02f4c1b86b201ec1404c198eca1db444b4c1791f61d9c4434c158e6a166c3874c13911e0be44534c1188f212ba607c59315fd30362cd85c89817091419e826e981318bc5a64c07828616da602c71f098d300e1228c018e6a263a5ffc7350e1d2ff62908a3497f70a345b54bf9847e08f44314bf78e461c844664bf58a3a13625f9c4bb0e1d2fc62c98595122d2fbe39b89648fb71ffc3ed4bed847e1c3a5f5c3af08b91f9628489a88fc31c4c39d4073804601cc3f087fb0fc92fa611f825097cf1ccc2744be5847a26425f1c7b10e9d2f862f285a297bf1c6c5c84bdd8e3e2bfa5edc2f90ef12f6638d877297af1cbc3c94bd58f661d4a5e9c6510ee52e2e17f8b8a97a31ef45214bcf8f7a28fa5e6c51b12e52f2e3888a7c9793014c1314bc7829e06f25e2c007080a02242814bc38cb62bfa5e0c2d3073d294e2f2872d14a52efe0b885da977b1a3c3ca4bbb867609fa5dcc60f0bb52ede28c8742976b00cc27e4bb38c0a144c4d44bb1829e184c2dc4baf867e1e525d6c5950b491f7e3ef80229757181439d4ba986761e725d3c60d0b692e96282874097471a843c94ba186921e5a5cfc7130b492e7628284ea8efb0c1438e877c97370f442da85d107652e662a58a10972f12ec4c64b95857e0e9a516c29714592e4e00781989723196c3b94b8f80b202fa5c6c30517171c743bb4b89858a02f25c3c691170b166c2e349e780ce279a5c1c05304cd2e0603f8abe96ff0b7402c82e296fb1c8409b89bc96f704dc2d44b798a4a2a325bbc72d0f252dd632585a296e70ffc30d852108912dc6290875496df011412a4b6d847a1c3a5b5c71f16d304dc1284b67843a0de25b2c1370b4d2d8e03f82bd01792d8638a85170e812d7e03f80bc960f1c5428b8b06960b1ccc5824b5d8e66) (ReplayFast.packedGroup 6 0x332447e4489891213a26d9cdb313be23742f18dab0c42183c48188ff171615542ab8ded00461f4c32f821b0da137b62bd8a629bd720d41a484c110de24141538a230fd2256c28b85130bea205445b84c511fd37a62ca88589bcf216c34c88569bcb2164349885a9bc71a3c4bd4de18d261e526efc617148d07260e48ddd8ebe241a6edc6a11201376648186931201375e6ab84051359074609481d093f309c43cb806713f137561ed85ba9ba714b46b34dd1896e23aa6e7c8af067a21f26e6c5251a9d372e6e285031b9316040154dc78a460ffc27f4dc5880e00aa6e1c709137d37064718d2d103536fe2908d469b7b1a644524dbb914e1a4c4544db98b2a238a6dbc2d7057e201a17dc15d166104ce17d813317d136d62968d469b5f18843a84dad896e13aa6d0c0fb074935ee30685b69ab704dc5f44b8584a61cfc01b850509b12516543889a8393072442944c587fe26220e4cb85128a241c0e48905119620d46d088fd054e13142b7873f0a0a145c2898815116e2ab641a873d0bc617d430388ff12060ffc52386750d62177428085b7024a01fc0c044c5919623b441a8da111fa131415384b9047e356c12a812d155a16e41da84cc9ab7232c4848045102a1e5c5d0833b067e21bc6be88a0898b20d411f854b054e1cf439f8607098a240c12986751ab5350e35585d883932e1446588ed097220d44838909128a36b46a18daf11fa36cc40a80451af612e40e484c88a9b1a4c4bd41c9847e094c17e85790aee153429d81c89b6714943a787530c1e0b5c16288ff1b632284176cc0f10dd072611f825502661f543ae896912020d2c0e482ec9b5f20d409b8dad047e09545b48045114234b440a4dad85120a943a985251029350e6a18d6f11f935ee28285150e9e189c45b4d6f9ade35ea6d5c60f0c4236a647f86991205350e6a189069b4b1a644bd4d2d8a4a34b25c2c945170a241c41a88fd10a636946d089049b4b14743a98d9d1b4a369e3ae89009b4b0a2411f89091b4a228415f886f17420d24138856f00ce26c26d2c90905ce0cfc17b879518561a8469e4da3950e21226d0c2a71539367e690873c9b3b14743a74d978c1622e26c5c2a70e792e164a28b851b1615bc41a890510a60a9c6cb8bcd1b21365e48282a71b2e22da6cdc51f1b3301fc27e4d9382ca05844b54d8b970a25146c58931108621841538d9314d2247a6c9c843054e364c6c688c51b2f182c39e4d958a3e135a6c9c2a71559362e5c28945120e20d448288530eba0a9c4808d8b1b2329a447f4d8b955a1e5c3c98b53067e1a3c48188a1148e362a6c7c07f00b936365e689d9148e127c082858e9b1719d455885b51b0a0f6437c89ed1b1308bc611878e9b0f16e42da81ef02a5361657884ae9afb0af4688c07f05012e164a289070a3a1d3c30786210bc634442b784fb07ca2e14496891f0eba2e1c4934b85920623fc3ae8699170a2402688c51d0e9e183c3108d7d1a2221826c1c167166135f628e874f0c421d4c6be89089b0321f460788ae9afb0a241738ba110de0afc45082f71855356e17a878e9a231e4c6ad8b530d4224624a2cd11128a241c6be89391b0224c44218d1f10c136066be89391a3a36043ae8d8510b21e5c5d0879316a60cfc422868f0d42216c4248d8310ad36166be8835120a0a9c4ad4d838cea1bc42ed85b7045e05f40a94d818bc635fe39d89049afb242468e8d6f1a3a35ee3cb8ba1067e21bc4ef88a09af3132c12a83b5025a16e26bbc1811aeb002409289ac9ae712dc2744d719196141c45b4d6f8c1e18846b4c90314be23fa4a2cd11128a241c4848d1d1ad235b654388a09ad718842db4d698eba24045d188ff0c1e277c6954d678c4e1d3a6b2c21d053e0de26b1c2d70eb135861a482709abf12742044d5d8eba22f26adcd5b0d321d744904d5b8eba245a6abc60f0bb125166888907128a214a6a6c60714fd2a8e2f18a7e928b242468e89450f261a3c3ae88e316a61a844728d4d11c1251668e8aa3128a1e4c347875d1076166c5a988391a9a20f24a2cd1d128935561e883b2954708fc4a28bf3106525166aa82a70e7e1cf455189450bc6240c1eb86750b6935563c9868f1aaa2d4c35089291236353633a860d0b6a1bbc2ec83d707b2351624784ae9a2334746a2891310aa245468889110f2e2e843c9833f10e2228c15f875d0ea224345a986a1121e18544854d119a2220da6a2cd451a9a217c4978d11108135366a688e7106234444274d4d90a635346ab88331a2223da6acc34d06961f726abc23f17e535362ca8d4d0b2a34446aac75d124534461538d109a8b34746a288eb11d220c44278b69113a1d744718ba10f262d4c43586a111ca0afc6a988e09a8b351447d883310a223e45b4889f0eba23cc5d0879316a621b435088f5057e23c46a9c6150ea1351625d8d449aa314ac6a7c2c50ea535363ae883a9a9714ac6964d498a4e351e30d874e9a8b241c4298d43847e35063ae89011a7f16543874d3d8c2a23fa69dc797121134e63ad89069a6f236439788c69a6b1cbc46d4d33922a1cbc46f4d3191ba1cbc4844d2f858a1d42696c2d70ea534ae5d0886e9a530afc1404d2791c61adc4704d25906a0a9c4294d239a460ab415188249a4720ac15388489a43348414d82a7108934864128291104d347e153873e96d30bdc5b44d1d9212))) (q (ReplayFast.packedGroup 6 0x164c4b7c3ef12dd39fe14a8e7d8e6e264273dc0fb02352eb6348896e827304e45d64e798cde19b40104e7785a239d602c82629ce71ccc2764e6d8e6639b2738c3ef196939be195832d004139b61f78e6b8bee172a70fc4b70a16387a734c3ad0821399e03788229ccb053c2db4e618e320c1414f81371cc1398e2fe8ce89c531c847144e618b4a1c2c1284e5f85720adc66c4e5d829e396e337866d04c209943e4c0e7004104c609887c89cb31e545ddc15d177510562c985e50e5a1a6420a85c6988b0ae413f44158d321cb43c98487082a1e5462280f30bca164c32d87190d9e008c3f985a3090e119425144158d3217942c9865b0e321b3c20a85a2988b07ec6224e578e460bfc1294e55859229e2729c7b31a59394607e8088848705dc16181c2807700ec12182529bf31ef46fc4e4f89b2136c0758a16936b34344da4e4d8022111a4c3c59b130d392e2d785b1090139261e9853a9c8f15dc5314e458d56176a721c4ff093629ba720c5190a1e239a71fc49d14dd11ae09b83c308d538f61ec8ba69c7700bc02e4e39893e1b2271bc22f0de938d628b8a809c670aa44014e3183d208d2717c60b0fd138b61508b029c5710a41d683dc8fc70d2451b457f8fc615fa714c13716a1389e3c98b530d32245a712c5130e75388e1a58e1a941b19fc5064a5394a6246a710c5951331387e02284ca944328844294e1d8c2a1d5270dc69f0f29386634789a29c2f0a245114e158ebe2142709c5231b3138162ce81610b91380e1d7846f07b932de691873c98a738141c88d109857189c65b4a218082242249bc3d70a77146c26b40ef8a3e136206ac55d09b101060778937106a30ac48380410f7a228414f82ff0eea192c5b489c111fa04b46b5404181de24dc6158907106a240c02080d511961e5434989011716153c175c76911d903563cb856f01aa0a94146881510de366c68e82ff1c0503563cb84c105fe03545c5823f0a760baa020c0ef126e30ac4818907106a01044658a2118a620542b7834910de0bfc5c587750aaa155c32f8d591bd615ec46e4c5385fe08fc7074a21926e03bc615890705fe232c5c587750aaa155c5104b138a5a32ea020c0ef126e30ac4818907106a314c5c5856f05fe010440a852b16263474701c7750c9e1ffe3b4890080830a9402085770aa6154470187fe80830a94260804098a724dc0778c2b0f860d2443782bf1206241c1a4886f05fe1e4c70988150a561d546d58c5311f9384e41a87930d3223fc66188b70c121a3c152800f199223f46d58d570bb61d541f2817d0a0a361c1da841e985720d417387b90f6e228417b829f185538462db85bb0c4e0f6a707c2a51605288632f8a211ab138361eb84da9be726c45fa802f1be5382e28e8e098c1e1d52703c61b148d381603f8525017933062968cc0971301fc2928b8892e714844b94e0382661f52700c33f1acb0bdc6b24dff889616d422384791bfb123c2584dfb8a4e0ba26f9c51d17ea135c668805d075a152400e8769092a117249bc937120935be33285b4926f24dc41a82a71ade37cc4654d6f89820a9c6fd4b858c1a19d42db4937847e24dc4838835120a0a9c5c2856f1ade20546ee8d1d1b36147c4378b1309fa364603382709adf15bc48282a70ebe34746c88093120a2f346728a80970b241441a82a7170a03ba6b0c1010069356e0bf85e09a3f05e413f4cd181b600c402e493781de241c41a8905054e24dc5c2c797067e22843dd8b85120524de41a88cb126e145c68f4937926e03ba659c611148d2c4e1a48aad9b3221ba49bc8150ade20d44658d1f0a0a24dc28988b71b3221bc4bd8aad11421eec481869912e623fa556c835054e2da455688fc85fb08fc17e8b12970b181c65947ff869a0d2c4b446638cc61ffa3fbc2451ac103be0778852839317d43f440ef921220d43fb82a5054e0a3407781c911da21bc48288151aa237f23fbc83501de07246688b850fee232c11f82ff04a600dc5c5854b17ea34743cb47f78fee23b25c2c8ed120a2e146fe4cd191da0d2419f886f1142334415f87f711961d4c28e8d1d1ade37ba668c2ff17d204b44828d5b11fa0b9c668864b0fd2178c2db4dfd91961fde2a78b8a8ab3039405f40ef81de2422235c5930bd616a2077c0ef0a72072441a88cb0fee0354153829f054a24146fe88a081ab08fc17f8b8b0eea11ac099855901aa0baa3fbc8cb067e22843fb82a7054a24146fecd4b10291fde19f88a1119637ec4828d4b102a010611f82ff17161dd42358133008215662ac87cf0fed37ee4658b8585fe08fc5c5854b170926f632d89bc9bf318844ef4df78d42246a6fac51d0a5620426d9c3d70b790ba61eb84d683f30f4426b40ef921207246d981f90f2e08fc17f80ef05d507e66fa8795047e0bfc0fc82e89beb37d441a8df7053e2284146886f05fe1e54515802317161dd42aa85570fa6198c47e8dab13bd37de5158023171615542ab81330fa537d641a8905054e37ce482883509821fa439f895b0bc617d430586070a2e23fc45b8903102a371c5588a4700fa37c6358802a9bd714946cc4db383920d341a4834b067e37ac41a886f114237c415288151a5a2054450886f05fe36cc47e8b8b0aaa155c46e87750cc6196c3e98903004622844ef86151bda23fa6f8c8a1047e0bfc6f88b03102937c641a8db31bdf) (q (ReplayFast.packedGroup 6 0x440e24ff7841e00aa7fac65b16f93ade0c58ff49cc70a9475b4dd78c9a398a020c24d008133b63968ba297cb183c6eb4b3d8c8233b24dec28f17c919562f289bc8273195409c46c38e5a2cf2360c0db004115a636080290d8515962b2801d0ad13fd63c88a209fe7196c3684f598e323d625e1c5fb1785395e11f8e5680831e440204eaf847e3aba70fc7231c3d3a7e1538e9e9baf32cc6eb4a918e622a425f2c73717c93ae61508eb887d71cbc1f54bc78e2e2f1a4dec719137938f633b8e3c82731c8409c4e0f8e46383a59ec59b1679198e2f586629fe31c645e94aff8b2a2bfa7f7c6a11e853c963588f2494331cbc50c4ec78e363b1a775c72f1dd5286e38a8a1a9d470aec75141d1840e07427bec4951ef939460198e509fdb111c247844a958b2b140154efb80663bea7f5c04d00693fa61628b129fcf0f5c26e4fe585660d6c13f4fe3869228ca7f0cbbd0de53f7e002814918393f761a1816704dd3f6e3c187c29fb3059c2cd8e6c9faf003c155819c9fab2a5c2984fd380b213727e8c36504fd3f3e03f82b705053f36002805c96df1c8c5b74fcb983a3d8c0028f449f93001c0674fc78c42274265fc2f9197d3f163148fb89f8701647e0c2cd04c93b6e38e8eda9f7f053c7dec2c704c13eee5fa802f13613ee62958fb785b21d527dac7110ee53ece39887929f630d0c13749f182ba27c26b1c7bd1ac53ebe3d98d4a9f5b049c0aa4fab806e09a27d4c05904cd3e9e0bb8fa580fe0a0a7d1c16f04fd3e8600280629f3f0b34294805919293e76002812518393e6e00483e09f3301bc7cbc23d04e52f0e38c8bc29f2b0d6c2454f9386b62bb25a8c5f90e262d4255ec6ad15793e461648e749f1f001c02e4f8d81163d124e9c9d30bb13e2e2958e1c9f13164c2e44f87824a05527c2c2ad15393e0e3908a209f031cc42c985eb13392a763898a9c9eff1a4c6204f7d8762102a7bdc7311535264639889909ef31c4439d4f778c9e2d627bac305047a094a078c79701e213aa7b9c71b06123dc62ab87769edf1c6c2aa83bf098d3db62da85bb036e18f27b5c60f0ea1122e15d8c428913122c2444f698c12292e00782ab14953d9e17c8774890b121424586ce9ecb1a4c5d7495f8c26257a7b1c265005e30727b0c287035a0a020b0c16100053d7e33984d699571c446554bd98c9e2f627aec54f0ee53d6e3968bae9eb3196c2d14ced8e3233b257fc71f0bf62bfa7abc3430f353d561f28d429ea702fc05e802f01213d4602c84d89cd31124734844a940f0d44159801b1e9e036c07082f3073e1dac0ff8a0704c13d3e15982629e9b08c43784f4b8c5e3d2616187509e8f218c44b8d83111d3d161418ed505013d0e39687949e83001c02f4f3984ca09840738f389e7f098479ec3170632008279dc26504c216dc2dc80e708fa3ce60f880209c3717e468341f783ee386a79bc61d13c93cd616782d100253cce1088375004e1b1a798c50f16092bfe3268afe9e5f147426b4f2d88fe03ac0104f2b8a921db407a80d9019d3ca63c78f2789ba16cc1334f258c3219860ba85da87cf1c6433083e68cc71c643314f238f7a08bc1d04f2187f2177278fc7b314153c765e689d9020a022278dc7bb04621be278cc5db0bb20fe40be800a84df08f4145826e9e2f040c0454f1581ce0172789c69110b1300e4708c0311093c4621d8ae89e1f11f41ee4bad8bde2eb2786c1e9046d3c0e06e80ce87130c941c48f029e1703841d24f098eb61d841ba4f0781ca0462782c15504c13c0e0708262978f0a4455246b7858e2f1a1e2c6b70bc10ef61318267059e0552098c3c5077a04c2780c2bb06a2310a12cc04504b13bfe04382809dfb18bc3ac4efb81fa022a77cc57316a53bde30c8a4c84b3180c12c4ef58a962e32779c07f1b32140c291840a9de31c845b44eef810e0a1a376c3a3073e1bb43df4eeb89763baa12cc13704b21c2c4df4eed81ee0e9a54ac06715293bae2b984ea9dd3178c3a14ee786760a02772c3470fb93b8e07b81189dc31ecc3a84edf8f721d42121c61d04853b7610182369db70bfc3ba4ed9857a01fc5274a1b8a12286a76bc72d14413b5610681829da7083c0c14ed1856a0992091c1fb1da10486091812104a13b460fa83789d9f120c2524ecd876e260a58ec73716393b2e38d854f0eed3b263db8a429d8f12e42a784c89d8b08f41458a9e86070c0c12881dd06f13b0e28f84da9d8318642ed4b2b847a0a2c5954ebf8a9e2e322bdc30506f10fae2bd83eb09d13af607b80909d7718743aa4a2b8f2e28ac2bf4eb9860a1c745814eb7808a096275ac16718e93ace3de862d0eb10d3e0c085e080d71cc41a7806b04e1168638b84cb04aa16844e14ab98f762ae23f7c349048a39f23e7c26506fe099a187c7cf0fde0c3a758c5fd1c513abe0228e569d5b1c4439e4eab8e6a0a6c54c441b8d9e1cec20d85c69d53081411a4ea78a4613f2752c175044a084a751c17306ae0a12750c6ab1bbd3a7e38b8a9c8ff30a5c3fc4e9d8462071a74dc299180527e639889f89d3301f408d4e978386071c100823684b304dc12c4e9582ce1cd42e44e938a4a3a4616c87529d1f08740ca4e8d843a1a643684cbf843a32fa745c0450e46094a5d6c3ef0b362eb2744c4b71d0f142c4c64e85817e02ec07b811a9bfb111c6fe844a9d0712ec5824e818bd2) (ReplayFast.packedGroup 6 0x21c2eb8502801b43a41b49115010e0a0415a883521d20da488a808705020a240068727102a23fc3568ddf116e182c5db5061a0c21d0a88bc6ad0f6a1eaa88ac72911b9443e15a8c42994f05f401586bd194d43a639388ff0e5243a446e50eb856a27fa874d0eb21d20d9c88887a921d343ac14387270e5243a447f817f0056161446e50e9a1d60a0415a8289050e295400687290e7244340bf802b0d7a1eac3ad87c7222620c488790e8a22705fc888cdc50a05443e2f1860b15622b14459510d8e4e23fa885c44d094211d41d9510986460462883c4d304c944163038838a1d71c9c87588fea20703a402f4ecf883e3b3c2114c5d8a9e2c020bcc02b010a05e462e800aa20307140e181e7046d43ee15a9006a1d743ac0068b4921f6176c2f0840707fe00ac85f82890bc61ce487fcce50e8543f68068776a1f72d24875800d02fe05dc0158dc50b0a176427d850521ed43e660e805f0036055287bc5e321eb20d45968814a1e7176c0bf8ac4a1db079c11a50eb801a022c01780050e521c9c47088110e7243b4875889d06b6122c41882b121d143b65a485e321e622cc81590ed07fa00aa879c5e30bfe182c46f883121e30ad484050ef8c3e177a876cb491ab6178418f827b02ee3312875c729001a2044157873921d333643a150e7891e102286fc53509b143761198c26801b1ca4006807f11b9436e0a4826496931af435f802a81b309941318cc51c9626da006d0dd01b21c9486d82b714aa0a0c14089ff02fe05f41b4800b148a100c35e85d921c600345a48e7504ca33140f6875b0b620cd407584dc96931ce486f400d8e52016439290dd056e0a0c0bf80d902fa002c1408369148a100c8718a55113a27fc41882ad0d7a003428290e719fe0c7c4728b4911bd439e39c852e801b1c9486e82b713fe0a0c0ae817f05020da406c817d0016291420190e30e52295444e800d00aa046c05e50e582a23ce42dd400d8e5220c415686bd080617642f1800d002e33fc5ad88e4a1c7345c28150e187f6140286ec7270e52238439282b71a220da41b3802b0b0a0d6c452807f1f9e03646cc85030a0a148c20088bb001605bc560883881b31c9415b800500ee012c52a828305020da486e8f45006a03640d18264a1bb437439250df998a0c7c00b852f0175437615b807705060a041b48a4502ee2954025803501b243741fe8016a1bb012c03b803514aa0adc141828106d2291435e8177000a036400b85d90c22331206cc0b501b2046a392c7251211436e39290d98ece242286bc4b70e5e1c3a86ac8ef119a242c46f84b917cd434e10082348faf0af4527430380aa098a0c6c15d02ce3f3c438416b97ea3cbc073847d004104ee02b802082470c1409183790e3a0944181818d02d61f5c09d45c586861cc42e28794a1a32a5c546852d0c71433e3de8bfca19b147427d50cb8c66149c1618754a1930ad479c50c7a18e202c14b8806a18f0abc14e8864a18b206c15788a6a18705bc00550c18a4e18b45f150bf86ce42f60bf827ea177186c76f50b9828616e285bc7190ee942d60a082609abf176c6af85dca16700a468185e10bb6184420450b182fa05bc31e50af862a0c4c010431f8c222b1218ec31f063a00825bfc26116fe099a856c35104fd42ae41882ad113942a619f8a1882bf0a4c123815f1521429e144873ca14b1c6438e8854a1470a241328d20a143428441b85f5121542862f38601107129a63938a68a13f185c357909d87fa177a84dc6ad157a17641fe8a44a133164c2f385a296bf0b045af50978abe156c010509584ca0504005509381c639d2848c71705462582847c2b720ef016483b508d8eb61d7c47d4b578b2a2d5a845c1ed02b142261608d1080770a8401d50878936127c5a250858ca21fea841cc230d1142060a78e650b7211f479c4bab8a262eaa83fc92d068622a283ec86f02ce23fa83dc6fb146d41e638e8040954b0a5c3888aa4a0ef39d413289b520eb07b4839c0eb066941c60f881ef04d141be1648262a0db186c22284410a5a004a835c4fb0a06148c0444ffd850617747fe85daa0d3193c7b350679602245a4bec72712f9419627e9063805e0222830c5e30c16181c2fa88c3125624743568a4696f717ac2c9872116f5417e1078180a0bb001c00283e1003e056282dc005138e0ae40178cc4a0b31cb43cd505787ae0ba42da85b919aa11fc0f780209cd7059c7354efd85aa1ef477e5055892a0ec422d50538c3a176a4e6c61f139941460428286a09f050c681504d804a00a4204904b800e022a807c0fd201d412630685daa08f18442ed504587f613ea821c6a110b141063188ff8a07f0a7442247e790aa257442d47d78fae1f9a4b3c72b12cd40f611783a8a077020c005503985b2325281bca21108d40d620a885aa0672a3c422503182e62bb2817c171038540b630185a2a05705fc2ed502989362912813c3ef204b1a8452850238d423e02810c5071609407e0bf82bf04fd40761f78a50a0372c0442c5019908e09144225017911604dc414501585160a7c4135013803615b2808c8910cb6222a807c033019d2f862c98be09e27216c7898856a01b232c2a788eca017123423684b0a01301f427e500782e609fa802c11b023a038400880baa0071044800c447089211d41f04fff92ea22827fec10313413fee00881c69ff3)))) (q (q (ReplayFast.packedGroup 6 0x221425b8882a41700241ed90b1241548569069213804e002400287690a9215a4067801d07b610a421b84a0a42300240028549019e00741ed920f887610a427d520d8b6200a400487690c2205f41ed920b8256007c0ea52098eda1d9490185b10012178c31186250c1a0f6c23a8027000a0074067801f002e00a41b8875f06ea0cec3b4854903aa15bc2c0849f025614bc8f4815d04fa481c13091b7236a1e5c4988c190e222882903d18b070602f47ef5205801a1ccc48d51ff8eca47fa901c76d0052009c199800500120f8400e80cf0eca0dd419d8765240347fc8438548a3ff15242b7858123df47bc48451fd97e247dc8fdc7190b5147e64938933167a24528f9d1f717e242948f951f7921a237c48588b923eb0fbc36151f38b522cf442c8137107547c68528ceea36b46d461b88eaa3df30dc3cb51ed8e7647ae3888713122547a61c583870de92d5e38c8b56a3cf342c3a151e5924a478e7f7891ca3c3248c7f7891aa3bf00347bc4df78f2a47743f08df71245477648686a11215348e6918742a3b71c4468351d9926226a446c51d7923626a446751d5926a248c598891aa3a724c448a91d1801a1f828e7c233239b1f0437a51cb859e42d28e2c8c3238a24aa8e4c2cf04c146f648a871919dd409649689191242243c47291bd186e40928e3c8ff082a23f27facff510c147164748925175a24728e1c8e5123246f45f351c1918a23645ae891ea37f24b448c8b31124146f648c83ef117d46ee4868b31121530de3968c3697e32fc4486859b121546e649589251226235c3269178a36f24cc4928b31123946ce49c91b7126624bc46b91b3123946de49c88dd236a3de448251b58e6630da8d9c72d135146c60068e9ea35f05c42f051ad882a23fa8d5c92b125e46a64928b511225469e1308267059a017a8d2c92b125e24945918912a347233446888d3164623528d0c8e711be239459188e2a33f1c6438d88cca33b2374465850b8a1620528cdd19b0e6e1cd4470519b90d61ccc43951998baa04aa4c2c985125d465e00688790e6e239a8cad19510b92616006892b115a26144895195801a211442d8855127e25728c9c6911fe546463b289330ed224944958693001a1db444a876512661e544bd8baf067621ec24588aca31f157c5fa518d923a153c4784ac38c2a2b0a8c5c01d003e0cda8c4c71d1441461e05f8c79002d461614482af055222bc6868860a30700342f38f88a303188c52d517f829e0b1c13446a382ca1a8c2e4517d86ae0e9a8bdc2310c3207128bcc71f0b452d565aa84c70972236a8bbc3c7088a45d623683b2a2e700844db8302a05f0504817517188f626da8b7c625210145b62ec85e10c2606028adc0830a05452628f8f50a28f147c639805909b211ec6118e6f2287052c134510d89f613f4203807d005543be30985daa0c30ab45b34e3390d231ce02c8ec2965b0ffc8774aa9841a0602395c33308891ca668b8bcc801b0034395886e8e4b184482b400d8e5223748868725001a1c9c3d4836706d24444653827d22b51ea63d59149050e446488947278b0e16143d487a5228e00aa006c725221a1ce43d1879f001a2aa40bf8d5b217e40ac14383ff0512178c03f90fe801b1c9439387a10f461d6c04384fd05021414144800d20c22102006c7250ece222437d800d0e4a1c9c88687650ec61e8c3d0808709fa141414082890a060ffc59691430baa1ce438382ff17163b6c3258e3319ba31cc2db516b906a181c4814e33a22e0b946cd900c965b2094550884a955300343928727221a1e7c3d08dc50a0613ec2ec807f0a0a178c5548825165a2012554c72715520a9c7194aa98bc62aa28a3c17f050e451c27c8d00a2d300ac0bf9050a2cf146c82b51658daa16da8b1c07f057a0a12822c51b20891c9e393910ca2bf0d9c8aec3690055454626d8cd500b93b0626e809d09ad349e16091508e4f1ca4392915f02ee3e4c44e872522ba457c394875b11d205dc76088e50e4e1bec1829163149a31f469351638c2625dc46f515f82ee1ce48a1915f194e3b041b386bf186a122c2f084f922c31eac3ad87c6a2bf05dc8ad515d801a1c94394884f139a212c0bb91431d82216c302915b194e0d9c85f908905122edc402515ba286451c1b387a71b8a17828acc35b2111455e11281bca1c700ac20090e2a2ab1d6c48e51538c9e25d284ec6bd213927360bb89cca2a30da48a7c07b05093b063568ec0a29b193c76d514b880a002a8a4c0871691451e8a19051169244e400551458a2e144c406514386d23bba8a0c36106c600aa89fc2e5050544ee30985dca257021c1ac8286a22b0d641ab8dc499c344ec41185dd2256004c88a851b0792338489ed00b076544ae2ee85e3139a44aa88ad115108544ee03f8abf057a1014553800aa27310142f049ff857627fa89ac1770576186489a5137810a002a89acffd091544ce0a189aca2632f3428d849119c144be10186f4a25b35542d88f62a253182c894400d801a1c92895cbb7118944a628c8b2ca24f0214281512584560752891c3b5164544861ac83570055447e281827d223b26942f0511b8d761ae40155115918a14642f18b2ca1d31bdc37781eb046500368748369222a021c1438a55001a1d6c1b48587004a009c39c8763223a1b1488d511d8b0e0da439c911922371f1c3d551198b0e) (q (ReplayFast.packedGroup 6 0x5542b7859104c201fc93587970e0f1c1c39688cf1072242c42b8e63103149ae48a88d9118a24cc48f8cf30ff5473693091cd24d549b620a8928a4d7083410885e10eca0cec91d800d246748fc48451cda4c2083410885e10eca009419d923b001a4734919856f0f2e49a63b28908a4671d9493083330a92333421d863109f648ca932c8d70fca23a2925c00d196d33361ef83e3000e33328e6c765239a492c1b6524d886e11d41f1524ba4ca1d94930820d042217845f8875f233e0ed42f1924b058e098409685a911f9492e5f8833b076a178c31d843723d20984096924b2499499e2f1833b2476497c930863b087613ec48489390fc24922932c203042226dc1c284750de94736108875f0eca080c1ab926508ea4732932c75f0eca0f8c21b91cca4c7007400f8334a4c310a41d683de82771db409d51f18f2e47c292fd23d10fa1cd448f41b7828a07ca09dc13b23ca00ac1048a45036e16c40955243a4861c4438e885ca38349648e0525d89e61022921c92f0e2e217a8f2c10701fe490c2a441b78ed206da892c35704f21f0c3a94f83922a24cc38c924698b7003448a892d18b621f20dbc1b702762fac3b283b51f060cec2f191e5224947ee39085a8a3cb04b43af85e323ca49245f891faa24b04b43af8bc6836f08440db84291a0106de09d8beb0eca08341088025224a002400283b50bc60f7400e801f08ea3e0c067812d0a921d7c2b78d01081213e40db86150c3a056c4e3925b978e169c929ccdd24a6244a2d3c5a71116243c438854d12192f1e48a892716ae24ca0dbc75f041a0cec2f1925b0c7e05040db828324b224c443e8bc710c1496e10182110676178c30c86f502b61f041c28f9106ae33948e992598f2e495e006873110f144963b69124a4ab1e5c9235253924a19344955251a18e1cf2922c00d248a2452927c929122220fc6eb8922a49b245449385950b51492e2d4924992163fbc486524799de24ca922c8431f0a22ba892c13b224a16c47c192438ed22faa920ca211b3e224a91fcda90f294706421893110c20a9c8e052398e221c6c46a51c19086247c5348930a24b04ec8928437085210ec00483b507c20ccc843801d1f06007c00280cf0a921da43b291c0a327210c4998915123e249c457892d043a464a8e0c02b042204b4002833b0bc61d7c680919f17e248e41b691c10c66056c1658a3f070a1644131923f00bd48f6396873110e547060158d01025a00142f1923d17e2470291ecbf1233e04b42f184ff011248f45f8919f025a178c318815b247f16a44868837122a242c0c68b30a47308446808203025a0cec2f183572472056c3198631247d47068cf91c0a47f2fc43af919f247b240c91d800d0b5224346f08914a4774784498523997e21d7c8cf812d0bc6050491c862d0b52222c4868913114641a44875239a39a18da8e0c5a9236a233446f89151bee14248f0519fa33e244c38f88d69333244c49589991249449600483df07b616c42378f839f06421e08380ff0a913e0e0158a451be70824095413b8eda47043b28df3087610fc21483d707a61da4013802906ea0dc419d8029004e00143af84d92402421c9018f830b0204ea7c1c4d924061d7c27d813ba36a04ec892862d246e22544898f8310bd48de8528a21112e222c44684151121449691a8636827700140b782bb0506449409f813b011548d63189233a36a242442991e10e2e48be5108888a407486c02d81450041421e5a2908709321522900c0db019d37ce013876d00521d941ba8371238248042d883d924361d7c9138df30b021da490191f5a36a178c31091f4a407178c9178625246137ce3b4802700520dd491383710bc637cc8da9233245e47d631491c524061c745108881112e221444691f5111d480e901885aa45f18f4858922f05760a0c00a8099014a1362919c5e30c4a1884918d1b5245248b6916892f112a48c442f5229928e24126f9c02700520dd491383711b360054914922f1be64332917c63d21620aec892c12b224a06f2914c02700520dd491385e30c4a18849148549092a13ec282922d125e2254919885ea45b48b4917871110b948a61ba8d9b000a033c668801b09b20754282812b04fa140c1f29229245e24bc44a9233801a48c638b8a20a45f1c74916d22b1236224c76b8930a457003439d522990ae21843618858a44f00a401380050ed205f4095908703aa006c0678549092a12645a25201804e1db4014876506ea0024002833b07ba007423780cf240148968da90a51442211c44b901723f9488e490890f125620f43288b64a407215c4278859175a212a8e0c0090bc6480c2d891c1089e125424b8e1107b610ec90ec6110eca13ec90e521f843a1a44909c64f0da1483605d80bd01c2018a902c00d240a239a904c92f1256235c420887b123a1c5475552078e2230e283ed07d1069470690185b10eda00a401380090eca0dd41b8920d2412188470882bf003e484c2b785810ed20754095815d04fa1d7c8da801d0c4e18a400b8621000a0cec2f191c5240e098403191c10176141490f51c1a36a46748e092150e3628844408885111a485c910cf311011481e19d92070a0a46d490fc797238148564688b31119d47068e088eaa4131db4901802700521d941ba920d0bc6482490a8581243b1d7c8d9521b936e48661598260a42f) (ReplayFast.packedGroup 6 0xdd401485910ade0cec1da85e30b4e497c96445a78a3a494c2f1861d25962f1c2d3901725824a1e37d87030e62168c4384bc7922a210c5e3813710c149662b78ce1076a0cec92c9286a5973d4426c906300a6452c27f4ce199c2261495e856f076a0cec2f18cdd25931e5c7c152c194424a7685292c0a02f405c4234cdd8df6491c39788df11d2238c66e8ce899c30d5c4c2833b19c24a7491952c7805e3d12919d1b524654a7695c843b0a3a18d2670c357130a0cec670929d0c36380c2a4918524024ac401585d50ba6128423a84b4a53b0ed4484928125524a742a49185087618fc0bb89ff0066002c1d68bbd0bc14a761d78e030016187c9538cc725394aa6447888b11262c8c44852a785120acc94d929da48628828c2d2a90a9133861ab89850676366c95c8bcd1b8a147431f8e030a06449c15d81770a92403c00585e11a1a1a3c94e87951262208c8c28ce0a53b0034449892f253a2172821d04310ad47be48889231182239c813891a937b21ec42f88e9137a20828f2c87d0522218288fc2b319893fae8f187650702261409d911f06ea00a410882030fce4a5c37a87bd1fd6134c9534feb8ade26141ba80290b220834108833b076a178c7f5925f23c93fae2f186170c32136490085e1075a002c27c8feb00a633948e9511fa3c61d941c0898502760cec1ab91ef223d4b16350879ca5870a9466452c192261c8442f52bd86ae3722511c00d144547be2b792bd1b9247ba95fc7bd13b54af62b786151b924a2a88fc985223e18b431786150f7a380c76a89db0a92134c958511f930a0cec2f1911f25024af491d91eb257e19ce33984d8a57f48042a483af1c06002c0299234a57b261488f92810bc6185c30c92291c06152490084d90a6a0af4662924314424aee44587e11125447e1ab85e3223e4ae42829285067647b491d52b989fa4a8e27d802b23e30214200800aa23f371488f51e38eca0e044c2813b06760dc41b68211041a1f9c8f192a2933347c4489885f0e42266295ac42925654a8e01487c30b224a8c95a86350c72147495bc2c30ea54ad621483c9226e2722951c7c30ade0ed42f192a30a3a290430e92b51226249442f884112561c846eb52b5a3e2429466e87030b46222c76d8854a5474a8c27985e0a5470ed48d28cdd0bc64a8a954d20109b14a8e2b783b50bc213641d6800b00a6490c9569254a3c726143b283710fce080c10880290676478a60cc8a70d4222925b4d0a5183222bc4308b691085479691d91eb24a9464630b9190a3c715bc1da85e3252e1bd43e0861523ca24948f18932a3cb46f48f2888b11462a1c48a51e5a37a1c643cb926ea37b1bec941926e930b009c8f247e78eca0e0409d833b00520094108820d04062fac2a4920109b24a8c4c283570fcd464695985e08fcf2fac2a4920109b210ec1da85e30fce2fd429587470e9a30ec62c83a901ba033c00384090bc2471491f91bc8fcf10ec28286350c7e1efc2f083ad07ba102428f8c592322337495a918b255a0ea4144929b255228a43f352b5858e098c17a92b4a323464449752b5a4e61c643888910930b10ec282920106da4ac44c252b3875a1022958cbf50a561d3414192af8066022a4c2c5e30c6a18fc2f083ad001600cc14190eb05124abc4c2885ea55f490c66e92ad25361cec7b388aaa55b0034955c89325533b6c42e52a38702009490084d904060844014876525460d5c953c5050676178c94b86f523d21d1c1c282632486474c30c8d072475474e92191d324ae2884445889310523a7c42352a38702009490084d904060844014876525454a9649286a112394a8e94b86f50e8e1f02950c71919d14a7e4908b57121d4a7666e8edaa537222c449895d11214a661668262a52f10dc23a84ae82af055c0f9528f8e76475c46a88c116ba239a1a7c61d069d49de0b3898687031db41c0494d929a21e414588aa929b24fc4a651ff91360a5c43451cd8fca144c4594b219442223c4458893164222421c0c75f239a4934930833302761d941c080ff0a8a333421d843f005612848ff862d0c3615a28ffc54509f61d9407f837106ea48048ff85690ba6187c947828300663cac93b528fa502467c159922ea3ff13ec3b2837106ea0cec3189235056603621c0d1cd06660cec2a48107251e0e0430d91ff00550e068e6876506661524083837106ea04ec947856f249a0cec1da83e30056007c2c0849f07022f0c9128796a52b244c49285952371489639788dc9787245446c8927118a24cc496859517850e0615f919f0bc61ef431786150dea05541c0826124494a4e47f92918fd62372912d1b51442489444a528f8eca041c19d928d005548d63b2861724694a362b7858125174a0469d52898e3e1c544885287922a249c4968b2312614a06006928112614a16006891b0e5a24c262dc93118b62182900c03124014a0e39688fea5031cbc473527f848a12dc60a527d9272465c49a8904a4ef00cc0459201017d4736106821124c20cec3b2875f0bc2473493b527b91b2231448f87eb11d549e617a9272a4ef467c1da85e3248e492493acbf1237246b68d68902a4e733743ba5125804a00a4892927189ea1642937c75f0eca491a8e6d1cd0ebe498410682110bc21d94101802500524934199813b067618b431786f507c633343de8749003e498c2a4836d0506))) (q (q (ReplayFast.packedGroup 6 0x372495c40a787022ed41ec83d10eca3ab42d8813b0676178c7bc8a7b23e2002c5c19243014e15bc3cb91c0a57b224c49192eb125d338e683850519c6013426c51c1a3e224c48f2873c814f0e042d88ead176a0f6409d83d10eca4a0c7bc8a7b06ea002c5c1924307ae00a45f58203041a47c42f191850a9214149388613014e4bbc8e24a7b87b20f5c94185b1067648b453d856f23824a1495e923b0f2e2a128e0c5e30c264af49674a7b8b620f6491683d70676178c8e08a7b24764b765429285247d2a1649388c5125a247c54288ea94f7490c6cd8ce525de29ea8e0c5b107b248b41ab83d707a24a0c2f1861300164704967d28124863adc914873aa4632314421886111d60a9c2868a28a38337148934f7987022ed41ec83d707a21d9475692830b6204ec19d85e30c4a18347bc83750052002c20592310ade47045c1c9b7170548c6941837500522fac8c2854909a600cc3e7850324613de63b283810c1a4a143128bb507b23ab42d8833b1ef215bc91692430f2e288444b522d856626d41304f798eca0e043068625176a0f5c75692830b62178c97092df24612cfe49188c11236239c2cd8b3e9a77490c97b4bb58eca3ab41c085b11ef22ed4310860f0c52189c916856f0676497c69d527f924a21ec48e8d83108148b69418375005229bc5f5854924021f3c96792d124be49fc91652d1a5a2235c391885ea5a31c7438d884ca4ff4b4493f884ea5a32fe4020888f242e218c60a888ca4ff211c4228859109a49fc42b52cf8a0613ec2928e50a4af47c4920522d912e24cc43092d11db5470692191c0976b04ec1c08ead0eca3de45da856f067647c469d4bb5a3e24a0c1ba802917d6080c10682110b62152490087cf176a495c96780a78b6248b43158a6f0a0613ec72880a7014a06f2916c5e30c7a10a491652578bc6188c3128a6f245a48c27a3c88d1e8e20a2916d1f109f614149164bb58bc6183430992e90bc249c48a58505176947c6006925712613de675683570eca4a0c1c085b102763de430786290c4e060c97891f1257a47d415f89c704c23f2c1328385013a353a8f8c60f0c5218842b482bf0c4e16c42a4920104ca47d42a4802b23e23d1480784f7003a12d42504f799d5a1d9494185e325ba4af47bc4eb7912624c475b883ea5ef48ac91d4f79a50224e44828f791352235a976c50523bd4b76756876525060e042d892df25ba4b3c974d2812486178c30686110c2649c489292ed25d22252976d2ed25924bd628685091161449689288d8a4e3490c93892f3912a24cc974c04110bd37966f28860a5bb0e042d892831d5a04ec96f83570eca4b7490785e325d14bc623783af07b54ba694292e894f72474497892b10be20841548a7aa5df4a1439d92eca3e313f48f884faa5db224c49192eb9252453442e52e9a4864b9427e92e78a0a35fa972c07f010a002c29b83ad09f54b861c085b125063ab496f87650bc6188c31292e0a5c7403c2a452e1a50a48b42828d9919c94b7630892dca5bf486c159846f04ca48042a452dda506371428184fb00fe14da956c895126624bc420800d1d6d49c6938873b112624c483c885ca4e3003495689230c9e24a2601c86b180620c289fc90311fe2404437927710693ab63af913f25061d941b880290276080c10483810b623ab41e883d900163e9426c854524e200d27d2c05300a20cc40f980209d5b44fc941876506e20e0475686210c1e18a47d252c9910a41e44275125918a141c4754fa5841a0db489289c724b13ab689f856f0eca0cec7568fa525021e5c9644fa59d5a1d9409d928306e2080c108802906da0e0494b87c10dea4b747d28906a5bb10ec21483cb226e13fa7d2d28306e2080c106836d0b62178c96f8fa5248600540de91e11442214c43f889305464b7296fc5e305124b7449188ab10ba454c49452dda4864ac6006873c9d5b1d9489f813b25060dc4106821100520db41c085b10676178c95892b52502178475682b704ca012c00583cb247625148e6c7150e22235a4a2c56f0e7624248e6894511053ab694183710422083401492b50bc24a041b6856f0b620cec2f192d705123ab444a92db915a2a1c49952d9809e00d2756d2811d5a48ea958c36d1f9e4ac496bcf6305054ac61b685e3051209e4958843b085213fa958cce525a944fe941876506e200a45f5813b041a0db41c085490ebe480489f84d907a24ac4005803305060a2428285e325ab1d0c48252d3911e193c44852d1924e193c4965283804e2fac843513f8eca0db41c0813b06e200a4108820d17d61524900913f000e00cc1419283256a17849678627138e47d2967c5e323654a0e2d8850309fa10a43a683db0816498c3098267248648bc8f0c00d120944fe1b8802917d615249008203041a08442d8800b1e56033c1d683cb01ba1784133928323ea0cec92192c923c244fc966d1b5247d44fe9008371041a0db42f18625002e44fc4c28505255d4b2646c88af11d6218449882a314354abe05b8279017d44fe957913ea50717841b6850304f201fc00a81bd24b32f1c7f5cfeb112a235c42f91e38e4628827f5cfeb10a641e44444feb91b2225c38d8a2099c324cc396891c978f4a0c4844985a50a1cea1c0c76d07011f9e2b7928a8b4f059c73643818ebe0e044c2813b0eca478c7f58ce106ea1f9c4c28ce124b2) (ReplayFast.packedGroup 6 0x4b769728502a4830e442b6521d84ce098415b805e8a8309e4053875f0eca055c1e885b108f60cec312860d0c4215025dac05f05920982283c88311024bec2838884930b235c46188e90f9f141c4d445418ada2ed41c8c0e901d6099a13cc1570b62029c23d854b243a0f5c26a84cf0aba1d942a082790c1e0e441b68df30f9e102c27d91f48723183c2d8833b0722419c4c2891d125641ec4994985930a1c7442d907b10ad419e31490671442223c44a8b011121419e3078ce10c1e261439690671231261644b8b8b10c10e46916839084f3157426784d507ae16c423d833b0bc609e431e898506da4c0495e8df3081613ec96e4df3804e4baa4c2ced1257a26146cc92dc930b4af49218ce5130909e62ae84d50b62178c309827906da47c43e79243248109e6309855d099e13541eb85b10bc637cc13c92ce9be713ec27e84070baa040c042800b1be600aa69dc12b001515063b280a7243a157426a81570b620cec2f186250c1a18845da85410f9e0db22a0c33b0aba2ed423d922d0a812ed694292431442223c4468893112e1a844d145418aba0f5c26784d506762ed427d92291a7609e684b826504ce09dc13c81e30256150471b4bb58816009c2478bb4a60f490c982c73b25794c0e442806f10114c064db917ea43b055c2d880a708f6178c5748f111c2210a490e52ffa5f6288497ec7170e2a213297dc9a911054be61228c14a5ef0adc13241578ed2055a977ca21246e2252970c10301fe38da95bc2ff05f221227acc5931eb148d648e892f14d221028f4c88b1422228a897d12f087613ea897c47b07c6133c27d4157814e14f40ab4bd3936e09a25dac3710f821f86108912e82af1d940538bb50aba133c26a847b1c56152c27d87e102ae18b4319861b236a2f4c1c882cb1bef26dc131439186da0dfe3e18a4082af1f841c880a708f638ac5da84cf0eca13ec2ae909709aa152c19d83b50bc60f74004837f1bee055c8da923f1f05055e0ec861d02ae3ccc1a7415793b6447c1c7838502ad37de1b8836d0f86009c3a986c704ee0b0c2f0863886ff076431786151daa46d46fb822f0f7a1d4c51f837f02ad37de1b8836d0206271c5e9d29d1442223c4458bd311292da648a8b6912651f861c880a708f638ac5da84cf0eca13ec2ae909709aa0cec1da926d25021f841e48df724664aa430f8a2123d226dc91a8375020603fc3e78035255f05140055235a54e098a8f4c37106da009c08180ff0d8e2d1471bc035001537de5da87e1086e1d94053847b1c56133c27d85e30aba0e4484b84d50c2e18c46fb9017136e38dc1ba80270d9247a41314e3788f60cec71b5017a50226f271bd235136e3d3a6fbd28112120cec3e08e368fc31d94053847b1c562ed426784fb2502178c2ae89090722425c26a833b1c060f7491480090fc24a5c25a802706e20dd47c686191bed3e3688f89bc8fc348a494089091f1a1f84481890711fa32ac48247e1a502242419d8bbd0fc2128401586190bc20d640c04f8d8676178c1b8836d0f82009c71b86350c7e1b1c0bb85e09c6f2ef437a81e703d208b413389bda4da2884447888b112a224c80b86510b2a2e7a1c8c0a708f638ac5da855f099e1d9427d855d212e13542a58029004a08441068203252e0e440038009079217843f089bd1c6e494c31c91c50ee642940a587ce9c6f1ef471b49bd86da046c4de86390f864ada4dec62f0dea005c3a492af1f191f868da833b0bc624249148df68723029c5da8029252e11ec71584cf0eca13ec84b855d06760ed42f183dd087e1f8431686330c364b841b683911a9628fc4de439186da080c104802506760e141c8838b03e63d4c4de8145198e002a4ded1b5246e26f2970d1b506760d5c91f91928fc3083410880250bc64bbc1b692e12502178c484833b251a185c71b91e9247649241c88f5319b21f82977c203041a08441ab87c10dea4b8494652eb80520dd2974c89510f622b448e8c0f10814b862f08bf0a51b494c93692838b4623f2936d1eb12221c6449751b9922224bc7ac8928976b1d7c5da4ead8f7234b2602c8cd135224425dac0a708f60f8c930854b06760ed42f1919f0eca2ed40838c0500563ab49464c05a33e152c2f18ead041a08442b7919f0676178c2f0928524a92ed61da80a708f60ccc930924d15b20f8c21d843f233e152c2f18bb5180a3ab6316861b17e23de48dc4c0589f61d942a58ead1226235c474892f096e14246024eada33e3de419d85e30c2e18c4756868f2502467c3b9879519e53ab600484a1005603e4081919f067648ec3b98cf31d5a0d648f49249017a194468588d11436238a756ccf306da3d1414487e8976b029c23d83e324c20ed48cf854b0bc6084410685e117e23ab43168bb49d5b029c23d83e30876498427d8765042208342f091b50bc63ab4933c8d711d21f944974ead814e467c2a58ead1ef3494c3b94ead814e11ec1089261041a178410183e3249a1d9431886f50f820d5c9334bb5a4a61dcc2d18912814f1da40534b839e7a099a53dc911126224bc936891a870321c414e8816814f1db4053413b8d423dda091c73524ed04860908122814f1d7c7569283070216c409d8765176a0f441eb83d9014e183c53d83750052002c2058b831ef216448e0cbf50a3a00bc27f4f798c1e43348fa4a7b8c1e0d5c91691f50a3a)) (q (ReplayFast.packedGroup 6 0x46929a8c5e10016033c0be8d01005604942a491f10b02099449c89051c2e4a52671c76919c54d3e48a871312614d3639d8892a69721fc1a18862836f016c02989b7004206dc0055349a50a49b45108893105222544238897268f0a9c3f4534589fe4d0e017800aa68300a42c8533f944232dc4495019a402099a5fccbf920314cf60b3887895f324444918af9125d4cee940893923da4c7a99cc34910d14cde49c893499c71d7c671533590221434406531b91262e8443c5313a4da1cf2988c28924de1cf491d52fb8b02160c945ccd3223b00ac68f800aa11349b48534ce38eca338c93680a5076a178c844843b0852185c3189285223a4cb498f873d120e23f498d8b3d053620ea555c73d051215bc05f82631cf60e6c1cb8aab0de94756996928524da4bec98f511da50a14f488e89891212405c7a882b7127209fc0ae91d4a23b4a1429e926d076a44741e984d925164c4466c85810b0613fc042802b0016347c144873d112648ec9018a20a6234a144de931123da48ea945d26d24dd447694283b5223a33649458911262624ba945ccd912694476942926d0b02160c27f80850056002c68f90a71209422629e926d076a178c1ee83df003a4cb488e8619250a4cac2c0840b21124c7c683873d0a0a339414484d91ea213fc04b918b0dda24fe49f894d108942262f1932b1ec24224945532ba4524b72945cce525ba13d429e928b09b14b768f691eea51716042c1840b09fe021401590fb00b944762f183b5265a0f7c29e856f24da18ec88e91f124aa26f47a8851f25164b7498e5255a3e24cb49368ce52656224c43c834924a94cae8f891eca63b22541a4887aa5bb4c6c1a4931ca23b0f7c88e84d3246a4a0429a89bd056e4bdc13f8125198948d62c0858309ea45a491a511d8a7a136488e9281137a3d440298ce7246b30d4005511d8b02160c8b4800b02fa30d427c911c9d7b02fc6638ebd0175338e671926d0eca178c91a847b1e222b6426a8e2b07ba4b7427d86171212405c4db8f9104c6336415993169f1b26f47c68145137148d66718765014a48d298bcd07263d48d693685e3246a4c5c995843b0c2e18c49078909263e405c7a88cd91a0d4cae98b8e0307ba152400e900f26554cce44a891d124a21ec350897aa65749b41da85e326564cbc998c91112462bec497532f8a0a341a98ed31d11154c6e98d8870a65b49b4923532ba4da178c27e9329a4524c9661c8904a63b2bec447531b90ea34246745317a46a178c98d81ad087618c41e984d9202e4c4690192bb80a6002a91ac5e307c20f7c199801d0c2e18c49078549201e4a144848939137a27dc49a931ea323222c19f88a2a11f429c14041ad9c060f742a4801d08ea403c1438281035a18ec61a85d50ba605fc00584a1019a00aa671c76524da0ed42f1926f19c64a0484791910876185c318931f246a405c92893171ea20ed49885191a11e338c2f183b50eca49b493783dd07be48a400e801f08ea11ec93191910c32474e61c931ea323380c2a492292502178c1da926d24de474c31d931d09a6099c0aa8125000a033c01392bb23214c768c28025239e4aee5de8cf52575423e052908f25ba0074237847b230715248078f60a11f1d9467192810bc60ed4936926f014a4c7421d86172476405c8c1847b15b2423c9925327912a0cfc4565183a4764a048c18f51264b33648f653238d422eba91dc89311560cfc91d5321911e0cfc4535183876a0f84199801d0a92403c143815d2622244c48e892f124a1a848c1531d814a380c1ee863b003a007c23a847b0a92403c14385d302fe473a671c5e3076a1d94936926f014a483c70183dd07be007423d92630a92403c27e850309a64c6c282851f263a18642058027019e338c98fc89310f20d2491d531da3a60b8c131531ba41e0f7400e8e0308f615248078f611c060f7431d801d08f6152480785030baa0a1a98cc00502a94c5e2a59316a46b24bc420887b053648d298bd26d26194c560138beaa6272cf48f68922a62348144808b3d25c94c3e3f288dea61b47a43bb8ff1182502963b680a4a6171e54984d3090d321a4c48b530992321a8449052fd8596098a8d1cdc921994686310862d07b90826104820303e52f6646a892312522f644974e21a502301649c91a32512468460287e51246388449452fb9a161cf2975c911124616548dc52e5919a237c3f28910a5bb189431883dc9b7336e446f52d59fde23fa90fd21f125d4b4e081802aa59f4a14491883f123624a493b8878a59321d43278876a43f248c41f891b1252487c45552ad8d222d62052c76901493ad64318829108e22344428eb5101148c64c28eb7255a1f9496488ea9e23133c78851e3a486495a80dc7b3147d029e14d8a68814b029c29e80a48a83225c46c91e310c1141e97e873a84f324e496a4157a0364b4c3b940a582ae16c4053847b0a9609e40038009075a0f2c1e887650ebe1504052860f0c524904283498591062364020884c8a0f24247f5872d19c2233c48c8bd9122d02963af87650b6211ec2a5833b0bc64904918863d0a0e13ec28192dd02060db46f9808906ea291405282d3040606f2283d28525a248ec283898520372e2c80d885aa463178c30987cf0a06040c9678f331be629142f047cfa5a24ab49408eb72462141c9648041109a1f3c42552cfa59e) (ReplayFast.packedGroup 6 0x28848e791d9911e2cc444651d38c1a009c5f58e21014a0a0414486230bc648a48e787432475473e942893126de1cea59fc02717d6388420589f5250a48e41ed8475167e48a48e991d8967f38848e79285245247644fb92ff167d473e012801f004e1b248e74429911a0cfc45242798ed2009c5f58e210eca06b405285e304f20f5c214861308163d844fa92b5950a4c7c9af91c4a4174a145429199a6124db2710c105233110a63b4802717d602940d6876504f20f5c1ec85b10c7a10a471092b50b06152457580cd01fa008400585030baa1efc90581e302554ad61eb92718bc648a49948c571209388631e922d1c4244ac2c180870baa140a710d2430c7a009c01286c70bc64a0495a8eb71c4202048474429835a02943b2876904f20f5c31e802717d60f6401286c70b62178c11c842923e24c942c1854915d6033407e80210016140c27e85d50a0a134c8449270a64b48a44828d0724131c444834c578e221d0c420829b10f510a60138429081217547774429804a2d1471081d9019a02047d2803484f3009c5f585e304f210a4309862b0816315a542ca851261315e62b85830a06466607e8548885309e40138beb0b6210a431e919907b537466e888d8a333009400f81d50bc6315c2c18549019a03f400591990a05315e91c89391a0e2412214c27923e2009c5f580250b62178c30883d5030e482421487bf26ca482c2c18c56a51b4a343c9520b8a922bac06680f50042002c1d281df0255315e49c9207120910a68f885e3264a4d5462b4279804e2fac01285b10bc610a4905800b019a02042a482810b060a2413c537396a62242214c5e3087610a430891b30b0613ea9b8ca210e7a224a9a6d21b248628849a6536f92621c44499536d91422ebc44441bb8dda06ec1d2536b92f621e262bd23918ad36f66de88a8a6d30ad41305367915e2a9443e536587ae18ac1ea9239136e48ba9b1c8e1131a20629b0c98d10352c4646588dd10a62c4440a535fa452481a9aec30510fd322606e8c889453003451442dd85ba02d29adc71114d14d661f78e6aa6af219c5828872a43f1cf490f53538b3625929a8c90523c21cea99fc901130e23fa785c0e71e1548e691c91cd125d4c96449883f123622ac6078878835b1d7c0d64d018056340400553158e262332988c2e319892c8e438887510f22c8c43b41ad8ed206b2954c2c704c94a7e14882a9100d4a3691a869910ee2e844485235911a2e844395233927e1cf28d7c13f02554696066800a9c2f196c76d4ce3a3da4af256cc6bf02ea17820d6cce3014a0ed42f18ad9035a11ec1ee861f17e24a32674c14b04c12bb64888ce9124506b694f8765076a178c0d6843b0852187c1e984d91c2e13ec4e485830b024d14015816d15da418c02b8021027e072c0954aeda50a49b497d8aed2621385e919890925520d2419f8e17218621cc98e919590e2105443b50c39ec22bb401790c29c2f22948c888ad1b1f105445441ada53e1d941da85e307ba18d499681ad0ade363c2828e17188648d416085349c2f178c8f891ed2635363e2b791a50bc64cb431a925324da13646c7922925024aa47b38cf10916310c70b88aa9b1f15bc00e87bf0bc6160c2c0802b1b1e47c498d9313051246bc7a8918b232a08941d05195929a46528d7c28918d6431c11283a69b1f443c7b091691b1d06b61ee801d0bc61d9431a8e03253e49b40d6854923e2403c97391aea5d73b6c42951af8a9213648c284fd0062009c01292b500161b1c8d7529f8eca0f7c30f83b518094a6e9848792980b178c60251ad9ec20ad413f81a502de002c0178ed0980b46949968b21a35a23f256ccce3014a1d946028ad90c7e10a421d863724da0ed42f18b21241e13fc2c185810a7a00ac26c802f268a3404681815b003607b402e84c50136025c8f886ed267d49f624c8bea980b2b6431f8429087618dc2f18c050a7a13647a8805324fa38842e9849f04fe1b1c005825d1a0549f678e8c5a980b2b6431f8429087618dc93683b50bc6483c940927d09aa425c9758c050ba642248538cc4a113051409581e304cd30169759281180a42246634c05a5d64a040058e21028a301293ec5e309b23d4402d805318b638842e98287201e022c98a85489c432d140054c5b99b249b49924c05a1464c4a56cc3e1003e0ed46028ad902b62c8431b85d30c7e10a421d85e3241e13fc2c185810ade00ac681800b20a201e48f88c5b2636342c9894ad98c6e30142e9868f07c22b6431f84290876388424f86c7004a082c2c884ff24fa00140179352a4fb0ed42b791a524da178c005812b025a49f48f88793265949f688e828912024a7c95889111bae20fa710c01d066618fc93685e30a92483c8078939120a0a1c61c4c05980a0f8400f86370c7e10a42f08f87003a10ec93683b50bc638840028b2109fe02148f88eb726264d148514b21a4da4a045904e21a4da002c031817d23e23adc51090a32535301631f8429087618dc1da85e324fa301400293451c41301621485e107c200741998ad9087e10ec1da85e30016017c0be91f126a2301408280fb017a42244824c05a3e20ed42f1920f18094d468f892010a9215bc4848cf1255149f631b863f085217841f0801d06662b641da85e326a600140be935124fa4d562c1920ea6a7007c929926d076a055413382f50eea))))) (q (q (q (ReplayFast.packedGroup 6 0x2b41d3823503fe080469d4a8da4be242454690b3242b4b8c27e4a8d9212497c00b8a8d00be00c48598548a14f0b2c8e98fcb188a429c0ae8dd1242a470e25b88dca307007493181bb04ce098401882b90a9224242b78cf6951b0b2c546839b1ea6388405e50a7a36a306c96f856f1212174471391c296cb196c5b25089921620e44528ef110ad41ee1448cc89b63196c6b8c7191ecd24fe49f883d1152200443b493f9eb220dc4518c0f10e108e611c81f28ba335c446e42799b6220d20ddc26704c20b4402f41ad8ebe24143b281ad037609e43088ae909aa184c788847b0b62029400685d11372473a2e8c00d0c26178c2e89243196d174684b86110bc624fc13381e903c614f427e84fb0baa174420382132112002c041802a927f48a4904922a83771d9413c8f1108f606b42d885e30376188c3128ae909aa241490491830abe4a1449f89b9245d24fe942893f250a429c13241bb920a1d9413c8f1108f6152c0d685b1014a178c95a8ae90c7a157c26a90970f7e41ec95e822b2602490c0dd82f50eee241a0ddc1bb07420b4c08c8c6b004e2b342058500a57b482494292bd127f1cec39e8ce5051224fc03f8d991cf602e295ed2851da23f04928507ba50a48a439d924326de3b4483d52b58b62178c1eb862b24724ad49428d7ea56b11ec9204d9f8e7a0ab46cf528f91361f9444e5271916e237447f8c831201495e3bb92b7108e2e3443f5211a56e4d7442351b3942222aa892c07b0055428e3bb87731826193c4488a1111513aae414888d11223aac4314d9f90621f9441742798ebe09e26bfca212421315e46c912513512e9634c8bae896b2a1c6de879284f31d940d685e30ed212d4311860d0c4a46cc13c89092466242493f871118ae4a146cf914919ca341a587c931123e210c462887d11d64dbc14d850d161d09e68d981ad096a1894306862304f21da43b285b10bc635fc92b923324ae48e497883db003a4a14053856f0a92480480784fd21462e92053d235174620ec0538874a4af48e4498891f1086029c43e5233924620fc48d8d8310f1489e44b8927123e21f46e89352a3671d940d684b50c1a4a1431291b3239f490c91751b38eca06b43b48279236602942d884b50c46183431291cf07b24a1490d8909244e224c491891b264622aa913c5e30eca06b425a86230c1a18948d980a50b6209e48e783d924364a148a48ce50e761d0c38888ad055a210290fc8ff23cf222499188a0a39f4a142f1923907b6473c2c0840b23ce288444992119052362c42351e7803a474c15b82b30a6e498c27f80852439474e6888fcaa39f0f6c00e92f1242215248078503050e102c0148182a3671d940d684b50c1a4a1431286230ed216c42f18d7f07b248a49a69183247624c28c1d229250a482439d4e4184fe026c1434dcba66a390428888b29b93220419f88989aff1d940d684b50c1a4a1431185e3247235fa680d22924724a3a339c79726421a8421444b584f21da43b281ad014a178c25a91f10ce646cc6e483d91a021efc6e5924323c6184c95e873d0e760a242828ce509b2015c010822b074e025c55f84fd21ff126c2054dcb9a020f642d891cf0bc624246e588932306248a6e5d14919ca479a680d1f10bc6372c3098d0121fe490c91992bca1ff4c2487f936b1125340668089309b97178c6e591e321ff452486390fe9b9346cc33991f10b62178c91c92f107b600748e9921f0f7e2424482920b231606ec08c82d3074208946e48549201e4cbc27e521f87b6007491c91f10bc6242492b920ba1664bc42a49201201e13f413282c90a6d474e91c91f10b62178c93189052466429c13051b38ce6178c8d986132569473e4db8fbca36719cc93851839252153443c50b38ade33c66789373111d41ee388892b123a4c7483d4dcba3e2224c491893112523d944554d01a6ce24ca542c893124624bc4949069115519ce8f885b10bc60f5c308862b24724b3c33993650e7a0a241308d208ce746cc308862b07ae48e454291f10ce6483a542c92d1262247c4218eab10f919ce2b78cea896b09e43b48765035a029425a8673150a18f494285e31ec201fc8d6924319ca4c12542c5b1014a2a14042800b244e2fac0158d031a0213e427b918524212a168e98dca8ce716c42f183d70c2218ac1ea920f25f648e494282890ce6486c9b84673a50a48e490f44b58eca1da40d685b1014a178c94091cf096a184c33983d9241648b486184d90a0a4c1a339d2f107b60074542930925021e4c2a2c56f230512d63b29281035a02942d88279239e48c41ec84b5245a490c75b863d0bc615148599227268619ca97fc8910082216a86fc88f00822162859c63d2502178c015908f82fe429c13f4fa58ade15222a2c5e3211d12d60d680a50b621d943b48279239e48c41ec863d096a15147d2922700164d0c03b90de9f4b2fac2c8802b0a9205fc85985478066002a2a2cc3523a608e401581d900160a1c7d285d50ba600d42a38545094148c691c92810bc635fe9148d7ea3a705fc14351cf8eca06b48d9c5e307ae18448d94b3fa4724a0491842798ed21d940d680a50bc6009c5f58e2104f2188c3068625081627d459f91d318af48a48e7931f18ae48a498b91ce9b9f373c44b51d3804e2fac1ec860d250a18943118e210b6202942f1828702ba474c91692432452) (q (ReplayFast.packedGroup 6 0x245c49388bd11c64c2454152cfa3f24c243c98ce10e5a245c59e890aa55f4a6c48452a984661bd2950d32b26594a1e2c091c6a50715bc2c08d0082c321d41a188a68033058400c526f801a362a58dc28d1635496e24d849f0bc107360e6812aa49324544218b7b10c1305611e8c14a0ff41fc43b5245914a0d0c439522392724d4290ad35710d547f63b681b6a3b30c447c840b384ce02cc13051c79272470648291ada50247b28d0d2e5233e16a28b4c8cf105e234481188689f0749144984c6f90d21c6c43d41b78ebe06da1efd191249109e613c8888836f04ec3b281ad014a0ed42f183df036e186c30a861d1c060f7400e801f08f63e0c637851d253a0ed42f1876920ce337483d4c6f89b21da492990df22d22d948d082d7009a31bc90a856f1f4931be5b29253253a30ec5108cf118de22528d0ccd10a9215bc6788731104e21ec438884510c64b0c4035169857e0a0413f817d2685437e26c8769253a1f0c833907b0e62437c911882710e221147588874a1bf354402e8cd119ba15242c1858122d141ee51090df25fe222c4148eb1108d3e0e30d8e0307ba007423d801f0c2a18741da85e31f06134c3a68265025a3e1c622876924b53e0e26c80531f0648542c18581001615bc015817b188a41ea861d253122a24cc9508926a0f71da492990671f4b4a1c6784f8389b21da492980531ea233747c1899905962da45098fa5204b2254495887b0a9a24927d2cb2119e231be2b791851e56009411a8c6e96d338840454999a4a62664489892b108222b47bf892493332664590c71911f9266648188fd106a375c48041b7835a0f7c09d8765014a0ed42f181b70c5a18bc8d08e03003a11ec4cc918b16421d1c295851d0e9a2da483d83a296d31da449f8b6896434a7426c8b210f7a276c6a5925f259e3ad65108eb4964313645b48b21242a16042b7840b09fe470402e807f19ed2c863b48b69253a2c84720d1f324fd2c868da8769164239040ae8a2123b12c8602e8cd1000a00bc2a4828703061636014858c933318b48d0801f0c5e0ed42f189990f7a0b2c3a984d30a561474132812d1f0e31143b491f923fa2254420887b263a23a44108991848a26424ccc47b003a380c1da92631332134c3a68262933339dc26c8053133248542c18581081613fc04482b925f524fe8da893e933346d43b485e320ce24fe9b689010d4223fa0dbc1ad07be04ec3b280a5076a178c0db8e0307ba007423d893f23162664590863905aa178c26c876921863c4496792150b061604015840b044a13fc04b839e9333178c3e18999164314743b49067164247124ccc6390bc613643a982c305b24b3c6688fa5133124fe70183dd003a11ec31c83b5059e24fc81284d30e8e14ac95481b5074e41ee6358c590a91409631c85e309b23d443b491ad25be3c467c191c5238e409249fd2630f86098c2698752836f04ec3b281ad014a18cc49f81b7253a4bbc8da925f241e0afc97d41b7927e0f7c1e981ad0c6604ec16589b7198e06dc26a9097255e09a20dbc93f07be0f4c4db81ad059610ec26c805b004209840f081e7036d24fe0d6863308761d9409d87c3127e4a749778f1119c21cb43a9888d121620e483d8856927f1d940d6813b0c6610ec3e18a411b023e041da85e3127d3e0648e89131256210443d86991f0124fe6c0925f11fe240c49f84151115488e911885aa0cf1da448a89330e3249ba4ccc769253a491c8da8bf1133246449938429082a40927fac3491cf92d9648a8933125a210c5b288609e232454499891f125a3fd442143df835a04ec1ef861b0c5a178c1da919f0ed2494c5f8928297a721c41a49248951b2454499891f1eb224b209dc75f035a18a430786210b621d9454683d902763c4426a8bd320cd369644a891d1256369443d52bda0f2216c42b8da51089419e310854b0c4e18a430785e30ed214f48fa90cd07ca419c37d86fd04724c2471385c71239389e38e885297a7389c1658bd29c4f1f0c52092bc9c234c2461f413b951a06b431386290c1e18843b280a50bc6384409d87691c4e1364991925f1a764c1c9678057242a15bc11c9309263e49fa11cc23912654b3e66892cf0a914c8e313860f057e47d41408cd31a224c1c0438cd10a92160488e531fa4be1e4c11cc8972312218209dce11151a06b4314860f0c421d942f187691c4e08e409d9317a4fe24ca09dd25f1b0204ec83c8f1390ae20944248c0f1089389e313860f0a3a47d211cc1ad0eca18843078629151a38442d8862707b21da419880a50bc6136411c8cd11a764c1c2a4856f1e2633844958e2712653c4e09d8f13262e1cb448c8917114a454c42b5317925a22bc493915310c104ee414888d112e224443f813b111d3c4e510871d10c23c4c3c953079efa150c866423980ae01341628e410042002c68f81290471384654683d9035a16c470882cb260b26dc13049918532264296fd215259f160c2c09063081613fa708c1ad0eca16c4310860f151a384431492bd8ed24ad692f91991b03225c48f8d811085384615c826509a60dfa546c1ad0b621d940528e110ed22a348534e0f85fe383a8c1d25f1fd5429e314860f24b134ee307862723e92a3600f801d0c4e4bc457486290c1e18842d885e323060b2c1308265214e497c54687471a76017c01885490ade33c44844d3b8096) (ReplayFast.packedGroup 6 0x241da85e307a20f242c88c050a3a00942f1863919ba05fc85e90c30bc2311415f868f253a2bee57d879899bb4b2c5b2d2531f4a2d9259fc56f1d6e2cfc7548cdd1a0218cc30e8c39178534062f183b519ba4a5400480071a023c1430d8183236a311491b4f05a33e0ed494a925307c63c8c00e801f02aa31b490e4ea98b02160c0154cdd801218a430781830796340462291f4967f15bc1d683af0012001c1da85e307a20f247828b3f20ce337430e8c3899bb1f0c75b85e30c720d3c6a88ce719ba284c7544b3f9e0a178c6838f051d6e178c31c834f057e2cfc140874716d23d447914f83912a24cc4748f618e5e2882791d29d24a648bc38185a31a653c162c191a29d6f127c3634eb5a186098c66e8ea9a53a41ea6bfc2c3200d341e30e8f109a030eb4004834f19c730e44844c5b8b4647da62bcc3b26a130e68da929a980b187496740d98ebe036259fc9db057e354428e8ce7050118d64db82cb1e463c1206cc0a7014a47f40038009075e1da43b680d90c2a18842b783b50bc61d9431a4a15912a33845104635a3f246f433940d98c2a18bc3168621076a178c3de8635249a0f8c3b28b230e9a0364140827f1c4213d49a0818281b31d34282926b003e05548cf85e324be49fc59f80d9183a00dc2928437980a2f4c21b8b3d142a238a602c88f167a222a59fc01d231647cc1d1852518d52c8e935919f13b628fc92f927f1442223c440888d111642144414635876a178c31a876523f118d62f187910c6a14ac28e874d09a630dc6738cc505021bb694e8eb48c6b1e443a989db0596497c3b4929d1442223c44688291b06218a21bd02711a1029e8fe80a50bc6029c3b2875f086e18d41e583c9241e471a31ac3af0eca1d7c2a487690eda001c1d683b50bc62c8c31a863f0dda2cfc28184fb1c421414666851f0112443c6714b3f8bc610ea591c7650ebe0eb42f183d1247247849188b1fa5ce13ea555c9b7128a099c13080c50592017a3f3c98513523ada21bd1fd014e1d7c3b287690eda02941da85e3086e188c1e383c9241e185c3188939269234045874437875e1d7c3b280090ed21db42a480071e560eb42f187e7086e186400b8aab004e388494b89f5250248a44de8b0f13ee316c16480d9163e02f2587d26d235a224c4978923122222ac57cc6511ecd2bb64fb89b71f22316a555d26d076a033c00d8155128a26f4381800d15f110de2f183b50ebe1d94996926d0a923cac942863b086e38844fa8f61245230e48f74437a50a0ed4996926d1e06480466684d90a0a2aac281851f011210dc11882bb073d2aae282928525ba4cb23f3c3af0ebe1d9400487690eda15241d680070bc616c41e8860d0c4a48e43f38945004a38840c189f5050e48a45878d072465251678190188fcf4a1491c922e886f1cec91d40a78ebe1db48fe80a5076a178c3b28769014e10dc3f383c9250e471c2c1802b128a187c5558703001a46e2555c56f1f062aac95390bc955749b45768b2326262a1614d8834928b1d943b48c048fcf0ed42b783ad0bc618d431f932d087616042c1802b02ea178434787930ddb494c9368703001a168c488443ba4da4cc221bc7690eca15bc2f185b107960f441e792390876184c8f084370dda16042c1802b150a48e484793528ddb478491c8945120910de8f089090ade0eb421b858324721bb490d922e8ddb1efc8f1920b1372006c7548f0a88774a149574437a502315c9408b3f243633c2053c7690eca1db42b791fd076a178c05387e70c2e4a146bf85e3076a1d943b480a70c2e18c49a483c9078e10dc21f843b075a002405289b71a0213fc376908b15564cb2845c989223e03846354aaba6924a14936856f23aa4c6c04b8117155534069428bf112124cec8d0812d24351f9e8fe876d0eca1da405380a50bc634043e0908b0fce0eb42c08583252e4c8c01547e7876a4cb493687e715f746449938afb2641422e1da932d0ade4a143394d018bc60ed43b48765265a15bc1d6908b1a0218648e085810b0600ac35885e102fe47c498d9313266a495641a829b10d1470691491c09a03178c3b48765265a15bc942863b1a024a0c2c1802b20624c6c99a88caa1171da43b2856f075a001c1da85e3079a422c30c92a10b02160c01586b10bc205fc92a91f10a3e3d444de52a18ade4a044de89b71f22495467389f6a117178c1da87690eca4cb42b783ad00124a1431d8231254216042c1802b20624c6c989828923da141467284d909fe3d4404c809726ae422c99481bd0522057443a8b3110e54a8694283b5254135fe3399066814f15bc2f185b107a20f3c3068625250a242433992852472029c4498923123620fc5108b3124364cf2053d2852472029c90d8d7e9a034a14680524f931a20527c1d26d1f064d74006924ea6bb35b44445331a50248a439d8aec8ddb1bb493685e326620a240069312a6af178c942863b04620e7c14482bb265a4c4c98d4ea99d52434c2f04c5798ae24c2339c6730f254d564268137105d2bb6491891112521934576535392124d463cb930716a641fa9a6c13716ad409e46388b1204e233a99ad1ed265f144c45b532990aa217c59e88589297252c14b829b10554c96286889ca6471ac437a82010bc14c7e248849f0de94c1e4538a8f10e94bee480907d166223fa977d25f25354b968fb8914a5bf))) (q (q (ReplayFast.packedGroup 6 0x2c7c92191cd150a0acc65b909709ae1374282805913712c7e311862513ea1d7c3b48d8b250a178c60c8a85056632dc58f4d01a2420a0258fc73b0a0a2c7c26b856c996f007c8724c198ebe1db494285e31a022bb24fac75f0eda1da46c59285196e30649848e25029e16ec4fa8f8da192498c9b44e258ebe178c9048e249ebf0ab415788029c4b3e34450434ba4fe1c441a54c19996e1d7c6c585e30c4a188c71285bb0cf21a143ee9239183138963af876d0ed205447128711123a38ce71989249c4b4a1460c90971ebd30663b492851c4a3e3460c4f23911a1a844474e259e462ebc44d8e2511313e3639e8f6d855a20d2791c75f0eda225443f882911020ab47174a85950a49fa65bc75f0eda1da494285e3248632dc31293091c822224791864b175e212476d88ac9e4718ac3128d8b0b763db40d2827f1e230cec66e4cb78ebe490c94285e3196d3c1602984dc987f22444bd887693eb30fc4fa45078ada141a400c83b10ea20044534eb5867e3fba755c52912a9396e0a78e5d0b7516be03b800a8aff141449c895519b10d362d78e5a869714e493f8eab0e761cf42828d0b12aa4c2494d8cdd12f60d2c1a68877259221a424285090afd2eae4408bab1121250e39d897b10ce250c28c880697572eac4414e418e7a2f66429829110dd1fd6921928514424bfc4468829108e0a9c4b047dd80b62f62232c7d10fea1192252c2a705622012232c41f08421194252410f821e1f72719d3271fdd2a168ed87e91a162a144a1c8671286144c7194d8b8b5a04ea680d2850fd23404683c2a710693406921903699bb4c244d14bd9a12e13725dac3f707652c7e84b856c961f15bc94d4aed9082362c42f4a8d82ba261a4dec2c922e526e639d87430e22210415888209333135c26e80590a691f9e2b6873a8f9f007c809456da65e232a0dbc8351202360c43740c5855a29a2053c91b0d86248a052c5e3076a029c23d80c502760294307861b0c2a18746808e2b07ba13542ae90cd00121d943b4876d036e3c8c21dc2cb198906de3b287691332419a052c7650ebe04ec06280a708f6152c05283b50bc61da43b681b7000e0eb42b6912f25021f3c26a9097079210ec9148619161e26f457689b71f1a3e4404647cfa50249b42f183e30c2e494c3b992668adb001c23d854b0bc616c430686110c260f442b692810f9e2f641c88d07136e2ed44dc456d8c1a0f441d6854b09f615b40068bd88adb14141e886130b6211ec2f1924124721f9a09dc75f02750f7e5f885a8835b0f7c48a413b8eca06b4053847b027615b466e83b50bc61da4546456d835a04ec8cf80a708f60f8c062854b0bc61d943b4920f250a15b453d92530ee649922b6c1ad014e11ec09d83e30c621da45f88765250a0314907876d076a178c2b69017234204b41c8413b8ebe1d9409d80a708f606b43b685b10ada0e44853413b8ebe04ea58bccf51b9d27d64478897111a21fc58b886285bb005c16e413b8eda04ec1d681ad018a178c3b28b1f13e9384660d802a963f4a1491c8b1e9b3f20c447088e310d6059c6064d07a472341a6bfd1b31125341e6cf928e927f003448d873510f11bb6417816710d106b63b281ad014e1574062847b076a178c3768d071c5643343b4876d036e0f2478846ed835a029c2ae84cf018a11ec1da85e30c4218bc71590cd0ed21db449f91b50f7a276c6a58bcf0dd906b63b280a7099e031423d81ad1a0e38ac27d41ada50a029c2ae83b50bc6341c93687690eda491c0d683c92655341e1e891fc9a03183c30d83e299bb188431683e29913497c6444ccd91a6216c39192fe9913247c421892724ee21f2641c83d123221dc0b391be980b1ccc6414b6597ee213438f8854967f0e943a4839e9647220441688bb10ce200444c4aab9112284445049f5a472488a4a2c83503770a6c43740d9a5124c5446a40c58a7a029e05283b50bc647f400483af075a029c3b4875f01b215243b68765037603144a289f50c362a365918a8c93eb1d941da85e3199a2f0c01380251c421b1c4fa8aab0c3a2c8e93a88fc9557178c31c8f2314260d3a4a2c3ad075e001c2d8860f079e429c4848945155638844fa8a13236a18d67088888818b06ec1d7876500121db400383ad076a178c1e883c9219a341c0624437819e4804781801b0779031686685490bc618e421b8027004a031471086c7069e0a04509874d057e437a21bc5490bc6480478191850e9a3ad20ddc3af0eca00243b68549000e3cac1d683b50bc61884316862f0c2a18d48cf8ccd07c600940628e21003e060c4fa8155050e46d4913843724c606ec72044378bc61884316862f0c2a467c8da92270f7a2c8c1658265006e17448cf843724fd2c8e2f1918b07461d3459146358c2a18841d7876500121db42a480071e560eb41da85e3219a0f3431a893f927e419a31ac62f0c421ef46a5863519a213643a68c8907460e9c0f4802081b31d9406c4afb920231f448140d98eda03642b791fd0ed2029c1d68009000e02941da85e3167e00a40128c050b22337457d861b259d2bee1da83e315f618746bf92ef17852bee5e1801f003a467c2f1863902aa340493181bb16ca05fc2f0868f15f53406483919f203e2d9493c81ba99bb16c43078629214e337415c91d299bb242492f8cf098b72fc462d4c05967e0094014856f075a) (ReplayFast.packedGroup 6 0xf948f14f7d8bc611a405389210c4e18a43b482b923c2240c6f58fdf1e8a021400591a302a2362c480864f0eea1dcc17a854b04c6017c06d85491efa44748f1c2b909f60ecc3a3845508a2448401089b71c4a0e8a8f0c769014e2484313846920cd47767ef8f44951b2a344e351a38572468a8edd343198947561e188c4a39b3d9c4574921920e2484934511d906a22844cf8b58924311a472088fc8fcf10548e3892088d31da43f34421a112223200cc3ef001e0a945be819902660bf42108469003140762a592569d7b0164168852b1d7926461a489909c1f08fc7074943878626fc4a184ca9cb304940054e33906a23749ac886e95f3448488e4801853228ca3f3c0a70c421f9c3de8af9014e1f9c3de8765100222544998ce1254a2ebc45648018fce1b8405280a70f7a1d1c3b286211cb2135c2a58801122a3fc44934b5da3ce2402400cb5d0e324c323f3c8ff0eca242448080a70c5a22dc35085e3014e18b4310862f0eca1f9c7198bf1100240748e651d39aa248b42ad854916d2033c07f8a12a03b1a8439692c1238e40746cf51cd8e5a2a0c44251c796623fbc0ae833b18892006396851d219a0f94361888f258229045e788009c672454445872d17a64b04520851d23ed1f9e47f80a70c421d9431687e724d6396471951a39bd63f2a72cc0a70c4233be8cf901296bb24348c88fee8fcf1f9c4834b1f96ba23a23f3c0a70c4223f4053862d116e178c05386210c5e1d948cf862d18b639645f883c319de1cb427087e7111e20ec5108a3f059614946e08e9b10ea2c7c7e54e9b86923a6a677c0a70c42467c3b285e319dd396644188d1105e23648d1872d14420b2c6c18b311cb221a262dc8cb116e23f41e189091202467c3288c5a9003200444751c1800e02228dfd339110546f647586a111c546e68218860a36722f435088c4a35b477448a51a391a21a8446c4af9911a242c48b891d114a1c6457c51a183ce07b41d251718a12234a4dac9b519d1455e146885c974748145d1512f913621245b7880aa1cb126422e50df9002245a768c14f1da14326470869111c9430e50d889ca14f07b406e8020a11f178c9584935801a24d2845c14b26d141ee24e84990766002a362c027004a1b12838c5e32455419e48188b711ba23fc5d689009cb70b1c72d502781f2040c05e5011a3d21dcc3bb90110cb60be44544df7858e37da80fc22b073d4066006926492cb259443c501789ba33141328145212d029e3b280a686d7009c01486b306d61eaa809c88911fa24043288fad9ece22827d5c2d3074d1f7600d87dc9f4b01e400540a78ebe029a7c4c51711953dce0f681e903793dc66cc8fcf1a2216042c18a44814f029c4844ee5a0e2425a74fcea300550d2e6398bbb22e23e420b6c16d22ad029e053834b11fe23f44838e41882a240a5d2c92b115a2e9444a4e2581c2038c1314da39012202c50888209b43234c20a88d699bb239420a88e898331eec3c783a9022e28ea053c0a712112eee2948f509757041c6d04ba3968e239a5bac67d064e1e3a58fc12d137d2c3e002805e95db0b1c0a581bc814f1d7c05347f585760c367d18cd3001507ee444823f10a506362ae84d682772e8c45e40a78ed2029c47f92851bb61e4a09ccda3108d029e1a5818d0c624a142f1813b122224bc3b489230fea2174491813912361a842c988c1014e2cc43ca848703f603cc0118b29061a0f9c3e947f592361a84942876d11262ebc45582c716621e544bd815d067609fc43c47e787862cf209dc34b11fa1f9c3b4834b24da4a141a58bf1031a04ec2f1873b0ade18c43fa922919ca366c7204a85862e33a24fac8990a26226a3f3c34b24da063431892850bc61f9a4a1c12d1f551fd6282895519c906360c689048e7b2cc45dd8fee89c70d14271418d8ed20632354ced9108d18ee15983fb07ee4484945416582ca1aa47c4418f861a3dc20c6c18f031a240209dc5e3076a2dd409d454583c23eb2271cf731dc9063e1a5875f23d5063647f834b250a178c350818d031e1e4c3af856f23da141436183e509c613ec418418f8e7a1d7c598818f16ae241a0c6c75f069620dc2a2863b250a178c489818d0fd20ab415888a3102e3e4475589b708fa04ea0c6c8cd0fea0ac440b8b31031a4c3a3fac7e9122515163af834b250a178c9368aed069618ec2f187f513ea4a144a192850d422a142a286c323da1e4c27188311d3e213a2a2c6a10d861e4c1f2856f0a892a1641b934710a91fd694287f5121a216474f883a93eb20ec9a388588feb4a143fa89439072215c74f890a8feb4a1499b86a10d8624d43c983e50a0a31822a2c51b09f50d2e484834b1209141e1fb800a86971d7c3b687691b164a142f189f5150a0d2c3158507058e053c65b85bb04ca09843448f2d01ce11cc3fa876d0ed2337494d833b0a891fd698487f509ae14148ed889512f621ea3fad309250a48e44a18baa8a0f0d2c315875f1b164a142f192431c82141c39d8505128e135c29e8d9b19c915fe8a2880f0a3222c21a5c75f2412362c3af876d150a1da43fa89f50bc64a141a582b3196e18f458790970a7615fc39d4b0f93ea1d7c3b68a850ed21fd42f192851b160d2c159863d161e4a1439d85050ed21db43af834b0afe13ec27e8d9907ee02147ef800a950b27d43af87691b164a142f186250c46)) (q (ReplayFast.packedGroup 6 0x223c4408f2310c620a42cd85f71339273e06789cf16062a3415c87690eca37ac67a88fe9bd7437c43f4cf599ea2422581ca8d1bd62c0c75c91a296074b4446b8b0310bd468e3b287e3019e1d3c2928769130d37ae54691a30e9637aa8d1c0cf0ed21f8c3a785250eca4476483898799c247848fc8883130e226a75cc7650f8537ae3d88907151a1f8c96888ff09fa019c75c8deb05863384541ca830e5a01048fc88829d734b4492f8eb905b248ba75cd25f23f2220c44d884d165621a2670ceb911b12a363f189cf019e1d5465887510a4a00548fe92650eca487c3de8769223a247449588c319c224942f7927f248e2a348d18d4f09ee002c0a8927718d316d463483b2a4ff48dc98b511d91fe1d944e787e31962033c3a8921f0f7a1da48fe92650eaa149400a911d1196240c48092470e36468c6a78151160231f42a582f504c6408c02f8549003a4bc434485b4a4ef4bc41e789b70042098c06d80e90a91491e0a7936924830e640e3511d8ea21ef43aa85251962005491b911d247f48fc2fb85ef107948fe45f85f1105948de932814f038e070c1128188a43f1d943b488ff12122404396921ea1bf223c44b888d10c60d0c7f74cf58e5a48c486f8cf51fdd47f63f189cf019e1d443aa85251962005496891fd1dc21ef43b48909261248dc48e892b1186338450a89250bde4ccc606815d038a0e3c13f5237819e1d448fe87bd0ed24b444299237111147f63f180cf0eaa14948fe890723f34b4444491f910293ae645788611266225c75c8822a3fb220c467889b0eca23643b48987867e3fbc46847e3819e273c8fe87e3248249dc92389871fd21da4833498785963b843b48903120223fc8da82cb247e0cec4fb8c451ec605740a7898724f317c441a5247911223fc920924724ef033c8fe87e3059649d67708908a4cf053c9b4526582923cea923c9030d3248ca920c0cf23fa27443f1523b88f616d23f1c90710a622248fe89cf0fc637e49688769246f240c17f8c7d1201326635087948fc7222447f8c990eca466c484886f0fc6240a81cc52d207148ce4bd886e9243238447288310be2248264cc889139e47f43b2919b25a232645105231829e0b3c79d475985b21d62745c28f1d1548b68f382951009488e0258262a41f053c7e0520b829226b2901c2d90ea147f63b291b50ed2240490f8908a3f307ec95b88a11c5a214a8fbc2d1162547d673f8814a3e70b6458951ef85721d428f4c857103222ec41c8259854a0962616c3ef185939fe19e8e7ea3cf0a2c147880a9cff091473f49cf8eca273a8f1c8cd109a33244174b03915a2254581882105b20b149744b0385ee08fc1448b02a3c3223446788a510ae3ae440c51d39142464e4bb8852939f273c720c9071b4323f447f8e4112112d766d088cc967b17a459e49cf921223fc4e787690e5a2d72853d02304c6099493190a69d5707b401049cf9d56273c14482d5120e23f44448853199220d24e7c0cf139d408e01880db00bd3ae611f8eb89fd71da44474f8190f6210474d88209eff23f448488351202408c4374d9f9196367c4294f2b85ae14c43a74eab819e2742725c5f7106d38ce47e88b70b2638ca6cfc8dd16122052067c75f019d353e0428f44999b21844218e631045320e510888c97ef14b46a74ba59116215448a8bf7008126d63268f7e819f033c47f4921a336367a234c28d054a201a067c765014e24843148d8b019e11a42f189b5174a14744d88f2f09b6152c3b4802f22a237ac98b8c3f9c4e055a5d2c0cf014e248431489090e5a3faa3f3c92d0e5a1f9a541c8471dae21824dac0a71242189c067876923e91f9e666892c8a7f41e442a41ad92561a6449940cf8eca029c5d281ad1b161f74314862708d214fc78284d70e9a1d1c65b8021136a15243f380cf066a009c13084b31c9526d623985bb0292114400547e79e561524067802501fe08d41d3453f8fce029c0d6862908d22e946c58769212e32dc16592b4835b1d9405381ad059e18cc3f38ba508d2178c92f87690d06029429f851d1e5e1d4c2ad9097136a1f0a29fcbf125ca14fc98488b71506337229fc92d118a23ac3488a82835b1d945d280a708d218e429387e70bc61da434180a509ae136c02981ad0596156c0d689b7212e2fc492f853f04c205140058c83076506b68c981ad26123e0420a8c3e99070f9464185c70d234c2434889268fcf2e9405382b90fce362c31487dd196e425c0108f2f1e0a135c3a3852b1d560cd413081491e8a002c2288b689d570ae465b909709ae14ac7828f2f0fba008475581490b7611cc8e94eab85723d148e2808a8fcf029c5d284690eca0ae43b48683014a1f9c29390cb1d56135c26d8a41198e156c3e192031e8a4714045863b2199471601283591efb060c62247e78ed21a0c05285e30c721f9c7be91c48fcf1f9c7bec51d1e5e29042ad90970f86052c91647e797e246d497292df0fce24b446288eb0d222a0a5d2c765014e248431485e30ed23df4499927f0ed23df4492859b126611a4495869919c2029c490862923c2362c2f182b91bd6468c7ef81511e8a021400585c707ca478c5d24f7d8ed2029c490862908d2178c7be911da4be44fa7bec9090bc611a405389210c521da415c91e126121cb46f58fdf1e8a021400591a302a2362c7be86fd0e36220c5d7889b0b8e) (ReplayFast.packedGroup 6 0x1edc7a55347a68e49143cb534799da4c1a9a0c6850b694cf6224844708ea12c28eec2d115253d5e8ee925f0eda15042b78f5712114a9e44488cb114220549538852a6770b6454953398c520b3c3814deb867e37aa999c8fd120622dc57f89009eaf3d5c61e887e9eaf48d49998c3d1ead4cce61e8890a3bb4ce43af876d0a8204c499d852509ea390499982b923b94cee99c875f0f861db45209332a6731d7c3e1932f1c814cd699a89c6a667242446588530e464cca7b8cf7100fe0b146a7920ca66f27ac99aca4514254cce4448ed711fd4cc61618c64939f225c46c8861047e273a91fd23f123220e430488baa62b233c98a88d080cb03a4032532f85863152803c361200d4cb6145829310492c661458b18a65705342de530da61a49149868ced02c14ca6319874ea64f08140e24ab380fe2aca1f1c47d07c54c8e522828282631ce43b68130a6371ef431689dea62f1ef43178a08a62b1bb4598531385ae2c4a987c7b118114ab62f892aca5b74b6c48f530da6121e6a97fc3630102284a5aecb5d119d4bbe25686f8a5cf19dc53552df803a006c34452dd803605444d752db925a249c43e812310854b3e16892cca46318a491852cd9e7a3cfc131815100aa0082965c87b1fd2230a93bc70b1521171611e828b0b8a2db2927c82f053e21a4376823d152146562968fb78c663eda7f5c52d0c5a1d5266eccdd11bd38ce8ca887a96bb2d7446c4e1f85262a426c7c6291cc9316e6c788a2826304c44824b1f8c564202381c14f24ca095e0e381c304020622098c13104ae23fc3818765163e15048da856f1c3e49dc2a04b1f8f7a1d943af85410ade232c7198df913be276c2f1862d0a0a1da462d8b1f118538ce7e38765236a2744317862d1c6531ee927886e8e0715042b78847109e1ccc381885b0eca297c43047038ebe4b443b28a210c5e31ea12bc8ff04ae166c7f582570a8215bc3b288a10e064af654389088b1b4d8443a42578a8215bc2c68257111916362c68888a51735b4484528992124a0e4508a8f10dd2e76415812310c9163609892830ebe241c2c688a105f21c6c3b48afa8b1b15043b2875f0b192d1e09c88608b1b163460f91b50ade214c5a38a1300ce0ae48da88dd096e2e742e884ea973b12dc033862d173a1d525a3c56f168e30f44994b47a5121c6c5a35289848a21ba941c5410ade226c46387330eca4a2a5d1c14f1ec504c6098891b250604c444988d5047e1c8c5d14c4d85aa31322e2c5c515211d663178758a4ff22bc71688229823228c7168816826304c460888fea4ef15bc484922d120531ee3de82d5046232842c8810718f530462cd87fe97db1bdc25acc110de104c609888cf11c22fb44464257914a1d9448f91b5150d04c693f856f096a04c43b291b504ae387e4758a5f11c9095e444825717db12dc3918765236a2fb212bc765236a04c42b788d314be2362098d2891112093412b81308aaf0b5c2968eb284af0b5c3af92d10f7a1d9451082310c5e32842c8810724ed04c63af856f11964adc46e8df9233a08fc12692d10ade205448388fd008a0bfc6d682571c3e2c24034855702614ade46e88151d1221ba25ac4b525131d948da44b5a4fe4a2425a875f11293d5e34c8f5710c54a5e58288b6896b49fc94b856f0eca12d448452b585b231527a4c6331e914a5e94b8888a54f0bdc7165297a4fe4a5c39192890ade09343b28a21254e480c96d52a78e4609344838a210f6e3d2c67b8ccca5430bdc11f8e2d1de2200a94bd2890ebe235a901c7b70c5e480a947c62d0a5a2f8a944c8890eca2374944928e92ef25dc47e529588f212c25a3cb4711b94a3e2b7889b25172a1c46c5289847e1c745a352878456053475c52838b361da4491527f8a82241252cc4ad14b149de08a83a6a4bb1e449664179810e05e2896c3af2259353e0028d4e82cb1cb40b241238be2048a8a3c2cd228d1a46365869082d73c8c0b54a078632281a00cc6030031489e61d9226986f30dc9855251a47a4af22d0c00d0b41491e3c89350a25b0eb4896522d8e5e297a90fc2b3248d30e63c88c38962346745884af985662be24dcc00d137147f60069250955f003455751f9801a01028c3cb13230d386e3898e1a92b300344ac4bb3801a2eca716c7231c5905962f58164831f1c740c751ed801a47b2898c3fb22611a8e2cd86a29cd71cd473551a38e363d7284dc61721353d5e3988f56995700346554a99801a2a625b0c00d16c13dc615b8f7095db08ac57646918b7e1a420b5c1f102d538d60068e34a10711fc84147e5801a1f9284cc71321311fde39887f6953b003454e4f85801a3e1286fc17f1b892c1e0068b069503003454049c3801a270a3a0c00d0e811cfe006873e935300344d4495d801a257258bc2e7162d40c61bb922c96eb1eec5ba4ffb86ae40c24a6c24d12993d0e1598ac69b971ce46e54f2d8936497261bc791186d3c8e0f88f2c9d730b4c7fd45418ebe15026f5c6991e851e2e3c58c851cdd33d69b18872999b23ac44b8823115e39fc43e4b0388e61a1a546c09d1e89273e66689148fcf14b43a747e38df2327c25745418fc6033c54689cf057e0b2c16a92d10eca497c6418b030e9e13ec3de83e50fce1504510869910c620a40b385f10b992c0e54689cf057e1f8c3b282d5059614844cec76925a2497c64185411442)))) (q (q (ReplayFast.packedGroup 6 0x3e267c48814a89b01f4753544b8ada48aa13cc27911fd09c6437942904e151260948180a88f3ae4a22c1250311510e4be88fea88332ac47e543f80963b42a1ec8ff166a23f2a1dca1110c550e67379266a86f26a4465478b829e1e2c9b4543583c2074a693c14f059a09824d5c95f02ee50cc69389aaa86705dc87753df80f64f7aa18c9390e7d50be3028607105950b606c893924562352a15d3c712524f2648785ff117d4f1e9e493c7118125c6465897111f9509e0039426a8532224437833d11414f262fc93c8a84f0fdc835542580221c0aa11c8ff0bda240aa10c9af029a0082395d00b0e55507e30792aea83b1874330541b91fe25f448143379ece220a0f8c3a1074e42bc4db81f101c60cdaa0cc8cf166a2332a0bc8ff0be622daa0ac93528274f5445d94118bfe242aa07c59517dd503615c90be92cb465c4b253c1a78222229dcc61f2771502e9ee88bb0c0a2462a04c93d12694a4647f88cb252222daa03d333119550164658b4b11b902ae1d280ab0741500e78383a4a80305dc84e4a81966a2a0440b4e4d8a5239329ffc617014d4ff685092b0a53f05fc55e494d8d0a4602113c2c10022089a4a0c94d1282217285cc62b217140fe94f903f10094fee39f8713273f4e7c45153f98c222252656c2d319594fde0a485baa7eb178c4dc53f387f20eca9f8c85b0bf221529f7c01308890e561ca839b1ea54fb62828a22a7d717fc91553e9923a25f449553e791ba3a0447e53cda79a21ca9f2cd850de54f8e9ea85f30bea1994732882ca7c31c444be53df856e0a029eec5ed0be622fa3ecc7d912d14f6e116814b038d4f6600b80b4a7af051c2db53d58bce17cc45c53d380b209a29e8c22d038e07bc379539ba736245a9e7c2cd21014f364528a2d12392fae24a8beb0b6a4b7c62d53cba18e1cfa9e4c60511714f1e2fd8910a78b08ac1cf81a103e54f0e2d680a4a35346a449553c190de302c45052eba5d622225e0c11517814efe49189110ca224ba9dec5ff0c0220b29ddc17521dd4ee60ba85dea76f17ec36853b5876217629d9c4090bb14ec63d88d52a75f0a7c40153ad8236038407284d8a757164c735539b91c64e6c45e53a98b26169a993c02b1fee4c9a772c04d09b525562958f5100b20b44772852b05a225540528754a74f23749d2c86f23ea22229d1c527145d3a462958e90a7433bc4429539f902e21c44458e7f11bd4e76452889d113220ac2d38864a653149c99449d58c4e27529cdc5a710754e662d383ef0e1232d2694c9171d62215a35dc35b1a51198635d8660a72f10249575395935a361c0a9801f07b54e4e0bb82c327233ff4621538f892a0ec495750f9a1f233129c6c71b1ecd485e4428883242e218c7438808a717192c2da9252a6a34d4442a4cc185a233029c4ce2502354e1e23b84b0a70b1af49c1c4030bb14e063de89dea6ff2bbc015537d965224ca9bdcc3b0f254de624d849f0bb14dde10282010bb52bfe48a8aff1189082e103820b0bb54d46466935118214dd62eb86f2a6e70b5c6605371a55e29144d085daa6df0ff4836536b880625b29b3c7b914154d4642a823d10e1496646c88c524b221829a4c5dd0bb2083c36353378c3a05d42ee53159206214c98a8900a64737644845315906a3ac447e52af8bba3fdc2ec4495893212542ec526b8bb612742ee4ff98c660b647fc5259922a210c12c8822a36746cc45d524f933a208291ad30b25b51fee49988ad0ff621ea240c4510901392e78681c6959f2b3c45c8e4b121547a6927884ca3c307bc0ac518380de202a842c0091b0d3a2e13180211c6703841d44cdda3d2242a62dc8950b6a11cc0104bd399ba238257cc23d1d15267640c881d082a205a4c3cc5b114922562dc81ef0b691fee9848a9a8a8321f4719887282771d94098c131130e04ec8678af882771da4098876d0a8215bc4c38af90f7a1d7c98b8d2d133a47848c189d10bc6225492f926b262a48d45e987fb26a204ec842888f1d3620ea5e9cbd3111547864c38af902621ef4696876d0a82160c2c082bf18a200aa4cec98715f24c5c3af876d1bf23f1c4ce4af995f23e063af8e4095f31db43b485410ade47844c3875f02621db42a085830b020afc7c08d4f24b22be499a84f509f21d542a18d8b07653e0615f8c7909ea3a7a44ac91d12663e0444a503590ae218442f903510a93146114835718a1478692f92aea23b06240e24f5780fe0b149918d10844f089c541c1730389261e4c3925f0eda15042b78ceb1211261e7ab89870ebe04c43b685410b0616042b782b915061da488e933509ea1d5431688ff24d61cb4339511d85721884932875509ea3d12541c62f13ca13d499b498782621db42a0856f1eae261c3af925f15063dc467b82389ee318bc99d4a8399ee33824c3c76d1eae04c44c38b650ed22a0c7b8901314293dc6317911c95071da44c3876d0a8215bc7ab81310f6e4d246e689cf0e0e19ca4c3c1310eda3d5c310875f25a21da488e8a15130e3fa46708a8323c1261e3b692d1142a04c400b89870a4a3dc288ed33b223945a68b488cca6cb059c54853638df21bbc1028232a6c308f4731535f91ae208442f8913108209644614c6780160224633535da33e1dd49acc9010ca223f29abc22703894d4e11e8343051627e23fdc87110ce34243fd5351901a206c8428816a693) (q (ReplayFast.packedGroup 6 0x1f403c8033212a01fc169801119523d4c112820d037a2bb40a0802100160f1c2298bb49ea71dac1ba4ca986ba00ac1fd8ca884132adc019838d159201d4315834b00fa01e431882d300221a0c104800b1ea60504930816d00563904654c58509f50826019909500ea01fc1a58ac9071a18cc053862b002200241fb8ca908860f1c4db802102962bb41048188a12b0b4c02a9001822e3252654d24d076611b4246845e956f01d403e807900660b4c0088ca91ea60fdc221917500660b4c55b8c95022e40e255bc2d300aa025c55b4f53801605040b6802b07f6110c2539304995301d403e807f00f22b2416980111952025c08b8f53005640e41e3800b028205b27a9c029212a00241e3818915da0082654c075071a18ac3198ac9014e00cc1698c9500aa2adc1e3934302820d2c06c826105ea43f44834075871a00cc169801100ea01dc7a9900100aa025ca208325150648749a1814b036a00841cf83c722420fd465454419ea60e349f4c633200718c43158f9ea00301d47a9838d0c6618c43158f431f3d3d4e0198f5280eb00cc03a8f5380b2136c5dd847b1bed01d61c686330c6218ac01982d3002201d47a9809712722b1c55a4075871a18cc315863100660b4c03a8115192a01540818939156a0c941cf81b5234d3e7e49c8ab49c4312e425b88da956b24144819441120d2a0e0a08a7b864a469a1c6cac900660b4c008838d004e01f403d8115246e3e7c53d8009200529ee1c6803305a6045464a934300222b2402a9491088e0ec4013807d1cd201ec12b814b004211dc710810304be29dc7cf9237145e036449c8a7b0eb61d8c9f44a7b927229ec208cd1d0eba523a1c6cac900660b4c0088a83192a522ca4b8117145e104401583fb1a2a0fd424e848f2912112c0028077158e095c0c4814b038a0084118839d071a0f4c3d58a7a882300cca458ac905a600441128eb9038a05040b9841100f2141a541cac900660b4c00880590096015404b8ab52686524422383f507ee00ac048822515052ad6004814124ca2ad4015948907f64002a48d343078e26dc010822b29212b2601982d30022187ca4d8ac900560ff4a4584490096124c5268a4701212b2630f82d3002240bc0198075020604540058c9507f20154224844708ea2ade4db901f004100ce1698011156e187c8178033004e524ca4c89b6806700441698ab70c3e526c564809d0142148c294852d00560ff401989b7293a4c04134549d936e187ca4d802b07fa46ac57a8091000e2b1c1f083a9088a12ac3df4033956e187c00880331e41526e0ba82250389526603a94850015524e04e8ab70c3e0b4c008902f014209a4a46802b00ea040c005839f07f24c060cf85dc9e430ff4199c4a7088900ce04e8ab723562b2430f82d3002240bc05085290a5a0f1c23e847b0016521c03b8033158e098c199861f0a0a0bd41888f21038a05d41ba83a70f7e26946874f2184620894790802b26f215228d5d1ab26012b2655b861f0a520274296850505a61d9456482691d720bd419289b704623c848d5c3d517613c86a4c8913125624bc2fc91ec959314b455b861f05a600448178529025a053c79082f5064a46ac112819f159146ae3b2861f038a05d4a49835f020a445c3b191ab2933036487e549396922b12790c09d05a6098a564d09d005601d4790800a956f0b4c04e8263156e0044169809d292e028429185290a5a14141929493025a5264a4d82310f6a2b248208a1d06be2912a4dd205127a47b48eb8929125e195448854998bc647b44825493813a0b4c1324ab780220b4c04e94970a4614a42968ab7292609a41928a7aa92f3b443159236a9270b4c296809d0a52148c55b814f158e29ea55bc0a105a60044118863120823ae40929491136e05040a785230a52027429694930016525c1e38ab714f5525e04e949585a62b1a55bc0110c6212b455b8444a927053c2918529013a14b4169801100ee2b1c53d8631095a2adc0a0814f088a11f45638a7b04621bcc0e2820f031129ee49e8bd316ba1f9453d5491a91a07141cf827d031152360148025044a0714522839ea9170b4c0088c950892111c08b8475207326dc8a18020956f0b4c008903900f20fec1fb807d00162adc015503985a6004481c81c51d7204942088c1b00ee05cc01583f5291110460c48029004a104281cd48d073a40e4a45548f920250244988ced123552365a6948b84620b4c56393cf127a29ec5e987e516ba3e441cb8f9e97a72f4c4755489801602440a0816f03851046208800701214fa648293e91ef340347bc45ab87ca16aaa43c075022a31daa42c3f922ed520e62181771ff9520630885b4a8f312eca3c547d85963432849c05b05a214ac84980be840b51fc2da8029040a51f4377547f8b6a327c37c947d886a3612a3dc4b911f549fe93f88d8a8f3138468e898ca8ef0c145b34b098a9e2c22a3ac8631db62112a39c7650b0213cc9a45471858e4202a37c713256151b644e85091135475646c91d5122951ae14a881ea8d305442db546794362392a32c6051549518e3098e64a8c320ac158880aa8bf234428488e2a8a35144469545d91a622a4a2dcb07103951662fa87409f5704547d551e3a3c6220aa2bc61d169951560be8b430e9209faa29c77311ad47d646e886f23ea2282a28c81d1c6a216aa27c60d0bb1) (ReplayFast.packedGroup 6 0x28d626d9151005e001c4f5c9b121fe13fa06acf1d13b22f34017808301aa163c68a849f03562cb24b2c52b1dc9250e022893f8a2a132a3f8c71d0ee51f460a880208f3704946af47578b6a1d1c3c746e78cea460236ec4c10a56399c56a43e987d20fb44b546b780ce09ca25bc7bd146911768068906886b22dc28a8814886710cc00b442f8c3a1d42208c61d29050fce17a8eca878f18749c9439d8e3e250a1cbd1cd112d0e562a48aeb019200ac0bd800a871b0ec41bdc49508b9043e1bc837b042e043a039c105015500063e887f1096e36b4274807300020fca199c75f1a3908260e281c3045605620f0ca4d12be0d644d041898f3624c48f2873e82db0fe41e5844481b300845068a6a80eb0044169949b006608c48bd8eb90056045403a801b03de07840f6814d278a0ea481381030a5202d4031905d01b2175c21693d081b3111436e8cfe80eb0044019823105a645ec75c817100ea0454010815901b239641fc83cb088a05b47d583a90206039c05a416d8dce520206cc2d30092521a03ac01d003e12b40ac83d50d0a4dd4222403385a60044019893f01b2187ca4d902f02da008403a823122f63ae40c4802b022a02d4025838d07f239620c4c4ad1e421abc23e86f280eb01d4294852d031248e449f816d004200cc06c801105a6187ca4d82090096521c01591ab18ee0e541fe8f210e5604b423e8333038a0e5c17a831103a20f1c324839c878f0e5c17a801101b2187c169949b0412012ca43802b072a04b48d580750a5a062429492390d720e76482927323510e5e169922304110cce1cb82628413036416980110c3e40bc005893f02da008400880d90c3e52120c4c93f02da008406c82d30022187c8178075085e10d4a4a804b00160fe41e3844482db036430f839c81b324fc03a85230a5214b4019816d085e062431582d3158e029c192850505a602b406c8225073e0d7420840d9809602b4192850505a6082419980a70d6e34742f1875d01b24814915929b12610cce056832505a602cc0da8f09073d082690e81a513d506260b6842f064a24fc03a85230a5214b428282d30022062411582250042525402580ad1506002c21a83c7066611141f289510d6e1d7c68e82088d6f1ebc1af83a2831305b41698ac7127e3ae40a5802102820b4c00881c502da0c9403a804b015a3964a468189066510d61928435085a402c13183b30b23012c005442f864a24fc03a852905a608c4318875f1476306478d84770acd0cce1e3802b07ea0cca1cac03305a631dc13483971d7105b603a852d0a0a0b4c008816d292e50f4482416d80ea05b4213842f0a5a14141698011009602b41ca89510eae050412f800b07ea00ac0c48591038906260cf86b703111d5e29685050b223ae20b6c16d0b1718ac9e7416d80ea2594056804b127e1d5c0b680290a5a141401982d30022162c2c881c50a0e3ae40928a5504be0e343df8b2e92cb24fc3ab816d005201d4296850500660b4c008949718ee162c2c8850713ee0e0c131493f80660b4c02a811718ed1d5e1698b1f006600441698115016a009403a852d0a0a162c2c88eb90a0e097c35bc359178116461188ab48a0f0b4c0089447038905b603a852d0a0a0b4c008816d009600aca4b9039044a162c0e28ff7156a12b4379847d08890e56019801105a602d4112948d04be3ae20b6c0750a5a14142c8801105a605b403a852d0a0a00cc1c68ab51d3e48da1c6c2d300224f6c0108011095a11141e3800a80eb00cc16980110176425465680590096045403a838d072a05b428386b70eae0e540198cad022a0044169861f293600aa3abd3e91cd2111c99e847527b6008235bc03300220b4c05d804b071a32b408a839502da141c03a805927d200cc656801105a602ec025909500b201d41c68395022a05b4283800b07f200ac7518e6904ae48dc0a58021095a3e7c7708e408a0f141c2804395871a00cc8708395212a004430f83fd0892129c010839d829608ac75c4395805200cc656811505a6004435b863326621d5c1ca839d2396447235bc0750066004416980bb0096016480186b7279e3e7a35bc2d3002208c425581c51d72112409283f500151646315858b8c622ad21c6c0750066004416980bb00b20e3468a849b0922178c31586310c3e18cc22180d9076a390452a8585127e24e491591d7125224bc7ac8910871b00cc656811500220b4c05d804b015605b42838033195a04541c6416d828205b4015438d89fe02ae2c587650b2101d600882d3006602ec0258059212a2a0c0058325195a045403a83f5005608943af80ab2082083455c40ab8066004416980bb0096016484a8a83001632b408a83f5005608941fb83f907ca02ac1ae8a451a3a1adc7fc89390413435449c94091262294c49440ab806632b400882d30176012c02c90951506002c08a83f500563a8c11283f707f20c943b080ab0f7224e4104814f127a03643ae8bf1285a502471089651125082600882d3006602ec0258059212a29ea03ac01105a600cc05d804b00b24254541800b064a01d4010814b234d01d61e38447088618c489e4033806601d41a5807900fe01f484a82091506002c1fb906b00662b241c68633014e01d41a59095041201e4541800b07ee1d6c03e807f0022163c01484910312110c57683c70041082655b820900ea))) (q (q (ReplayFast.packedGroup 6 0xd430a89d123de2d345718395075a0fe420185b50d0a096c3ee8d8515ae43a434786ad18762424535cd1d0f25096e01a8615169a47bc1ca83f90e9e2b8c7ea4083962e28ca01ac6152462020c01a91ef0e9e0e54535852704b529ae873840915ae0604935425b8c2a002c918803523de0e543a8874f152e020c96e89d10a624b9c010842707fa10b42dc825b15ae00ac0c090e9157a1a3c61d8a6b020631c422d4ad7a6ee2b5a1cacadf289d00d63d880830c2a002c91892dd13a200d40128395018229ac0818081030230ec2ed868f0d56074c18c845ba6da24221cac035004a009c3d887b701061854005923125ba1a1401085b507aa11bc2048d430bba060497f8b1d0edd00d6041861524624b744e880dd072a00d434280210b6a0f549598c2707b700a411943958bb649ac6f840dda89e1abca0f40358c2a002c027801d0f621edc04192310bae037415c82d10302023c014820b006a031c064845b0ede199432440dd8bae013c00e87b10f6e48c430a92dd13a238241318f3d01ba41cc01a839523ee2b14047820d21790e562048f2d005212542a482330ede199461340838c2a002c55883db01064abc01593711fee0ffc9bb820b27ca19d434286650cee013c1bd8bed0f620e543a584f704c6037401a43958c2a013c86f815d23ba274470e82891656019c72884f906321dbc8c783950a962ed44848c170fee21fa60bc731068609d25dac86510f631bca1d431986320bca595c03509fa03242c740838c2a2ac491892dd13a200940418233165629ac6598d8519190f6e30a800b13a2176c2ee868f0d5a1ac46e28083138e29ac3428bb507b529ae06092d887b718542da83ff1562477491892dd13a236149b187b707b629ac70e43db810614743a584f307b6007408f81090196429a5dac08306760db41b7810701fe1d8427e80350a0a21bc01b82e7173624cc60b8ec711b12e6e39887949657020c2eb81811736456a58cc6ab0c2a16d493e86b10d5e399496e83ad07960f3c01585dd002e00840c08a6d0572389458c8b2b15ce021c5cdc10714252c6603d8bb495d7513c35786150bba3fdc57e86ad0d1e350c96e89d111ba24245758b1910de0ae48f7817d0daa16d493e8b9b07960f3c59580170042044603d8111176b015405a4b9b91ba1cbc00592ff26d92cae5cd83cb0a612c7604080cd142600d4843804f08f6008258cd44f0d5a2424397861513a222843478a9a95fb302436a8e6495db057446e873704d618544e888a100120eb41fc8403176216d46c28835030219dc149937715ae1ec4484834304ea4f0403792cf10292bae536886f0eaa2f8c48482cb11420d0c61d8bbc957329b4437875517c6242416588a1068630ec5de8755059622845368be305a20a2455c4ac9902a2374037890911420d0c8ce8b1c957321bc40a88dd00de24241a18c3b0bb6057413a4ab58eda4e9a535cd7b1562052412e800b14a64abc01583ff0d624ddc9f24a538106358427e469b8c5e27921f6c16707da1a6c2e6478d82e63e4a31ac0e301ea046a11bcf3d07a631ca0d7c0d50ade26c4033878c80bb147402e84d909b611ec1ee8007075a3464044810509f5017628e81af0ade43344d8802f22a201741d6801d07b906be28e875505aa2284052851d0eaa0a2416a8037253a06bc11b8635060a241a31ac253047a21ba11bd033109106be457886110fa3dd449940d590de1cc467540a595921e0411b80a526762b243d6851d0eaa0b0c0d780d513ca1ee45298f2f17ea17941d683dd003a01747dd856f0ec21d7431a89088f1b10a4398886e8c6b491c983873110ee2194431869315f9179627f84fb020a29aa11bc0a5159208dc1ec83d10bca2fd431a814d02861e26010805180a2002a31ac77f0b6d17966118789191506be28e80a50eaa0b0c99d8ac9035e08dc1eb8ab70f022fd4142ca8320c508de0528ac91e5e308c3c4932a835f029499d851d13ca1d54161818d15921eb492f87b914a606bc4e489b107ca15bc3ae876119ee24b448a891f0bca1a4452841af80ce029428e89e50eaa0b0c56487b90f5a294c3ae876124be18d4457886110fa2cac44b418d8a3a2ae2052cac90f721eb4529851d0c5218cc3a4861d014a451c11b807f1b362e0455b849b19aa063473d858f17120dbc0d78284846f1ee43d6823718463cbc1da8ab700ce1d743c6892d122a247c43089270e4219345f0478da4be10a211bc7ad24be1ee428e823709f615bc3ae930d121110a642988a110de0d0c58c4237803e38ac11b40a59592029411bc7811e5d029630e8ac90e9218cc3148ab7156a08dc0528c230f1a33a2052c51d15921eb43dc86330e92187455b8085010e10a427d8bf500b602947378ad599d20082052c47d079a02943b0800b0b1e3e8c0148c1e88530eb4537800b00523e8c3b08370846f18cc30e8ab70c522ad40428237219a38ac00e856100ba2fd211bc51d0c5218cc3af861d156e2ad40438ac90e92178c3dc87ad14a615bc2c78029046e1e0426c4237810a005402e801d00360f7411b80090ec205640de815d0eba2424984842916624c8482c442988521e6255bc51d156d2b2628e93291b3a1d4c74886290c3a0b3c1618ab9946a2ad455bce4313612ad628e8a6b1507009c0828a7b94de4332535d06301121364003856107b9294e31787b71b39) (ReplayFast.packedGroup 6 0x44ba608cc111199047608e80ec9d730b2c4f44e9f88fa135a74cc02906e53a1e15c82629cf728644364e679d7638242a24a6386761e6232ccd1526790c2e32c830b0ee91a9e0078464890f298c35384870b9939660ef81c093df18bc4f74e438a4e12da710c71d05163dd270ec573151d37c66f887529c0f0b3c0f14df18eaa18bc3e14dd189b611ec5fa4dcfa88a071a570cbed15c243a26d6c07d00f24dfc00544b595ae4ddc35884b49ac313e408292ae9a334de4957810509fd34261658c4513ee05f44e2402d83c6058c15c802c99ef43b41cf4cf38a3a0b448498059164e02ec05f87b91d3133be1688b891a2203e49c44ce987fe2dcc7038493269133366ab8ca9a0be1772646cdc71bbe01f44d24c7792be10140bb861324d650cc828800b186a413c5724c7190fa23ac46c8e87104531261618c78950b0b1c5424c1797ea136c1ec856a96d315cc9164b278a56424c4aa8c731ea211ec2b54ae39aae1014659860f17ca04940d09394956b058c01a861513a22ad2570c4af003e08ca55cc01b0ad52ad662488fc83c700d459381e3233e18540b189d1120e22845088889006a23f40b18c1689df05f4274cffd04fd078e30a8e1d276227447c5851d03c622844378909151e228455a8d1c83c72b840f144378e5e13ba0f1ce1d0a3a3e2c30a8b272762058c01a89d103c6347421b88a111fa242448388dd11da1c64508888909761cbc66385051dd613a403383e514262d0c1b1800b198a4e3c26983b2886f141421b887d11d6208ca3c88fa886f34749414397a74a22820f1ce1d1f16185459393b1006a27440f184370d1e1abc35886ab072e00240158cc70a3a3314268876d16d22c5c61d879519990e5e661851d198e002c6af817d0eda30ec4838b17273e1c643ca8396886f331c28e8cc3086e176c2ec8e591e5a1024130802704ca1db478184d10a9110de28e80090bb2176c1d68403157202ac663901709a21db421b85489573331c28e802503022da4268901683c7387428e8cc30c2a078c9da84952765078e70e861527622744347876d1919058e01a861513a2152c0b18a6d05724ec455c8f8b0a3a2b8c6638c7103c61db45b48c770d1e3236484851d244a4db263bc5db0bb205f41d8800a96d32da48438a1283c7058c15c803515722b8c6638c710c2a330c7c58b272762274463b8ffd06c605f40058cc500b61dbc6a186ab0cd20ec4324854503a2078c1304c7794da141415c8c45142605f40338cc5006e30a64508835102a0aac6144c7182c60ae401a8ab915c6331c30a8a6d0a3a3e2c045933505061abc0be938300152b8e0b18ae18c2a4e4a55cc16305722c9c30a803513a211743b68769153f33bc48349c5998a00bc87c467da3b6001c6734163806a18544e88163059e2794593867d0a3a467c22e876d138a058c1678b270c2a279433e851d10de11743b68889048a4c3c4e88b17267620844568933052a1cc43ca868f153e414a33ec163059e2c9c483861502c6279433e852b006a0b3c593845d0eda467c4e889c58ed2404a33ec163261e18544e8867d13c9058e30a8163138a1d949d887b121820b446ce886f102a23b445b88dd097632d41f28ac2938b152c0b189c51c3a0b4430a89d1006a2284437890915720d0c3988ae317ea3cbc029800b1e3a2bbc78783dd003e11d41198fe0938b18544e881630a3a14ac33ec5050cf926060048d5e8cfb22844378909102a237455a806f1dd623b21cbcafd072d120e00483ad15c1108e3db878f0cfa28ec33d805b09ba0ef400483dc82c7058c3b2875b08b9058e01a88fd119621bc0b189090ebe1d843ae873111da2224480841f848a1ff2016c02d02c63b2429080350ebe18548ee88cb11fa23b438f84b918dd058e30a89d1006a467c01691dd0d96242441a88cb11fa241c638876d189215544378889048a1cc440a88a1052a23f446593c100d605740b189c5116e25c421a800f0c06107c2118ecf09062602638c61513a2241c01a88fd233e11746244c6f919625c421a84c698932aac60bcff10ed62402016c61513a200b43b68d1d2511165e547886a805b18544e88071005a33041f5d1f5111101c68e188ca805b00d430a89d1182e0b44593890911ba467c2e88c3b106a22dc46588fd12e221bc444824511420a4c38784cb2782057c3fb83eb0b2e00b40b1800300e21f7a60bc6150a622ae25fec5731ae52ed66e8876516392d561e18b54872b1024873802907292c765da8e21118d2c5e6e78b1726952c66684887a84eb28cc981827495fb33cc4994aed9d8e132c46183c312252bae02f80e90f1d2b26463880f176a263212dc86d0686227a01ac25b289e185401a8009029235ec36a8aeb1b3a2ff44d6425b84b6185401a81490b7248c4577800913a21d3c21389ad1b3a439c20483958d5e43a212dc035029235ec30a926505a20ae414489af072227443d8874b0daa096c5f2805b17e9096e1c8825b00b6136212dcac910dd00d630a8035000e2c741ca8a6d05724e4c12d8d5720923c6420283ad080605fc29880170b6a00ac088868484b7096c01a86d516310e5601a8395080a096c30a8035072a0eb42da86d520922bb443743958c2a513c57e8394976b38846244b2b87960fe45d88394963b096c01a861525ba38f41e880210b6a335402d874b15bf1374791826284b7)) (q (ReplayFast.packedGroup 6 0x26dc0f782630d1616cc010804f01c249941cf800b22420ec44b643afa50a473a098c77f02621d9409d87c082631dfc239864b08ba117c82a8461004e00a424b800700120ebc0c18f4504fe022c3d184fb0f821d1c29081311b0e4b443b9935e826311cc79c81ef00421a2c2d9841d000e11843ee8130883b16d432582b924ca053c20c8f4514da47bc045851d02761dfc46588ed2346241a20cc2b91e8a00940818f7c827b18240c5860f027a1d34292851d102a003c20c88a10556292c5ad812d1f9641f220cc525102a183c47f818b0d960654437907d0e6a0a6499f8199025a32bc4448a330692105e3b18908832b14943a6851d1fbe183c09d87471a9e3f2c8e28f45001605442d884f70766065c20b835b0329105e62283eda1a60e9a0cbce25023106561a8912106ae115c22690ed0ede39bc745413d8c1e104c0c580170c1214544848dab1d9a0b2c51f813d10de314c0ca815d050609fc610912104c2098c0a485b12686100467e84fa832b183c1658d4f11fe24243968dab267e17341a683e5032a05242d891c500160ecc22c84fb08ae163a0cacfcb1a0a486a09ec8ff12121cb43048e05049a167c209818b002e059c1f68e950b9a1bf4384870b032a086410d8197102a003c14c819900d61f6409e4197859627a451f8cf3027611744658197006e132420b84cc832f28fc16591870736098a0cac8ff12121cb40b385cd1d2a1c2c38486fd059627a44838a3f0826062c00b819505322054679813b08ba232c7eb812d032e106420e84c69faf2c943bb419582ce1cb40cd898f032a003c1a4812d102a39544444ecd8a2a24246d5860f11fe18240c586cb11420874766886f20fa0a4c93b8e949d9b2284209818b002e33bc52082b9102a3f5c0968fdb04c1145630784130316005c30486cb2036228428a886f19de290415c8815001e0aac5ad815d0f4609fa28ac8ff031609ac39a82790ed644fa021c71b0972145476384c71ede010c01e8ecca17321bc853cba1111142568808025264d41ce1eb90b89cb304fc72c91ae9f7b0f242204d7f9afe24ba7c4c81d0a2223926e5c64d16b1239e27f8d6109f523066e588e7103e143c4604f33986614143928ce4942f16dc2da8151142d39766818eb70d8e127427d464780120f443234c339f12241260cc61116052d060f7815496074de495749ff8c264202346c9ff0ed20b1c30e87550a0a0894029868d0cda467c00f845d2396192c1de803728a6467c22e8b4111d91a364ff8225058e098472e81ef0d1927fe11280530c960c8c73c82f5233e24d63ba89068d0f06d498041a58bb206942f0467186aa00aa20fc01d00360c8c02a917f0d19089620f86710eba0892338c325058e08c43dd8a3b13e6039460c42258efe0892323d14b0bb241ec9a44225858e107c192875b044a05dc875910f1e864da404b8ffd036a0ea2112c0530c8e089430985e3058e107c0198325158e098402581ef0282002c3438b0308fa0ecc8a585d1126a2412112c225064a3ef2112c325058e1d84112441f864a014c163877f18662b1c130804f005e19c451d89ff0eb61d8420f82259e6641cc1d08225033e41de2ed926b0d8d41ce07c8df326e13cce1d483a3033e3ccc2ed4c33864a0b1c131877f064a014c02f80e10eba41cc4f98613186541ce19282c70eba098c840805f186638944f9441f8ebe191c8f8814f0bc6187c839891110f2248c47b88d5083e224a839c57f126941ae43b905f853a2072782c50309fa0ffc29b4e9d9c360e0439f4cdba0be24d2323c61d0ccd014e1638ad508fa11cc23f8f0500a60c94130814100164fcc1d984d72296191c4cc86678f7227f2323c2c7064a39d466d405395aa11f423f8f0517620b1c0298171028204ac21b86470d0510de30c8231037d014e029831115aa11f45d8847f08e60b1c00593f30766199c26b84032296016412f8505002a37dc83584370c323a7221bc6830ec61da421b506b858e187492089fc9bef44848874437a0e624c2029cad508fa11fc23982c704c6098473a80530282002c9f983b3086e135c8a58cdb8c3a14d221bc2c704c2050413180531cea2b5423e8bb108fe11cc9f983b309ae0f948a585051bee1a0c3b1906b27261da468e8c3b1212237463f8cdb086d41ae56a847d17620b1c73a847327e611fc26b826300a609840a083b3229637dc8355073a0be47b2835c6830ec649b43b594830ed224c46e7905fa78e4f226fbc2c703c614d256ac2c71a1a26dc56a4931926223dc43c889311ce15cc5d04dcf9b9648aa333c2c704c637dc791847d09b911b6355801f0cce1bcc2368dcea0bb23ac50d88d89b9f1dac32481d11c892b66317852b1e9600546e781c48e530ffc56c8728a0b3494c9754cff87fa33fa827c7911a3a33aa819c7b313bd405e47e85fd106940169dc802aa00723342fc88d29ff3077c11a4fe1856e34427eac71125613eee2ff92b080f32ac427d84fd00f201f49bf914a9f3f1ab46ef4f93881629bc7bac00722a13d6633a8a889ea704940c04f2d9ea231cc23d90769e4317fc3a04f1d86ce0da4a00802a96bf00446cc807f16be03ec80249a1a86631dc0bb895f1342040c1414f0f962e27e2781c2c9064a0e8a772c6291dc130463158a5a96cb09345b282f704a2304495093549d9f227c4198ef111dd3b2612688a3026e) (ReplayFast.packedGroup 6 0x1d6c0d88c7116ca2422638c74f0a4228247a58c7096cb347458e828916ca0afc8d5921711ba012c5f7886ea3572c746dc858d1d93165447e4b659d921e44025888916ca3d844274ec9909220ac43f823f1d9146a601380250d914666430891522fb225c4578ef11085273e0d8875b139d45d64258881105a3bc444c4b65847e2d9283dcef1110538b64278831110a3bc444e4de99bd24d442ca88a7103638b4468504fa4fe218281ec7210e1d3da64c688049bd337a442a4c71963a347461d904f18e11ff648088ed0ffa232a2e6c853106a22dc2e68814810302040054ba59a662e927acc8531e6b20d447e88a11de222226dbc84510e2209c6db8e6310d13c5ea3d88d89d2f497c5f88cf180961c3a4b9c34925890e4e9ec8530840b23842b988f0836318843db874f0a0a25cc31086750b6e079c2da83b50f6e1d7c3ad8f590ea206c40a9820500120afc16b83930f1e152c267804b15d2148468e8b1d19e2131c8ba88c699e3012c263880e92e719d431087b728fe1d3a102d47f040a16da323c5210c360ffc4b9849f11cd08d6043807f010a09f40bf817d21be00ac00582350bb2513c8968cb70766434c22689b7004238941cf42359952002c01589a51692174c35c849f0c8e08d2654c00b00560c7c1e5907a98a300946284c898c464b9a50fc281143e03dc0cb47d784520d741d341df8de60e643774077873e322400d81df05e61db460d87d700ee0342644d0d304fd1c8e02088288e3f0c9c81e4701845245f237ecc451e2e271a348c83d10523d9441d45599952176211ac53709f5012e8d4804b119608ce38f88fc8097232c391804b10a507ae167814f28c6071c0f58cf0809746ac3b0804b0dfa08cc3078629046a005c5bc87b90f5a33bc3ae869088b701542ac42338e0247bc3d686670ec21d7411986cb0df64c8c22d47018096199c37e91dd0ec21c043a887ad191133c60a78e9699131d7411986cb16e72424575c88910de2a36991897a8dfb012c3b082330d9647dc65882cb1e6a0ae416786fd0f5a1e2c3ae8b1704661b2c37d923494a7196427d478b8a42189c5b983ff1966124c99e47018ebe012c11a87830ec21d7437e874b0f5a0b3c14487010df61a4466684052296101c4d6825d14a6163c27e806704e11bf602582350e9e148416782330dfa04b44508815116e3da441a469184661b2c91f869119111bf602582350e9e14843c1875d059e1d844d685b9075a333437d82330d9648fc37e47838012482a11ac76104661b2c37d85e30c1e18a411a8fdf05960ae43ae86fd8eb61bf211ac761046a0a2416582b90c521e0ca1488350e021bec4c7886e8f07183c47f46fd962e4c2c64446918f222c5c37e4235846a1a4237ec2330d961bec98546918c52183c2f1876104661bf43ad875d0f06247c421887d0d223a523c1c2330d964c2437d886f12f2222211ac04b0c1e18a43b082330d961bec7a280670eb61d7411a8a41032a4664484445784be2baa11ac6290c4e1ee43c18263006e232c21a8c28809733c415c804b1fbe08d430786270c5210647a28531011629040178456846b33c415c804b1fbe08cc36591ef14da14c43c58f3b002605447ed801d065a098c11a804f0b66002c87c841c846b16d47ed83cb231d012e67882b9046a499454680550096283400586810b6a0f3c0104a8d857247bc22bc78304c508d63b0845719e208d4307813b0f22347437d875d0ce508d615c83250f72277c7a189db19220984307862702922a3429840b3864a1ee4333862913d2098c05980ad02a208d47814cf188ae1d843af875d0f22347411986cb0df633c2864c75d11c52486864892088af115c30791cb239a47ba8e5d1cd08ae183c37f875f152e1d6c68e8c7088af08cc36591cb239a1d743ad92db256a115a8ebc75b1211472e8e591cd8f5a24228e5c13b23de189c3ad8d1d24f508ce1198902a38b18a45a651c3859642ea119c8cb0e3e08cc47e51af864a28ec3728e3304c508ce11991ab91961c6c4834233a356232c3918852840b08140f38232a3573d648d4c8cb0e2a24127accf590cea3f1c3db86210e9e4b74a3f82050465469e11986f2a33f015415b8262a31f013c00546818d0251a28c3caf126c545fe6c3875105b636d4666939508064aca5edc64f17b545d64c68868a2a30cec68491be9acf14846b3514f905e21a43768e1ea27b1b941d4512f8c4247ba88ec7b9192143fe3b187c2a1fb1f441304a4b8c1204b452550f982da0fe425884931aad439e14c8b929ad719946b550e1874608d61d482030469435630e933aa10b2da44694fdb8c4e03627ebc6fd12dd292620490e714913df624d810500553c660bb861927213b3615a8ffd221d3a66160914e9d17149c82b4e698eaa1d4c31687c29a0b49ac2ee8d5f25664212629c71f0b512d0e0028b431e3212743634c2181f203dc143496d8f861d423ecca1911c91f2e0138e988e9b21447ae884c87771f2c1dd87d48e1711743b9468b8bce4ac22e6c2591195150e02b80eb09b1145629582d100b202ea266c40726f2433224bc52b05ae1d52230c2d713d11166013802906e1115e5da833318e10ec66278014875f4e1c73441ef81be0082098c4730efe04c40f7845f08c200a4004818304fe1e8c1a8876e83df04c43bf87650eda04ec2a180cf0f7e1ba41d784731e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ae260875f0b1a18b430a862f0bc606c423584bf10c22454421891f23aa04dc2c98c5288d7130402588ef106623c42358850897f1d842c686150982006431781b1141215cc5d2902110ae229441c8ef111191286431858d0c5e06c425088a31056212425ec3c316f512860d888fd10de214c2c6862f078606c441a823d265a059c548924888af20cc43688f111f6227c5b2885080331d7c2c686150c5e1c3400c8b1d0eb63c5c25084cf09ca115c25c886d02ce12f47568e1f113d12f622b84b909ca16343af875b0c2a18bc3b08cf088af13942c686150ebe006426781b1097a1d6c31784bf1136115c09693550596297225fcf170e1a453a22bc0190b1a18bc30a875f099e139437688690c5a12fc2508b1d0bc61edc69690e708ad13962c686150ebe006431684bf036212f43178b1d0bc61edc6e684e51bd20ae47e5812d1b86232a272c75f0032163431684bf036212f431784a10e12178c09b89bf0b1a18bc00c875b0e0a09343b08984899f23c425c88ce897f22d425c88b0897b23bc25c88cc894320cc25c882e88af203c25c88128847007c00d856716e910367a191af08ae307200cc58d0c5a06c43db84e50ce6276c00c8f43064a108a00cc75f0ce61d6c27287b713b61474282875d057e35443b087050b1a18b430a862f0bc606c400c88e111c646f4206835904fe0574606440d8ce6139415f87b71aa2163430a862f081a12844f684bd16ea13743c780210dca38ca25ecc231e0e1c7a250c67b0ac21e3c26e8f15000a4b1a00cc6ff097612f425f88ef116a20cc4288813110e23c409b8018881b139433987b71aa20afc628802b0ebe1d6c4ed851d0b12347460187050b1a18b430a81b1099e380c369878f065227b408c83cd08ea1034250868f0db62ea41d346d38dc619ec3698e2b094119ce272898f0a3a1edc0d8858d0c5e18543168d51148228d43b0849d09f615bc3ae91d70e0a19ca24ecf931c5600a424e848f003e19ec954498f8ec21c143af858d0c2a1d6c3ae8c031a3a19ca2cbc8e11662238a272c7610ebe1634316862f002e18540d88597131e31ec7168ebd0976020c47788b5106621b447884e5275531ee295858d03621edc5bc8753010615bc4d884fb0136136426d85611c55263e3db858d0c5a18540d885e30c5e1d842cb875f18f638b43ae875b0a3a1d4c14485e507ca263c439887d0d8621d24c7c8ff162e1c343828d81131e39ee361883a8bcb13ec27f85e5020a418c26d4e2d913a21ac41888e1181e22122cbc75f0b1a18b430a862f03621edc2cb8c7b1a7a213c6dcc2cb147e0c94131842389a2108a69ec7b71a9616343168615036214745e7818c98f71c2425d88b5106621b42d388f08b2f1edc6a5875b0eba1d7c2c6862d0c2a06c4126818d1806165c43584bb10d9165e3af858d0c5a185431785e30b2e20c44708d8311c5165e25d88b51066165c4094c0391d612ec47d4bf38b1a18543ad80830c5a18bc2f181b10f6e2fcc3ae876117e2352c7a38909047a46ac1a4828f1fea300a5f9c58d0c2a18b49484b97a37e236242ac82d10622c1441c40838b1a185431781b10eb6497c0418855106e21c4451890b1fba2452041c08310c734f42c640838b1a18bc30a875b24be214c431882b10ca059c14680830ec221fa431c58d0c5e2e5c3b08862972f163431786150eb62a3c3b08d8096cb08f4146936490c7219442288271de2218a504ce2d11bd27c68ba88b893a741ec4664597a73223c22c6c1b10f6e1d6c3af87610ea21d3c1448b650a3a14ac68e858d14123d2c6048b17209e165c73d8d1d0b2e2fe440a8ff5111116363af875b0f6e1d3c5b2851d1a3a14ac28287510b1a0ae416588ed13a623ac2cbc5971139274e25d8c7a8b1b1d7c3ad87b70e9e2d9428e8d1d0a5614143a881b113a60afc4f8858d11be21c440b8b9711dd27c6428884f108a2e5c402458d83621d743db874f0a0a2d9428e852b0ebe1d6c68e875113a60afc2c6872113e116363848db90b2a16324f8c1b10f6e1d3c5b2851d0a561d7c3ad875113a60afc8278c3b0ec22fe429382890eba27c44358bf310d927c64448c3b1a3a0d248468811116620c4301800f026e300c0cc89f10f3942365fc8c3b1fea204c40d84bb1a7d413e3ae87610eb64234430891511d6249c44b887d0e4212eca0749d38f6e1d3c5b2851d0a0a1d843af875b036245a44e9917d209e24528bec8fd1a3a04e63908138a2d31d843ad8d33209e1cbc716504f8ec21d6c8be886093a71d743b0875f0eb6466468e89d31442221425d888693a7288444286730f261a3c4e94b658f6e1d3c3a887610eb6012c5b282d10a4a0b1490188891d3730ec5104985809626125b2c7b70ea21d743b0875f0eb606c45b282b9181200b46db8e97a2d223626dbc02d19e221bc44484b9048a3a5a678c8fb1066204c443886d1d3623c25b2c7b716ca1d443ae87610ebe1d6c0d88cf1209e0afc5fc8db71196205447e883526c2214a827c8fd209e41ee426889b20f620ba827c835116e205412c885299e328247a58bf9209e21bc67888cb239712e44764de990a212e44264cf190a622843988bf911120bdc6f48cf0a09f218444b88af05ee413a8d5c8111036203440c8c718d4225ba5b2c7b70e9e1d443b0852116ca0ae416583ea96cb1edc3a785210a0a1d443ae87610ebe) (q (ReplayFast.packedGroup 6 0x594099815a82cb4cec00c82c3189e00540e291010406347c828800a827340c48f38848826718a499d9339059e0ec204ec761223a18a499d8019026617746ab933712be269c0ae8647002a1d740f588a1013a2fe40b2800b22b62d2409c4165978a009c3ad9348826704cc314840717724cec1ff80150032425416180a5080a26b40a7815b97f24a9a099c3ff014a18a420289ad029e4cec0ae8177034210bc76f87ad0eba1d845fc8133027321bc8188a91121104ce00c8865115e21fc6dd897a813b345c75b4083915e1cbc44e40198f6e06c42c686150032020c09c89db013a1d840ad875d0eb614748da81331216223442b89170e4208fc69f41338ebe020c3db813913b6056c28e875b1a3a163430a91b50ec21d740d88d4b013a14141bb80190c5a18bc0b288b9105a357445988c5101a212c44091b30e422f9c152879d07e204cc17e8b7d0ca635620b2c18d033a059440b8f3111bd06769108884831b2014798884e82cb1854316862f0bc61b2c3908b0510aa2044475813702c9056e3b0809d01061edc0ad80190b1a18540d8804b119a233c4268593110608fc0c68dcd118e1ccc387418d82b61d84441809d036223342c6862f26aa213430a88cf105e18b4458804b02720ddc2f186cb101e273c0b2c2a5001e164c0ce816523f604cc17e822107821f3204ec08302720afc3db89db0ebe163431781b11e8612f41928b3708463e1c4e3905b013a103209cc08302b61edc0c681391482147446541398b1a185431781b10ec210843b087b7010606346e6875b02b6163431686150c5e178c0d889d30a3a28d41da875d093a43340db856f17e204e20dbc90d1116228c75a8914827304e4412882910861c8476b4139827204dc4294139827222bc4308ef1112d04e639681390b5106363b0888902b6232c0c6875f0b1a18bc0d881b703aa3b3c42841d5831a06dc2c686150c5e06c4844875b03621634317818d036e28243db80831aa24664652850f102906de3db80831aa200643af858d0c2a18bc2f181b10572290466385050eb61d7437e8d1d02ba23fc582859711d50636041815b0b1a18b430a862f0bc606c43db88bb116235444f882b9198e1d6c3ae86fd118a0bec45e408383aa06dc2c6862f036218b400b818d040a3af404186150ec21d7c716875b233215cc22b41b783aa06dc0c6815b0b1a18b431781b10f6e2334458882f10d2226c2c985a7118e1d6c5bc91e911b107560db818d02b61634316862f03623ab40ea88cd116220bc43493a9118d07563db8d4a836f06340ad858d0c2a1edc4678d4b02b6163430a88cf040a06dc0ea420598f606320dbc15b0b1a1854467818d0ebe18b4317801703623af41028082831b218c437818d036e12f42c686150eb6497c3b0862d0c5e2c8c0c681b70eb61d8425e858d0c2a06c43ae8bf1003218b431785e307860f7c9ce8e2d07de30bc4018c0f101112f63db858d0c5a06c46dc43df97e2497c1ef84bd0b4e23aa25ec16717e246ac14c84bd07de3f8c44244bd97e239aa1efc83117de20a21e1c58d0c2a06c40db875d17e21d6c3b0862d0c5e178c28e8d3d0bca0f946c08e6b1cf506de3b0815b0b1a18bc4178869101e220c3768735053228cc3ad8b96831b1d840ad875f0b1a18b430a81b1036e215c43988cf031a2fcc10281d58eb6247a0dbcbf9036e056c00c859303aa012c5ff886883ab06dc2c98bf9003216343168615036206348cd81d5207a21120eac58d0c2a18b40d8818d2336006431781d5105a20c4616880283ab163430a862d036206348cd8bf902ce0754459884b163620320eac58d0c5a18540d8818d036e164c0ea85a7109d07562c686150c5a06c40c681b70ebe178c09b8bf3051a075440988110ae61d6c41141d582ce2e4a0dbc15b0b1a18b430a862f036220dc45c890b119a21c440b818d2732237a0adc1d50eb6163430a815b078618b431785e303621edc3ae83df1a5a24240db8cdc87bf1634317815b0eb61d842f1875d0c2a06c45f884c10096497c00c81d51e8e1d7c3168d1d244e174490a8bf3273625cc42b41d58b1a0f0c260804b00321edc1658325235e1e3c131854b147e00dc28284c882b70f0c260875f0b1a18bc0d887b713b60afc211815b03aa0c947a182611c4a02b498c805e83ab1d6c3af858d0c5a18540ea858d0c2a06c43ae87610f6e13043af862f1b9a273c38388fd03f61ff20adc58d0c2a0f0c3ad875f0c5a056c75681d59a3a1304948415b8ebe13041e184230b1a18bc0d883df064a056c4f687610eba1edc15f870103aa18544ed875b0c5a178c298925909c2353c38384bd02ba09fc141812b22560cec27a84f7001600ac5de910a897b337426092590e0e2fc447e81fb0b922cc48218dc11cc620ea1efc3c3057e1edc2c684bd0f1e152c4ed8505003218b40d884c100960f7a25ec785227911ae140827f08d6339a250c08b041e11ae002818287bf25c426343c38eb6163431688b7098211ac25083c30096163430a862f0bc606c425e84bf05723f2c096875d07bd12fe23587610ebe130425e858d0c5e06c43ae8db6897b11ac3af858d0c2a1edc5bc8d1d252512860d888fc88d706c447e87b7094211ac6e6858d0c2a18bc25e88571072096440c44bd8b1a006431784c10f6e12842358dcd0786012c25e88251286200a25ec4bd10a5) (ReplayFast.packedGroup 6 0x201c4db89bd04c61174027841d0ee6497c499891d263a06b43ca4809923a2da447c4807a46225b43cec04b05960ae46c092e90ee6201c3ce854f11ea20cc2f888088f3b497c3ce480991ea20cc746889e900f4634467470d87521c341d147d98fb223d23fecfad11111fc644488531db6241a3e6cdb526e61f0a064c0c900151ede932918f04c51e7646988d9172e28dc4674785809641c238fc2b10e7d1c3610190ec844b184c1128e648e13014ca3145158a2a24b2383cca511c91ade35b80ba8e0301fc16280171a9e33bc90645158eca23d2048c05905a2005c84980910a2a3af41ec8e751d56099228accf316f1024628a82d10a562e3c07b896518e6024237ec05925ed1b962958754830b04940c24237846e39d2219c07f058a258c372843315251bb619682628dcb0a0405e80bb204e015c08d46e38c1e34bc4eb92b50c1e374c2958a9722fe35d468246dd8a561d4a369c40511cd19ce00484051999194e30d8bbd148d17ee16285251b32258c3298cd30bf5194e2928963080e36640838f568ca344541ac85dd160609f4889464786460e7a2fdd14b09f230d22d4c10726e116363b192528a7b0034494872d0e5e246447284e58c360f02267c0a504e9132e09d87550ebe1d9431093c30996135c2a584e5124e24cc49684cf10c1139609d87552786135c2a5875f0eca1d4c31087c3197a31e426585e309ca1db40678d3b1d5228d41ab916302ba30fc8db44e58bc64bea267c64f0fe1132e09d87552786135c84b875f0eca1d4c31087c324d20c840a88b3714f2497c85980ce871f0e3c31c44bfa12614ac25ec0591d0912ce2938e68890323fc22bcddb1211104606686a10d1e0e3c01784570822229222bc62f05aa3bf43de82310a4e2b640148bec882303343af92a50eca46b43508411019a19447b3876d11191046952871923590e6628e869a823f33b408f86c2871f03343b28f8084eb14746ce875505aa1f0a08fc56f07ca4332066c02f0ebe1d9430e842f019a149c00a811f1c0e2d34167902f24a61a0c3e1949b041209d40e3838f05ea0c441cc9025216e23f21ccc92726fa24521c7cbc90296002c131909700b6134c010936b0966120213ac765073241dc0cf826084132bcc1c7910e823f00bc21780cd0a4e005428e861d023e0b5410481770c3a00bc066851d0a4e10bc00a811f05aa08240ae931704ea071c096851d0ebe149c48388530822115c24ec8fd0bf622da22bc81d11ca31d443b441192022d5c47e4275805e033408f9317042a1d943af92530a4e4c8c48188b7276e23f2104c9810411047e017842f019a149c00a851d0c3a1d7c3b282751302090c4838411023d10c64d285de88231d942ed868f05431db402f4159a3c2056400f87e284871874161824284eb0334017842f02ba05dc42987650ebe147409c827518760a844058f9911390a863b2823d1f2e2a4436e41398272201c42282a110c909d643d8b19108a25d443241ab90920d0c43040cd819a1a3c0178ebb05860b5479b875f120e09d422b81aa84eb03343af8ebb05aa191c16189070d1e3cdc0d5c76518761db49b6811f915e218457e8974819b00bc75d82c305aa0a243af8f370c3a1d3c2178765086210440d5802b0782176c2ec815d02e2069c1fc876518761d3c3af89070f86033421286f30c961db458b827528e9033600580cd0eca135c26d8cd52686047c3b6853d06da04220d5c3fd0bbe06ac22484ab0f8510c60178457082210c222bcebb05863cdc217861d0eca0172218c02f0c3a3aec16a875f1e6e10bc48385d90862009c20492b31ee910c694e802b26f212543b6901d230910be29582d91d7510460ba9052805f1db4017875f153d0f063238a46805f04ec0179373262e04ec3b2875f0eda0f0401782d908210f065758bc2865f012c3b9402f805e4c5c197424384862bcc0f38158877b176c0d386f6865f1d7c3b68a9e805f1d7c017876d08ae241c667888880bf2c5c61d8794805f04ec30e87651c0e3cdc167802f00be4de4a3993490a6210c41fc902f0015017e017805f0ebe04ec70382cf093a1524881842e80bf04ec703861d0eca0cbc1de801d00be0f04005449da04604ec1678e070ebe10be24e8262877b1d94228832e805f1d94484813b085e001425e83bd005e43ac3b6886f111204ec703890306921cc420644bd8ebe04ec703849d85ea115e929804b126910be09d861d169a381c3b2875f003e052c8e489b70f8510861d483a101f23c1a206cde112010fc612289f887bf23644938aff12590f0e42988fd17f621ba1e0c2cf12ad0cbe19793b506f50ec620285d8865f126436390e5004a4e3a17ec0e703da097c19742fb85b210ba110c62117c5081639a85bf109221846f38a9a83ab04b44d641b78c5244ca0d8d00d1719068641a825911f906764c388ac831b493c411416582ca202c9d7880482cb059415282a11055059642482ab1049056e4378c1512010276314933b02b602740048007189e14841fb82c309f613fc0828c66813b029446580a5013a04ec8e580a50c524cec88e9231086a012c40a88a110a6011415084cb076a16e4096885316de1d840fd415b82ca057400c809d09c2240c47f815b265e31243d68add121217bc396875d267d056e31480a5013a447499d81330ec2056a0b2c0a5013a4474314933b0ec2))) (q (ReplayFast.packedGroup 6 0x1ec45f885e30c5e005c25f8d3b1a7e34f445288a7115e1a844b78433113934fe29582c50eaa178c8dc885712de10cc4274d3da6b225d269dc89912ea212a275c4bb0aea01b427544bd859a12f2261c4c31c4102ee2c885af0175347e2f388fc99e30fdc7de4399856e39d202ec62f07323dc402e4b198f7a354458c862f0121339e28e8bce99bf2f3c51a4b63809a02ea113c5230022089c5b181151b3234540154cdd8a0a1d0266dc76d1111334e2958a4299031cbc6404ccf84fa1782663c61902ee177a654c06305e531ee9ea941098eb2b547fd82bb13ee3e8c0439137005610041e68a248d931bc464f86c898df1cbc9604c678572078a62ac7671111314e3b2813b005a1db40178c3fa5822222617c35f222d30b6203808726fe44da60ec141086d30561608fa697ff13fc27d807d16052ff623b84ae97f710142038dac97e712043ca457d87a6136a078c57d01e12f9e3de8d52979344847f04bc5a6b2241a5dec1551f0e271c045851d02761dba190c7bd064208bc0cb8b2e977308bc0104ba98622281c1598351149e09fc07e82f3040e04a4a1a8a7881fb2ea407e81309753151c07e8060974b11ec1ee4b978c3e029a5c9c50d110915e62bc83470f2d2dee16189a096df14841ff8a5300260b5475d4b6599621e2c16a801296bf10bc1a0ccc1012104361a0810d06f9046e15c8cc3085e14ac6a880591cee005c05d9093171e01ec1cd811a967b0ae413f89c70206412a598c2b902fa09fc4e38b2b8206022a591d11b0c912c6e09281528d471a8c23247018a4a1c02223c44b088e123c94a8a5a963314ac6b149cb956e136a232c50f07de12ec39984ed139601b42324b11858637c20d7c51d0d364c5c0d744618a5a11824acc51712b12bfe30292b095fb05dc1434a2f8a4228bc009861b07fe294a575c2310f6a0d6c52a8ad9143a03dc8844ad986b60aec1d04a9f806e38da54dc17d0101078630981e109152976160852316bd28de43885f910ed28ce73c8a16942b16dc50b815100b613642b190970edd282623e868893e30f2c9f949d380a639924e7c15107aa26f24dfc2c7163d1b4e369903a934f02044c7c0c11c6d261e15d948292e70b04a41410f8556043a2e2c7350b891c062fd87008ca71cc43294189a3e206224b2c64124e51d36025874c84a31c7412844878e5a121a4abc0091655250e0258c6e926b48f49a349338b7e2cf247dc73919b5224e14f94768e8f07ec953468d80962c421c7c38f014d06de00481b68b0f17d46c144f59c0e1a32185c72f1df108d638e830a82f31cbc5fe40d1a7c64f72065c72f192500b6703802c818f1c5c8fc400b818e002a060c0c10015018e065800a80930124005404d809a002a018c0310015001e003806280c3001c0684005800a0182098c00501a10226002808881170014045408d800a0232042c8f11fbe1d9404285870b0a345c0cb8a45046a42fc100828119a6004c27a84f900161d6c3d0876714820e9c09883cb088e110c1d98623201504c622e804b11250216478804b0eca021411a87470502021c0158ff7217e1d9c3d5875b026205e43da87b108ba224e6bf8da3112620e489488ba9127012c449882f160e20aa449c5f505624ac20bcc8f10eb605e43ad890711f61d8c44948fb8eca4032449c04b120a1ecc851457f85563a3a0bcd23f0afe26e2098c0850e8e0a040438ff70f56334c3b1875b005642fc4788fdf001608d465883f702f20f2c28283b3026216d42f189b912091d1e1b48a44846b053c0b98f6322ba0a02042c8f11fbe009c014808507f6449c6548c1d029e060a042c029004e23c47ef87650e8e02147b1800b029e10040c184fb0eb61d9c5a493850a0a355c2f182351372224a47bc821108244a446148939156224c49782f911ed1d1e47880150052009c7ef8a5509fa444c7a2814f04c214dc62a930f0e8e392a47bc8f711aa3b2c49748f19fc201fc7e7835b06d20d9c1b290e3148a345c27e88ef222614944788183287e002a478c14921b64994858875b04c2015434292631ba923be1fd85230a0122e6025873e8e8b1d1448c41bf828606f40df862b002922d64b08745a56217d441e470780221d1211cd1a311b5013e33589070cd61da4027864b0839013e0d686290cca013c3b184ce809f06b411c86290ed219940278c490a0a22e481988b5125a246447a8707117d22e60d6804f265e19ac33290fe916b23b447f88dd0e172da4484404fa33606b43b48665009e0b547728d1d0ed64a34484404f809e19ac32585ad90a63ffc48342398c523a2a0d6c1ad0cca19ac73c8763110e013c3e1876b0e1506b6332866b1cf21d8c11c8887009e0afc431923f0ed616b445a891d035a28544618fd711d116b628e8cd50b5a1d52385c70b120e22d671391b5245d221e025866b0ec6013c44388978ed62852443c64b0cd61da420e48838ed62222431c6271d1508e63b1925f0cd6013c332864b0ed608e49758da48efb1df44504435886a232a42acb8d10a520ce3d989da902720d45ac88a0900f337c405882b05322192027c763009d1e760259404869b15cc43583431139013e3b58e79009e51f40278e790cd619943ce82b9069a25b23cec909162e1f0c92e870b8a3a36742d68cd4883b012c385404f809619ac3b4866f1cf219b4332864b24621e741a68f390b66) (q (ReplayFast.packedGroup 6 0x2f0a549c2d715252b8e1a7826d15c62dae6ce87b326452b8e347834f08d609b42ed8dd924ea0b2c571426d9646241c235834f04da2dac7b587c30ece280c3b2845d0096428a5b5c34f04da280c3aa8521280d09b69918b2304da240c480876508ba1d9c5b5888884db0d3c6ce932304da1e844d8426da64611ac1a7868f0ece22242ed815d0512019c13d88a110de0cf4122826c96d722845ed890696471d6c9914a8d9a26315250fd153120124ee1658ee08fe31f0c8f746b187ca3202349ca871111191e41a890111fa38a4429434fa6461d6c1a7437b943e1c341ac8196869f0d3c3b29322869f2404235861d106a11ac3078ec90c8e4c8c235860f24a60dec1a788151f5e501a1a7c68f120623b4307834f0a0a406c33ec8fd1d62214a1a7c60f0c3a178c47e834f1d62214c80d867d11ba1474465897122f119f6165856f0126138425d898d10de2954598867c869f024c3b388890f661eac19d835b06ba0d7c4378299048a0d3c339ce7d11b90d3e01587ab2222101c044834e8c8f240432389028cbb474c47e464788d61a4c48389091142183c25fc8fd1b62315224cc2d1097d11ae4cf890286f70dec481407390660afc1ad87b30a421eac2358281005201ca1bdc61b133d0cc649d832fa3d64ac20b1c60f0ce503b64378a8d1211034e30785b4800b240c076864f12020bac48180ed0c9e240441a8525102a1474465800510a626543b582a51cae2222002c51d120603b432789010cb623f432e865f0c96242400287710096149429082b91fbe1dac4448163065e23fc7a28fcb0e5a44dc0a88a11114206542da83cf1c8e1e5401080d31ab10cbe3b582b90c1e3cec2da896d02a24bc43288c45142607440438b2282c70ae448189090d1e1a646d588ff076217644b69137080e3402076c51d065e00163b8851d0a4a14842a588b7121240343b6837b000a240c07689010c9e1a4c0b188350c122d6445087f1057e0cc401380871a010cc615f813b032e0cc489090bd00550cc615f876d0052160420385031ec643b41988ccf09321524811900f06463a1a198c2bf0eda3424323860f17d64b8a0b1d00d0eda2224919890881db14745db40058a3a403409d861502c61484292837b0eda222400285db076203b40be88cb102a20d40fd8853272a0a9417f8b6b11f903b6806813b02c60dec3b68be51111001628e900d0276058c290852506f61db4444800517ca148428e900d027618540b1837b0eda4e047ac400586f6403409d86150d623aa457389a502c61db4444854b0ee24e544d68005024a2f946108eef270203fc843833125e203b462d4be59212012c638886e86f740343b68889027624242a5861d078e21bc67c8769019a06dc5588d851bc61da40668f250c3a2ac40158ea920920ec45f291a5033e1524379867706f533e6806876d1112242409d83c710de0d243988903081a2ede3b4900c97032e046cd849b22423442550c61f15e51c36192870d04c1212630586a585621d021a2c3450d4a1e523efc26502a2393c13147498e221c4c38b88ad11461d2442447578ae215d43ef444787ae189c29384468e931d243a5cc23065633e23a4c749141a016c1968f268e931d2c02c880b0e92135c2dd85b5029e097c41587570f1e1d6c45591291132188c3e247498e960164405805b07b20f5c737802111321e3c0a8868104c2178c1448749176e22aa3a5c4d909ba14141ec83d71cde2264131878f04ce0a243a5814f11562a844154cf99846054467c82669a670f442dd4cf9984605442b18a0d09aa16ea665c9d9179a0ffc0828b029833371c291807d183213ea638c731144108163c8820491e73b2c4794c6f82e23962628cf8f1f9a4d12601d06323820f7426d4bbda4be4b6c5cecb9d10ca209c439887525924ab25ced30b248a0d0c5ce816096fb497c4448d8100823c4a102c857040a211259ccc0f1111248649088e294a308449694a4d897633e21a7c7a7069d25be32792ac900b153c508446988d2201414c88448db720944178eaf100505ee68286db005200940bd9397283e1b761d68d868db735dc68246bb91a2206c42c8e0f1075010e2a780428b9f515c3c1855889cf1ccc0b384e70b9d14fe94e890311121e447c1853f1c2e31bc427453f8f2234cc29f46a38c3a2932219c7911092020c020432190de10cc9c092bf1c864c5c2f186150a3a2fc435092e5064220e441d882d106231c44214321886621bc9c09317257e1474350861517e2178c9ac87190642245c2d28b7d0eea04b459c88588d4318543de82bf18a20d6c35d827f08d6060c3d5808b0db63bb2190c86f2702185495f851d0bc6390c3508321269a2182190c86f270218542198e43262e1ef415f8c51257e141428e86a1123e231447583ef17e21dc4351835106b20c845de82651cda05744e38b3d01164aea351c8eb123e0afc6228a1308d6060c0928067195e39cc0678c028d43178c47f88b70d42471c9a6884e8d431a84740460387ca29422f4c00f0d4510ce9ac84330bd2155c4328feb01260b444ba8cca8bd310cc438809326b2219c2f482d705b20b4443288271996180c73045e98866219c43888750b2a4d647c588730bd234ec43286dd0f6221f4350896f10d63dc40488975108934ee3de8faf1a5a21f4638886a886714ac9ac82c51aa24afc7c587551fd6) (ReplayFast.packedGroup 6 0x3e0c481872f109e45344714213814606b40b0801312120cb41a68d1d04260eec69a80a3035a0584009832d069a242420c8dd90776032c29e88e30c9e08e21ddcdd914d50cb602f81ad121208ec65882bf1196214c02588ed0972056a11dcd1d187106b611d805f035a028c313804b112e0f043b58f828477017c11d81ad8c4e0b2c932832d035a16dc2da815107aa0f2c4db83bb00410cb631382cb24ca38241968ccd07f2109c20e9480865b189c1658f3b02a2382412d9481026a10b494a86b91aad096e31382cb24ca0f541e589b70042463c743423b80be189c025890904764dcc1e0876b111228843978d37109e20c47078810847724243b5888924a20afc5108cb12369017e051805f0f86359a02fc05f0146012c484823b1bb20cb43b6825b0832103442d884f10a20c2c42c441991f224ac474830b124910362068419192623d220cc8a10832234418588c888330c148a988f2881b231c44e8ebf11b5096e397853d0106096c474432d921237644448f83120610cc5d7872f04b7213c8a988e284771da402f80a3009624243b588891f06240c219833f04762614020880510a108ee397884f112620c202fc23b0026028c31389090fe20cb46ec825b02761db41a6805e84b724241968dd90c4e028c3f8823b0026096c1a6925f0ff62e7483f8794869b189c674425b8146189c3f88c3b12120cb46ec840d0f2a0d3412d440d865a242405186270fe2315a196c62701461fc411d801312120cb43c58769110630ec68e8c3c86db0f54225432d8ed6028c09d804b121222249748b17065a4034508432d90ca36f45cd423ba3ee028c3e680a302c23fa4025876b16f9028e3b080a28427234c4688d3716a5061606588dc8147012c0c288890eba028c009890914421cb439788dd0f1623fa051c90914423fa4313923d1876028c58941858ebe189c3b0875d12121a047ed832d030a2cdc2db826105962c5c3bf874f0a4210320c2c6270d023f6c00e91f7002605240c290f90cce084c53682b908323d14290904a8427189c3b0875d23ee004c10986bb1211084e29083f714a506163b086270d021d740a481d71fb60cb48fb918f25fa3a1c11d836d162e242420680130c4e1484529878b07f606142b4821300561b6e81d898e8d772c5c206c7d91876103234bc47708851a567ce89c48b4b0b2c1ac86952096169234ac2cb05063d147ce81250a4e2cdc1c28a3e8b4b022c8ed45a38ed23472235c0590fbd026e04d8ab6883b19b473c89b70777463c97e434f8a3a2f4466f43098a3a433427f8105180509b60ae8b5a82c3242418484c104da0d3c18484c104da24240868fe90a5a189c989816110da219409d876d1c12028c4448c3b175d0586484873112060c24260804b04da04347f4852d0c4e47cc5de8cc11c12028c0b083bb0eda22245d784328777193c44f91530e990d3e025852d08264b2c47c873102761db46608fb725e5058643a816117350c2605788ca84db130402589031202317448340a387fe33a49a480a326f223ba0adc15b11fd02be4ea80af26261f0a123c2cf18f102be4ea8cbd0f860b54009844680db189c1eb8a03015e3b0a034c06d00d225aa08cc7b905960c941d083a901f20e2408c410d821a09b446e410d821a1074184846b12064c8c3b28f1f1142240450f88532746012c0abd00d1601043620e830908d60d3c0869323114220d43b387b3127640cc4448d491b6a214c23488cb1d5e205209ac2bf20da4dbc1fc9121217a09fc1408a9b0055043641a841d12060c24235821d02ae4c8c0868cc110a621bc80a8a8c821b10743b8846b06121b6c1ef925306ee055c40393230eca240c10e890110de23b440a88fd202e1a5c34a87370976165438c86bb0aa61c3c08685a30b4a09241238969026a0eea35dc9030d76107236dd3230eca1074025900d0ece0ddc851415786ee10743b8830908d637641a781570eca1f0c6a4874f23de1db42968ce082af3764484841d06ee0c24235834f0d1e055c1b2836706d200ac18f909d04ee330c275c04b2025055e23583090d1e0d3c20e87710ece17642ed902b158a0fe40be80811426055c1ef905882af1074025900d02ad12fe78e910e883b2c8c48343df8a4e1c92184c26d11ba4c8c3ad890712060f7c9918765069e1d6c45083091202193c50f885305a21b9420e430987be2284991875b120e4c8c3b288ed097e240c36d868f08d622dc480886f102a1a5c34a850f0e6e32d427583e50046355c47e8b291fe20c2418385510fa51b6e13693230eca237425d88ec897f4c8c3ad84bf00964c8c3b2890308ba241c35dcb01120112fe45b83df0d1e0d3c23593230eb619f43b2826d1206241c48088dd11422054476864f0a1e12ec25f8d5707ca454c42982b923de1d9c3d1888905023d9c03386fb09d919f616286e487bf09b41a783df26461ecc7958ee087bf11ac6ec83df1e3e24221efc34f08d6125c1368dd90d1e0f7c6ab85db07ca057433e8289057e0b2c35d876511ba21bc40a88b711da12ec65a46bb904623ac43e8c3b1f32379233ec34f1dc24c8a1efc34f07be4c8c49d885287bf09345688647120509b61a7826d16d611ac1368bb705ae0d3c5b78ae305aa0b2c14489031bb20f7c3ad876726be222436d867d0d752ede235834f0d1e291c1a78a0304da3b7c5718dd91dc2)))) (q (q (ReplayFast.packedGroup 6 0x181c111c5f51231029e02580a722d64ac2053cc8d093d027e3da87d681330b241308099003e22e41a5804b037600cc1648739013e055441383d515c60fdc1d98c8908e6232204fc8b90696027c0dd803302920494053849f0a460ffc27f925b0bc201f43d2858e8153045403e80b8814f052445c834b0096148c0dd803309f60ffc9fe4099814e22e429184ff044622e404f86f90152148c03e858f1a2a02648374223814e0cc445c40a79172027c37c80a908460d2c0258523037600cc164873907fe0fdc1fd8223014e045c01084fd012e3e940a28268814f0b2405342238592163c27c8115020e02e41d1839f00aa2ee43df40a985920f8468b835d0152045c01082230f420e82054cd1706ba1614291834b00660b241d1839f0f6a088c258802100aa02e413484f908822b1c93283cb01512b1e7cd815487c3148c1a582c909f65134a1384fd07f63e94015926515960f84258844b0132098a37cc5e311720d2c02581bb25610c0e1818020893f012c9fe40a7893e02a204fc09f0e7222e41a5804b0a4606ec01982c916b613ec1ff83f727fa02a40539264815316447d280b8813f1ce445c834b009606ec01982c901524ffc04f83ff07ee2b1c45c83ff022e0d2c02581bb00660b2437c89b7004209a40a893fc8df3045445c83fb005608a41ff873927fe045c1a581bb00660b24256826300960e6c37c868527f9027e9ff852316d612b4224809f09fd2dae16489b704c6148c04b84fe815322e45ad80a90663148c27d40a9859206ec45c842301522d6c29183ff07ee0cc486d8fa509f92d6e437856f0eda1d94853890881531ce41a5804b0a4600cc16480a9012e371c0538ea70cb20fdc563c591093f49949fe44238ebe0c9445c852306960b243ad849f0f76108c13189bd0cf612b43c7847b158e3c0c3f08f091647041c8044ac78a4604540548097088613f41fd858e893f2d6c19288b90a4600cc1648739158e0984054809716d600a41fd88ef1ea63454248849f088616c45914b6b96b60b245638097064a098408a803311720d2c3ad804b0a4606ec2c7850107fe0fdc5b5859096b700cc45c834b0eb60c94025852303760b243b0826304c22d6c5b78025201243b4083839e96df148c2c7942709f616441ff8b6b82924ff25adc0291be633da5a5c739119323249584b238bc218da45cc1bb0afa22e258fc73928612b8e2c8826283ff07fc7fc4ad7a2e223922bec0590a523e442be89b689472a7447e446788ce128a45cc739127222e250dc04b143620c454c88e49437012c50d92b1105e181c46941bb83762a6a559c39f05ea259254dc03310692a363dd8e3d0c1a27b46c487e294f3306c535c9a521e5291e1ff8cb30c221af42ee9119255d27be30f83ff0a462ffa4c7c61b12f34dcc5b7496b857a0d6c688496985822aca4a9c2c713c618940a78323135d249633b8c8491f318ac82b48e79b66053461144938c220ffc52384410926239a47ac61715ad21ae434850910d523ce0ad88528193032471b48db82ee3b32468d2f51166144c46348c98bc616d449e489f8c623d3244bcbed091e1bda449cedb111121d62dc83ad135921b668b910c90cb196c47e484991424c5c481482787fe3062408c7130e7d20263a584dd07b239bc13347fb84621fea402c62b12a51fee16990408fb30f2466a840c8f9b0ad458f47c9829e1d3619292188e57012c95840fb8a56366c5c480fb27591c962b78d9a8df70ae479d46e587a20cb235dc3c909ad1a5e8d081528d2b4d643b946898c961dd2237c66508de35ba340c73120f111be35587690c9211bc82a8d428b531c4493745a59a164ac22d1c2c714f1056616a87bd046218bc4f78c09038e04940ac45198a32212229ec6251e9911e61ad8acb0f561acc708446187b21f8a22ed3790b5110ee16a8c78886709342348827051e200a213c6191e9910767e78ed51a2110662938c64881b0f247c784da87832f344ec810501110eee28d8c730a76136c66a8013257600841fb8696869b16d444a8688865b1d2c7e942a18f1e3ca402d8a0c84b742f489282808477013426d4239a4a23692109c1ed0f9106b60d6845d0146017c025890720221dac47e8ff1120106b605187c3121204ec30d8dbf0fe206b43b48dd8835b0a8448440a380be028c30d8e4105961ee4230811902c30c943868261032e04d601290ec8147017c33382cb16e21d54282852d014604ec0c68b1d026a16946228695142504d668e8bd3131a1502051c2cb16e2028c02f82cb0eaa14b4282866716e2012c48481610d1e17642ed8427085a3e7409a843b0ed230ec01b8d1d08ba1dac3cb888922a20d245a5886a82c3168c0d640a39212376402f86670596028c9b989fd002605843b68889042615bc4bd886f1662342488f89c522420e1481189c707fa09847c3872b0f9e1522109c909014637640d6c9090f261e6461d833b1a110586484805f24a6012c22e87730831028e09d804b24a62f4c22e8773101224aa02fc90900be06b410982cb1962058411d805f04260b2c6588161014606b44848dd9047234749bd41618426017c1658cb1014606b40b089091bb204ec3b68889047230ec12d886f106a264440a425b92f221aa11cc62705963cec0a8825b290204d423c86888427028c0d681610026012c484821302761db41a688891442) (q (ReplayFast.packedGroup 6 0x135c1da83c9009a04fc0e387690ed61d8c0e789091a3a04ac0b790b8838f076c47e88350e724d6410f8e59172e071c476421f82e207d684c88fe838f240441a8717001a178c318861f120623fc4cf8c0d242642440fa821f0ee61fb42a885530fa907163af88dd11da0714450875b0ec224248548888838b2374476814d00362dd419389030eba24040e287af061624220e2c73912721d7448085050f1e283426b912311f9053646e8739127233640a682d3058221bc0e2855d11da12ec4a388e711fa116c429823d0e2e00346a041c59142152c22d8853171a241a0a6c54b0e7233644a3801108b6214c38b89390a0a129c0a68c230042241c1e98477089618ac31888fd1722240a0a6c14d0a0a251c39c893919b2129c22d885311ba08ac0e3823b11fe07143158b9711fa23b448684bb0b560ebc43745ab864e2374476890304561c2c3d78ad8875f23fc2c98717001a2db20e2c011075e00a40e28506847708ac00f8011001a187c55081c31bfa21bc0ae84d5047a0a4435b41c7829a1ce466c89470022141431881c7089201d20e3c14d128e1ce466c8631250e23f400881c7025a1fec0ae893908b6214c38b800d11fe164c2f38c5f11fe23f42d58e4c829b14144a3873912723364253801108b6214c38b88a105463a1426a8b63192a18c40e38e4d029a04fc47e823b07f223d447f4c95803e423c6fe41c78c6208b40e34b638e72116c42988a1054624e44a385051846008448384771faa178c22544a780ae039464a445b8e72336449c89470a0a129c41a8011059a00cc22d8bba894f1ce449c8cd9128e062c253873919b224e402c850509b61ce466c89470132062c4a5893914130f5c25144bd80220b3422dc45b097911261fe84ab089123d62f38aae8e0f0a9c55744a78a0a3d4472f846b00b239d497b8cc509b603ac0a283d3004105ce00882c1038a00ac0b981c300420f4c225847709ad01ee03d8706838b004416084a700423fb41e481c302de16bc5b141c38386079c0e244a787a6129c22547038c2e1ab447a90e886ff00141bf42859e5e0a145fa44f58a3a3cbc66a856a84031d8c34a41b7859632c43de87b90c52053c99d8015243e071c381822b1762399427a8a08816306dc0a78247040200540588fc0984f1d8c50f4b379fd21494624801701f61c021efc763021909be39882570f2a0574347904884af1cc413740dd8c420f7c01a8d7b136611bc3b780dd0f3605f426687f322823bba06ec0351af626cc0a981ed03ce03741b18ca881bb188406e87f3184d08060a78629059e070c0e3820103d63c3459b82569a9f04344bd4d478052009405546ed81d21bb2430c7171bca218470a83d70c22361c1e080cb109d211637388448f371e6c2db446f8c1a11ba69fce5b07b22b52324c2991801174e0e886490ba63b4a546cfcd09b921666ef8bcd13b2185c3578d60908b19d454647218c46459a211c0190ee2012c29389dd0f723ae46a39329108a108c42c872118c92ede3108bb69a771ab43d88ac3205635148744d3785aa3b9269ac7b1225d32d665a886e86f715bc2a48d1c836b006415c874d0f7204640da837a9a431ee46a54285850a2ada68ac13d1205342627e89c7142613fc083902899f344dc7a24a8395062ada565c62715950c2623d8e2b0611262e4c58cf78a560b4423547218246242c390885694f7163c53d406d814a0064223806d0025239e3158563141a239a674c58520892ae601486b3234d243600f8ab890b32164390890c99c30b348a14cdfa576136265ace7f11413266590890695972b2c0254c85805200949cb442390b61c842114c65906e1c84412484590e21c844224c5d8a3e21b262bc10d0f2510a640a88dd10de01bc2144c3d975e2422610c10d0f2901b60368446983323f439088529807016494c422f94761e3c611822f08412fbe80b890297cb10146aa47e380b2483a1edd3630fc60f6c25745bd87b216f25e1ce27120d2ef67e282d5197a00546488b6f243e4ce25dcc8b30c1223925dbc9d110a52df65be88b68bef22cc2fb88e0971322dc41a860912052df62fb88fe9597149c5654b6f829e3cdc167910717611f7e02c82b70a3e1f7a5b5c62521e11f463e8921a96b705bc7b94b2b9e461372565d05700952b1e38b885285fb137417e85ba8fe72ac44d2902b00551b3e302884a8d3300240aa44858e2623f2233c52909bd106e2d984dc83ef11f42d9921a81e717b40fb859b0d321cb4388841b01e507de34c872d090a1e4a079c7110bda1a64079877308ce1b3a079c5ed03ee1a6439687f30f261cb401180f3193107de34c872d03ee484a54dc68f28664c22492c14f056a249479f45bd8cee16f2547c94b0e7d23260a085a28a23205c28888de917342844dc4851a18e288a41fc7b506b61eaa3ebc9a721bd1e96690883f22ae21e23d0c1491ca9171638e85c48e57387445046f9951e22722cec52b102913e62ce870e893f02bc02f41dd909e12ec428416982ce003c14c8199033605a40ee80428927164c5f74423921e00644894239847222221f0c839106e105441e434b8c9e0954146883a86634ef46cb883683770a0c595827e8117271c62283690115029e7a09342813322e41a581bb0e5602644db8033037622e41a580a7191222e4291803303760d2c04c89b7014e0f542498a9b04d3) (ReplayFast.packedGroup 6 0x1f4c0348003007202521b5c6c520cd085642982151a3a1d9c44486c506d64d6476d436b90a6011c2b782151a3a1ecc3b38889047e3ebc36289011a6e275441a836b070e37e447f919b10de10cc2cd816718020cec3d5868f09ce17dc2e4436b842a3474429876711120bfc38e86c515f5085642986c51202011c10a93171206193c3b68892842b1d9410a8cda819b033447e42159212214c38e83ea819b1e4468e8cdb244a240c20a88ff0f22347406688350bfa24042ca865b0e32011c3b892c11a9e0b2c1b5886f1bc2085419d8c45142605f48ed8429035a232c5ee88b68853011c16587911a3a255482580f715650dae481810d0da1064e36583df0da1011e0c98d1d0ec6011a0b2c43f09bd011e0b281931a3a1ec44818047106a228408689010c9e0dac62088fc86d724040b281931a3a1ec40868047106a2284327836b0a9640345ac8dfb17110dae480864f1142064c68e83bd0ef1011e0c981651a3a1ec402388ff06d623f431488dd120610a442982cf029e091c027850512022eb445b8265197a00dc806879c885322840b281931a3a1ec4208cc271205013e02785b686d7064c0b28d1d0f6222841b5919312050ef617c8c5486d70dac096804711fe064c0b28d1d0f621954481436b859e064c0b28d1d0f62240c592865b216d011e0b281931a3a1ec402381eb11fa1c641b541eb829e07aa1b5c04702ca064c68e87630f6222843b8836b029e494c3ea8c5486d7011c1678165032634743b189010f6207ac592896483d718744f281eb0b722dbc21e80b0808f05940c98d1d0ec61ec44508903143e214a01fc03f008e260a0c9c16511421dc43b287c312121db4444819310de30ec1b5862f077a11944298fb1246605743478e4521de104448043bd82ca1dc43b287c306d618bc0c98c3b121204ec7dc842906d605943b887650f8618bc09d8fb9032630ec3b6888911424e8c00a93390ed21d94484890108222eba1b5c76d1112064c4378765187622840b287710f8620d41b584650c81064e0c987fe86d74624429419391421d94484876d11120cfc96a81930eca24243b6888902ca1dc43e18c6710a60a2e38e92250081064e0c983c70275064e0b287710eca1f0c45089090eda222419f87690c5e3ee486580150eca242448092d5058618bc57986df0d4505960b289010ec6347466d8165120216ac2a881930ec624248f788530e3a3d2c1f54193914216ac0b289010ec6242468e855110de30ec1b588351812214c145819302763a44214436b8b5605944808763187621bc45089090aa20a4c32081939c8a05747f141658b561544450856f077a20d40b2886f032634743b3888906d61d4435987ab167223fc23285db05b608346da8ae08d6721bc4508d1d106a1ab4320cc0f11fd064e0b2886f0b5622843b289090686064c42992d508cb00d45908ab48327059443788a10eca24241a183bd0b56154412687071fde23fc3a88cd305b505961de855123de214c38e86410aa247bc68e87672422222439c83bd1aa205942d5871d17d21d3c29388b7106a354440a800f11ba23b468e91ef02ca1d4436588a1025a04dc47e85bd0f5e0cec8af827706f21acc10b81932092119447f47af916e237441a856f0f5634ec34788ff16fa301239cc55123de0ef402587071a3a40343b392568e0f012c320c7650eda242444483eba44a28821dec5ab1e9622841f5876512121c1c444833f0b5619042a8877118761ce409d8c5313ae3dac95a85310f2a1a3ca27842d07791ce61f5876518762284484870711120cfc2d586410aa24ca43a887951fde1a3c20888ff1c7a513c6a283bc8e0f1db41f5cd1d18aa16ac7a5855105ce1d4416c83ea8b57154445087710b56222417c87070f5e20d45a68739265e4a744b247398aa21ebc41a8b4d0b56222439c88a110de2fe419e87d5256a237440a81391cf91ebe3d788ff0e0e22844b789028f5f16ac444873911421f542d588890e7222842a887070dc63d9c3a88641021a012c43188dd12061ebc1cb47d59ae223f23d7c2c3106a2e245ac47399206193c383c9010d8b1da43b18d1c8d6f1db406745518aa216ae3b687671a391546450856f1112154468e80cf0c2a183c2b1c9030aa736c447e4551914222242a9855111fd154e2f186150c3a183c481883511fa08741ef8ff28aa3237445087710aa2240c2b18c99159622dc5d685528ac722842a88903114241a42a9c7631201154617c87630c42240459488fc894f09e416c8396870f0e1c88b44a197ee0afc8198f490d4209fc14086c509410e1e1ae835f00561854561909b17ce4e141c38a48894708c430c88970bb1116e1af8faa875f22a414b8876864f0b249e9424f916e4f9c47f423ba07e093a0edc4011895053602b814c839f2f341ff8583160504fe0e7813f031645ac22d870710a5073e39c8939039e076c10f89070c96152c22d88530e2e1dca10fc5631475076e39c845b10a604fc1538939128e460425141cf839e1ce466c893900ae04fc22d8853128e46c44a688fc839f1ce422d8853027e0a9c49c89470a0a282426f41c78d1623fa0a6c2d3200104fe2828739127220d40a6813f09ad071616085af050504fe39c8cd9127204fc4a383d30042015c2828835029a136209fc505128e1ce449c8835029a0ba466c801108b6214c0e2890709b2))) (q (q (ReplayFast.packedGroup 6 0x364c0cc415f9206188447f872d061e00542608435102a04ec47688b710de4ce483e8295106a2df4007819b1522057c2438579042e09241f486a6876f2374298872b14da21ba187c4c123ba05e2180c8a1116e1304180813b11fe23b4806813d12060c1c18789090e5a0edc7b88701106a3dfc437907d0526302c44143b7897213044a1430f916e0c1c48184b909821ec45bc8942860f237400187ea86031304180876511da04f448187b12762064c52182d10a610c0626088fd114200b4481813d0cb623b43b6938d11110b66450885312ee214c45086cb0ee20c0409e88ed0eca1db448487c311123dac700883505b20b0c4ca8e2110dd0c064508853098204ec120cebf11d905e60019290827b00fc48480438a9e1c6c3b38aaa807f010c429803f01af153c058cb8d1141010e3b887910d9600fc3e1854f00862de42508bdf11fe1b8c47e40438ee21e44365803f0f8622842a788b7098220545ef88fd016220d402188ff1b521cb42508795000a0d0c43740438a9e2f7c47e871b1ed60ae4437815f0eee0c1c021403f807e153c06b8bdf11f9035e06b879109721c6c09e86290c1e23fc39684a11442222476c876b11e504f62608a930ba2237425088ff01961a3c6ab83e502f1035e2a784b90e36130421a8996807f153c38d87730cb623f4325877705ea12e445b803f102a065406983b525fa00dc49f403f8596153c38d87730cb623f43258d8f0eee0bd426080d7007e149425088ff0c1e034c3c1946915c60f3c4de403f916e1d54704803f094223fa06bc835059622dc28285d1027a1d5201fc4c1027623b425c88ff0e5a40343658da90e362ddc2bb8ec71ede131c3b987770f2a197c06b8301007e138c187824109f100fe3148835076e0efc01f813d10a512865b488dc887b4c4c45b82d709821d943d98e531ed6174458e88dd00062c1447f4195898204ec476854f032a242469b83bd087a127a1dec7b30c4e359c49d8d9e832b23fc26086cb0f2236a4396816900be189c0ca837f80061e4a0b4c8b7098204ec476843502d1065627084c1027623b499d8d3708762424282816915b9001645b84c1086a1dc43658005106a128431482c316f624244b6813b02d223b2002c4c100961b2c0c581950c1e0dfc45080050eca40341de40058ee21f0c002874e86ff183c15f9033000a38220cac37f1142130409d88ed116e10d40b48909032a127a1bfc4c10276062c3b886cb06ee06c4429819506fd0ef61de8776887b13043b2900d0f66406c21e8530893f130421a849e89431d94260900d116e2f7c47e86cb1766241469b88a1016206c4429449f8eca23b425c84c1201a012c4cb41958eca403402582b9010a3f947e88aaa82d312e42a78bdf11fa23fc2f788150982012c36587911b522da446e81950992265416581b7106a05a409e886f000a1d52180c3011ab1065664888351ace22dc6968815098210d42a784b9009605a4264886f132a29040ca91ee887b34b416587510d9628fc0ca8f6b0ec61b2c08684c1027623b431385e30982012c3658773160223fc964881b117a05a441d4429a3de173a20dc90b107234a448c4415931e1f0c6df43eb8eda0fac0d6853e87d71da401743e78a3a1ef41a783090e9d0ee659e91da84eb187413a4243857e14746848087032e090c27d83b906ae333c89086b91d6d0ee628e8087048613eca3e82bf1406276c85e9455005644dc67e83cd243626dc01081e7167d090e88a90df1889082616a861d0412090a1cdca3d1b310e5624d8283020e29121c9c76d0d250e1e15f8df903c2330c02f436b896e10ec24f434d840e5122145c5931d2901ce039876306b61ecc250421b824a060a10cd0330f621ab4561902b15c20856201839483271ec430a86ad27622ac42ed84b517da069c57041918f621ab452187ab09e62b0a0abce31074504be004840322d903364a58a1a807319dc91d4023804226dc074826280071dc42b780470d8a000c01c8023019a347409d876d0c1e2fac0978853059627f493287552462017c298819101a616e41a692df08fe15248078157201e4dac7e48d01004a3d4c83b41918276183c16587550a6249944fe876d03221f3c574847b075a26dc010919f1999064629892650a923cec0a889bd003a0f3c807815780622b8c1cd8392825f000c0668d1d0eda222409d86c50072242448189010a9a21bc1e380cd121234743b6828b1111033601c89030006012c36280cd1201008e36289010072240c001804b00462424066c76502ad00e6001804b0d8a011c3b880390f22347409d876d156a222442982ff26ba1ef46fc8c911d3500e6023800312121d943b3900d111200e47e38b8b10a500e600189090eca1b14806804b0d29000e3628901008e15bc10a82cb00061ef47218c0917ce3f1c6a58835159e23fc190873502ce360c484876711120914606868f0f560cec32488148007085436280470ee215bc0018d1d1212008c057876d059600e43aa9265177a2554a3e8a17019a4aec26884d3112a316c63485491df6480401380251a02103c0c09076819b0b2c97e82651e46106a01cc60f0d6d008e36280cc80071b1448089030c9e08540238765203624ec7d788ed0a0a149c2f1836b1e3e183c41a88fd0326237410d82190aea15c440a88b70eae008c007859516ae0f9c1dc812f0322) (ReplayFast.packedGroup 6 0x13641e98788868f274c3f190c6861f08c42368ad4860f08c41d089f31e9a03e44d2430187ce0a1217dc01917a21d8c28e8c3b2582220a16cc62f1f7109be497887b14ea208212ec6ad20922aa40c08d47222d09661ec832c8493100488542418512420410bcf5f28c107ae41a886f10a650e447e41b19df60bca0d6c5051c9d0686506805709b5066e1698ca283331c5428b871e832b0e7c37483a2806b1dc445080051622232c0ca803500063bd41424035a4be06444448035121106563b88b1124be2424450819500062a2c43741958ee218cc3a787c31622242445081af0ed6459c69e419192121dc438e824d05ce28845888cea82f70d1c7f741799ce2242a0b4c9c51a01057e7ce81ba823b16541ce40d79ca240ec6e2937104160bca003c0071f4901ce2348433104901c6307817a809f14fc484404583220d7c1ae8dc51585010e30d8dbf0a420ffc3d88a528083101c6678502807f1ecc7a48072806b1dac49a402f8ed64d62016c9e317620f544db40058e3613043b88005005a240c0178627006a214c01f805f23e620544ca804110de08f41478e2111420dac0ca8b650a0a01c46bc4041805e001401684c1007e017c8f9877112064cbc02087c2807f1d8c480802d1206193c01787650982403401a8853007e10f43be403f8eca1304806803510a600bc00283bd0ef900d6002802f005a47dc01a886f008a004c021878b007e2372021c045106a00b4002802f0c4e010c49d88a1006a47dc40a890311fe41f42f880d7009e04b42bf40d790de23fc39a8903106a17c489f4045800a00bc01a886f23ee091c290803f15b5010e01780050c4e00b42608771035a47140a782cf13c61f0c64789b6806b00bc00291f70c4e00b448184c10ee200d40d687f1008307840ca4035800a00bc31387651276010c476402f91fa1304017813b006900fe40a80031d1100be47e84c1005e00d6806802d17be240a017c02d000a1dc43b28415005a1dc43b2890909820fac002402d800a1304017802d09ca04ea016c005005e18b4867802d16e20ae44298241114100b6437803f048a2224002862d005e2dc401a8853059e14845f184c1005a23fc020876b1efd0106437803f048a22243b884c1000a18b4017852117c600d4429802d027615945b882cf1212433c45083430e624b746448f3d004201044438bf2808347745b885b50b6e0f2c0a4825d00161b6c08e403f89820014316802f0a422f8c01a8853005a2dc4167883511fe477440a8909219e228443783430c9100d6002862d005e14845f18909219e22844378343049a388412b8995232a194c83e402f806a24243d884c1005e04ec476800311ba0014316928f0ea2205495b82b91612214a01ac4c1005e04ec8068005006a155c7f588a105a2215201ac791005e23fc01f8457098204ec80680050c5a1c6c01a88a11422220a01fc8dd005e23fc399837e806b27446cf402f91ba001401788ed006a142c660855701ae214a01ac4c1005e40340028035007e24243d88a431b6a2b0c2168703261e367a01fc035114200bc2608791005a09044294035805e23b4002862d0aae27444ca8ec6805f1304038800311ba00143b2876d121222243978d6d0aae46743168557102a26349c0886e800b00d401f87bd000a34b40208909007e130401788b70ba2237400180450e5e18547aa8d7280831d8c017403f805e240c02088ed007e105a020c769005f00d400282d7005e010409ec7bd1b5d010602088dd000a00d4017843d12121cbc035c00312022d4c4814045860e23fa017c041120223f42ca9359098225c42e888b70e360114017902d10690116260871b201a2d52020c005006a01043de8d2c80834ccc0028525006a0b5c2608e090eaa10f409d8621121223b401f8902800b01ac4768769008a4ccc260806b11da1db444480450eca04ec48180350082214c1658e090a6200143b480ec80d70114481804110a600d438d84c1097200fc484901b12761d9c29888890ec62404a03860f000a23fc97c886e808b00d40208853059613047e381e3027623b480684b91285010640a803500820114476876d11120bfc57c886f1bf204f2022c815008a130421a8ec68083093424f8903049a205401a88b70e36242401f816911da1db444481fb00d621bc1e388350082096439788fd000a2372035c28f0fde0d2403587311c4628aa09ec015102a22dc0ac81a0806b1304450803510a604f401a82d9120613040cd815f036206640bc41b1898200d442982d91206066c0af87b111420c1445b830711fe185469782fb10a620d4437823d0785057e3d881930a4a1d64380815e833713043b88909036214940cd886f16221c020cdc03510a64d4c4504199806a0b644818853114206640cd890903622cdc437834304dd06c601a885311422374001872f072609020cdc7b103261b8a0ccc03510a62284260813d827a1db40d8413d89821d1a01ecb4f01a500d645088b709821dc4180803d006a07ac3078903106a04f447687650f862a5c2148815149621d201ec301098204ec476813d120600f469a930f02bf1d9c13c403d8602130409d88ed027a240c31088a112120c3c0af82b9098204ec47683b7086a205447f872d0f06228445b8e470af248c441a8f4500ce30a4007803d05560ae447f818b16fa1bec67c812d0756)) (q (ReplayFast.packedGroup 6 0x5ae0338efb0b2e412c1798eeb26860c4c0d640cb91da242463c85050a3a032a06ec20705e2074c0c1801b203e3f147714083807610f413580830ed60c82041c02f1b4100ee01d8771121200bc21e876b0106147458880c391fa240447f88350bd6047a041c047236a2424240879280771dac3b8802f00761f0c99789031142240447f896f106900ee484802f087a188433e80830902240447f803b0a3a011c676403b91fe166c484872d102a22dc450877114da2c444298bc3106a0c141a28b7d02f600ec702837a81071884745402f8ee223b4484843d005e007430793930ed60e4c04180c30c1e19f400e88b7102a2374234850f0d1e1ac46ab40c3887a183c3b58e3d01864e4c13b87f317ca3bbc06e817d0cf205ac031811288d3011c5eb88dc81071dc448488ed0f8604346ce80831205115e5c488351eee22821c9c43d12120afc5278e0b1c12019c28280ca805f115c0178f01057e2f9c3b59314805f00bc22b90a506c31dd44298305114109de30a843d14060d8c1b08277072600aa22bc771121210f415c8c6704fa1f0c3a98a010a0a011c3b5810d08ae019c5318a1288af23b4065ceeb11b9020e22b80830c122ee418588bc8107115c06588a7113a020c77c40cb96b2193c06588e288af20ec1858830887b1d84219c90708630014465435d98460d720f9c22d03e510b61418f9d1e8910a615b8e6f233e43f21fac17d198a28142c843eb8a3638321f4c5291c190f9e7f0915f00fe161447743c387f600aa1dfc13f12f90ef6a138fa4876f0c441338263058e05521d2c2b31fc227dc1cf8087032d0e4e2038430871b0acc13f437b87d2171a1aec6bb06b90d5e1da8be086ab1aec66f43538a1a1d0a12bc3050243095c11e81208633181455742e586a619c2170c231058e0e82016c2c7005909f63b58ba884df0fd4513425d856644841cf819701ee340212aca0f19bd08ee09f922a8417107403f8bc91fc2445467e850282e7443c13e90ea82db00cc0a6c529097a2eea084c529029a05cc03dc11500f503fe3028a5681c304fc51140c1827e1d02047c2cd0c565092046c2d3009202d200ec0e1011e184452d808d003a39e433583d71762415c29485270a0a192c06040e18c22296c00e866507ae4fcc3228108818341cc02880c11fcd023e00e808d0c22296c3219432803b023483983d71762184482b85290a4e16e409693f914b6192c04790831fce00dc668801d01c201449a180d9248603fc57e811305ea1dd4497823b10bd044e10582f281ff184482b852707ae02345d893f914b6023c8418fe720e60384028801d18b61d9c48491670a5233441bd928114e5038630883d7011a023c2dc83f902da068c89d401d811a184452d83d727f2023c8418fe720e6007407f861108ba415c29483d7011a2ec452d93f9011e420c7f38cd10a4e14143258c5b01b21524921876f1e3a03844834109811a18441eb85b907f205b40d185de81ff02343088a5b07ae4fe404790831fce41cc07f801d803a4b7c028875f01864fca07fc61120ae14a41eb808d1762296c9fc808f21063f9c01b85270a0a16e4096864b01b238ec9218afd17f20384497885f207e0952070c0e1207e2412070c73f25550306921854b0ee609ba047c61114b60234342808f20ae149c1eb8bb10cea38f4839852922ce4fe41058f2501c203fc08483f900a203044d38fe71c6e465c5fc855f00ce33ec081876f0d5a4124437911702ba25041394109811a18441eb85b914b6513c89d86d7192d03fe3b680c327e601440058e3702060bca070c9a5063d030e24a845e811f039c7918fe6811b184482b85290a4e459c1eb85b914b6038433a86850226465c0478149024e049404682e1157a427c8e7876d01fe4dfc2c480c305e6038c084408f82260384308916720ae149c29483d71b0e296c342805b09ba3c8c13182e304ba037c3ee86650cea4fe410589571c6e1dbc04783550631044e3088a5b01c21a141eb839305ca044c356929f1b0e513c67f802b00b60fe44d342e58c22296c07086650d0a19d41eb93f90726044c6c3805b0fba13743b780df04160c6413b8363134a4122105c20b03a5044e3088a5b01c21a1482b85290a4e0f5c2dc814902fa2bbc1729049213e00ac89081130daa1b647858b2b0749038630890570a52004c29383d727f216e452d816d076e19fc3358a0d1846137402d8051042603843ad838d07262d0c172877f26ee0d5c1d2438d8c22459c82b852714b60edc50683d727f2308c26e805b0f4a19ac29485b9025a214c3b0875f17f224c41c68992876f184482b8529002605b429383d727f216e452d83b702920ef43b18a330c861efc02d84dd1e46039406f82631c6e176c13d8aa921a60e94171416d87ae184452d816d27e6123494a43bd8c220f5c2dc814927f2296c84192df09ba316c9f992ba876f184482b852907ae4fe42dc8a5b1636361c1db908325be2a321dbc61114b6190c2ed438d8eb621820c4c13f0e7d03fe618861126e203fc823821106761a3c2ee83f907fe32f41eb8a5b0c96415c32187a70a0a14a436386751c7a1a1436a86d9071a0e8c92183b706f606221dbc0eb084216b21d1d26525762b7a1c9c61109d20f5c9fc86110b72296c0bb817d1636415c294801315be016c95d9485004109f613e8ffc86ff1aac379435d89ae) (ReplayFast.packedGroup 6 0x9e2017c00b1112303c049851d16fa240413588a1005e04341108300805f059c39a8c0c801702c40448761120e001401a802f10de00c4005876b11ba23fc48088cb106a166c72185a7116d00d601a800b005e00c48cd876111424c5c3b3805d1211030e16a89e8816300d445040898ec2241c3b580310016000c3b38ce2810702b40cb4035806a436201dc0051a7100d6005802f006221bc1a18035120e006492e403586ee002c01780310ed6000c49a403180761dac0188767121200d400580c280771dac018803b0032241c002800b005e1d9c01a8e9680771d8401d40478516243a01dc031007500d6018843d014a00d401dc7670016390201ac035001610f43b5851d005e21bc98b869b0ece46e4484925f03561e5201ac43d014a241c28e800b00764c5c16c8034807710f4052800b0062147401d82d517aa390201dc0310ed610f405289070e3a093413b40358ece00d2018c43d0a3a00c400483d103f2335401d8cf71f8a361c31080830ec2011a041c01f027a262a023ccf70a96002c3b589070ad61d9448484cb05ae011a01dc51d00620f4426d802f0ece1db401d906519fa163a01dc03107a2147466a84db1f1e1db43b081f900121dac012836f010626c4080803a810700943b68cd50ec2136c3b5802f1ca200ee2b5890d027a074c2dd825f05e500c6005802f0076218c01881330122020c0448027020a102c86640838a3a27aa018c03b10c61474005802f006228d455b8a83011100c601d8031028e07343b688630ece1474005802f1f8a061c01480250816163c27d4031806200ec3b08907005e14743b5886f00420f64065813d0b76135c01b85b5025a050c2a586211206214c11e871d06961dca023c00b005e02c4102403180761db43b08907001600bc3b3925f1212218c018851d0ed6335455b8a8301123f142a18057002e13640728a7b017e0b5c3e582f3024e0bc432585b70c422e74481403b80621474005876b005e00ec9a1903b07d6136c26c80470036157c075876714f600a40e982f306760dcc0418d9d0716280a041c00b005e497c484876b0c423082023c03b26861db428e8761182d00ee28e800b136213fc24d8863081500c628e800b007600c42a383eb139500ee06d876d01fa04c408089b0801700bc21e8047040e035c32580830076007430780d30b6e0f641e889b30272147410982f300164f5c36081ef09b1002e0418047040e035c325803b087a183c2db89b3005e007406983d10272084c17987610eda002c0bd4213899a0dbc9b8417b8a3a00c460b41398f36341406ecc85030100ee06b876b0075020e3b580d7010600ee9ac803a8107035c3258207008e10f400e860f01a616dc1ec83d1042607b40a990af063a1e6c0418bf481af081c3b08907178631b406e860f040e011c0178313199a1b7421e80dd0c1e00bc437876b008e1d84483876d04fa043400e88ed0272125c06b817b0a3a01aa06bc0dd0c1e00bc0238313199a10f43b587670ec2241c3b6827d021a007409c8497040e341483b926b004a035c2c789b082f70c4c21e80dd0c1e00bc437876b008e1d84483876d04fa043400e88ed0272125c103817b00d633440058c16862710f406e860f005e21bc3b580470ece24243b089070eda09f4086801d11da04e424b833900d62e6c28e833b06250ce621e80dd0c1e00bc3b580470ece1d84483876d04fa043400e8139092e260483b926b004a163c04489b0862710f406e860f005e21bc3b580470ec2241c3b6827d021a00744768139092e081c1a6812500d60bcc2db8cd125be305a13ec20704fa00642d642f19c4e0d8213ec8ed0032241c06e843d0c1e007424b87bd1b3a00bc437806b902a01ac45b40dd82d609f400c8907040e214c017886f0c2a10f44ba88a10ece1ef45e889091b3a141406e88dc84fb1dac10380472629081e0178047087a0d043b5886f040e1d9c6578311059624245f38731021a1db43c987950ade347419d89b10a3a394473382f2840f1d844838047087a1dac3b38465021a1f0c6a4813882d71db447641399202115c481406b8006293446e4047a1b21dac21e80470ec2241c79b851d0006381c086802f1f6621ba02ec76b00d6241a023c43d008e187416a8a03005e3c7c61d89090ed64d9c4838003262e315a023c761008e1d9c272843d0c3a367428e802f0f86017471e8ab10eda3c9466b802b07a25084028817102864594877405180a21b6a023c27d087a10bc017886f0ec2241c30e82070e9e011c28281390ece242437c8853005e1d9c61d8909087a10bc437823d02d6057489d83e50eda320447642078eda081a13ec761120e1dac7138277a6b20d82103c8ed005e21bc10387b112121cac46e42078ec21d9c3e141ad9b7e186c3de897882f70d3455482f282d72a4413991831139037606e8eea827b11fc74f40dd80de1672065c51d1ba100be3b68767005d020e0758338805f00bc01dc761120d00be21e802f00760afc1a890ad149e09f4041813d197a1dac065812902d6037428e8087146a0f6485782f30262036e06d80df17e9037606e890882d7242476c80dd800630e2065c03b057e10f40418cbd005e04f45278067215a1dac065923f02ba09f41a8877101ba060c014802502d614ac76c85af081e0f440fc83b308e2335a0b5c90911da05ac28e8a7b1469))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c3bf803700790276048806f12122284005809d1111022e0058889114201bc48480910116027647f872d028e006401885211cd1022e0058889114201bc484833f00ba024441a82ab0116214c17b8379043a240c00c8615120e280c218408b83c6240c02e8093145e23f404888350116012c4658971000a375c6d389068117078c48188fd114201bc4848091106a280407e87c280df22840488835013a01bc5018a010bc61ec409c406f813a01744508091106a0aac06b93b11986240c5c488b7001e09b404e80d719862374048883500ba024c450800b111201bc39b886f021623f404593a08217183c6af8b3d1a0901be02e88dd01ae01bc04e810b07ca049c30785dc824f027406b93b10122017446e806f02160f941e280930016222498a808b196901be033806f050621ba085c8dd00ba330c45b850f013613b206bc09d00ba024c06b8cbd01c9035e46e88ff013a026c4508091106a23f42f5875b120e000c06b87530f62049a06bc5050a4e4a5a04ec00b1112024441a805d012622844658005120e1eb43a88753013a14c4313861b11fa042c7788853085a057c4e2409d8122232c00289070032240c3d687530a42035c4658005120e1eb43a9852100323dac3b194068117271c04583b88137026c38288a10016222404e81431212051e6d48bae8287026c47f8091106a027448185f111421d9447684bb097223744658a0102731eb4099c907024f1d8c08fc903120204347bb409d8032241c00288cb013a1d9447687b1021f12ec07dca0111b9027600c8907000a232c04d88ff012220d448484b3116e2df401888dd09760fbc47686c30ffd026e38286ff0122002c444809b03c64ec4510409b9142024441a890300ba0aac00588890136178c30788fd013a1d7448382f916ce0cfc20b409d920624040868dca813722840488835120608743a8809b1202043404e8907000a193c46586d119862e2204ec705001622243d68c3c81371d443aa875d120e1f0c002876511da232c25d851d11b90246048809b023e043c48488a100ba024c04e8127119600144838c4f01f60f1c4378731052a002c444861d002a0064605815d2202507407640fb9196001448380190016222407d88fe824f029428e8df0823f012c0528c98821f1d6c04e809b012222840058889120e001417c88cb140618bc2c68774813b024402e809300160b3c04e8907014a1d1a04ec2c30122002c00288cb0a3a02743178be3035e242204ec00b11120b3c429809b11fa385c481409b81222284005809d0c52241c00288cb0a3a280c62489e5051221bca1481fb10a627e44848be30821024604d809111ba002c16184a68137026c00c89070006002c44488a10c5e237404888ff0e661d443d892bc8137237404888ff00ba042c04d876511da12ec69c88dd000a000c46590cb1e6222da04dc09100162224484809b1141042e0058889114201744378295048a50a4339409191ba002c02e8093078e0e5a02ec09100b9026e19f925c8123026c0488019102a2284005888921aa3a4c47f87ad121203ee6d48f5a813702443ad809b10a620d40488019120622840058889017b3804484409b8122006448188a1106a087440a800b11120b4404d8cc1002e03ec484833f00ba1494677886f048a0a4c398827100ce02f4085837c80bb002c44488a101f6242419f809111ba1d7c02e40fd936a369a07dc75b0121026e048881511fe026c3d68b7901f9026e04888ff0032240c450800b01362222075cf611211024640a88a1001622244838005119614ac07d883501d623fc048885317860a7c087886f058a38246f7410f906a0014465852b0016222465f89030c2a2f8c63889088123330408f809081f7205448380051196228400588891f8a0b642b140eb902a241c00288cb0a5616fc0058889021e09e4162867d023e214c09388b7002e03ec46e80030e6606443d880eb1205049e40a862d16261974481411f8cfa14ac005849900b21bf400b8e8720ea0592087c0051196002c6a8827881fb20542df800b00321eb4481810f01fa09e2087d2b5232a0f7c12740fd906a17c43d6801911ba1ccc2df8bf70eba043493840eb91ba0fbc39985bf0eca23b425d8853001622844448907000a232c278806701d63f142a940eb9142002c444883504f235941628ee681cb237447f88b7102a03940018d3881cb143c1f787330eca31fc47640db8eb610ca06bc031247e034e3b1875b07be241c409864f1201026e6f58908806323fc04d86210032241c00588890862147411089090e5a00c453680b197862882018c09b0032241c218851d044200c4437409b8032241c00288cb11fe006400b809b164e2b3c0058889120e02c45018a010f622424396811f12021da447688fd1c8e20d445088151ada198c17c833f0af215bc08790cd08c638ac27a40b181361474005888909c20a2415c886f048a00bc78789088137214c0058f3481133bc447e405d943223b2018c0190e6a09ac005888900620a244038a030122188496040318a3a002c444890906920fc2017c763005e237445b851d00622f5416a883480631d6c01840358a3a1364797809b050900c6018826b0016222448388a1120220d44818bdb0a963cbc14283b51f8a24cc47e40318a3a2f8c3178834805f1d8c0c5826b0016237401788151f5e) (q (ReplayFast.packedGroup 6 0xc067803b9406133c15f8238801f003c01f8413006200ec27088cb11fe14740278909005e20cc437404f8a3a23fc018800b11121e44396805f009e277495f8bc31c8210ec510405f91fe1cb43c880310016222469084971a961ef405886291c81013e005888910de0d2447f872d0a3a07ec429803f0826205451a828f1b222ada01dc8ed009e00ec007803f0062232c47f88dd1202352c39983ef102a017c5c38733007e00c41bb88490bd220d202fc8ff007e104c018837716fa17bc4248834809f00c43de87b311fe237438589028077003c476803f0062232c47f88dd0eba352c25d8907102a000c798400f807e00144838019120623fc2f7800f11ba1ccc1f78b871b4d003e01f8005120e006448188ff0bde214c01887b90982012c47684b9082634b421a8815132a00ec484872d167623f4648875d106a056c00782a5057e025454a933e807f00fc45b4047815a098a01fc031009e1ecc023886f17ee00c415f8ee11066186c290803e808f01b4018804f0f66011c02f86330c3618b405180730eb6406c86889070a0a001400180ae80e7011c027806d00be18cc01887b3013a09ac039852d14e1028e018804f0a422f54023804f00da017c01887b30a4228fc3198289013b1d6c044c00b0112241a02fc0310f661f9c4fd805e811300148f1405f8f222ed402f406d8062013c3d980472626189c6b380310f222ed4819886f00bf34e48ce800500060272027c047009600c400588891212013c036886f0e62022402f8fc714410226005888900620b5488e8cb1120e000c5d0406d8062189c48482bf070e37e44f08cb10276241c4768005118e4214467404f808e0224027806d017a46d4051804b001648ba061c031057e0a047718b94814700c4027931b0145013e05e80310c664c5c4f0804e817b00c415f90bb08650226023806d011202f44838047086102f661d8047009600c4005888926ce470c510408980da04ec68e8089121102be09d8ac8813b3274463406d9212012c018800b1112148403681ad247a027477e8bcf14410276018806d035a242491e85210096002c444804f01863ae4510406d8a4200c415f89dd09ca3acc027c907000a2d72023c04f116e011c04e80311c8602f4293806d1d7202bc720406d81a600c472180bd0a4e01b4018836b0191034e01882d50831032694e9035120e242400588891442240c3968e17121501b60188e43017a2424293800b11121d74052806d13ba108c91e8a20817b00c46df87b90829027602389090062390c005809d003a352466187b905aa0b2c29f409d808e149c0188e43013a00c41b58bd2813b00c43ae89dd01862482023c5270062390c00588890f66406c5ea8c4d13aa0a24023884f11ca20c446f8cc9120e3ac486440478a4e00c43d9874f0bc635244ea8c4d203620cc4378e430ec6043420d809d008e20f204ec5270062390c80d87b3189a27546a48763083602746328837107619341ab852700621ecc626901b13aa20dc419886f1c863ebc6a4876308361cd4086874f0bc6335426d860318a102762938031106621bc721901b0f6631344ea8d490ec6106c5f8810d0e9e178c74a404f916e1384018800b1c86027400e8d4919861ee43d982d50596013a04ec5270062390c04e82bf05aa0b2c43180bd0eca23b425d890311fe20d447e8c1910a623cc09b875d0caa241a05ec0311c86149c04e82bf10de0b5448188ff106a39040918da6813b00c465d8bd513d2390204dc031057e34345f3860f02161f4437d8a1702fe0f648768adf08e60e8c12f8d5508060972048c02f11c10226437806f8016429a02ec16303a9010e3b288ec807b1d7c476403782362d7a018c00b00ba024c01e803711ba00c415c8396806300c44818091106a2284005888910a602f4450809100ba024c0188903106a004c02180db088e2e240694043801622240448852806f002c44488a1006e214c04888350062240c02188ff1c0224242f88133012200dc0188903114220d4005888910a638048eb4043812200dc4298835114200c4481800b1112010c05e4037801600f415c809104f200dc4848043806201740498091002620d4450804317121d8c3ad811f120d00de01e82b910de00dc4838791001600c4444875d01d900de0058889012220d445080311206087402e82ab1a2500c601e88a1012220d400588890032241c00288cb00de00c4484803711fe1cb405882b905d900de00588891142024400c8907000a232c037803112120cfc01e805d106a0aac0498615013607ec4298bc305b600dc3cc856f15ce433461689b0806f185400c89070016222417c868f07623bc412989c111fa00dc0969049289e26bc0be87d6813700642328906806343040c9803080df237400c8907000a232c005888911420be401e805d012220d41558093072e0ae40fd885317863bc412989c111fa00dc0968621185635ac03785b91a0a26bc1e8827b02fa032410c876e80df241c00288cb00ba228404888350556002c444803d012623741cb82b910a627040968ef111fa30ac00188ff01ca1ccc945403d807a01bc484800b1112228419f88dd0e5e1e5c045c0030666241a01ec00b111222840378909067e026c02e8091106a0aac049808b196202747058f6b0096232c21a8005120e00643ae8903043a1d1c1bc80ed05ea) (ReplayFast.packedGroup 6 0xd601788ff0062003c002851d2036242400180190016222401b82431a55000e018800f000a0b2c01a89090f661d6c5008002806b00142b78791011626c4033800b1112003c018802f11fe00dc00c851d1e6e090c4378835102a0a643fb40038006241a017c019001e00fc20985bf005e062c023863900d6241c01a8d15000500d600c890314c200d4018800f000a0b2c48487b301f500d600c803f082600bc0c585bf008e18e40358907007613842878003006a49a474188ec80d7001400780310f72017e192804f8e960a82023c5bf003200c40078005059624ec3338a031212241c8da80031ad100ee40a802f031616fc00c8005001e00fc2098031092e33dc31c402f8b7e00c40078005059600fc209802f0076011c6fa8a3f1d721d5402f804f00b233cc0658017037226dc193404f803200140078031100601740c64047805e003c002804711da255440a4047805e00ec484801916d2240a01dc031012a0012017c0050062003c165802f0076011c3b288ed0f6612ec5008830808f00ec00c883d005e1c142df8909008e297a01dc02f012616fc00c8031001e001402e803b1212013c720403b8062003c00282cb0eca23b43d9810e805f024c2df8031001e0014165803f082600ec03587b3127600bc500886f10623f941ad81a928fa030a035c8350062003c16580050b7e00ec0498909009e017c5008019036e390202fc019000a003c018883117a601763148bbc809f0064018800f000a0b2c00588890eba1ee40228a0110de0d2461b40478062003c00282cb008e1d7c3dc8a011a39011e00c800f000a241c001851d1c82091c41a403b807600d448440458062003c0da8666807713843ad890700063cc401f403589c200644818b69245a23b40018ddc803300c400787bd181200d400c8834806b001401f84130062003c58c88148033006401d8167006a1d940078031000a002c673890911120d2416581e3236a200201dc019006a1d94002803f08262424018800f0596078c58c87bd1812339c0058889103220e44c888e0803300d400c89070062003c7e380050ed20c8201ac031001e0b2c0f188ff006200140078ce711ba00d448488ed0062003c5e78505194a00fa01ac8ed0062003c16581e3000a00fc2098b190f7a30244e88fc719ce1a84437803b097600d40bc8816807700c4002803f0826003c58c8ce713a21ef460486a110de0b2c0f18090806b00644838031000a00fc209800f1632339c4e887bd18121a8416581e3179e14140018cf50032241c38c8031000a00fc209800f1632339c4e887bd18121a8443782cb03c6002c4448493005d00160028019086500160028031001e0b2c01f84330ebe199c75c83251d5a2c742f18505119600ec30e8035073a164c47f4035806a23f201dc031001e10cc1928eb90f72001416580470e1900d600284330062003c16580b2800b00c400782cb1196001448380190f72046401a911d02c100d647e800f0062232c00289070cce1d7c47684b9007e104c2f18325086a0b2c1ce85951b4d003e01a804b001e00fc20980310016222401d8909008a1ee49b3804f1d5a2884398886f057e3dac2e688fc809f00c4022800f006a00ec9b3804b00de2372022c035086500ee01a800f007e104c018800b11123c7c01d886f0eb6241c002884d105e0a3404489c10c1e0174038403b80621ecc3b2800f057e3dac3b18d39007600d402587711ef100ee0078035007e104c0188be717a20b5c2988045006a00644838005001e00c43de884d121200ec7b588cd0016222417f823f007e104c00a880f02b24d5441782a504a100ee018800b11120afc16a868110dd00d602f800f006200d478f83c726ce2424437804f120d00d602f8035001e00c4005888900d6006430a9381253a00ec47687651d3500ee02f800f00d600644838003006218549c0886f17a214143de8cd30a72027401d884e813b01ac00c8907006a003c018861527020bec9ac800b112501ae481806b00be00d4018885311ba306441a82a500de02567d7881480e7055c1d3406f801603ac444406d88421e3a035c835006a00fc2098ad100d61d74323406b80d6002c44489071992214a035c03511f9017e018851d00be241c007803517a202943ae931480bf00d402f876326b2002c975405f806a42943b8800f00162224484805f1442214c398886f0bf6205447e92c31069017e018851d17a209d201ac00f0062002c444860f006a1ee43de87b31212017c70584cf057e21bc39880b080bf00c401a87b312121ee4483800f00162224027886f178623741e38f60809f000c03740358062003c3078d9d13be21bc01a873711b900d601f8413001e00c430784971b3a3dac14489df10de002c6488d0502ba00d447688891fc624243ad806b120d00ee0ee8f68806b00c4007860f13be324401f84131b3a34140ae886f1ed60a2400588890eca242461d8fe2801f00c40058889001e1d943af8909120e00ec98b8035236a013c83c8bb6809f00c4007803b262e1d7c3b28035236a002c61f4035827600c43de8d4b007e104c28e834f1402367495f8d8b061200d201dc00f0ed2003c3b28909009e30e4007813b007e104c018851d00760e3c26593c305ae28d201dc00f0eca2424018875f0276002c01d404f801e1d9448480310ebe241c09d800b0ade))) (q (q (ReplayFast.packedGroup 6 0x51c020826d0f3e2f14020910f0e4e192c65980db04121834076911702fe4b746c291a681b732cc0208727042a036c1c6812681b701047f08159221e1c9c0bf802b010e295428185d50482036c13c421580823f8439380270052101c65385e10bb2140c13d9137010a44b48858cb70042343409341478eb61d8c4298215028e0a1c1788bc485f70c048ef42f1804e00a435e831f027e192c07682f10e22443c180922a85e323a449588c3241203fa076c6bd01da513a143c7630eb62f143258853050e1afc01582fb0c2252041e583d50b6e052417842fb90a6085414386bf00564f7c0ac864b221e0bec3b1875b028e0c044dc4241860209043a14301a85e20f430588be850f214c10a910f0ec61d6c0a382871ab6176401585e327be05644dc4287860200ac815817f217a184414382b720990c06325910f05f6051c9ef815906024acc9fa938a86031844a40904707f20f542db817d05e3054417842fb8d5a0824a27860d205605f42da92dd00560eb49598081084a29548d341478c96033c0a380db0d5a0824a27860d205605f42da92dd075a03b4204802b19120bc6010918f134d03b624d848f222e03b210ac75b0ec6192c429835b22be0d9c3d187a706d20bc4067814701b6518c18f821485e3457c1b487a70f460d9c1ad833b0ece1d6c3b1864b10a62f14a31831f042a0bc417d88e30c9e23a217dc2fb0c9e304c453906110750beea1788ad1082230c156835285e3192ca31813f05e222a210ad44f0c1a085217bcbef24550bc641e8ac1117d01068af86bd0e4e0102176cbef286d03b6a31860d25ba2ae206dc0ed0c9e036a171d48310490b7e68b808725450b7603f8963072a366216dc61709d108367e7820d1fc1082e004820a85271864149407786a201da119c4b904650a165e3828484ff184c13f40f38c9e03ca097c6bd025d044615b811085b314e42b542d78a721dba16ac5390b1d0b4629c8566826314e409840618a720182167c53908bd0b2e8d288ec858b115447642c38ab623b215fc55f11d90ae62ae88ec8557114447642a58b0623b2151c58111d90a8622788ec853f002420285588533389c92b420b856e082a14ac6e1235d0a4e1638306851f012c3fe40f18e5e03c203bc2bd00ed08ce1198aec851b00a425a428b8ee24d72142cbc3190509fe8788346839f073c6c6427d8c2e29e213cc8f7019d09d628f8f2c84e3147c03c40a3a79a028a136c7270f5101c603880c884bf1894a10412f805204ba129c6231249094615b841c844f18c411340758c3e01d2127d019019d092e30b8448848f187c25f42438c3e261a11ec7b508f108e63988fe28453146c67842218566340210ec6af19fd0866315928684270b1c81c40d18bc60342104c6ad20910276288809c840f0ebc06d42058ac23922072c86b01c907e62098c7a83df28dc07241e3a00602ca0eed3f1015d0756a0b810c839b508c086410ba8da042a0e1d16b021906e686280ec836f252405941b5929e02ba0d7c9a51ded06b642982a31141064e008861f032506ae2a488ec835300345a3419382ee2a840e18edd188506468c083d70a523354342418790be033c15188ac82f70244a3791ba82f315b447d41678de61bbc11480d280773e9401d416584fe0acc15d8a208007000c3d2416380064c420b0c0031e09057e001942a82b7000c460415980063cca0abc0031865051e00193be8287000c16e413b8006266209cc003269d04de0018b7e8267000c914412780064582091c0032161047e0018ce48237000c66c4119800614ba087c00305c5043600189048217000c45540fd80061f1207dc0030a6503b6001892281d7000c16f40e5800621e206dc0031251035e00187be81a7000c3e040cf800624ba065c0030a69032600189388187000c29b40bd8006256a059c00311a902be001885c815b000c40f40a5800618f2051c0031235027600189108137000c31f4095800618da048c0031279022e0438aa681134aec66f8ba509b501ce0e388fc80e3000c6198a5d0ad9006600c914880df04fc8ef406b966623fa034c5e723bd019e00190c710f251ac455405d8096512a024c8fd0bce23fa023c4751a1e12ba022c0031866288a01fc0030f8d00ee0248e36806f0abc41140358d5a331a018c6b5005500be001924316d647aa00ccc7308f6300c7e191471e7a41d2007c003115e36f44d188aa8017000c45587490095001629490568007011420b800510de002c00190a6800b011c002800f005e00dc01a8b3100620b2c02283c7007e104c04d8cc525760eac3b18909007623b400c8903102a237447e869d0d3e143c02e8eeb0b3201a202ec045005e0014007800b006e00d45988763121200c446e872f007623b425d803f102a143c023801912061a7c34e8413078e026c3ae8c990596331495d83ab11121c3c775824b00d1011e01a80450ec6242401d818511d901160078005001600bc01b8035006200fc2098889102a2374022805d0c1e026c41a893b10de264448440458062003c002803511ba00bc01b8815007e104c00a804710de2cc402282091415011e01d88ed097600fc28780031319011601d800f000a002c0178037006a006401882cb1662011488f876f25761ecc52a835b281a412c07b8072807700d400180190eca242446e872f0ed2315a017c02f11fd) (ReplayFast.packedGroup 6 0xe5c3a185e312e60cc2093c04f06362c5c737856101ba0dc4086914902660bf401e810f122a04e49f588c481fb2fbc123809081bb013c73780dd040a158417e832a81bb03740278e6f0ac20bf408681a303f1002e08d800b0e7d03760278e6f0ac20bf408681a301ba013c737856105fa0e7408640dd840a04da027c75d0eb6037408680fd00b20e642948c031f52013c09382b91846051426d83c902c605ec7d289d9036b42841dc417b821e24220b1c761162d049e07e8bbb01b903f606e80fd009e049c15c8c230746146c26d83c904ce058c0a29137139213f471b83fb02020b52093c0fd01ba049c1d1415d8d1e061209bc11b061504ae2f3891481fb037408681a300b60e8c1028021009e03f426a812b2116004c09b81298a3604a404a8dfc825703f426a82b901ba013c02d83a3040a008408681a302ba087c42c87610f0204ac42c814b0c6208b40f986c90de2340c28d92bb03b20fdc014802520c60b54280415d81ba013c086812901220ee2094c51b07fe06d430f837a81fb0374027805b07460814010851b021a068c1aa81450252422c07e813790b204ae24293fc81fb397407e83ff168904a602d80dd074614ec10280210a360d540a2804f021a068c1e0813701fa28ec318822d03e604a40e581c1087210ac3798e3909f503f607e89090f1e07940bd815d02550e8e06e832b009f013c37380fc8657046c08681a30617121439f40dd81ba1d2c611810d0616016419588a111fa3e1441a430b81ba308c3a5810d0346047c185908b07550c2e06e874b18460c2c0b1c267028a058a185c1a3021a03743a5811f07460c2c61184d1072e00542f284052576051409b861918dd0ee645088fd10de1c4c4b3416384ce052c0b1430b8346043406e874b0ec2047c9fd40dd8eba1d6c06e8399023e0c2c3b0810d03460ee41de86750e86178c2da8a15142e16dc18e84d302921b6c1a581d4877b0e640fcc11f0e86178c19893d5056a236c0fc88ba87730e6408f810d03460ee21ddc88926462eba185c03d0ec203741cc810d0346032c26c805b061628ec484839902b6032c1dd8ee914290eee0ad810f10224642185c00d061624221dcc743075f178c0af90f106010c2e1d788a7113a0c2c45443af875e238c4728f6511090ebe2b98a19150e4c8418588908747057c3a140dd874604340d1813301ba0e7460183ab86621d0a087ca1911b903761d1810f01ba1f8c01e83ab10fa2314493891f11d63f6442143ab9a3624d21d1c10d2292043c1cec8fd116e1c4c2ff91fc872f1cfc3a1871327aa242a087c11f021a068c02780fd0cea043c02d8ee9142d0dc602c837085fb39bc18d867f07b20bf20dec14103790e4e14090fb010e00ac7d1839184aa4aec26984f7144907e62f1948303f1080e40682af1131068e08681a3038b205415788a08347080c2b0838705121bf402c83990722050426e83cd0b5e38dc31a80b5034607121c8c10d071f3db4450438b915e0ab4421437187a6119a101c10d070e0a24737839904c6098402d80210296085a0dec16f1f460a0c0de810304060dc2195c32b19c10e1e086838391420a5c43741bb82fa06ea1bfc3251f210df61e493f282630c44179813102d50dee68c84fa86f342d495d43779c4a1a121bac2310c320dce6a1846d1a8a0dfa1b7c7bb070637cc1ba878f17fa1f82003c631043206440108117000d0d9e08a836686db26942ec432980ea227a107c23114761eec10743158d0a045c18a8194800f148c008832906ce02fc015800701ce52321b5c2e507410d9e03e83298a4632b2148c6bf2775083e194819a83d72f6408640318f6a08c47a68c9f0061036619480d8800f3e8400340758ff618c4118820f0a0e1abc03a41dd97de07bc148829d03ba05b440b8e1b103906d628d853b18e60ffc5e68013088611dc24884b0831704340c583d70c56254400e8357000a046c51481b4831700741ab800506d618ac1eb8951182219fc0c5859f021a40fc13581eb02361c5c1b341b5836a1d0a1b5c62b20ae20145e1801d000a1414086873f06d348ac0da836791fe0d86154897d10390016315800486af18ac8b34353a17a2b9414040638596018c16b434f8c1a269477b944f20562b14959840321b90d3615b92cc869718343f9434780c2151a1a2cc8925ba45ca1a0cc9f1b090ce68c08625046211842da403b98e60f4428f8c731ea211ec16c839101be052401d410f84c6099c0a7810e83030adc932825081db518c3068d7b04121ab42da814915520604a2780ed26ee1bcc2128d848667183424185b4865b15649578087044102b675780ac811b0f2c06c811701190c9e0bb9076864326940b38dc4863b0f442da42598c26322a06ec01d0fc6016412c86e5065a1d2c40480ef085205242d880dd1abd0c4e0b588888613146c1eb853b27ee33543a583bb003e0b62183cd9909fa51341de42f19a664aea174c4ad06d90a4e282815705d2047a143c74d02a2053c0a48f4305660c943c0874b0dda008c0368f4108f64d0c2da842d05061834869427b8a0a36640644279854a0a8c0154241856e3f841068fcf00fe307c1fa42158f760c943a68f43007a0a4c3c780e905a2007c0aa8f871f9e2c3a0bfc7611111051e9ac81470eb6244a0a3d359028e179c8aa41478e2608ea093c51b09b1036e42987630eb6)) (q (ReplayFast.packedGroup 6 0x7ac60c811f021a02fc48a8f21118902fe08f81eb183223f40cc80bf1095066608f8a28826b022c30c804f04621eec09a89ef07fe29644f6817f134a1bdc9dc84ab005505fe5668bab02c104d60458619009e08c404681eb021a15b409a8a29109904d6086804f011608c430c808d03d6306447e81f9116d02fe2ff8a7e811b0aec60a801515e5022e08680118eb6004202ac2c9022e015405f40119212013c0458135002205fc04687c91e861d3421481490cfe16441e785b50416178c18d408d826a00440bf804f01320234180805c82ff0dfc027408d826a013c0088099011608943f1808c80f7502c9154073860250da008c03d120601cc025800d002228840bf401180e604d4045804f0022232c5d988b703c207344d48505019201ec4b48989060e0fec16a401183d600440398135264606141ae89ef0331004603981350116013c33583bd03c20044046c56d04dd004602782190c56004460385b5011a0f2c2d743bd811619ac027813500e6012c0f583bd043218ac0088c070b6a02341e58fa503110ef60f580730737012c17bc56d0e7d01ce4818ac7026a0bdc1cd800d009e28840398d07106a211c6a68ed9027d0e6e17b81eb158e01ce09a808b0632007403983d716950c6618092b085ef04d4045800d0eba0bdc54d87930e4a061217bc1eb0116062c0ccc853063222da09ac903077a013c09a82f701161f2440a88cb033220d217bc13502ae012c17b8135077a022c02781e102ae012ca2142f7873a1cfa141c15704df502ca1b4165902a214c5b088ca826b0ef4045804f02ca0c943e48f430e9a0acc02f874b1a1a052401e877f142e1f4495d825505063d14052830904de412c09a825c850700740658be5089a0926890835282cb022c40a88530e2e0aa40b28a991069059640a88530552062c0a0c11f01b904a60ab873e8117022c481409582be48aa045c8fd009e0e6c19283bd01160e643a685f902f200cc18d84c50785022e47e875d077a0e6c027874d025a1c4c0458095027e2d444be8916812b013c1de839b0e9a04b43ae876101163c441e38713001a02540928164812b0ef40a0808b012a004c027839b05661d34192815519f23d140f3808704ba00a420082490a0a047c32c92b8811705043898bef04760ef41cd804f02820acc094817d09de022c1c68283013618ec19d8e19199d04a61de81410026013c1cd874d1e860c940aa801f03ce097420382490a0a055c08f9345079204a2124c1410e260bda0a0c8fd0e2617e411d875d009e0ef41cd83251e861d340a087130bf20f142b4824902ae29fa124c2b315aa0de463a83cd224233f412443c796a2223a1e2d10f21d637dc0bb833b2686100c70c85e08787083410d8fce84b7448412d43c1801a305409f873a87371d741e08c19077a003447e932310a646c441a83c3182a0e6c282943c878717e411d436780fe26241b38ea307850f061e088fc861b047c9154127809e0aec28d830d1f46049c20643c1902a214c154895c877b1d741ddc76116e507be02594371d3a1cfc82f81ee83bb077491543b98c3e073a1d5c2bd05ba35f21d1c8d30a2622fa1cec4a510690896112804e872f12e43ed437189de2d0202fc05f009d0d76025832b9336240a027c75b009d0c9e15a814f010a3f3c96b4267856a27fa05ec6ab2091013e3ae810d017a013c0258267064e055c2b680c900e2209c4508835018a23fa193c04f017a099c02588a1286e1cfc2f181ad055a43c441a4267817a013c13381570ada03244848827114221bc2408b1484cf013c025826685fb17d441742b9842e1cfa133c8a10ff221ba05ec10d1212228447e804f04ce232c17e9283065623f402788cb001a0ae446e8f85017a1f9441a8289064e068a133c04f04ce0bf647e88ff0bce228459a8f8505f9099e01e857311ba23f402788cb1142099c58a886f06572c1c7c2835d1029099e47e857311ba2284347832b04ce21ba195c32b06aa50da1aecc1510690d560ab84c50ad90cae47e8601034620d40bb8b2c84cf2374465804b052e2c1c7c2873f102a099c41a432782ee0b6a18dc13f286d0ae63ae82b902190b0602588a1120623fc0e6896712fa0314160886e85fb0ee4160c07110690ae63b088a1001a0eec484426793de15b2116cfe1056e0b72102c8df0bce23820fcc5131e4107ce14b88670bfe21c20f2c96103b32a6441c41cb82c6286a0e0c91f034325844964193a8ce234a06ac613286631dc1088326809f013c086407387ae14a40d0404f8eb622843b0819301aa1c5c0398675009e06b495888890bc625fc09685b6835307549584193809e214a06ac9090eba1d8400683ba80e71d6c484810d0ec2064c02781ad038200f403981a903b2228c006879301aa1a3c0e588f51149076602781930ec2070401e8073035a003460c87970f26035454391910d1e072c345888c839727645e683ff098a021c5a28b0d05aa44dc009913080e706b460c856f179a01ca0e0c04f035a30640c44193821a013c60c81ad0325068e47e85ff116d064e47e8fbb116d05ee08f873e827304e445041638582064a0a2c3011a46492c2868717109504de04892b0824f006c1ae409da79647f404e85f91f11037651487430d9e216a027c75b009e39bc2b0810d01ba45241b882fd034604cc09b81268273242419f8888826f) (ReplayFast.packedGroup 6 0x6a608682a703120c84153872103510cce28f8332866b18948b3433399aa4d02190c215021908e64bd85c304710046008832080c70044031403b802200ea16bc01105ad0b6600882d8830f00440c341678022059a017c011005d0cbe00888b8865300445e24325802241d20c6c01103190676008819c84eb004413a430b8022107a119c011046507c600881f081470044051430780221502170c01125bd0a160088284849f004412742dd80223e32168c011193102c600880b0857b00448f642bb8022498a153c01117850a56008918a81af004406b40d38022034a143c01110f5033e00880ce84f70044456403f802200fa137c0111041096600888d684af0044495424580222472117c011118508b60088334844b0044489421f80221a0a10cc0111081085647e8011039e32640e341cf82fe073c3b193590ece4baa108c6ad0f6a109a0f0c011153a21020e7c01103c2013c64c806b0bc612740e78188841f4c9444c420b8686095a0fdc3311fa907d619892b083c323f4008804f19324ac439f85ff116e240c42c813e8333192c1b9935882cb004464c818880d70044197404f821a23f4027806b0122214c0cc81ad03d6341c0bc943702ca0d9c06441af80223902035c8fd009e214c0d781ad00d605e20d7c04f03332574481417f8022241a035c1eb0486341a032cbef2561013e08688cb00ca06b40f5806b10a6341c02794130ada26a20a9c8151db22222027c04f002a05dc0d783591d31036635687b509450196008806b0ada0192035c8fd01b206b40f588531a0e01ac09ac157044e032208eca81103101ae0088c9901b2214c0d681eb1a0e090c03540f9991a055a06cc8fd002232640e3830b02ae323406440978bce1fa2045c4c30b89019664c873e80bf17fc458404f8462186457a40398072008a008c0bf002100f61998ae9174d00463ae809701b21d6c01e804f0022017c3dd83ba8023043406c804f012e0c9401e806500221d6c3b080f91f220a2448488fd106a21bc444808b102a1c4c12283491cfa237442c8519116d0366086875b00ca20d4484804f007a025c063804b10de0a6c53e40c782ae02642b64097812e0432045c83510de24040458908812f1d8403288530eb6031a045c58711fd00f6086808b012e013c15980f90e9a0c943dd80d9027e00f433a81510f1e008c3c28038807b022c0278097007a0acc07c80d9072e04fc3ae832500ca041c09a833111fa2404465811d116d04d602782b300ca185c13e821d09de05a2083c13f214250da06cc08b012e013c15980f90e9a0c943dd806501b219d43c782870786306c1a540f9809e0c943dd8f911a1a08ba06cc08b012e036402782b30e9a019410a829506e10366027809711fa019441a860100961d341e181570d4a205204bc10d0116025c06c813f009e19d4032883510a60a9c38b945911fe21145d383b51386182c45b827d0d19037e28f83aa81b3036442940c79212031c44440d9809e022c04b8065106a341c38b80d9108a23fc37394590a0a0eac08f40d9809e019441a8d070e2e036447f806d28b1036602787bb00ca0d2c5c28359010e30d40a986971836006c6358160812f1d843ad8c1900ca40dc3ad8909021a019468380c711162a74414406d8a0a055c13d896300fe0af41ca8d7c80cb025c032875b1a61019609a804f0116036433a86251e36301c3dd875d0462327c29e803d020e01b452c80f913da0b3c3ad878f03c2239c1688065134a27c406f8acd1c6d04d6027808b01b219d43128f1b0f7608c464f82bb22420e8457889ec80db1d6c03640f9809e1eec107832881b3475c06c810d0f22022c04b813f00da30640f58a7c80db013c3dd8325058e27cc17083890ec203e451d836f009e08c43dd863114b20ca44f6806c81b3022c09a80d911fd04d689a804e824f504c91540d9821a025c09f80d9009600f455185bf0eba022c02782bb021a1e4411887bb012e049c1928b2f1c4a28ec7fd86c8824f16fc09340d9809e022c3ae9135007a0aec086809701b223fc093cc19027e049c0cc88de824f30643c88c93033246b206cc04f04621eec1928f9115aa19ec03640bf801a043204bc04f01161eec118875b017e025c33a86250eba3c6c08381fb01b20782083c04f0f7619d41a040d9811602fc04b86250cea013c78d87bb0462327c29e8845134a09646c280d902fd02fe3ad804f0f760c9416382e113e61d841c480f91476098c0cb8083006608b41b7409781161d6c05f8135012e041c4844097809e08c43dd820f0a3e0b4c0fd809705ba013c28f8097164600f43b0875b0f7637cc16a836f09f60ea453787871b29025e02787bb07420e9c4f687871b2a03bc23a80970dea38fc55f4107821a013c04581350f7602fc11881f5024e306408f810683eb043404581350eba02fc3ad820b03c2192c10f853b076a07d447e420b83d6306408f94130e81049e0938631224232848224135809e022c3dd8135041e07ec05f81f9021907ee1b3832883f3504c02e41358eb6242409a803c83c3013c11886310f7629644f6889f0d921e3c8d48211280504d60ab80bf1832043409a88cd119e06662f38a7e826b12e43b088fd10a607ec40a899505521682083d41314fd02fe027808b04621eec3ad8619026a21647928ab1005602fc13881071f5502fe30c804f130e)))) (q (q (ReplayFast.packedGroup 6 0x122c68381cf148e050203dc00700f602e40f580c5027e0372062c003017207ac0e7807b009e214c00380dd0a0a21b414883010b5220d205cc003009e214c1ad80b9017f122c68340b9817e013a058c00701b901ee00182a700f607ac0e78827031101ee0278853000e000c7ca8d07039e00742628a1a809f001c058885b00f607ac144804f027e000c153922b0bc6181c17140b180f607ac0018d07009e04fc153922b0bc6261a03dc0f9009f003402780b100f607ac68386a9073901ee00181cf000e0a9c03d8003039e013c00382a7256202b64138300809f001c00182a7009e0a240f58c15139a268408f8094809f000c0e78007054e013c03dc73f0282007405c404f8006001c15389ef2562240c30288b6800705fc001804f207e01ea027c00310a6013c47f80ad073a49e47ea404f809e214c0018007054e01ec1548819018a046c1b040c586b6000c00382a70fea0da428281570fb2047a03dc8ff14720012027c853009e000c47f839d0191013e0038909000601ec154881d133a20649f0850502ae23e408f4005800e240a001c005009e000a056c0070159000e00182a7018a076400180c9800e0a9c45a40c58006001c1538744809f001402788531a0e02fe153896b031102b648c883d0bea16a2027c005001a001c15380b1009e341c42b885b108e3b641df404f815a0a9c02740ad800e0014153890312c20a12002c00503d601ee00382a7065500160029159027e001c153941a800b02b400380bf027e01ec00281cd286d01ee09f8007054e01ea05fc367000e502c153922b0a0a0eaa056c007035d013e76c81888063502c9584007800e013c0868031000e07ac89a8d248063001c018804f835a0432018c04f000e00c442980ad1a0e0432056c00703d60a243da835b0ece08c456c83a7052a038c12f404f80621d8c00382a7009e09dc0c3404f821a00c400381eb06b61ed43b3885305120aa4683823115b20a540f8804f2826015c40b811f23a1015e11887b512d608f422d931f0155013e00381eb10a6341c02782a900ae2052018c10d10a6001c1548815121205fc05682a70062031405f80c902d612040c240c9806223fc15388dd111224044658ded05fe3fbc0c7823501923562062c909017e23fc3b5813f286e222411f82eb030a170446e90d7119502fe0c8813f03aa48aa056c0071a0e0aa4018813f035a07ac153804f015a015c08e40ad827e049a02bc631021100c6086803110a501360b781be8063001c018804c80a30fdc1fd91210fe900c6429800703d606b40188d07044e15b40ea9436809b0aa440a4031800e06b40f582891701001e05f810d054e06240038051054e3e7c0bd80510062001c7cf82a700ae0bdc19080070d5a513c3068bfb07623e7c28f886d004a0a4457793ad009a050a02bc2a70e4e366c1aa873e80a30a9c0c48051054e04a4028800700860c841538057002605ec04fc6230a360fac1eb893701d2112c25682d880af0144153817b066a0c82028c031054e014405680510062001c429804300ae228418288ff00db3b2c04f405780a200c41908057019e23fa02bc62300d901460bf8031000e214c021805700a2228202bc3210c4a001c018833307b2097c02b80ef0a961d9c14c40ad84f60914062821880db0f5c1994031821a0a9c0c4810d015a01b4003832100621ed430682091f3e036414f828d1ea626b2018c0ad054e04a4003876310a602b4480806d0f222b4c19082a7006223fc4378835022e1414a2c41178b3620d483e85f504e6279c2e5409f85fa3f52018c7b50c4a08c4169845b00621a1408b809f0a0e0bda056c10d0642001c39087b5015a1834558828d1a2e30bc01540ad8642001c39087b5054e05ec390851f015a23fc04592b0815b08c419c86850a86066a036c10d01f207240038767054e25ac056806d0e7d08e61fb8c86839304341538321000e0624086896b0e4205ea0d4c8d10e7d059e5c98880815f0d8c77f40ad815e02b444440cf854e022c92540b38bea200a056c0b3015a033a0a9d19d00e904e60ba93568193155432b877a816f09640e4882e811717d42f9882c800f02fc086808b10a605fc45080b7000e014675f88ca800f05fc48480070642007445b80c90642001c00e80b70116228442980d3054e04e40c4801d0c1a38f412f817f060a2ac43b5828d059e00ac5f280510d12301a09cc08b114224240bf8853000e16fc190859f054e04e407c873f0f2e082c282811f0ade2ab2064ce2f106902de15380b714420c4a05bc2a7000e02dc00382a70192062207cc2a7031103261908e3d04be0afc3068f2504f209c414980748117001c04582a7016f1cfc06480f90ad9022e153808b14420c84003873f003a005c71e860d0a0a04fc08f8889156242bc1bd82e517f605ac27e82d50202045417980b71366015c4d7408b8642001c153808b0e7e02e6064856d104e055a045c321000e18341538e3d003a097c39f8505027e047c1bd82d3022e015c5fd80b8800f0434153800711fe29a441a4007821a24240d482a7000e23fc429873f114205fc4658071011621ba03ac2a70e7d001e0d482a7163e08e40d4876b09020c8415389a306761cfc46582e70462189428b856d02ae054c169850700ea0c540148167095a001a11cc1a9054e23fc44492b10e7e075411c813510dd) (q (ReplayFast.packedGroup 6 0x1e003808f0243047c511408f800e01ee0708fd50bc601ec8b3804480db43c400140079faa023c03d80e10006001c021803b014223fc2f9806d0b1615b444c8a2d10cd01b62fa882910560be4036411b80060adc37e839900b205241928f45021313741e885ae818345bc00140a180060adc021803b11e1023e04780a1014717d447f40a1800601ec4a98834813f000c04b8098811f023c38880a1013e0302050c711011e047c3a0409f800601ec4a980130e22001c021809f02ae1d02047c003059201ec3888007011e02640508cdd08d50286388856d0e81023e388896b018101ee03d88fe8117000c2828231058e1ed409f827515aa047c09e863125dd01ee68f8fd4801f000c52a835b0f6a2bac50e805715aa028409e400782fe1c4404581c10006022c388807b000e042458b800f023621cc48c80a3154a14140f2940b11f2023c08ec8cf0a2e206208dc003011601ec0848b17001e1c4400389610fd2502c65c85f5036e20f4047945a822f000c2f185f50bda43c441e40d191a2288a045c90900f6022c47f8109162e1fa42fa80d1106a000c003808f0089042603d88ff000e1fa42f985f5106a03fc6e480d081ff1f34001408b921201ec00388ff01162c5c3f485e301a2459c07040d1800623fc2f980d12366268a045c003000e2dac07080070fd2178c8b3808a80f705fc388807b123e0684001807b000e254c421935b123d03e60018a170b76053c052407b80f60382072c003056634344a640bb80060acc93280550d0a1f442da83cf01750326311809701f6004c1748003012e004c31182b3136e1f443db83cb08963fb406485b4812f000c1598623068901ee3f4807b0bc6001ca05916701ca025a03dc0030fd2178c003895301d2459c07c80030e2201ea07cc0030fd2178c003895301d2459c3888181025103ae111883c81d3022c45d860b1071039606b80dd0676021c1a4886e810f000c15980d50fa2007c1c68d7d13ee021c7b18197029e0fb206ecda91345035600182b300360c8c712926721c1033e00182b312a6188c0c09265002633e41e583f7047232242da8445058a26dc064c6eb04b902c600182b31a1a1f4405880c9014a28cc16b40c9800624dc23f8308816302c416b40c58006254c1598d0d0fa21a1400f83d927ee33e418e82d708a6076c2e99121071902c669f8002812f001c3f48003111a17d42f6882912a6224203ac0030592147c235400791fa0b4403a88ff012e001a03dc0c70e7d01d6345891e809f04ac48f400785a2001a01fc00300b2452415f82c30425001e122868b044900161268003821a214c0bf8003035a001c15380dd060a0014027803f00ea417439f876318fa517a03ac0cf0a2900fe0278005007e037400181ad054e03e4064873f01ca0d0c4d186cd0af5013e00280dd009e01d403d80c90c0a23144588ebf008501ee03d8003035a0854153861107fe1cfc282837a80eb013c01f80dd000606b410a859f00f616fc15380b100ea0322058c07b007e037400181ad042a32cc3478f7b10dd013e0028003035a085403d8007054e514439f8827074500160028003035a085403d801d016100160028767018a013c00181ad042a01ec00e88c50c0a3f52062c005009e001c3b3892c800b013c03d8003035a085400e803f01ba003400380c5000a03242f183010c0a0a44433888118ba0cf407580151d8a4402062c92d118a519443e404f800606b410a807b003a00fc06e859f0b7e0a9c064804f00eb18141058866809f1e4401f80dd060a000c0d682150b3e01ec2df8007054e41fc090887680830c047ea403f808200fc00181ad00f6001c03a815303962342020c041018a000c0d6821500f6007401f8007054e013c39f80ff028a056c4d588c48083000c0d6821500f6007401f8040818b000c0d6821500f6007401f80d5000e0324180815d2865010600382a711ca2aec45f403f800606b410a807b000e010408b80c50c0e00fc0848301148e210a01fc041000606b401f80c50c0a181c10a807b00ea03a4523856c822f010401f8003035a085403d80070f220324303860501d20424180882f098a25644014109a866257c6128c76808300fc06a80dd000e033a01fc003035a085403d8007054e0074084803f25620c043028c770082231201fc109000601ec003892d008200fc1364109800606b410a807b003a001c0648301286631dc3478c9a81ab05ac06a40f9800606b4003819281ab032408480d50086000c0d6800d00f6001c1538909000a181c07c811702c606a208bc003035a054a084c0d500f6000c0d68215003a04cc51140d5800606b410a8007019203540e140e9800606b400680e9021203e4421410980f630544e6914500e903e6153872281d301ec4c289cd116103760038003035a085403d88a90192181444c801d1136430c00181ad042a01ec00388a90192181444c801d1136181c41589ef1c6a202a06ac04300f6001c17580d4819f3afc469407b821a001c00182c1019e01ec00181ad042a0d5c0018007035a0a9c01840cf800e20d413480c9800606b4062c2a7256101ee00181ad01f1000e001810c809f2bfc459400382fe001c001807b009e07ac0a081eb039e0a9c00e8128817f1dcc05cc54f119502c609f80b0809f013c1ad8853000602fc07c804f06b601ec42980070006) (ReplayFast.packedGroup 6 0xde01b88ae8213206415788a4805f0144003802f0212065e13d82ad043104260038051005e00240378835055a17d44524105800e085c08d8104816b042405a4105820a00260018007042e09441068fe10012116460f8ef2805f00bc0038289033604fc0cb419b805e014400382890336030403880072456504c52e81c48337014400380190389065e91580c10091049e001814d024d006600c800280a301440bf41918e221dea0c7c819053a21ca09ac8430562208a076c869053a203a028c051026a03b40018007027e342c04c80e9240d04d6028813f0e2203b4082808f0269041609f816481db000c028813f01d9031615583b280a3000c388800700a203140828d0b013204d2067c86f053a2052062c00300a21c440038289020a033c0b280c5031e3f7c67c82d70cca04d43118c62831f1c4404b813482cb1c44850922a819f0414028871102ca0cbc067813482cf20d4158881482cb000c08280510e222f240c7813581d248aa082c051020902ae001851f0155041600180ed92a650f2042c00315ca0882028c00700a2251400180c70a0a001c042811f01573d44639847b15a902160018711051218c456a84ad07a608a429d84db0a962c2c1bc40518102014400380ab010a2052055c2b1106902160018081001a3f8403f8bc911de242419d8a308103000c08f856d00fe2f246cd849b157d014600185050c62014409a8ad5095a0f4c220403d80060ad40bb90eb182a44e400a81bd226d00b60018617056609f442c807b0376004c4db8a6b043a5214040400782fe02140168711000e00f40558165007b001c042810501da00f438887fc81db0014001864b01b603b2082c085005a1c44003810502ce02aa0bdc17b0ee5059e0828167007a0a3a0b3c003010a00b4003860d030e00f4325946301a7034c8c383da820b04140b2c085005a1c44003831900061f8c0c44105800e021408280bd05ad04160828165007a021438880072146152c51180030a0a3d440ac4105800602140b381051cf1059e0018007010a0594016871128c60c620b2c003000e021430681871c7a0084082c05b057e4fb426c40ab80064ac439f85e30602141421a88d117fe053c43a40638006184ca38403d807a065a020c00309ba13642d889ba807b000c016803d010a001c384804080ab210c30588c4807b00b40548007005a021471e860d030e0084090801700aa288a008c003007218342da92f10f060484558832d053e00f46c2801100c60a940d54039800618340c382b30072000c30685b525e21e0c05d811902ca3d3c81181ab26f202ac082822082cb000c30685b5136e2bc41e781df0d5e02044d2411980060acc558865106a502ee00182b30242005c30680bb04b62ac408c412180061834a3840558006141402a8158817b18340c3846f03a202f2068c00300a60842042c121010a4d6401687111faa03447b3815b913217fc45141218242065a054c56d144501e60018619058e147c02c807901524de416a4121800602149ac87110eea0bd47c8802d0241034644085ff11150216016871102ca00b40c880d103220214001802d0e221cfc282820f02b6059c5cc8f50832306440cbc02d073506460038085005a1c440fa80030ec61aac30c8ab11c8a2efc1d880d317da4aec0d3819f04c902160168711010a05960af92b0810b00b40b2819111a202120c9c0030c320c3a0b2c007005a05940fd80030cd21aac30c8f2515622efc1d8802b231e1b6a0c8c003000e00b40b2805303f50596003802d06ea07ea07ec0031fc23f3c0be8a450b224b82042cbcb082d00b60038085005a007407e8007005a209c0c440fd9436000c003802d0b160622016c085005a03f43888a2325622b5c0f1895d0a12237a07ec02d000e1c441ff8a23256214140ab85e317fd00b600180850e220594016816d00c900b601680fd010a1c4404e4165800e1c441ff851b211e0dea07ec0850e22001c03280318006187c46d402d800603f4003808502ca007401681910062286a07ec003010a059407e8099008a0214388806502ca001c39480e081fb000c07e8fd4832302640c4c159144505960018165010a001c0c481910326000c10f802d0c220b840fb87d115e2286c1ff84c527dd0646001818902ca0644337866d137a01120c8c003031206440c9c0990089064604280070e22090c0324189800605940428711000e0074029806482cb062402280850e22001c00e8065000e00741dc81648313001c0c480030c2252044e785b68313000c04280330311063e1518e1283132fbc7ea4187a5ba000a0bdc8a10a9e0cda0b7d3591f6905a60018177056a0b6a042c007010a0384646804482bb000c35682b314aa20fc85f81051efa2c0a0a9c00304fa04a407d8617056613bc0a28013049605a20a2c8db0005020604082208253000c30b82b309de0ffc4e6800315620cb2042c00710b2038203dc00304fa185c15984ef003a236c90c821d02aa079c12e403180060acc0428fe4800f05fc3888007006204a403d4143a5621cfc2f19167027d04a60bf800702521c4445a88fe8283000c02c83e8826f000c164805904ca054468689bd142e0f6456f41339fca2954001805915ee447a094c711000e04a4018412b90ca240a094c0030e22001c2c58136800f001c0bf40e587ce000a047c0e50191))) (q (q (ReplayFast.packedGroup 6 0x44023838b001a131408590ab286e181c415833f0d222864175403d802a004c003887f055a20a2004c007002600544a5803d0062004402380c90012026e08594368013001c00980150012252a01ec003000e004c00a894b0716085c008803d0482001c0088013002a2fbc018810b0579021e0d0889a808f22a4156883c807b065c0ce82ad07c100c60018007002600544a582170512016437e839903da0c9411680e30062050486d8017016900c600180070026005410b894b00b2065c0088289198a00f404d8030807b000c0038013002a252c10b83990dfa07b411680e3064a01640cb82890a522e3c26f843f006313bc08240158006004c0088007008e019c00a803104ce0a0c00180070026011c03387cd0061005600180070026011c03382890062053c76887cd24ce0b74699805b002a4aec5ad822c8063000c0038013008e019c00882d10102443c875803108b229440af803d1b9d020601b819d055e0632023c013034e000c0098011000e0a240408c1513fe058c0bb910f21d6057c22c8a510bc24acc02380030dfa0e641928ec08103000c00880870102162ca058013011301c4a1b40878006004c00c87e3027e0b4409340798bda4412013c82f0562203a009c003000e004401380891a16004c09a80b100f20a2406b815701aa1f44062808701f643d42f1830107aa37fa043c249010e101c19d86510c2229940618c60818b022403c8157000e004401380c5009643d44be91048113000c03c80270022001c044809901be49545d9882d0536219a06fc877053620f2044c0070512022401380111212037c0e1813f00f250da07cc0030fa2006c4de4089816201e40138011000e0a244848089027e03de48194370193045c8824089800634447e7807f179209440c0833b0112048a062c81d056220f2058c011004e2fbc03c80b1017b055c15e40b18022009c5f7809500f200440bc80031212001c14480991a2201fc5e4833b0113299c4774079804e001c0b3817f004e004403c808900ea04fc17d40898022009c03c83010112025609f82bc8113000c003828904e901e62be8002808f234415e4027804e018c00882d100f204fc04a800300f204fc0238011013207bc003804700f204fc00882d103b901e6168801100f2057c186801100f202ac0bc40798006011c013801101320ee406381ee808f000c01380111212099c168804702be0c340018011004e099c484804702be0b441e040478006443c19d8df702ee187c1fe8e190bbd009e0088007008e009c046871100a201e4a05830c80f326fc0014051860e0a740c640278006011c00880d700f2502c08f805124ce03544db8027019650dc042c3d9027a03e2013c00300a2499c4db8ed1008e01e408f801128163fec0428027240250dc042801101620b0c1508279035501460238079023e014203cc0030f9a0202028c01100f1011e0018047002200cca0580810fc60142040c011035d011e00180110066502c023813f01021f8ca1b40818006011c09f8011006601e6a0582bc808f000c0088033281602040559436804707cc0ad4011800e008c1c38011004600fe4a280068023001c0118011019d00be56a8002802300bc01f8011008e048409f81a3286d011e017812102fe064c9ac82d1000631b47c8403f8006008c0038099019d00460018023000e00fc6858099005e011c306818700ea02f44de867705ae0042023c003000e008c01f8d0b01320cc40238051818e50da023c003000e0a2413a8d0a807f001c011803f011a00bc090828900f20b44118861900a200540cc917b0272011c06180ed018a00ac3698088818b101c27d8f5d04f10226061811f02c213fc13c84051b8a08cc0808a9e808f0224001819300a608c4090861915aa01f4023802b0bae40ec1e682d701890226001819300a608c4090861915aa011c2eb850305ae09e2023c00300fa0ec437992bb011211dc02384dc80fb1abc25486f280a3008c01f802f10b2000c00380ed1d420ffc046812100a2087403e810301ee29dc17a828a80a301440b0408d850e0a7413740519d420ffc9ac805100fa468c152407d934a4012028cea126b2468c151403f805e00fc484861900a201f45fd836c80a3001c144807900a205fa03cc00302e23072028c003024208c4019861903320144003828900f2269401583b117da19840ba8591086e098c0a5838503ae3a9203cc00d00f210141d885030d1e28f203cc00305a2164471b80bf0595014630c8ab0807f01e401f4023805e001c01182891e320e3a01cc61902e500b6688820d08b2307c03f8a0501f9008e0178051226a001c144802d011a032405e82d7000602ec306818700721a1433b83770646008c3db8f4f032a408c1ac845d271e06aa046c02d009600bc0289135011a054c1988dce811b00b4025802f00a244d409f808c805b000c0178007051234340168e3d0fa100b60178051226a04fc08c90f5005a0cc208cc2d1226a023613e833124550146484802f000e0a241248027069600bc046800700a20a2406f815702320cc487a4119825200ba06fc0031a22306c7e7807f067629942b79112811b18644e682310119014642c8081226a046406f90f6805f014401781a6835b09ec14b828683530a2406041a78706001a085d0ab0a12042c0d0c2ad105d066e40b82af1145) (ReplayFast.packedGroup 6 0x192c33b816b259a0d3414480a9002e1dca019c009001e00040378003007615b48ef403180060b34060401b905e17d4467400f8006001400380010b16003c4a580e100360004001858b104e028c41a401b8006000400280070b16003c009c94b1fa9003e0018c89069900060038001001e08940cb81e0801f0004007833100ba0024000800f0662004c15e40178006001c2a591490061004e0018059000a141409f84d918e611ec16c8b8307ba006c34c400f800e0004004800f1296004c64680e08027001c0da400f801e02e4002876b02dd003e00182b7000a016437e8237198a04fc09282db02c900060bf800103460004007805d000e00640d1813f240d003e000801303f2003c003801900dd000600480011212001c47e801713de00c6450802391ba3874437401785a20e0c0e3400180060024003814d0826024c135807100262974a0c89a9040a013c1cb800d021e06142b980f1091207f468f8000802b017c466401380060b3401c4011a3be008c511400f80060b342f19483282500260b58004800f00143b38003000e001418880091a4e476406b80110132031c03940078006002400283111a4e027c00382c9259a098c3d08591079e19dc5d391d90029002600287670006003c004800523b2035c008809902f1004600182c906220d445038077074204540ff82f3026205ac13180610b21003e001800500124764007833100b9003e00180050012476404c8ed904fa041a004c003000a00cc8ec81a300b9001e001800523b215b2002c003000e0a24004800f000a085c033801300221c440a78ed124ce0b7407382f5045a07a402687630372005c0188c7d28b900c6312806c802f0bc400140118022004e002800f000e09ec157826e8023001c0078005033600440ab8013040617fca1b40138006002400780050022055c003819b00ce085c12381090bce50da008c007001e00140cd80110026080c2ff91de8027000c0088007000a003c0048067042e091c03481088023001408f8505000e003c0028067042e0a24004813f000633a48af8fa321f60b7c1404005800a003c0048043000e0044009894b032e1c4400b8035008e00c401e80c8806b0014003800f0026005c004894b032e1c440218035006203a401ec0db02f500d60018007001e004c00b80870022065c00480430512188c64492dd07e60c0a018c013000e0a24008800f1296005c004809b004323c400140178006001c0078013032e252c00882890236050423586fd07321f7c00b850502a20c9411691df027604441d785b3069d004e00180110fc6162c010801304b2095c5d9822e8027000c00780210022162c3f180070062081c00994370c0a219c14b88988027004c00780070a2627d414b88668063000c01080110b161f8c0048267064e502c037402d8006099c014d40b23bd008600881a9000d004e00791ff000d0046003801100121d8c194800f032e0b443fe4011800e003c00881ad05a200243b190128023004400981790022004c0af800f05a2006411d40138022003c004801300e250543568ef68027000c00487630022003c37e8399003204b415d8325027e04ec1ee83ad006a504c5f8814723be2e7c1124011800605b4004824701ca004411282450bce093a008c00300121d8c0b684eb001f001c0078167000e003c4a280130022003c00480a1027e008403980110012306c0038289005242fc5a4831e80530084008800f0052045c06489188053002400880a1027e004ca1b4021801e002400880a1027e004c04b80bb002b03a4a1b4013800600440078009000e0a2402c90db128a000c03a814100b229547f280f9026e16bc1ec804108e20ecc2ea81830052103a008c17f001e001c4a28003001200440078a5500fe04fc17680030012295403f813f00221d8c11e83291a8e004c3c2815c8027000c00480431fca02e400780070512086c13082f5032100460078009007e04cc001400f8012001c00780110026023407680150006010c1f98fbe802b001c009800f0012010c046801101da153c0258200802700240078011002600540168003029e00cc2f1940b12a216dc43a89ad061611f409789b700424abc115835f178100b600180110066017200ac0030066004c00881788027000c0198011001203644a981f88023000c0078007002209fc3f18953031e062c65c8007011a1c441864011801e0024003801101a2004c8358381002a001c00780130702002400880d120d60234394811f1955004e00180090022034401980ab02be0252008c01100250056003808d027e32aa009c007001e033a008c011001e02ac0bf813f0122481a008c00f0012001c0458011031e023403483808023000c00480332826022c15e400f80060024003828914aa003c0098ba30021004e0018009001e2bac003828906b63e546868ad500223b443e6808509a20e4c06540118022002400780031f2a2bac04880948023000c0048f95001e2bac048800705120d6c7d1878d14aa0b7c28282bc801f000c004800705120d6c7d18a551f2a00cc03f85af001e502c09f94370006295403f813f1f2a00cca0587e30579003e001878d183600ac019800f12a6015c11e83e319f9002600382890022004c00a8217129600c4004803d0602026c0168002807b00f40048007002600544a582170062)) (q (ReplayFast.packedGroup 6 0x1c44000800b001e0274003800d0bc6332a007c00d000e178c0a2400b801a057c00385e3000a010c0608039015200bc010809f01ae0fe41be9177089a06cc1b540098e220014004805d000e00040018159279500260028767001e0024006801302b60054583800a8027003c00080070012055c38881692795003e0048001000e001478081570e22033c39f400b801a000440b85ff10190026004800d0346003c003885902d20004033800b00462422007c0070326004a003c017001a0004002800704de09142f685f504ae086402e802504f62c1c12c4007800e508c0064007801e001c000801f042e288c006801b0002006428b80b2803f003c00387110002007c21a93cb001a178c0368016803f005c00280b10002001c0ab8851001f005c003800f00020112003c017001a007ca05818b000d007e00f8711002e00340008005004a085c0a180e8804f01543428098803f1c4400b800d0bc60004002805d000e03a48b3808f1a16050a00bc049001b00143b3817f002e00047ea8289001a007c0618d0b0052085a00fc00d1faa005c0078001042e02240334011855e2072007c289000201cc002804300ba012c68580691e824d0c06a400d9faa0a2400b8001000a00ac004800d0186342c10b8011003d00360158fd50512005c0008005001a085c033803d01fe022c02f805525da0212006cfd5001200ac260801700020014006805d026a342c1a880270022003c9848c9280573f543888017000200140128d0b042e01a43429181061900a600280430002015c03480b500e6029c527401f80c6010c02b835100d202d4051801f149e42f401f90ed2686074c1cf82f301ea0182007c00f11c9009e00080050086017402b8069016a0164064804d004e007c05c90d3007e031406f80d70841007e00f804100bd009601e862501b216f43428055010d005e0bf80050ece000405e82d10002005c01280290b4a0004002804300ae028c1a88a4f0a8a06c2012c01700120b440008005005200942d24029802e0b440008028804b010c034805701460d4452780af0a8a0bcc06d8346802f0254008802d002e0b440008005005647f40218039018200bc054804b013e0f3420283b30d0e0694226847105ca1b1c069839f004a020a015c017000a00d403b8075200e02bc19d802b080e333c70c8908805b00cc1688001005200cc00b82d1000200b4000816923f900ce00080bd002e00440098001006243d2009c0050086000430c80c1005e024c118805300fa0b9400981128063000409f8859023d005e00b800102ce01aa013c001004e236405b88ce8053085c95840198002047200bc095002e0b44000801900520204958402980320004002802900a201aa014c0a906a200a40cf80c880330b440008019002247f401a8001256200dc0dc873d021100b608f82bc803300640008005046202a4096801117e200a40358b9f070100a60218351018d008604980ca803300449ac401398b2016a008c76b00090006000817e801f238447580f311c5001e03c80ea80031c440088009017e004400080290042006400740018012004438880bf0002003c014864b012e02b40038021001e00a43258097002500a600480110e2202fc000812a80330004003864b012e0332008c0210e22001c0008011129600640a0831880330084003801112961c4400080648023008400780070062030c00c813f00210086000802903860084007831b006600140388d1100fe02bc86f833b06ca140c5338908805300840078033000e0004061816302f100860078001000a02840238021027e00a40488005001e00a400080a1008e008409f8bef23bd00a605082ef00e9008604d80ab00e230540be8154801f001c0008021001e00b4066804f0042000409f80d1005100b60078021027e0004002876701c603dc010813f00020344016400f804204fc388800700762a3c010813f0176003a01dc021027e00ec02780010123050417d404f804204fc000809123bd00ee04d8021027e00f40074021800a4364027803b01ca0004002800d00660084688890906761dac985404f800e0004450886f0686037201dc0e5000202ec0278141007603bc05282bf0a963ed4325809881cb00143b380e3800206ba001c2670005037e1c8800281b704c400140d99512000a01dc03b0005020e041800281ab10b400140d384aa000a068c58b0005032e1db800281930e3400140c7874a000a062c25d0005030e4ff80028183232400140bb8fc6000a05cc7d1000502d67a780028163094c00140ab8fbe000a054c5a30005028e90c800281430e64001409fa576000a04dc6fd0005026650b800280a7014c0014097a8c6000a049ca85000502364e2800281173b4400140879706000a03bd0eb000501d6887800280e73f7c00140719f9e000a037cf3d000501a6503800280bf3cfc001405d988e000a02dca77000501664fb800280af0acc001405580b6000a027c0590005013613080028097098c0014047862e000a021c311000501060a88002807f0524001403d829e000a01cc2c7000500d615a800280670adc0014031859a000a008c003000e053400840018002005e3b38004801f000c003814d2826477a000c17f000200c40038711001e005c02a838b2561005e0018001000a00c400780330bc6061c388800701a6) (ReplayFast.packedGroup 3 0x4340bf800100060014685800703120022002c009000e0014000815900061c4401482b8800b0004002800700120034001801d060238f403785e3004e012c14481888013000c000800902ae002c10b8a228017000c004800102ae002c6858a2280170014003800d0bc6000402b8a4f09de0232004c003001a0cc45f7800710b2000c0008009042e0382004c003001a0cc45f78001000e0014021807b1a1600c45114003800a1d9c388800700020014004815900ba000c9e54009801200040058157001e288c0068001033617e400888a8801f00240058001000e055c0028f0103dd002e004800d02be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438390 : (runProg 6 (evenMask 217) (s2438390,get4 s2438390 0) p2438390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  intro h48 h64 h112 h122 h123 h125 h181
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1142 71),Z1783,Z2662⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,(R (R Z1371 u89 89) u123 123),Z1952,Z2797⟩,⟨⟨(R u71 Z727 71),(R (R Z4142 u48 48) u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2221 u123 123),(R u57 Z2918 57)⟩,⟨(R Z945 u67 67),Z1615,Z2419,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4030,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1187 u8 8),(R Z1824 u164 164),Z2684⟩,⟨⟨Z560,(R (R Z4094 u48 48) u112 112),Z560,Z560⟩,Z1387,Z2005,Z2817⟩,⟨⟨(R u1 Z795 1),Z4158,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2257,(R u57 Z2955 57)⟩,⟨Z979,Z1635,Z2557,(R u125 Z3240 125)⟩⟩,⟨⟨⟨Z433,Z4046,Z433,Z433⟩,(R u57 Z1225 57),Z1846,Z2700⟩,⟨⟨Z607,Z4110,Z607,Z607⟩,Z1409,Z2117,Z2853⟩,⟨Z873,Z1540,(R u125 Z2312 125),(R Z3076 u188 188)⟩,⟨Z1000,Z1705,Z2595,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4062,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R Z1903 u69 69),Z2770⟩,⟨⟨(R u70 Z670 70),Z4126,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1425,Z2170,Z2896⟩,⟨Z902,Z1571,Z2372,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u70 Z1089 70),(R Z1744 u66 66),(R (R Z2646 u113 113) u123 123),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R Z1794 u67 67),Z2666⟩,⟨⟨(R Z521 u67 67),(R (R Z4082 u48 48) u112 112),(R Z521 u67 67),(R Z521 u67 67)⟩,Z1375,(R u7 Z1977 7),Z2803⟩,⟨⟨Z735,(R (R Z4146 u48 48) u112 112),Z735,Z735⟩,Z1497,Z2226,(R u57 Z2926 57)⟩,⟨(R Z950 u67 67),Z1619,(R Z2429 u112 112),Z3198⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4034,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,Z1828,Z2688⟩,⟨⟨Z564,Z4098,Z564,Z564⟩,Z1391,Z2040,Z2824⟩,⟨⟨(R u65 Z830 65),Z4162,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2264,(R u57 Z3002 57)⟩,⟨Z984,Z1639,(R Z2565 u178 178),(R u125 Z3253 125)⟩⟩,⟨⟨⟨Z448,Z4050,Z448,Z448⟩,(R u57 Z1232 57),Z1850,(R Z2749 u113 113)⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,Z1413,(R Z2140 u170 170),Z2858⟩,⟨Z880,Z1547,(R Z2324 u105 105),Z3096⟩,⟨Z1019,Z1721,(R Z2616 u179 179),Z3317⟩⟩,⟨⟨⟨Z478,Z4066,Z478,Z478⟩,(R Z1321 u122 122),(R u6 Z1921 6),Z2783⟩,⟨⟨(R u70 Z677 70),Z4130,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u61 61) u157 157),(R Z2191 u171 171),Z2900⟩,⟨Z913,Z1579,(R Z2378 u112 112),(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u70 Z1097 70),Z1749,Z2650,Z3489⟩⟩⟩,⟨⟨⟨⟨Z187,Z4022,Z187,Z187⟩,(R u71 Z1156 71),(R Z1798 u67 67),Z2676⟩,⟨⟨(R Z526 u67 67),Z4086,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1379,(R u71 Z1993 71),Z2807⟩,⟨⟨Z766,Z4150,Z766,Z766⟩,Z1508,Z2233,(R u57 Z2947 57)⟩,⟨Z962,Z1623,(R Z2433 u112 112),Z3211⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4038,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,Z1834,Z2692⟩,⟨⟨Z568,Z4102,Z568,Z568⟩,Z1395,(R (R Z2061 u72 72) u112 112),Z2839⟩,⟨⟨Z854,Z4166,Z854,Z854⟩,Z1529,(R Z2271 u112 112),(R u57 Z3012 57)⟩,⟨Z988,(R u65 Z1679 65),Z2583,Z3295⟩⟩,⟨⟨⟨Z454,Z4054,Z454,Z454⟩,(R Z1291 u154 154),Z1883,Z2758⟩,⟨⟨(R Z628 u69 69),Z4118,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2156,(R (R Z2881 u64 64) u184 184)⟩,⟨Z889,Z1561,Z2337,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z1051 u69 69),Z1727,Z2626,Z3328⟩⟩,⟨⟨⟨Z493,Z4070,Z493,Z493⟩,(R Z1345 u155 155),(R u70 Z1940 70),Z2787⟩,⟨⟨(R u7 Z703 7),Z4134,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u125 Z1463 125),(R Z2196 u171 171),Z2907⟩,⟨Z928,Z1584,Z2393,Z3158⟩,⟨(R u70 Z1103 70),Z1763,Z2654,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4026,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1170,Z1803,Z2680⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1383,(R u71 Z2000 71),Z2811⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4154,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1513,Z2243,(R u57 Z2951 57)⟩,⟨(R Z975 u148 148),Z1628,(R u57 Z2497 57),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z422,Z4042,Z422,Z422⟩,(R Z1214 u72 72),Z1838,Z2696⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,Z1405,(R u57 Z2070 57),Z2844⟩,⟨Z863,Z1533,Z2276,Z3052⟩,⟨Z993,Z1696,(R (R Z2591 u113 113) u122 122),Z3303⟩⟩,⟨⟨⟨Z463,Z4058,Z463,Z463⟩,(R Z1295 u154 154),Z1895,Z2762⟩,⟨⟨(R u70 Z661 70),Z4122,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R (R Z2166 u105 105) u122 122),Z2889⟩,⟨(R Z896 u66 66),Z1566,(R Z2351 u48 48),(R Z3104 u122 122)⟩,⟨(R Z1056 u69 69),Z1736,(R (R Z2641 u113 113) u123 123),Z3376⟩⟩,⟨⟨⟨Z504,Z4074,Z504,Z504⟩,Z1354,(R u70 Z1947 70),Z2792⟩,⟨⟨(R u71 Z720 71),Z4138,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2214,Z2911⟩,⟨Z935,(R (R Z1609 u64 64) u160 160),Z2398,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u7 Z1126 7),Z1775,Z2658,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4015,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1144 71),Z1784,Z2663⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2800⟩,⟨⟨(R u71 Z729 71),(R (R Z4143 u48 48) u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R (R Z2222 u105 105) u123 123),(R u57 Z2920 57)⟩,⟨(R Z947 u67 67),Z1616,Z2421,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4031,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1191,(R Z1825 u164 164),Z2685⟩,⟨⟨Z561,Z4095,Z561,Z561⟩,Z1388,(R (R Z2033 u8 8) u48 48),Z2819⟩,⟨⟨(R u1 Z806 1),Z4159,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,Z2258,(R u57 Z2956 57)⟩,⟨Z980,Z1636,(R Z2562 u178 178),(R u125 Z3241 125)⟩⟩,⟨⟨⟨Z434,Z4047,Z434,Z434⟩,(R u57 Z1226 57),Z1847,(R u125 Z2728 125)⟩,⟨⟨Z609,Z4111,Z609,Z609⟩,Z1410,Z2121,Z2854⟩,⟨Z875,Z1541,(R u125 Z2316 125),(R (R Z3077 u64 64) u188 188)⟩,⟨Z1001,Z1707,Z2601,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4063,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1318 u89 89) u122 122),Z1905,Z2771⟩,⟨⟨(R u70 Z673 70),Z4127,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1426,Z2175,Z2897⟩,⟨Z903,Z1572,Z2374,(R u125 (R u121 Z3142 121) 125)⟩,⟨(R u70 Z1091 70),(R Z1745 u66 66),Z2647,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4019,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1152 71),(R Z1795 u67 67),Z2667⟩,⟨⟨(R Z522 u67 67),Z4083,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1376,(R u7 Z1978 7),Z2804⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1499,Z2227,(R u57 Z2927 57)⟩,⟨Z951,Z1620,(R Z2430 u112 112),Z3199⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4035,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1200,Z1829,Z2689⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1392,Z2043,Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4163,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,Z2265,(R u57 Z3003 57)⟩,⟨Z985,Z1640,(R Z2567 u178 178),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z450,Z4051,Z450,Z450⟩,(R u57 Z1234 57),Z1851,Z2753⟩,⟨⟨Z618,(R (R Z4115 u48 48) u112 112),Z618,Z618⟩,Z1414,(R Z2141 u170 170),Z2859⟩,⟨Z882,Z1549,Z2329,Z3097⟩,⟨Z1031,Z1722,(R Z2618 u179 179),Z3319⟩⟩,⟨⟨⟨Z480,Z4067,Z480,Z480⟩,Z1322,(R u6 Z1925 6),Z2784⟩,⟨⟨(R u70 Z679 70),Z4131,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2193 u171 171),Z2901⟩,⟨(R Z921 u3 3),Z1581,(R Z2379 u112 112),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u70 Z1099 70),Z1751,Z2651,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4023,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1158,Z1799,Z2677⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,Z1380,(R u71 Z1994 71),Z2808⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1509,Z2237,(R u57 Z2948 57)⟩,⟨Z964,Z1624,(R u57 Z2490 57),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4039,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u72 72),Z1835,Z2693⟩,⟨⟨Z569,Z4103,Z569,Z569⟩,Z1402,(R (R Z2062 u72 72) u112 112),Z2840⟩,⟨⟨Z856,Z4167,Z856,Z856⟩,Z1530,(R Z2272 u112 112),(R u57 Z3013 57)⟩,⟨Z989,(R (R Z1687 u105 105) u113 113),Z2586,Z3297⟩⟩,⟨⟨⟨Z457,(R (R Z4055 u48 48) u112 112),Z457,Z457⟩,(R Z1292 u154 154),Z1884,Z2759⟩,⟨⟨Z633,Z4119,Z633,Z633⟩,Z1418,Z2158,Z2886⟩,⟨(R Z892 u66 66),Z1562,Z2339,(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z1053 u69 69),Z1730,Z2627,Z3372⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4071,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1346 u155 155),(R u70 Z1941 70),Z2788⟩,⟨⟨(R u7 Z706 7),Z4135,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1475 u89 89),Z2201,Z2908⟩,⟨Z929,Z1585,Z2394,(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨Z1105,(R Z1769 u3 3),Z2655,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4027,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,Z1804,Z2681⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1384,(R u71 Z2002 71),Z2812⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4155,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1514,Z2251,(R u57 Z2952 57)⟩,⟨(R Z976 u148 148),Z1629,(R u57 Z2499 57),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z424,Z4043,Z424,Z424⟩,(R Z1215 u72 72),Z1839,Z2697⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,Z1406,(R u57 Z2076 57),Z2845⟩,⟨(R Z868 u2 2),Z1534,Z2280,(R (R Z3073 u64 64) u188 188)⟩,⟨Z995,Z1699,(R (R Z2592 u113 113) u122 122),Z3305⟩⟩,⟨⟨⟨Z466,Z4059,Z466,Z466⟩,Z1306,(R Z1900 u69 69),Z2764⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1422,(R (R Z2167 u105 105) u122 122),Z2892⟩,⟨(R Z897 u66 66),Z1567,Z2360,(R u125 (R u121 Z3132 121) 125)⟩,⟨Z1057,(R Z1741 u66 66),(R (R Z2642 u113 113) u123 123),Z3382⟩⟩,⟨⟨⟨Z506,Z4075,Z506,Z506⟩,Z1356,(R u70 Z1949 70),Z2793⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,(R (R Z2217 u105 105) u123 123),(R u57 Z2914 57)⟩,⟨Z937,(R (R Z1610 u64 64) u160 160),Z2399,(R (R Z3183 u61 61) u190 190)⟩,⟨(R u7 Z1127 7),Z1777,Z2659,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1146 71),Z1786,Z2664⟩,⟨⟨Z516,Z4080,Z516,Z516⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2801⟩,⟨⟨(R u71 Z730 71),(R (R Z4144 u48 48) u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,Z2223,(R u57 Z2921 57)⟩,⟨(R Z948 u67 67),Z1617,Z2425,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4032,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,Z1826,Z2686⟩,⟨⟨Z562,Z4096,Z562,Z562⟩,Z1389,(R (R Z2035 u8 8) u48 48),Z2821⟩,⟨⟨(R u65 Z821 65),Z4160,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2259,(R u57 Z3000 57)⟩,⟨Z981,Z1637,(R Z2563 u178 178),(R u125 Z3251 125)⟩⟩,⟨⟨⟨Z437,Z4048,Z437,Z437⟩,(R u57 Z1229 57),Z1848,Z2729⟩,⟨⟨Z610,Z4112,Z610,Z610⟩,Z1411,Z2130,Z2855⟩,⟨Z876,Z1543,(R u125 Z2318 125),(R (R Z3078 u64 64) u188 188)⟩,⟨Z1002,Z1710,Z2607,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4064,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1918 6),Z2780⟩,⟨⟨(R u70 Z674 70),Z4128,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1427,Z2181,Z2898⟩,⟨Z905,Z1573,(R Z2376 u112 112),(R u125 (R u121 Z3143 121) 125)⟩,⟨(R u70 Z1093 70),Z1746,Z2648,Z3427⟩⟩⟩,⟨⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u71 Z1153 71),(R Z1796 u67 67),Z2674⟩,⟨⟨(R Z524 u67 67),Z4084,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1377,(R u71 Z1988 71),Z2805⟩,⟨⟨Z745,Z4148,Z745,Z745⟩,Z1500,Z2231,(R u57 Z2928 57)⟩,⟨Z952,Z1621,(R Z2431 u112 112),Z3200⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4036,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,Z1830,Z2690⟩,⟨⟨Z566,Z4100,Z566,Z566⟩,Z1393,Z2049,Z2837⟩,⟨⟨Z845,Z4164,Z845,Z845⟩,Z1526,Z2269,(R u57 Z3010 57)⟩,⟨Z986,(R u65 Z1670 65),Z2579,Z3291⟩⟩,⟨⟨⟨Z451,Z4052,Z451,Z451⟩,Z1269,Z1879,Z2754⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1415,(R Z2142 u170 170),Z2866⟩,⟨Z884,Z1550,Z2334,Z3098⟩,⟨Z1035,Z1724,(R Z2619 u179 179),Z3320⟩⟩,⟨⟨⟨Z481,Z4068,Z481,Z481⟩,(R Z1343 u155 155),(R u70 Z1935 70),Z2785⟩,⟨⟨Z682,(R (R Z4132 u48 48) u112 112),Z682,Z682⟩,(R (R Z1454 u61 61) u157 157),(R Z2194 u171 171),Z2903⟩,⟨Z925,Z1582,(R Z2381 u112 112),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u70 Z1100 70),Z1752,Z2652,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4024 u48 48) u112 112),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1163,Z1800,Z2678⟩,⟨⟨(R Z551 u140 140),Z4088,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1381,(R u71 Z1997 71),Z2809⟩,⟨⟨Z771,Z4152,Z771,Z771⟩,Z1510,Z2238,(R u57 Z2949 57)⟩,⟨(R Z973 u148 148),Z1626,(R u57 Z2493 57),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4040 u48 48) u112 112),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1212 u72 72),Z1836,Z2694⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,Z1403,(R (R Z2063 u72 72) u112 112),Z2841⟩,⟨Z858,Z1531,(R Z2274 u112 112),(R u57 Z3014 57)⟩,⟨Z990,Z1693,(R (R Z2588 u113 113) u122 122),Z3299⟩⟩,⟨⟨⟨Z459,Z4056,Z459,Z459⟩,(R Z1293 u154 154),Z1889,Z2760⟩,⟨⟨(R u6 Z642 6),Z4120,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1419,Z2161,Z2887⟩,⟨(R Z894 u66 66),Z1563,Z2346,(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z1054 u69 69),Z1731,Z2630,Z3373⟩⟩,⟨⟨⟨Z501,Z4072,Z501,Z501⟩,(R Z1347 u155 155),(R u70 Z1944 70),Z2790⟩,⟨⟨(R u71 Z714 71),Z4136,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2203,Z2909⟩,⟨Z931,Z1586,Z2395,(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨(R u7 Z1116 7),Z1773,Z2656,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,Z1808,Z2682⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,Z1385,(R u71 Z2003 71),Z2814⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4156,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1516,Z2252,(R u57 Z2953 57)⟩,⟨(R Z977 u148 148),Z1633,(R u57 Z2503 57),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨⟨Z425,Z4044,Z425,Z425⟩,(R u57 Z1220 57),Z1840,Z2698⟩,⟨⟨Z578,Z4108,Z578,Z578⟩,Z1407,(R u57 Z2078 57),Z2849⟩,⟨(R Z870 u2 2),Z1535,(R u125 Z2305 125),(R (R Z3074 u64 64) u188 188)⟩,⟨Z998,Z1701,(R Z2593 u122 122),Z3308⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4060,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1309,(R Z1901 u69 69),Z2767⟩,⟨⟨(R u70 Z667 70),(R (R Z4124 u48 48) u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1423,(R (R Z2168 u105 105) u122 122),Z2893⟩,⟨Z898,Z1569,Z2361,(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u6 Z1069 6),(R Z1742 u66 66),(R (R Z2644 u113 113) u123 123),Z3384⟩⟩,⟨⟨⟨Z507,Z4076,Z507,Z507⟩,Z1365,(R u70 Z1950 70),Z2794⟩,⟨⟨(R u71 Z723 71),(R (R Z4140 u48 48) u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R (R Z2219 u105 105) u123 123),(R u57 Z2916 57)⟩,⟨Z939,(R (R Z1612 u64 64) u160 160),Z2401,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u7 Z1130 7),Z1778,Z2660,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),Z1789,Z2665⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),Z2802⟩,⟨⟨(R u71 Z732 71),(R (R Z4145 u48 48) u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,Z2225,(R u57 Z2922 57)⟩,⟨(R Z949 u67 67),Z1618,Z2427,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4033,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,Z1827,Z2687⟩,⟨⟨Z563,Z4097,Z563,Z563⟩,Z1390,Z2038,Z2823⟩,⟨⟨(R u65 Z824 65),Z4161,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2263,(R u57 Z3001 57)⟩,⟨Z982,Z1638,(R Z2564 u178 178),(R u125 Z3252 125)⟩⟩,⟨⟨⟨Z440,Z4049,Z440,Z440⟩,(R u57 Z1231 57),Z1849,(R u125 Z2735 125)⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,Z1412,(R Z2138 u170 170),Z2856⟩,⟨Z878,Z1544,(R u125 Z2322 125),Z3095⟩,⟨Z1003,Z1720,(R Z2615 u179 179),(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z474,Z4065,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1920 6),Z2782⟩,⟨⟨(R u70 Z676 70),Z4129,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2188,Z2899⟩,⟨Z907,Z1578,(R Z2377 u112 112),(R u125 (R u121 Z3144 121) 125)⟩,⟨(R u70 Z1095 70),Z1748,Z2649,Z3488⟩⟩⟩,⟨⟨⟨⟨Z161,Z4021,Z161,Z161⟩,(R u71 Z1155 71),(R Z1797 u67 67),Z2675⟩,⟨⟨(R Z525 u67 67),Z4085,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1378,(R u71 Z1991 71),Z2806⟩,⟨⟨Z751,Z4149,Z751,Z751⟩,Z1502,Z2232,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨Z953,Z1622,(R Z2432 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4037,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,Z1833,Z2691⟩,⟨⟨Z567,Z4101,Z567,Z567⟩,Z1394,(R (R Z2059 u72 72) u112 112),Z2838⟩,⟨⟨Z849,Z4165,Z849,Z849⟩,Z1528,(R Z2270 u112 112),(R u57 Z3011 57)⟩,⟨Z987,(R u65 Z1673 65),Z2580,Z3294⟩⟩,⟨⟨⟨Z453,Z4053,Z453,Z453⟩,(R Z1290 u154 154),Z1880,Z2755⟩,⟨⟨(R Z627 u69 69),Z4117,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2154,(R (R Z2880 u64 64) u184 184)⟩,⟨Z886,Z1553,Z2335,(R (R Z3099 u122 122) u123 123)⟩,⟨Z1037,Z1725,(R Z2620 u179 179),Z3321⟩⟩,⟨⟨⟨Z484,(R (R Z4069 u48 48) u112 112),Z484,Z484⟩,(R Z1344 u155 155),(R u70 Z1938 70),Z2786⟩,⟨⟨(R u7 Z701 7),Z4133,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u125 Z1458 125),(R Z2195 u171 171),Z2906⟩,⟨Z926,Z1583,Z2382,(R u125 Z3155 125)⟩,⟨(R u70 Z1102 70),Z1754,Z2653,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4025,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1168,Z1801,Z2679⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1382,(R u71 Z1999 71),Z2810⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1512,Z2239,(R u57 Z2950 57)⟩,⟨(R Z974 u148 148),Z1627,(R u57 Z2496 57),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z421,Z4041,Z421,Z421⟩,(R Z1213 u72 72),Z1837,Z2695⟩,⟨⟨Z575,(R (R Z4105 u48 48) u112 112),Z575,Z575⟩,Z1404,(R u57 Z2067 57),Z2843⟩,⟨Z860,Z1532,(R Z2275 u112 112),(R u57 Z3015 57)⟩,⟨Z992,Z1695,(R (R Z2589 u113 113) u122 122),Z3301⟩⟩,⟨⟨⟨Z460,Z4057,Z460,Z460⟩,(R Z1294 u154 154),Z1890,Z2761⟩,⟨⟨(R u6 Z650 6),Z4121,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R (R Z2164 u105 105) u122 122),Z2888⟩,⟨(R Z895 u66 66),Z1565,Z2348,(R Z3103 u123 123)⟩,⟨(R Z1055 u69 69),Z1733,Z2639,Z3375⟩⟩,⟨⟨⟨Z503,Z4073,Z503,Z503⟩,Z1353,(R u70 Z1946 70),Z2791⟩,⟨⟨(R u71 Z717 71),Z4137,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2205,Z2910⟩,⟨Z933,Z1587,Z2396,(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨(R u7 Z1118 7),Z1774,Z2657,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4029,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1184 u8 8),(R Z1823 u164 164),Z2683⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,Z1386,(R u71 Z2004 71),Z2815⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4157,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1517,Z2253,(R u57 Z2954 57)⟩,⟨Z978,Z1634,Z2541,(R u125 Z3239 125)⟩⟩,⟨⟨⟨Z431,Z4045,Z431,Z431⟩,(R u57 Z1223 57),Z1841,Z2699⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,Z1408,(R u57 Z2080 57),Z2850⟩,⟨Z872,Z1538,(R u125 Z2310 125),(R (R Z3075 u64 64) u188 188)⟩,⟨Z999,Z1704,Z2594,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4061,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1312,(R Z1902 u69 69),Z2768⟩,⟨⟨(R u70 Z668 70),Z4125,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1424,(R Z2169 u122 122),Z2894⟩,⟨Z900,Z1570,Z2362,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u70 Z1086 70),(R Z1743 u66 66),(R Z2645 u123 123),Z3385⟩⟩,⟨⟨⟨Z510,Z4077,Z510,Z510⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1951 70),Z2796⟩,⟨⟨(R u71 Z726 71),(R (R Z4141 u48 48) u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R (R Z2220 u105 105) u123 123),(R u57 Z2917 57)⟩,⟨Z942,Z1614,(R Z2404 u48 48),(R u125 Z3186 125)⟩,⟨(R u71 Z1139 71),Z1780,Z2661,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438390 ok2438390)
