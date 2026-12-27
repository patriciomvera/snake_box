import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326245) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 48933166964805) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 3391845) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025196665124454420) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 1474612) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 14564368585) (lf 111225898279995991999184944)) (node (node (lf 1324114368627269666) (lf 125358956118106) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 96718788228421268288176160) (lf 123710025195727) (lf 14020102023849557327932))) (node (node (node (lf 148439304618014) (lf 3359031) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 50029725442067) (lf 3375473) (lf 50029725442067) (lf 50029725442067)) (lf 105015777091751) (lf 132505178595533) (lf 132507057873069)) (node (node (lf 106113677910173) (lf 126456051843126) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 104576584825608357357961242) (lf 1085497268139327664)) (node (node (lf 15637815463) (lf 139653412798566) (lf 15637815463) (lf 15637815463)) (lf 5033746499) (lf 106390194929471084095537184) (lf 8658083937))) (node (node (node (lf 14161191059) (lf 3506497) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 2214830107) (lf 3391869) (lf 2214830107) (lf 2214830107)) (lf 12953526455) (lf 14698586323) (lf 62129856897071)) (node (node (lf 3422871587) (lf 116561118134336) (lf 3422871587) (lf 3422871587)) (lf 69823350956079) (lf 990912328639266970) (lf 1859795)) (node (lf 10994736874783114616866) (lf 55530505183301) (lf 1859683) (lf 3350935))) (node (node (node (lf 99516071190675) (lf 3473749) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 14832738501) (lf 109412288176133265261609034)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550665770) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 1736788) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 123709890977949) (lf 1769656)) (node (lf 3288703013) (lf 1026937276696404162) (lf 15504007331) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 119310502125765) (lf 1044961022799544484)) (node (node (lf 100066162573463) (lf 3359079) (lf 100066162573463) (lf 100066162573463)) (lf 99517816152213) (lf 16040714439) (lf 7315742821)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 15101272217) (lf 132507192107217)) (node (node (lf 12282355879) (lf 139652607492186) (lf 12282355879) (lf 12282355879)) (lf 106115691389089) (lf 140202833862815) (lf 2089087))) (node (node (node (lf 13825851550) (lf 3359035) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 12175256455500821782594) (lf 1071983720075411622)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530070) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 122610379350219) (lf 958515)) (node (lf 12416589961) (lf 14161584323) (lf 123710025179345) (lf 70927023611969))) (node (node (node (lf 12013756563) (lf 3342661) (lf 12013756563) (lf 12013756563)) (lf 16174817457) (lf 5436448837) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 12416639129) (lf 14698569875) (lf 61030076833871)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 6510321755) (lf 958565)) (node (lf 102815948431523) (lf 11953940561512800755778) (lf 6778806307) (lf 3547567))) (node (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 5436465223) (lf 131407546245323)) (node (node (lf 14832607389) (lf 119856968712216) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 990910679573217476) (lf 140203773485263)) (node (node (lf 15369281699) (lf 126458065109076) (lf 15369281699) (lf 15369281699)) (lf 140200551833775) (lf 123709890928797) (lf 1007723)) (node (lf 7315234853) (lf 56630151028807) (lf 1876069) (lf 3211543)))) (node (node (node (node (lf 13490135177) (lf 3211569) (lf 13490135177) (lf 13490135177)) (lf 7449468967) (lf 119311039013061) (lf 61029942616163)) (node (node (lf 119307817394327) (lf 3359083) (lf 119307817394327) (lf 119307817394327)) (lf 828761849185206420) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 102266795671606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 52233044189267) (lf 132507057856721)) (node (node (lf 127005338427555) (lf 131956428636256) (lf 127005338427555) (lf 127005338427555)) (lf 869299194305118384) (lf 1008928926708908190) (lf 115457138711701987074490430))) (node (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 1080987069898653896) (lf 1067481769849749676)) (node (node (lf 1008894837821505688) (lf 119859250413626) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 864795044787617948) (lf 121510733373595) (lf 974899)) (node (lf 1044936279761125512) (lf 15235375299) (lf 123709890961569) (lf 70926084087873))) (node (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 7315628109) (lf 15638241481)) (node (node (lf 6241361941) (lf 3408255) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 51132995624981) (lf 132507192090855)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 53332555767837) (lf 7852564533)) (node (lf 129204361715875) (lf 125907840311491) (lf 7181459523) (lf 3244301))) (node (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 6375989323) (lf 131407411962059)) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 15369347237) (lf 1785946) (lf 15369347237) (lf 15369347237)) (lf 9371810785588751548574) (lf 1008927826794610844) (lf 8523833435)) (node (lf 12684992683) (lf 127007486189767) (lf 107598678076773038304280612) (lf 3244315)))) (node (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 128106595131529) (lf 108202919607636519910162470)) (node (node (lf 6789122479188201341064) (lf 3195245) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 65425170178103) (lf 62128917192781) (lf 7315693613)) (node (node (lf 53330676293663) (lf 1490998) (lf 53330676293663) (lf 53330676293663)) (lf 4094074925) (lf 52232909905995) (lf 1085498367919587504)) (node (node (lf 11879637157) (lf 131956697071716) (lf 11879637157) (lf 11879637157)) (lf 869298094524989600) (lf 53332690051153) (lf 17114710206))) (node (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 5704933395) (lf 69826572574827)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 120410684874907) (lf 811091)) (node (lf 58827831877675) (lf 55530236715075) (lf 1013431976714764448) (lf 3219847))) (node (node (node (lf 46732801155093) (lf 3342675) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 15906480331) (lf 1925227)) (node (node (lf 10537361557) (lf 3539327) (lf 10537361557) (lf 10537361557)) (lf 1515673) (lf 102762974726248130400632852) (lf 140203907735783)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (lf 140200686117047) (lf 6241820701) (lf 7986798647)) (node (lf 1053937981860438178) (lf 125908377215173) (lf 15369789635) (lf 3162383))) (node (node (node (lf 954862087519273109) (lf 3490145) (lf 954862087519273109) (lf 954862087519273109)) (lf 93089501971846011145191444) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 48933972287513) (lf 9372026984762097385646)) (node (node (lf 1368103) (lf 1917034) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 53332690034719) (lf 8255135803)) (node (lf 15906250925) (lf 126457663258823) (lf 107598678076773038304034852) (lf 3424547))))) (node (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (lf 1433647) (lf 57729796874309) (lf 128108474179749)) (node (node (lf 100615985488019) (lf 3424613) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593222676) (lf 14966972619) (lf 1941613)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 119311307448473) (lf 111225898279995991998988336)) (node (node (lf 11745419427) (lf 126458467762266) (lf 11745419427) (lf 11745419427)) (lf 96718788228420168508112928) (lf 140202833862875) (lf 14020102023849020457020))) (node (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 58829979623499) (lf 1071984270166999206)) (node (node (lf 50031738724379) (lf 3408241) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 123705863954589) (lf 128655075131446) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 104576584816600607743361050) (lf 974965)) (node (node (lf 12416589989) (lf 131957099724906) (lf 12416589989) (lf 12416589989)) (lf 5570617411) (lf 106390194929471083827036192) (lf 8658083905))) (node (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 1053955576194228418) (lf 1908967)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 14295916739) (lf 69826572574799)) (node (node (lf 3422904355) (lf 1572928) (lf 3422904355) (lf 3422904355)) (lf 69823350956063) (lf 999919527894007962) (lf 1859763)) (node (lf 10994736881380318609451) (lf 55531042054213) (lf 6913040483) (lf 3449251))) (node (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 14832378013) (lf 109961363914776) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550665754) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 1315079681447600162) (lf 119860995244116) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 140200551866551) (lf 121510733455565) (lf 15571026104)) (node (lf 4094042157) (lf 1026937276964839618) (lf 15772442819) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 110514274869385) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 16040845519) (lf 59930565189709)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 14564270233) (lf 132507192107185)) (node (node (lf 15503581351) (lf 125359358771296) (lf 15503581351) (lf 15503581351)) (lf 106115557171361) (lf 140202699612367) (lf 115457138711704186634747998))) (node (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 1008921229322191048) (lf 1080994218402152652)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 122610379350171) (lf 1007735)) (node (lf 828759099600830600) (lf 15235326147) (lf 123710025179297) (lf 8657969249))) (node (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (lf 1080969475564880044) (lf 6241787981) (lf 16175145189)) (node (node (lf 4093911069) (lf 3539325) (lf 4093911069) (lf 4093911069)) (lf 12953526453) (lf 981901281160872082) (lf 69826438291535)) (node (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (lf 96114251527134608588390430) (lf 53332555816989) (lf 958549)) (node (lf 129204227498147) (lf 117111478853827) (lf 7181492323) (lf 3383707))) (node (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 6376005711) (lf 131407546245291)) (node (node (lf 8117414157133615939732) (lf 123155503644696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 128657088397396) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833759) (lf 1008927827197329612) (lf 1007707)) (node (lf 7315365933) (lf 1468216364308684866) (lf 59930162520133) (lf 3227927)))) (node (node (node (node (lf 13423018121) (lf 3309873) (lf 13423018121) (lf 13423018121)) (lf 7449600047) (lf 128107132035269) (lf 61029808365607)) (node (node (lf 119309428007063) (lf 3391851) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 62128917192783) (lf 7584194637)) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (lf 4362575925) (lf 52233044189259) (lf 132507057856689)) (node (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 869299194305118368) (lf 1144037465621479582) (lf 115457101795695841518534718))) (node (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (lf 1369129474381430828) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 1728595) (lf 1080994217999302828)) (node (node (lf 1008911880453079196) (lf 123157785346106) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 864795044384964764) (lf 122610245066955) (lf 1007715)) (node (lf 1044936280432230536) (lf 8338874188302428700867) (lf 123709622460577) (lf 3162371))) (node (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 14027432139) (lf 16175145161)) (node (node (lf 6241624093) (lf 3441023) (lf 6241624093) (lf 6241624093)) (lf 12953526425) (lf 46734814781461) (lf 140203907735787)) (node (node (lf 12013854883) (lf 116561655005256) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 6510321741) (lf 7852433461)) (node (lf 129205167055019) (lf 125908377182403) (lf 7181459491) (lf 3260685))) (node (node (node (lf 810733705035423890) (lf 3408225) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 7449731147) (lf 131407411962027)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1777753) (lf 9372026984762366017710)) (node (node (lf 15369412773) (lf 1835104) (lf 15369412773) (lf 15369412773)) (lf 9371810785588751483038) (lf 1826911) (lf 8523833403)) (node (lf 15906218155) (lf 127007486173379) (lf 107598382910851810972958756) (lf 3277083)))) (node (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 7969930299079227113608) (lf 108203214755541699262988326)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730989123407855654) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 119858981978166) (lf 53330676293661) (lf 53330676293661)) (lf 4094074909) (lf 52232909905947) (lf 8892402629997261095088)) (node (node (lf 12416508069) (lf 139653278580836) (lf 12416508069) (lf 12416508069)) (lf 4765294659) (lf 53332689952801) (lf 17114579134))) (node (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 129206509461699) (lf 15638257893)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639157) (lf 6107586627) (lf 62129856929839)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 999920078253867210) (lf 811059)) (node (lf 58827831894059) (lf 55530505150531) (lf 1013431976714698912) (lf 3227907))) (node (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 14027432133) (lf 61030211084331)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 102762974726246480931749908) (lf 132507192058063)) (node (node (lf 8338730055520019054755) (lf 128656283091016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 15638143161)) (node (lf 3288703019) (lf 125908377247941) (lf 15369789603) (lf 3211535))) (node (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337380) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 105565196386356) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 53332287234073) (lf 9372022478413690945710)) (node (node (lf 56628003266595) (lf 1966192) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260897) (lf 69825498701903) (lf 7315628093)) (node (lf 12684992677) (lf 126457663250626) (lf 128108474425541) (lf 3178789))))) (node (node (node (node (node (lf 141841429446674) (lf 3309863) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 99135754527527676485861384) (lf 1062977070778040516)) (node (node (lf 86871620378770) (lf 3457381) (lf 86871620378770) (lf 86871620378770)) (lf 101716973740197) (lf 16040714443) (lf 62129722712165)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 4362575931) (lf 14564368537) (lf 111225898279994892218925104)) (node (node (lf 12282290339) (lf 128657491050586) (lf 12282290339) (lf 12282290339)) (lf 106115691421881) (lf 123710025195679) (lf 14020074998952721350716))) (node (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 58829979639883) (lf 1044962122311188646)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 132506252353743) (lf 130307900350637)) (node (node (lf 123705863954585) (lf 131953610063926) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 104576584825607806998102042) (lf 958563)) (node (node (lf 12416491657) (lf 139653681234026) (lf 12416491657) (lf 12416491657)) (lf 13356277955) (lf 106390194929469984315408416) (lf 70927023743073))) (node (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (lf 16174686381) (lf 5167996997) (lf 15638257865)) (node (node (lf 4093878299) (lf 3441021) (lf 4093878299) (lf 4093878299)) (lf 12953526455) (lf 14295916691) (lf 69826572574767)) (node (node (lf 6644129827) (lf 119859653066816) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 1810525) (lf 1728691)) (node (lf 102816082665643) (lf 55531042086981) (lf 7181475939) (lf 3482023))) (node (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 15906611405) (lf 109411845445267746617638954)) (node (node (lf 12684861589) (lf 116558433779736) (lf 12684861589) (lf 12684861589)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 131407411994831)) (node (node (lf 1315106069726666786) (lf 123159530176596) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 140200551866543) (lf 121510733455517) (lf 15571026104)) (node (lf 7315267629) (lf 1026937276964864197) (lf 15772442787) (lf 3227925)))) (node (node (node (node (lf 13020446866) (lf 3309867) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 119311039013063) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 7584194661)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 1008925627771322520) (lf 132507192074449)) (node (node (lf 15503646887) (lf 126458870415456) (lf 15503646887) (lf 15503646887)) (lf 106115288670369) (lf 140202699612319) (lf 115457138711704186634747966))) (node (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 1080978823360118984) (lf 1080994218402152620)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787683500) (lf 121510733439179) (lf 974947)) (node (lf 1044936280432230564) (lf 13624729795) (lf 123710025113761) (lf 8657969217))) (node (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 6241755205) (lf 15638241481)) (node (node (lf 6241394717) (lf 3359103) (lf 6241394717) (lf 6241394717)) (lf 12953526453) (lf 1744981) (lf 69826438291503)) (node (node (lf 12013838499) (lf 128655746220096) (lf 12013838499) (lf 12013838499)) (lf 106115691405495) (lf 6241869909) (lf 958517)) (node (lf 129205167038635) (lf 125907571876035) (lf 6913024067) (lf 3178765))) (node (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 7449747535) (lf 130307900334251)) (node (node (lf 1302559) (lf 125354526933016) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 131955623329876) (lf 125906229436579) (lf 125906229436579)) (lf 7084410014100092207262) (lf 1008927827197329564) (lf 1007675)) (node (lf 11879686315) (lf 113812943986883) (lf 59930162520101) (lf 3162395)))) (node (node (node (node (lf 147339658756124) (lf 3375413) (lf 147339658756124) (lf 147339658756124)) (lf 91277957943850287122169894) (lf 128107668906181) (lf 108203214782563847118798918)) (node (node (lf 119309428007061) (lf 3441003) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 53331750395977) (lf 7584194605)) (node (node (lf 35736342749209) (lf 109963377180726) (lf 35736342749209) (lf 35736342749209)) (lf 4362575917) (lf 52233044189211) (lf 132507057660081)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 869299194305052832) (lf 1144037465621381278) (lf 140203773386943))) (node (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (lf 1369155862660497452) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 6107603027) (lf 1957999)) (node (node (lf 1008911880453079192) (lf 125356808634426) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1564735) (lf 122610245066907) (lf 1007699)) (node (lf 1044936280432214152) (lf 1613893) (lf 1013431976714764496) (lf 3187075))) (node (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 13758980293) (lf 1974505)) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581241) (lf 102762974726248130400632900) (lf 132507192090831)) (node (node (lf 15235080355) (lf 1638472) (lf 15235080355) (lf 15235080355)) (lf 106115691372719) (lf 6510321693) (lf 8523800679)) (node (lf 129205167022243) (lf 117111747322053) (lf 15504023779) (lf 3293453))) (node (node (node (lf 954848893111279762) (lf 3440993) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 6375989319) (lf 131407411765419)) (node (node (lf 2080595991) (lf 139648178307096) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 53332287332425) (lf 8855513644349823500462)) (node (node (lf 125906229502117) (lf 1867876) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 53332690034767) (lf 8255266907)) (node (lf 11879686309) (lf 113263121064130) (lf 107598678058756990325784612) (lf 3490077)))) (node (node (node (node (lf 13691617436) (lf 3506485) (lf 13691617436) (lf 13691617436)) (lf 16040468655) (lf 8560262142083443769480) (lf 131407277777123)) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730989123407855638) (lf 12396644407632502292552) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 52232909840411) (lf 1085498367919390896)) (node (node (lf 15637733541) (lf 128658296356966) (lf 15637733541) (lf 15637733541)) (lf 5033730115) (lf 53332287299617) (lf 140203706269886))) (node (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 129207314800843) (lf 16175145191)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 6107586579) (lf 69826572574823)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 999920078253867162) (lf 679987)) (node (lf 58827831861283) (lf 55531042021443) (lf 1013431976446263456) (lf 3293443))) (node (node (node (lf 10182836931263069331474) (lf 3391829) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959840787) (lf 14832771277) (lf 59930565173323)) (node (node (lf 14832345243) (lf 100065759117336) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 102762974726248130400518164) (lf 132507192058031)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 123709890978005) (lf 1900760)) (node (lf 3020251173) (lf 954875284611965122) (lf 15772475619) (lf 3244303))) (node (node (node (lf 1252017190694215698) (lf 3539297) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 93091568025198314593337364) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 15101272277) (lf 1974385)) (node (node (lf 56628540137507) (lf 2080894) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288241712) (lf 69825498701855) (lf 14020102023849557459036)) (node (lf 15906218149) (lf 1646665) (lf 130307497681093) (lf 3227941))))) (node (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 114912455614661) (lf 1062977070778040484)) (node (node (lf 100065759912082) (lf 3539301) (lf 100065759912082) (lf 100065759912082)) (lf 101716973740181) (lf 14966972615) (lf 7584194667)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 15101272265) (lf 132507192107241)) (node (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (lf 106115691421857) (lf 140202833862863) (lf 14020102020550485573692))) (node (node (node (lf 1695919) (lf 3522871) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530086) (lf 132506252353741) (lf 132507057823949)) (node (node (lf 123708011454623) (lf 139650191573046) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 122610379350227) (lf 958547)) (node (node (lf 15637880997) (lf 139654083887216) (lf 15637880997) (lf 15637880997)) (lf 13624713411) (lf 123710025212121) (lf 70927023743041))) (node (node (node (lf 14161207443) (lf 3178821) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 7315497035) (lf 16175145189)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 1515703) (lf 14698569923) (lf 69826438324327)) (node (node (lf 87650737709102135901454371) (lf 123158187999296) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 53332555817045) (lf 15168323762)) (node (lf 129204361732267) (lf 11953868503918762827842) (lf 6778806339) (lf 3514795))) (node (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 8707854109071898132676) (lf 109412288176133265261412394)) (node (node (lf 14832345237) (lf 1245208) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 12148056227) (lf 125358553464916) (lf 12148056227) (lf 12148056227)) (lf 140200551866527) (lf 123709890928845) (lf 1040507)) (node (lf 4094009381) (lf 56629748359235) (lf 8634112179769926238370) (lf 3277077)))) (node (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 119310502125705) (lf 1892455)) (node (node (lf 101715094462613) (lf 3457383) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 1712209) (lf 62129722662989)) (node (node (lf 14966841503) (lf 139650057355316) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 1794139) (lf 132507191877809)) (node (node (lf 100617059360931) (lf 128657893703776) (lf 100617059360931) (lf 100617059360931)) (lf 7121298999747529801888) (lf 1144037465621479630) (lf 115457138711704186634616894))) (node (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 120410416455883) (lf 57731273498697)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 1080987069898670280) (lf 1080994218401956012)) (node (node (lf 864779649745649816) (lf 1523770) (lf 864779649745649816) (lf 864779649745649816)) (lf 864795044787683484) (lf 121510733439131) (lf 974931)) (node (lf 1044931881714614408) (lf 14161633475) (lf 123709890961617) (lf 8657838145))) (node (node (node (lf 1220629) (lf 3424585) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 7315497029) (lf 1908965)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 1515701) (lf 48933972369477) (lf 110620845065368920025317422)) (node (node (lf 15235063971) (lf 131954281152576) (lf 15235063971) (lf 15235063971)) (lf 106115691405487) (lf 6510321749) (lf 7852564565)) (node (lf 102816082649251) (lf 117111747289283) (lf 6913024035) (lf 3195149))) (node (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 5302214727) (lf 130307900137643)) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 12148121765) (lf 139652204838996) (lf 12148121765) (lf 12148121765)) (lf 9371810785588751548590) (lf 1008927827197264028) (lf 8523833451)) (node (lf 11611234469) (lf 127007083520195) (lf 107598678076773038304280644) (lf 3195163)))) (node (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 119310502109321) (lf 108203214782563847118798886)) (node (node (lf 101715631349897) (lf 3457387) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 62127843418185) (lf 7315693645)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (lf 4362575901) (lf 51133398278171) (lf 1085498367919587536)) (node (node (lf 1035927981531652258) (lf 128658162139236) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 869299194036617376) (lf 1843297) (lf 17114710238))) (node (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (lf 11879702701) (lf 129207314784459) (lf 15638257893)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 5704933443) (lf 62129856929895)) (node (node (lf 1008911880453062808) (lf 126456320278586) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356244535) (lf 122610245001371) (lf 1007667)) (node (lf 1400875) (lf 46734143692867) (lf 8302034753247350751392) (lf 3195139))) (node (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14832738507) (lf 1908937)) (node (node (lf 10805813403) (lf 3506559) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 102762089264516544363790356) (lf 132507192090799)) (node (node (lf 12013887651) (lf 125357748158536) (lf 12013887651) (lf 12013887651)) (lf 106115691372703) (lf 6241820749) (lf 8523800631)) (node (lf 837765199746654370) (lf 125907840344261) (lf 15772459235) (lf 3326221))) (node (node (node (lf 954862087250813074) (lf 3473761) (lf 954862087250813074) (lf 954862087250813074)) (lf 33538661834773) (lf 7449862223) (lf 129207851638955)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 53332287332377) (lf 9372026984762365821102)) (node (node (lf 1026919682631049378) (lf 1884262) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9371806279240076607646) (lf 69825498701915) (lf 8255266875)) (node (lf 12685025453) (lf 126457260597442) (lf 107598678076771388835266596) (lf 3293473)))) (node (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (lf 11745452199) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 93696104730988573316399126) (lf 123709085573325) (lf 132507057873101)) (node (node (lf 10625756950164884652056) (lf 125356540198966) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187765) (lf 104576584825608357357961290) (lf 1085498367650955440)) (node (node (lf 12416589991) (lf 131956831289446) (lf 12416589991) (lf 12416589991)) (lf 5570601027) (lf 106390194929471084095537232) (lf 8658083953))) (node (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (lf 16174686383) (lf 129207314768067) (lf 16175145191)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 12470404363979179180050) (lf 62129856897103)) (node (node (lf 3422855203) (lf 109964048269376) (lf 3422855203) (lf 3422855203)) (lf 69823350956087) (lf 999920078253801626) (lf 111830139851395718072385586)) (node (lf 10994520702001000833058) (lf 46734412161093) (lf 1013430876934635680) (lf 3326211))) (node (node (node (lf 10182981046451145187346) (lf 3424597) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12282405043) (lf 15906513101) (lf 59930565173291)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 119311307530437) (lf 140203907735759)) (node (node (lf 55528894275619) (lf 139651399532616) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 123709890977997) (lf 1900728)) (node (lf 7315234859) (lf 1026932878649893058) (lf 15504007363) (lf 3293455))) (node (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 93091568007182266614972436) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 123709622493337) (lf 111225898279995991999184976)) (node (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288241696) (lf 69825364451359) (lf 14020102023849557459004)) (node (lf 15906349229) (lf 44535120453701) (lf 125909316706469) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c04082a896db24e4182894c96d7117c2554b698f5e2c9a442c5c311092d9e12b833705352d9632a8ad6915b22b439f4b638dc22d861b2879896bf13d425a8ade96bb191c3064b5b86d61e6a5acc251049e24425abc7530ea2259a5aac53d0a7e0ebc2214b538b8617144ce47d991761f625a8c3a7088529fe30a8a7f0bdd2d3e128827a969b1da4344877c96971d9c3be4b498c5a17ba5a3c74b0d1a0f0c5a2c77d14ca135242fc8b910bd2d0e3718796910722e44414b4193b21d1a59dcb3b11a92cfe33b8542967b093c59382b31679298e3b3868d14c62c2c3be484f9172213a59ec8c5104a0a72413c845104d2cee447861496731dbc3c64b378cee0bfa59ac04901752cce12f87469663170c34689c8965f1b643cb4b2d84e21d1a595c1870c452ca631b8622964f0c4c3a68780964b22a44534b2384ca1d1a590c5d502e618ec3044b1f867a1e32265c0070016132a3eec7dd00412c7631a860490f321ec43c4b1b8ed21a1c3be4b1990760dfa56ac00901722b5258bc9ff0cc52c563a2843f138e0bd42a14b13858a0e5a588c3010f012c3e3b683090f01291e3b68a46961b19e43a182f89617287c45f4b099196207c13d4b07919e2282582c6f90cf12c0e13082f896032a143c04aff950a1e2a57ec5a115f71e0457cc8c110e52bde35b85cb0c292bd6127827a95e72b843a34af18ce60bfa56dc76f15b52bbe35a878a95db13dc575c11d0b412ba602c827e95cf13d424d859e95cb0a6c469882591722092446c8b911192b8e2ee867895c3001c00485e695bf0f0c26a4add858e2ab256dc6b90f152b6626480ba95af0b3c3af4a7b823a29ea56ac4430a85210e3b487848f931f244214ad38d8e1852568c49b0f561c12567c785136326c44414acd857e097c1464acb89361bfa564c7b109361c12563c6c70c2d2b161e085ee95871a243c24ac1866e0a7255fc6890efd2af625b84b913891a2e2e2868b078a17ba55dc63d0ebd1ede45e87b68f9f1f3c0104ab983ce07841c14ab7849e0a7255ac30306fd2ace0bc86168f9b1f3400a4ab180b213624e4c3c30bdd1ed63da89c8955f23243e384d8913f016413e4885878617bc44284d48d9f008436787df10de227a428c8bb10a10cbe1d3845507c50cb6197801706592336260853c8f971d9c3c088bf0f9623344de4a69894e29a2556c18d03652aae36e81910c452aa63cb879b06ba284a553c46107b92a964aa850712e52a8e23083e295431b7438f4a9f92ea18b44bb4a9d8baa182254dc0ff02160e52448c785117e1f2c44888ab0cc2146439f4a9986b21e6a54bc3f10c41281e36e8a06952b1dc45404a938d061812548c1fb00392a3e19f878c951b0b443b04a8b85a21d7a544c5dd0c412a1e3be8a85945e22fa541c6d30f2d2a063ab833f0f1d29fe50f887e88db175c3a3446b88d611b23f0c261063e0a323e0c0210f821f8253ec30905c529ee24d85a294f31d0c33d485d90ba230c4394a778eaa1b2c3c54a75857e1d8a539c0b905fd29c6353801c94df28bc43f4a6d94ce1e02535c3d90c0929a6353872094cf26c440c4a659362217a531c6bd0c37170c30a45f98b86186a2f9c5f30e4a17e2526c34d149929860c6862294bf099c1b182f894bb1bb43cb4871945e21c252dc225005129662a485a094af18f43ae4a55857e1d82529c817107511b6236878a94a30b343b048179186205a440c8c31101293e329875c8fdb22ec3f644dd8cae28ca23bc78f08ee1e3226bc4d70e4e13723f7c8bd0fdd293613382a894970f6c00e4a4984be0afc1544a47860a1e02522c64314870b543af4a418db21e62460c8c3118128fe3c98a3d945e205251dc3531381218e21f8542903f1f2440f47c78f8e218a442c8851152218251cc27f146f218c43d881c946b230c42e4a33859e1d8a518c7c5103528be46788cc945b15243c04a2b89fa1d72141c2c50ebd09e613c8729050520a63e58828945318dc3ae4a278a021d72512c2cd0ebd288e12f82bf05552886128830904f5287e4678888943b1d3c1e185f49437170c2f848398a121d82194c32900391f0e12788cd11a61f2c3e188151072209413e837f011a0a720dfc205037d28661ce844508520f2442888bb108d285e304860708c61aa400e4a158c12181c23183dc942712244fd4a118dde283e2448028941b07543404a0b8b8a1a143314a09830e190c3124a078db600a2502c6d10d01280e2e286890cc128062e2868913f219844ffc8bf13fb233c44849fb845200a24fcc74d06261e8c3bf49f78e8a0bb429e49f5838a0bea4f9c36706ca00a24f8c5db0e8d27be36f879693db23ac02c8904911f22a444749eb82fa05fc4dac9b5000927a602784d893cf04dc08849e5817214f23e2c7c51109278e2c689e18b1600a24efc5dd0e8d27763278604938700140b089c293b715044ecc4c9098e00324ebc26d13ab09bc00649d38cf61a040ff89d188b200724e7c4370039273637587db8dd200a23e7c7db0f7300543dc87ce93971adc30b49c98f6600124e3c5e3087e19fa4e2c005138700543d988bb0f99208646788209383098418f82f8937f1d0c4d649bd8eae0d143c649bb8d1a26e6189877e87db0fb44dbc439076526d601087b7117a1f6a4d9c7db004126c63e188c4935f0eac1d38678935b063431249ab87a613b24d4c0d90039) (ReplayFast.packedGroup 6 0x156c3df886c9913232443c85a0892b154c24a4c878c8e0a0a642c2c50ec1320e28288e68cbf197c0e04c8187b2183263fc3d909d131f61e984e898f7016c1404c798972015426c4c77911e1f4a634c57b18d131d64c686c7131d31ce25b84b90f6d31c61da860898df05440eb4a538606294a636c50b18c131ae4a88337124d307e04f853c84230a741088c1f00f931a6235859e98cf177433d45f3878617ca632c97b0d7225e2631c6bd12953186326875c98bf142c6134c5d8c8e1d7a529c05917a6294c13e4c5b860604641bf4c5984a20c1c02d827c98af175c352860a98ab175431a86068d1f1a3c24c86fe98a7120c5a84c518da21882627c85f09a928e602c8a391561313625b84b90f69312e24d84fb0b3d2ac627b8ab0880310041ff859e892b12542cf4c499346126c4ad4c47867a250a622c7c911b1310e323860698830b5c3b24c3f8c8e1d7261ec345053930ee468878a987312241fa4c378baa18dc3104c3589860f4c1d94c338baa1812618c47b095530be2828c2d85921d82615c0a5138930a6158827c983b141460e4c278c821d72612c3c9000a2122611c25110b13086164875e983f1fac3ee4c1d85ae1d8260dcbe710b2234260cc0051099305e320875e982b1dcc5bc4c1392fa25cc2bb897097d7095c14d4b7996f22faa608c1c70cf9303e23e84870839303619b830506f91ab60ea86ac9817126424987ce981301c4195828e980f040c0984c058446089c0ad4c03832218a2600cbb50cf12ffe01384830d0222640eb49398eda1da449c4bfd890e120c1d94bfb91e623bc5b988e297f304340444ac78b961d545634bf7867a0d144894b798f1e2f9c5bc4be997d22fd64d2868913352fce5f3892515b6248a5f8c6b70cc12fbe08480ba97d326945f4899a97db2d4c34485ee97d724a4540891097d317142f74bd597aa268c344899897cf1d5c1a2878e97cb122c37c80230b292f8e2f2859384c61d1a2c7c593004a163a5f0c76d0ece24f25efc4c30bc61d1a5eec10d01092f6e2ef862097b3098c3a3814f05192f56343868d132d2ee64b88b318a9225ca55fca630ade13a2531c4ed01ce13a24ddc265098a1d1a45ac563116924c63b5876d1261233e0f6867a91870e9c1e788b6917b1db4587877d11771a3448348b9803202ea45bc67911321aca45ac5290aca226400e48b3898210fc21b852907be13a2458c501115f19043b148ad84d209ac00648ab887e0eca454c501113b19343b148998cf207cc34048858f3e298a43dc74f110921be3a58b3090d71eb44dd48678ed22afa41bc21717a9005641b8014800b20dc0024801906e2002010c86f00411ef643787bc8fef21bc3fb47bf913a1efa3ddc8b70f751ff645b87fc8fd722dc3f547e5916e1f92432c8bd1131214e45e8852901322f440448079176201a401c8bb10051f7e45c87de828f22e40a34859918622b2422c8c310cd20ae461882a8faf233c3eb482f919e2192407c845105d035643d80d48ff321ec43542159152085239fc8b50e7d1fd6459873e8fbf22bc39f47d791561cfa3e9c8b10e7d12fe42c84be842b203c10a41478ff2051a06ac7f501a900863ef8020802b1f5c00a47d18fa200523dfc7d3002900163df80048f7b1ef400247bb8f7600125d8c465003928362f28a0c91231da44484a638c5a298a3e1c2b50f8529fe2e18a7e910b18bc442404b8092012a598c63116612b562648ad493771d244dd4a018ed228025cec75717610c6e3a6831a96e71eac5b94b998bae2ee255fc749157d2e2e16c8b9c970318b45c04b6f8c9e290a0c9c2690325027616c809c85870b0c5b74b0f8e9a2c3a555c5e115551a2e3a7868a94431d345104a058bba28124dec773137928262f08a0893f31d9c4fc4a038ed2280a3f0c1ef17310b2e16687e083b70b2c5c541bf83b606fa5a8c45516a12f5e32787628f67170c2e685cf000a05943d988bb0ff52f560f6824a97a7047415c837e97a303a42b88bcf80360cca5e6c43d0a752f2e21e867e9793004c0d981b50292065a5e3c48b08fa1c7a5e2c71908fe1c825e1c3ff0dfd2f0621e85dd0dca19e25dfc9d90a75225e4548896977b05c40da481991722062449c8c311252eee06b839297731a8c33c84550c092ede08482f8976b1a7c350801c8fb31f640104bb383e6076218dc55506361e02108c21304220a6a5d8c3490afa1e3a3eac01510de1f525d7c74505f102d605a800c975b1da45d5c6870efd2ea62a48962974f16cc39048a78e32117c38f4877914e22a443b4ba582060e5a5d1c0e300392e165c286fe97431d9c3bf47b78f6e001253cca7905ed2e7e027827c973b195c5cdc50b0ec92e660a58176813b0044285809c972f1dac2a4877c972b07bc17b4b938eb205f42e78616972311643574b8f8d8e1e2a5c6c1d505ed2e2e0b987e0971303f406b8130824f049c05b8110960f193c3af4889960e22225c3c397072203840984b858efe2bce46088a294e30f5c30246ad85fe0bdc06d89d28d531aa453846ab8d56006c356404b80962bca5c1c76914152e062e187550d7a185a5bfc18d054d2df612b834505c52dee4de878d16f30cf4489437192321d5c4be419383260aba1b7c37100460dba5bbc8c510ea15543c080cb0b412dd60d381a5083d2dce24d86b70c621a1c37f4b7185220a34072807496df)) (q (ReplayFast.packedGroup 6 0x365e35183d10cf212241d94d958caa364e163875e9b231a143304cd5935e33526c7c755167136360ea867e9b070a4414680e51b05362e130828d1b130c94193801c9b0f098c2ed8d8585220a34303860901ca118c6c1c1ff003928ce3218a3293931a144e44d818bb6182a562c46501d2007224ac18b0c4512463a486971589032e24a859f0b42124406587ce9aff0d743cd4d7d8dde0d6c3cc420b8bb2176c00640f18f1a11dc078820b136535ee69882590f7535e600a889b0d3526e626089b9119935de12782b3053535d608d85510b4135ce3a282a70556042c0424d71808201da6b7c0e500e535b63cd8bdd055d35ae148804116e135a63ad81aa9acf08c43e74d6581d2037417d4d6388c60f7a6b0c4550881357e0fb824a9abb036c05d4d5b8d1a286a6acc1ef03ad355e06f83949aab038c0984d53859e0a3a6a8c3130f0d353e1e283bd07fd35363298d409a97141c6134d498a0e34426a3c6550ec935162ee86e71a05350e08280848e131c242dd4d418a0e1d7269fc219072d34f6116837c9a77153c68c873d156133d63218cf49a7314ec245867881e71ba42c5879c81e303c4079878e9a6f230441d4d338eda1dfa107c20f1a6534d60a0813b04f534ce103837c9a63096c25c8858938b00b44e24d2f8e9615343b587809a5b12d42a684d8861f0c3c13d81e183c20df2695c1dd138934a63d7854f161d18fe31f86229a4f074c17f4d2584520dd2691c1d306ca0bfa690c3130f460df255ac2b3066e2ad268fc6b91671347632187629a370ef43dd4d1986261d3402c854f09ee09f440e88190f8e231426c873516d1345e11182fe9a2b193c3ae4d138f5a1a343c34d118ca61d92687c74d14ce1dfa1a4c6b9170503e63ab8349053a03e43c74cd986323362686c4c109dd342e2bb87710f1e148419a809f05f134262ab877c9a0f12d468348318f7e20c418e4d0780b228da62dc31f05ed0cee19d8c5a9a0b160c3cd4d0383a619ea680c33f05352c7e3b98b1e8bd723043be8a3510b217ac26a4cff8ece2c9a67ec10f02120bea67bc5c70b921ed2677c1b1036a08641254ccd85b21d82628c85d0b412f0e31186290c820fd25d8c3530f352e0632b876293871f5c45f49b989061502452cccd06fd04ce0818132911307f45d848858d4a1a8c00e48278e9a26e220fc653083d1cfe413873e87f70e941fd485785f207c417f481182e6181a3e9c5c10e8233bc2f747c19102228a2ccc883103217c439d827a893b1304671855d193e14f44598540892f040c097446b86c60bda1e3c445078d112e3e985ee87ff057c4e142338bba3142104c74906321a643bf41e38b92094c42c40d38f3e1d9c34687490b8618b43aa86bd04661e343c580fb0412078c30a8a7f110a222c446844d110223044528a1b0efe1bfc06981e70f9a11ac3ec41e38f3e1af43aa876704661e34104878b0c5a170c346874903c6229445188831182286c2f7877d0efe113406981e707fd0e6e15f82a683c71d9c3cf86bd0eaa08cc3c5847503c61e3410480fb0c5a170c34687490dfe1f643e08857109a0e6c2f787c5118e1df4225859909390e6e23a839b07d508ce35e862d0b861e7c3b3868d0e92234c46888d5110622344608b25143617bc5c0877d0efe1c040f3813b089a081c06987b90faa20443ff823313f2058a0f1c6bd0eaa18b42e1879f0ece1a343a481e30f16234c46a8883164a2f0c2f741e383c61af43aa862d0b861e7c3b3868d0e92229445188a1110623045178a1b0bde1df43bf878d03ce0f04069820907ff1ee467b41e38d7a1d5431685c30f3e1d9c34687490dfe1c0424b83ff0bde21fc3e28a2f118e1e343be877f041233dc06981e30f71082635e862d0f3e1a341078209170222243804a378ea60c242a6827d146e136267dc5df19f317840064cf788ea03ec4d94cf5831a0b1c0d8405180a2095413e4a4b89d613b40748a4a9397172c4e54cf38da2188a678c4fd190933be1da84e8963b0f6c58e4ced896a1482675c2470e3933a609e81dd0381156e063855a8cb71dcc41688d30cb5339e34686fe8cb70b8432d878c99cb22fc417851e901f203c46547f58f8e1fd244fc2b9113d338e260855d09d533864de891899bf1e2c56d86bd133931862838c6099bb13f43b047d38f8a1f4a63dc5c50fad0c1e128830718f5336e21b84ac8aa70c2c66d87cd0aa61a4c3be4cdb8aaa0c343c0430b8616336634a877e99af0e9c66ac45507bd334e64f84ee991b0cf46464cd195f21692644cc89161d333e1da8a9c999b1f2443e4ccb813e0b92664c02d00f9197e0a2865e998f206413e4cc58a162272661c6070c1619341ee4a6794ce09f2660c54f12c12cee02784b309d91b2e36583e9167629da65fc62b0ec532f65878af90b3d32ee2a48b0e99731f544064a538572294a457c50b115d32de19e878e996b13140064cb38a0231fa651cca30a7532c634e8604994f132413587468a97152c6534caf867a32b61818bd2995709a4654c5e50e8d329e0518520994b10fc0064ca382121502650c4210cf1327e06c803d00e5327606c84ee993720ac41d4c9988a21ee2529c25114a5325e0db867a992b0c2c3bf81df05c130f612b8c3c99270cf46474c9188a612aa647c305191b04741bf4ba98a9e2ea2645c5490aee2c3c542878e90db03d401980a88ab7) (ReplayFast.packedGroup 6 0x39f66b98185001932ee2808a4e938b1ebc65d40d186261d34159824f0f1a234c46888d91032209446087c905360a745938827061e09f469a80d108a2271273dc1690c1139e64bd86bd12ed39de34289789ceb059c1464e738c4630e431241d183a200a2738c6290c4618e41fa4e6f8dde1e62736c6c712ed39ae1918321003936ce3a08a0d0cf607fc22c86b2962f17144338689162d079e0f58db283c3079c0f04e6983920bda733c7490e9a241a732c48b0051398e36a86d7005128b628789311459140e0318502906307ac4184e61896e12e44f54e5f8166007272ec5650ac600726d7c5c51b5d396e0fd817680a30ae40284e598d12365a231c74108c611942774d8582e6361272bc9a7067e253a72ac5b90b7a11742564e5381d20cc2728c1ff03fa0a52727cc931c9b34dc6dc4ddd8a9e2d3220fc74b0f42107a155c2ab0c4a37743114e0f82e60a42579caf30dfd35ee06e8e0e976f043c5db45678ace15a400e47378e6e35ea725c5630a8139263b3876b1311391e3b389a69c8b19fc33c822303ad390e04381108997132c5f14e3f8cf238fc33e4e418da6300433e87991c7f179411081d69c7b097c15f828e98ff039c147488987b231fc302860914c622226a3c2d51a8d38ee24083ad088138e621b801d0ac202b429e4e378c86188a71ac169180938ce136800c9c631bbc3ce4e0f820a383a717c15d040138b606f812e9c571a1c4854e298a9a2d2a401c0b305f91fee40187fa9c4f0dac1b48028862b0c54118837c9c4b0d741ad8028883b042c02643fb8e3e1c642478683083a167a0d4c1a907f5324623c8c909c470d1412b829e80ff01fc0064c73895a16d253fc76716961d5c57f48098ece2d2c5428a808d17034c486459b8b1a00a2186cb1f150a36e2102c3c314fd0776243859481ab1da457f8b4c80a71eac2a78b4d118e225c5c18a03117e20bc59288c51106232434485c50ed2367434585f10dfe1c041de813d03ba124c1028c0b136620244298c730f6e06fc21480a500a6152c186859b01a938862c080289c3f36e470eca85196d1b3e517882f0f1e1e2c28f821308e61b3a70dc50705aa344253fc62f14fd386647c825711ed385e22b844295830acc5604e1593861df2709c0170ae122ee45d890c9c2324ec34689349c1f010c05d4e0d91f623dc46d88f91c170adc19b8c8e9c1318bc316895c9c0f243447f890910de23f2702c5c31691380e484898d12962fb44774ba9975225942a6897e9c030cbc2a1853b18ef0374230857095ef31dc57b4c5189ee04746288ab0831306241534dff81ca0cca6fec3691bf137ee37487969bf31bac3cc4df784521bd26eec10b142537660ae86f29ba3089c0144da19a32239a6cfc6890d1a25e4369897a9af71cc46bd4d978c5e367a2a9c76d0aa5356e3178da09a771eac6cb4a37896a28da645c7a1191510b62f1842c97db1d4c69d4ad38cb22fb2379c62d1ab51bc63aa8ad28adb1bc401386f28ad715ac00c856c9af71cec6bd45eb8e9e17aa6cfc5c31b3d154e3d58552968b1da45a24d9d8e9236726cbc6331ba128de1288a36992b1db464a4a398ea628e2645c76d19152fce3b98bf2885b10b46cb4d0784a2341a2ccc7510b3132363d48c8c99271ebc6494c8f8f5e323a529c75314a5230e1d588c297db1d245f64c1585b630525bdc77316f536463a68ddc8d2b1eb434a4d8f8b8a3642574c75315d132de3b98cb69a031d5c6804d198572346266cc74d19b135463a68d509a271d246894d5b8e92356a58ec6a716390c2e3b6830a83c71d440f14caf8f5232ba558c7531561152e3bc854a97ff122c5ff4ad38b962b4a6c6c76d1bb12d363a48b4c939317144e44d2d8d8e363a67fc74b1a5931e63d18cfe98df1d4c63c4c598ea63162601c5e118052f9e3b98be696fb1dcc5be465f8bca36321e3c39d078d11ae133846a83bf077c32f4c358bb230d22fec21f18dd011e2fe80469ab3052c6ac4a97952e00a26a1c0431a8537d61648cc49be70d145f54df18602013c1474def800e05b45b84ded8e9a37ae1898af585662bd26f4c26d0e8d379e2bb85490b3d0ebe1d784409bcb191c5124de38f422d2a6f0c76d0612343a6efc059056a09f26eec7af1aa1376e189833f0f862a0253bc57b14ed37663a683090efd36862e18da09baf054c0cb45038a0613aa6eac185054d374e1a987989ba31d241e1854f1b3917262e4813b0be113c627884eb09860f7a6e7c00900e53736580878c883f153c5a5441d95f22d2a1fdc41f07f610726e5c5c30c2d34ee15c8d3a9b930b240424dc784be0e6a6e2c7490d12171443385f1060205741464a958f5215dc54a48c387a6230a6e1c007017537063a583170ab21e021dfc74b0aae0efc26a4dbf85921d8a6b3c22f1acd1a5634a82310e0136f631b875e9b77131c3a342c185822dfa4f2c4c913c92a4e3a588d311a2217c46084d50efa0ed45494db98eda0c143bf4db7887e14ea4d6c63b135936d608b85a09b6707941be4db181720bf26d7c6890be136b6189827c9b3b1a346ce85ee968b1a1c3a58b449b57153c58d4da987560f8a4e4c74f0c6627226d3c6311595369605c85409b471d2c5b9854f1146230458d4da18a9e13d46cfc3c30e9221ec2f787351b3b1f14463877c9b370eac1ef40478756358a022c047008a1d1a6ccc06f09d5))) (q (q (ReplayFast.packedGroup 6 0xf72771cee31e121eb44a84f4992f63d1e34389788c93193c3244f1784a20c0c1714cf1921a242447e89051216368c47f4cdf804e0db2324c8b90c920f8c75f80b905e213047974c75874e0032324c8b91e2a13043248f4f0caa31d41bb8f471e9a3c5463a8f1706ed1f063e089a698eb33c47a9857312720cd41da862b1e92105427282c50c863b9466f897b1eaa1f040ae8c749eab097c1484f499e2a3d227a9cf151ea313047a984151ea13d4e7a9865719ad3d4e2608f530a7d3d262608f489ea73c042754f5199ae14ea7a7c64911723c5426083731e8e3c5c7a6c4fd1e913d2e034800c9e9313ac7808ebe9e8f22e426080271e8b2d4429d4f3d874a0fd2324c8b907c63afc08386490b161e542c18a5b1e7600a41da862b04360d6c38e8f3d074a0eac3148f439daa25d44a18bd51dd23d063a48f249e7f36e44974f3d801a190c0254f3b8826116c255464991723afc0838f01098214ec22a83a70c913ce64aa8f3789ea25ca79ac9d90a823cce05c800c9e630bc43a348b991720cbc1f189d90a8202e41788f2f801a0eac3a348b987c60cbc76d88b9065e276a5dfc58b177d3cb64cd896f134a257c4d389930b8a34ea795c7a112e53c0601e8f009e53150401188b98cae22e2793c97b0f5a250a792c5ef0f8a24bc4638db89e471d841c485be9def25ec3cf897c93e33ba476989f10f1e234c468888311822f5477b4f1f97aa1dfa78dc0231e2f009c2ca4ed990be2fb24f8c99b12de257c4d08bf51ab6264a45cc3e107ca002445c46398032006c19843e387c618e478a802913e23c6c76c8f169e37176c3018f0e9e2f27c41f186391e2a00a41b28ebf05d23b842608b510a7615cc136835f069e086c114800b066a0ed43158ef11cea3c7c78b8f091e353c7e78c8ee91dc218ac32a8f1e9e43220c2f74f1f97aa399c78d878f11a6234444188c10bde1dfc78ec9490626241a78dce671336243c4d3895117d226c44354f199e0a249c3ac89a09e2f194c38e845b07bd27c61f186391e2a00a432789f09dab3b544bd4f15821e041c4664f138ea217d2788c3f5180536be3a48dae93e327c476cc5e51e0d27c601186390982002c0038ebf01763c0400c86499dfe0f7a31cc3e3001627c476c85db0c0627cc7878029016e043c29f8b51086e07541ee867b0c72192437c4f0f84da0894786c1cf02b53c2e1b380289e131e7c7714e799cf21e32783c229044219ea4f8c3e30cae27c2782c7550eae24824f8c00b07c20f742ed8603003211544f88edb821e041c29f49f1800e00a452d80bb044215043a2815a87c727c41f18edb082a00942608007137213ac780c0d901753b6e4f88edb07c63c042608025004e0ddc781c5db04d21d1a780c02513e20f8c005800707be006405d89b89db70f8c260858b1db53bfe20a84ea94fb094453e4eef931a24dc4a58909195a23ba1f1c64f13e2009c012800b000e0f8c19783e10032105405d8eef1dfb0ddc64283729def17bc3be8edf9dbe259a777c58b0a7d27c632a89f098eb31d4774888312ea1d242fa4c7591a61e3c3c987a118e93b96775897c9dbb265c363899493e309b477784c113e209b477784c11de226e41748edd076a3bdc2b984830b02197c32b862b19be39d61678e7499bf3ba45ea8ee112f63b943e08eeb19be234c4418e671df717bc4ba4ef9859e0a323e0c99b0e92264c4af89a513422fa43e08b729def3bbc260800b0a7610bc77ac65707bd3bce06989749de317843a34eef8c9e3b62776cbfb11e13bae3aa89769dd32d4c4cb85cb13293b9e77289a70f422642772c79f0f56264a771c9a70f46253a770c7670ed2269276fc54f13153b76327858b1db2130476dc53b090a1e5a76cc00b1daf195c1f04ed58f5a1eac4a34ed38e921d2c4b34ed192e6258427b88e69d9f25cc4b0897b12f2153c5a24ecd92321d644bb4ecb922a2494491892116e62472764c8270efa25042a789469d8f119433c4c01803a10dc600480384c219ec34f8bb51b12200a762c22506e9388e3ab8e229d8715344c14db7898e36da760c45b08c216fa57bc5cb15ed3afe26089b916a2150275ec64b0e2d3aee26a8eb9896a25c212ec25d0fad3ade371879c9d6b1d0c148483582d228521a5c021106a0d2a615c5d51651028e0518c2a95bf1cbc3918ade9d67016446e4eb18212099c17f8bb703e20762757c3091b1a203e40782e29d5b151c5584eab8dc21e62754c01303553a9e1b580289d4b13b45318072937f19141f789be9d47161c3cb463f8db218fa750c0591a1d28de02c8a3712513a7e189837e935b17544d64e9d869a0be274dc4ad0b7d3a6610d871c93f7122c08789fa86ab0d5c1aa80289d2f1ff43e84e95887e3912749ca4705c6151460f4e91860a323c41d88c114593a3e0d981b103ea092a746c6e90f393a2e12f82bb03113a2600e83db09d13a1e2ef800c9d0b11ec1fa4e8382da0a4271cc19506d20a9a690c5851c7132660a9814d035d2e8e13282630019273e16a83910726090c5d145238a9a148a194c32b0651184e309853c8ff7130446686138a7602cc4e741e58626083c3a6827b061e06043fd816481a31e8c3b3833f0eae184c2e680d081e30c4c3d18767107a23144698d2106fe27e459381e501e2033464c4e818e821a0444c85fc9cff195c28082c70ec5125e2df84970b69) (ReplayFast.packedGroup 6 0x1d1a7e0cfd101092cd62848a508c3b072c7e086370c82335c1ef83e1003211842608b350e8e18743cc4fc183963f0432786570982335c1ef8eff0032392c2c6858b17de00a46fc804a9fdb26c42f74feb8f3216342c58fe98dc200a27f3cbe31e953f964bd8fe38f5625ca7e0ced7039617ec30186470c9a330c5538f4d00322cd43a3879b0f3216342c58fc31f821bd279bc9551e6e25827f0c54f13213f7e149828d05a201d259ac7450a82328c59a4e1d9c3a291a7eecbe10f0124f65f087811eea24f447c8c7912513f6e3c08f75126623e45b489289fb33dd47e288f896db1e043be8b6d0d0e24ec523894e9faf1dcc65b8c630f15366627f8d988087010c0064e2b9c562432635cc6b12793f56499854f12593f4e49b833d12953f4608681050a7d3f362c28fcd0a7d3ede7db878a9f9f250c58f892e9f9b03f42dd4d39887a34e211cc23904010dde0e8837698c7318c4a74fcb81b62cd27e4c43d0b0214ea1bbc67b1ba20dda172c53d0a82162c5a8418f8052063c006420d85ca0b8c10681c09f8f24bc6608b0e9f8b0c4c4944bbb81b62eea0c7c745031e0aba7e1c745180a27626abc0e51aad330666089729f833d347dfcfb900510b4e1c8839505a62e227ddcfbb122d3ef60148c03001900ee01d800c9f770cdc4a04fb98cf2088c33f4fb79f6e1af44928be712753ede49b8be712413ed633e802703ad30463758c109f67008c37c4fb18f0e1e043b68e109f5f24ec587890c838f1bac0e3867a9f5b1a346c64fab923e034c4924fa981a6253a7d3c23d07213cbe6c689049deb3bd475f8f2f09d538862c28e209f4b3bd475f84eb0b1a3c027d1c929067e24427d0c5e503a219ea7cfc01d1f3b019c0064f9b8a763cbc2a04e1996b238627ccc2a7001a063c0144f2f82123c025f4c99b134a2fa44d88b4c8827105420985b49dff335c1ef84610a752a8e2ae8aa29deb14ec7a8802516a1399675580289c1b3c543c08b4d16d9278670689048397193c0e546498c921af435c899c8c93267c36389a2865f22fc517878f12f9072e0e58ef51cca131c7b183ab074e002c004832f0a8a0cd41da862b1dfe15747c6865517aa27847738ee106e2190c3248f2f1f2f09847334f95859a0a3a798c5810919278626389e11e613e4e1b0835f00513bd6197846103963bd42fd8603198613047c8c9d70e8d3bd619784611de93e3e323865307bd39961d583a7098e19fc78389af05e6150c0878e6493c30d944f04f319e62150a7c6c2670e8d3e2e0e6867e9f1312340144f63821e3d8a7c3c0291cc610f433e48b984c222e27c2cf07039a19ec33f843d0df13e0e491868712493e063a689009eff043c0144f7d8a5219e424586f887c7131c004843f07c53de67bc8f7b13221e9c4a34f7b8f4a1ea44a74f799326269c3d889509ed7264c4b7890f12a2314447a4f5d8ac2007277ec95512e625e44bb8da312f536a63a5896097ff25ac4b78d2d12d1072e32781ca97970aec7aa441984521e5a1c4c3890b790dde0ad800c857b0af47aa42a5915a1d1a0e5c32f1dfa3dac08785291eba072c73289ae83973bf41978f6b0a523d740878bcb1cba072c273855d0a56149c23083df08322ffc2ca8377001a122c456867d009a35640f682a3054a06aa5ffc10f13c12f2e2308aa31b52002c5ff41cb839600a42f28bca9eef26ec0064f7586120c1447d4f73809a003278ac935148e252277ec32f1dfe15742708f151ed6043c77e4f7186520a5274cc2291d313dae32b832f08c23bfc2608cd71ed60f7a7b7c97b1b3a25d27b6c7a30f42251a7b5c00907c53c561978eff09c213042308f15021e162c014876106d23bd4004800b07563da63a382cf04e13d963a489749e2b3bfc260832f1e2a00241d383e29e2b3bfc2608f63065e159423083df1e2a3d943208797090a150c02580ba8a072f542814f6795c20f8a7b2cf6300510f8e1f185429ec700940838b510a853c561978eff0aca1304013802316a2150c05d864100953bf62ca80271df93bfe197846119ab195c1f24bcd8b7a0e243b046499dd21df446288bf110628bc5f485ef1dba1e32281c8c10ef90f8e06e810701750cbe1f18649065e140c2fd8f07179a0f4c78a8f5f1b4a00325e6c5030c9a3d9419786491e9a3bfa45ccd890525140e45c8f15065e3d942818da50c920f8c7b18cd71dfd140e7b288b91e2a1304197864907c6009c114834f06ca2f3466a8cd7082a104c28184eb00ce125c2ca4f65865e19241f18f619b6e3d7e4f2800c9dff27ec66ac6790cfa1d041798540979b08a44d7800c865f335478a8649065e17ec78383e307a62ffc7838bcd00193356324832f0bf63c1c1f18cd5021e2ffe5ff802899ab192419785fb07c636dc3268cd4979b13245e680289c7f041c00684c90a7933567a68f5f07b90cbe7b083e30c920cbc78a84c11ea238fc00480291372122c7808eff19a938fe1f18649065e3c542608e3f1ec70f2c0064e3f99ae150405d8019002e366c7224cd599aa38fc1ef4f618c9208a47ae865719a90cbe1978edb1eba00a44ec853b17fe122c6d48e3f803638fa7afc01b1c893d761148c111c7d3d6e1e98f331d7d3d661338b409eaf279463a853a9b4b00a42418d35899236920f2cd3503c93d4e3c0854f12d62eac4b64f4f8e9a1d2c47f4eaf84a23aba7a6c455074e)) (q (ReplayFast.packedGroup 6 0x9c45f4c2c70ec12e0e42b87431f16215c1308e67076a18ac01481c505f60c045abcbd51dd225d47f687869547193c66a47c196ae23fc3a789068a070674230864f19aa190c281819d1cba2e0c1e5864f0caa15cc2a283b50c563b945f28aa30f8225e432480d512e92e0e0ce852b03962e0a551c19d0a5226bc33e81cd1f69140e3278655033a14a42b984610a8a0ed43158aa30aba0eac71083e51da63ee43208be91dc2402c28188d09757067429581cb07a639745c1cfb513e30ddc4ea885690cf162c2c68e6f00510dde13681c905fd06761bb84c7074e067429d48439e0235746a942dd89fa16e20cec65506ee0e9c1d58413098e00240e5819d05ba162c2c680290c9e195c1728bef003234141da862b07ca3e943ad8e6f203a3d0a1e8c9391ea6263c49c8b6d1756399216ec19d0caa0ddc1d383ab08260f4416e83a7098e193c79443d185ba008c013859507a6131c77a42dd927215cc1da862b1c423b9c1e8864f1da6195c3218f2d0c923b94805897b10ce24bc4bc89f111a20b744498b8312e90f46710902085a7122c37b42398b0a00a20cec65506ee0e9c1d58413098e072c1da862b0a82328c059819d19e23b9c79387990b1600a411c83d11cde08745ea8e671dd23fbc16983011bd617bc3e288c712f233044214deb93161eac4cc4cf1833a0ddc1d384c70a8202cc65186550756104c1da862b204e407c2c580291bd640a432b86431df63c846784efb9dae3ba47698bd51d923bec4625029879a18dc8124deb87560ed431583d307960f3c5ea8f8d0e8e007413082ed05ea08dc733864304023ba40ae89750bde221c440881f114624047658deb1285409e0ce8377074e131c2a08ca30caa0eac20981cb203e162c0148e6f1fde195c812cefd12c13fbe1e78c1d1cd62e247f7501f833a0ddc1d386550756104c80f5023923a153c48b501f876a18ac32b864f203d40861da862b07a60f2c80fc6431ff5067632a81cb1a0a3bdc0ce43d184c20c7c16683d0833b0ddc26383a71946160401483ab0826072c6828ee10a8202cc32a8573076a18ac0ce864f0c862f547698ee91dca25f480488d31df7220c77d500b9dca40220cec3b50c560f4c1e7801d0c8608dc2b6819d0602362480543d185ee085c1c842398c060f447358239003940765dd8beea0373db44c987af12a13bd627e8ef4a0333fcc4be501792aa13e4473500d92ae259c27c88ec9fe71e8c4a14fef847a0e527dfc33f11ed3e3e6c482f695b71e3c69c8adb1cad08e60e282389d532524540891e833b07140ce82009cd311f4245871c9a73253454089228827131c6518d391f7d0dde0e58ff306ee39a429d84551f1e1e6c77384130c9e335a734cfb51fe610540e5900d18a634d42a08ca3016639a42c587991ba2003413680291fde073c17b8747029e3aa2734c3770caa3bda1bbcff306ee193c32b8efe86ef3ed47348ff306ee314c2a082ed0166328c20a90172032162c0148fef0e8e053c0aa8ea89daf1da44bc4ea99dae195c1ef801b0666307411e82d51d5140667da8ff31cd20ddc629854105da105418090171de215cc1da862b0caa3fbc805ce6710cf3b84805864920321e2c3aa899d10ce265280cc8d111823c7a80ac68912f139a61bb8ff31f6a072c80a8f571cbe09b4734501798a63cd280acc531e6a09b417b901382b21d1a807c6c712f10dde7f98fb5201e40344f2853b0a7a184c4fb80b703f610f400685e506ed40360e58fb5201a3cd40e58fb5201a3fcc59b901193aa1d1a807cfb503962e347af81cb1f6a2e3479a853713aa0be2806c65f0a6e125a59bc7430a6e2cda5c6c26d1719125e1368496a017266c43389a4a01319243c54e5f8a7614f422a8e5ea00f248c19f894ca00b02dc17f50038392056a800c64915fd3ff612789009fe713047f9422b933e1e7c4d0419d833a08aa72bce5712493f864a5833f124139967f0896c9b33224c3314b9586262eaa3e9c7450e82400224bc1d505fd10567da81cb04c23fcc20a846109ce39746c48b95117110567f984c11f6a09848018497082a13943ad8cd705221d1c69a814f0019125e7da8ff30982098427580691b323fcc26084eb00d200341da8fb51fe613048018497039613ac8028eff0ae6335c3e9865f0caa3992790c2610e8d39967708ee90c561f045ea8ee70c92295478c878b1e4225d23e9c4c1194613ac03482610b161d1c00682610c56197c0ac814f1cca0bdc1658bd506023c9c4ba87490fa61f144638ffca00b01a403890049b333bc400644979fe613f4671806900e2072c2608d991f6a400c8028cd707be3bfc651845b0b0200341308029039e0bdc18f8496a00b09841ea8d89003a39a4006500384c23fba800c02903063c324d8c9730a9e25aa433cad31362219a7ffc0b70b0a14fa4e5c88d13953c3678680289fef197c0064ff58cf23ee437c4fb58c863fd47f984c10c9e18747da86531f1e335c00c801b08c214ec2a08ca317de1654003804b004e1b547fb4ffd90ce25e27dacff51fe61304327861d0cae335c1ef8019003611847da4ffb8f823fe64bb8ef39de625ea7dac53b0a82328c5f28bef0b2a001c7da804a9fef075c33e4f2191a61d247904ff59fe613f4671864f1546130432b8cd71f353fce3278ed69fe313047cd8ebf16a200947804b059f7234e45824fef8bf6) (ReplayFast.packedGroup 6 0x195c83787970dd61ba4838897b12c224bc83ac95520e71a3443787c5118e250c3d68db8a0e335fc014506f8caa41b64bd906b81a625f24d1caf30ef9265e4d186550cae41ac6f589571332259c4cb8da3131541ae32b86551fc725ec7f190669347268c32a865712fa25d43ed90699e4e419e4bd897312aa25843468d5a8fb71e6c3cb835b06ba1f6a779c15d009e3d524d1c6551de51b1e15f80d30d8e268a563c509185922060a4800c8d8f1b1c12f8881111623445638d2d02f20cd41cd50658f460c32807d00f12f9256e4ad86c712bd35ee76e899a9a9f009400c855f085e2b624fec53b1af6150a400c05b1a9d058e42a880102c522864fe88a0a0c71d042968ec7116d203e12b876d060a36e419b880ea0c3250447d8ae911c1417e2428442a0bb263c08e88f0a0b705cc5e5505980161764596505792ee1adc4bd4cdf804a337a05dc025001210e405d8542a0ab07ec06d801ca0a7247448b88f7156223726d8c489090a36c2828c02500461bd2827c1ff0525412e44286690ac2412a826caa31a4214ea825c0ad0a7d41262eb8747115a36dc2fd8efa83df07bc4e350479f8e2402813c683110a19a43be80ad0a8a14fa77dc43f1b6e3bec74a4c5782e2315a6e5c5d7204d2fc62e58bf0913310f444c4b0b9616372a822c79b04523a9a821c43d116d24d649a8305129140f678a8e118efa1e04708868d060a253a49bc99f117a24da763c4371d8d3d467a8903c9d5f1db475750418032119456c503586ce3af600687fb89921fea447c6d30d3a223c81a8ebc8663036c198503f88ae150a77ac76d1de93c064668d0d020e3c0281ec8cd1e023432813c67b1ab2182a50ec43d204d27c65da89f084bb170c3b6854f0f0223144418bef117e20a442f84f5078628746ad84d509ae1a6439e84b705c60b84061813d04b9325e182876d118220ac6dc82e10d06325a80fc777203d40ee4b08ddd12e5272e29589caa0730da43cc4fd5927238347ea8edf13621a246dc89411bba251a095c5830ac204ac2dd503786ca1ab40064d339eea34ca81aca830b1612aa447c0190036223a209c5e3087e104a819ca2113c12cfe3a080b9167e33c266ac01719a9223e447801c9157131c4554e419982250c523892e911f10dc7204207911e2c943608dcb040e1c026a7c0551a9d40c67cd8d0c983330641f5502f839a33c2611c773184540b66ba8d4ea05707ec0fb81aaa05301b4671502791321852812c0d3132139f626384c91cf93136069897a84bb1f34626825d0f691a7e34f8baaa00709b48014a3184da0bf22fac5f514622bd2810c22105f1407e12887d6a03b12c42334ad98a762b6429f4ffb9cd60d3c1ca4fef95c23fb61378746971f1dbc5c74feb925e09444804fb5926609444824dd584d2375255ec4d709aa016c55e4fa5864a05bc130828c9d2b002c2f18e949f1f24cc58789049f13178c21f88989edf24ac523893e975710dc32f441d84de2eac20e80289ebb178c21f89f116ae072a7a9c0b30a853d0e3a0852d1f151ab62f2826d0d591fee1378baa8c2b39743fd446988d21852455c5e3115537163b3857b0afa26cc3dc8555062e1e025f7c3c50d2e17ba440c8810e8a2fba440c8811182371279dc0fd1e53035c0974bef912623045a68bef140527ae1aa82a881eb01a4686403384ae3c5c56080f5006627aa786c0250b0a2d5277dc54301ba221225fc005097d334e7098e5d19a52c8e2648b2299ab13040388cd49deb0c2412882e0833b18040ce4e9d8c2614fc3a2866f05f939a63b3878f0f16395c35e8fe09ccb099c74e4e139cba23326d8c3b3001927be2c589ee9abb0bc421c85429a0728bc4bb8d2d12f133c61378db099d72a1c3c64cd59cba13ba608c4c70a7a14ec059843300392fbe2a284210a752eae05c89e510ae0be42a18e5d154603a422b857087db0fb40064b838e8a0bfa5abc6d71a052a8e2af8f5c93e310f436a86789397215c72e4867887200a22fdc01b1c2514c658182fd04420762281c1fb066512c6321819c8397131c01480b70a8506760e5819d08c22a8a20ac7450a5e215a1bbcd8904c23f7a0f8c9a5121631e44a641cb83e2072c3cd8376875705bc148437783e206741bb855d0caa3b9c2b284c10a8a0ed431584151f6a00241d383ab0a8602ec0128ff51dd23b847b74415833a0ddc2ae865503960ed431584150cae3fea20ace5d10ce07344e34377833a157432a8ee71cba13040f884610a8a072c31585fb0c0619341e984b11f6a10542818f8d0ada3b841bb8f19017214c405b83f7120227c4246874d001a07141368f0d05ee05e418089770f0225ec46289cb12f127c62b683f71f1122e645c826103de3e3a433ce5d0a061d0c2f28f3310ad140e7c5853113e10dde2a1837710ae09bc63a41f1833a11845518503033a072c2ae81f10c7a219c77341f1833a138428181cb03e21d847f582d51e4d07c60ce855d1cba140c29484610396406c7738bab1e36091c3298d9b1cd23cec2ca8ceb02061bec1ca81f10cfd187673582fa8a070674230861d19aa06740e585031a0a18742c6858b0caa14a42fd86370c9a00a47dc90248c3b140c0e588670caa140c5d5819d1cba139c270858d0b16072c29585290a4e15141da862b17061874004800b075600a43a38c1117de0b3c0b78295060225d43a48b5697df)))) (q (q (q (ReplayFast.packedGroup 6 0x25ea1d1c30504a23d42102c0650a0e01a43ae41a99c0e0b5470382c7125e25dc4ba8ed300ca381c4b083a305b2246412b8943066e0c14766806911ce06a41028954835312a40d485bd1a0a1e5c4f781011fd106a625485bd0b6a038c551812f004a008c0d487210e3e1a8437d43a39d9a3b4c0328e0712c2165c28488e712862a9448c830504ae0cdc102c20512fa3d441678900840b246412b862f0786170c3b68ecd15061e5c4bc86b51b3e2b4c102844b10fe0b3c1d183e9143e208441489010066185a4b2c7650a12141c009872e90df09240d981b50292396c0bb839903fa2e9a397c249036606d40a48197044e089438f85b3072d1cae19e8f508ab70acc15a88e0866332542ad82e280cb39f455982cf12ea01a43b18a031e4e3b4c0328965126626344c889470d1a36e4462888310de2a92032c0690ec6280c032850b20d225da032c97700ca153c55980690ec613cc5018f271da60cc4395872f1c222314441885f09b2013c766897b1bb23d52198c331125d18e62a185fb08ae394c63f85708663280c76980650a9e3c9c3b68e11118a217c4418ab300d21d8c2798331049a1cf44f482571fc61364027829102ba07ec3798e53124a35cc29e433194063b4c032854f1e4e1db470888cb0f92231444185c315661f7c4a184b312f61bcc473815d1c16246412f83311df217ec72940659566280c7938ed3125a25a44a0896d11ca1db4182868d0efe231446588830f921bcc0ae8b9b04be2b345e58b710c720194264857106612e6e4a08fbb191e245a559ca031e4e2e6c769897315660b644a189010a9e0c4c7d888c510be2fb481588de956724b44b38965128223fc4b6876d10d60b1c16c88cb1f762acc4724b9b92e62e6c4bb4c478b8625d25cdca0300d225847f58f2712ea24048338b9b1b41280e623879b13de3894034875f059e280a561c7af1285280e4b98c470f3627bc3cb86e10d6a2a0c49c8ed315863ba45018ea71d992b0e49c8ed31faa1ebc4a0854f1585280e71388c51c320db450187df020e10842598542958724a44a4894d1eea2b0a501c8c7112e25d45018978a0f7259c501896aa04b262c4c6902513253ece69d8739168d311e6238e7d1f6625ca83cc7df01e13ece4b0854f058e0b647d9505581e220945604f5185720164663ccc701e1311e4b989771ea239f403487631dca2584623850b20be24ba7a8cf5112ed3f8e839828f052218e482a4f5199823b9473e8f5100d21d8c7f18fb31ae60cc612f853d0e8e41cc75a828f02de0cc26b9c25f0992131c6b9888116e1311e623892ea0e700f406c8074a0d70b643b144d384a23f6c7ba8e15118a220c40c85f709a60a024f4c24d0e7a27a41474fb3925e3b4c7d9897ca0bf2404815c2511b413f8e497850b188d3c965328bec9b4336844a14c4792fa3b4c80d8961188e3c927a8c54500d239f43af82c7125e3b944b98ed312fa3d445c58fb3a0362fdc48c8943148e232c47387c9191f0adc6474f519ea225f21e0c5c307860f027a8ced312ee406c4b08bf71e4b25544ba89430c5e0c1412e4e7d85aa381e034875e9aab1e844be44bf920224bc4b08973128612fc4734ab38f9232b2025c04b07fd12fe3d88a5287ff0024264905f0a850f063fa84d487733b6c56c406992ee193c32b8068873f0fdc246406992ea0ffc1dc8e7d078213340348e670c56143c2e1868d1c0e3864766892f120224644b9876d06121eac3bf8ab3118a250c44187df101e1bcc2f7839f0072057c25f4033866e00ca559c3c10c56307416a879b0f2e004c1ae86b51ea235542a28e5d117a090c4628399111a2acc8154e0787fe1a341dc8e7d078219540348e670c562a64793892f12aa25cc699849b118e2c9437f85998d6a1e5a1ffc65512f50f06260855d20de3d4466b8ca28773195c4ba8fb300d2399c32a862b1fc625ec49785c31c0e1db47ba868d1c3223fc4a0891712a621ac3d682b3101e231479285991bc200bc06183b907820ffa7f1c92f0caa01a47338e7d0f2e25ec346879b06ba0d6c3b68fe320e2121423f812b15b215144b0890112aa0c24567cacf10dd3ece73e80690caa2a6432b8e6712ea25844bd892f1c0f381c83987ad127d3c0632b906912e9381e3468d33118a220c437895499ab41ac4ba4997804a3eca2c9ce07120d0eae23286b280d3193c03440bb8bb6164a034c9970caa195c1678e7d017601a41cdcf010f3501a632a8997073639f432b82cf017601a42b18e5d02de37dc3b0832909c60a5205dc4c1075501a62608be3059e195c66a806901760032728d06d12e90eae66b8eff096214ec1e786b309ce3942034c0f504ca01a41d58e5c817722ac05d83f89bef1e6c3cb8cdf1bed27f6828879c8d8f14043b0439b8c9e097c15f899709821954363874720ee1aac57084b119aa27f42f38155029e288c1cd8f5506d601bc04249fd84be1d1c05d83b11c4e27f452450778f361e5c7b3cdfd0dd23a9a363cf670d5612c4837862b0d8d41be260855d09fa13a2363cee712ea1b1c4be4f6784be0afc2608be317be195c77f800d01ea01a472e816f1ea9265e32789969a9f2a1420f4997932e195483b8d4f1cfb41bc4ba4d4f9a0a1e5c8288df71a9e11fc24282cf10721d8473e8cdf065204ac00e8ad9048616c41cc4e7d84be39f43a38f670a7541de4ba8ed30caa) (ReplayFast.packedGroup 6 0x21b6636888e8ffb1ff4323875f04a225844b982d91b411ff63fe880b958625ca3fec25112c225e44b989750d1236846ad870597162552381c7531bbd184638286110e0515463a987fd0aa21eea3f8c7f1101621b4106455180aa0594140405b8ea6016c2a884d88d231a440b08a1a84bb18bc12e4dc5862637120d4c7570351388e3c48e229c6b3db47e749e985b627a25cac7ad1729379e0878de68a4712d42914e298dc61e5c2c185dd0b0e1e640878a5b0c5200a411086811e0e116471d482184ae208212ec74b04b91b3e3b886ce9b8b1d2c7a840338eb200ca3d4c7a91b892af63a98abc80a71d2c02943fb8f420fea4fec5d913f906a619f81a895b71e2456d441d81721072711cee51cf127a63d78e908e531ca44f445f58ea217d270fc789201538767708f2c96db24e45b64e0d92723832708c74d1d91381e3d08e4e8d971d5436542078c5a081a5cac769172914c613085309bdf1e8c70e4db383aa36ca6f3c0231d6137863d18e1e90131e8c40447378e521cda45ece671179227e3a9889e9bb3161482543ed93b20fb25f7c74917dd22e600d88b889cf139c7f84dbf821e38fa58bc769162d148e3b58522862b1eb418a4da58e9638a26d1c7a11bcd367e1288de09583093c5604d878f56368a183c753060d13fe27f9028971f1d545c74d738dd640da6b8c5891afd35866d289e487c70f8c6db4a7d8eda29f26aac2631ce934ae25a8eac99ab176c71a4c938982392a61ec757187920d61bc8834991f1d047e14c7f8f123c2263ac48707e931c61318e82963b175458e4ac585da3f2a360c3a71ac1185e0ff8ac482f71ee43e689b302f61ed21c0c2510ea6153c3b689c3161d05ee360817b0c2d08d611a8380989f00bc1064c238e82131c50a4c218ea6308a5fbc3b10bcd12ae3908bc509552f2e02c88e6974f2fdc4be4b9b8fda02a25c8ca471a6e324a4fec60517220eca4cec4590c0918e635e892f137a23444608b1b1bc625e434185d7102110460b68d86861b18241e68ba282531af41a2878d11a220ac46088d306121f2c2ac8557061901960948b6f00c909962eb869d0c0a099455943a39aaa25ca132cd47049210443904129925e250c034806504ca04a41d186391b5227f44ce4a0384ae24624fec2cf13fa141c26e499d9dc63b944ce463980d20ffe6a083ff0952004c0b982cf1b0e06d40d8823f032d0ffe28483fe874701a42548b650c7104a613280691e9e2e9c7728129173608162848dbe825308145d38ee31e9e09940328bcb125e04a44a1430d99b236343e687ed100e280a094cf750bae3b94034812912f62464480897d0d7a0cdc159830d01e21a0c40c860702ba2bd2094cf750bae38644b48909134224841d18fd3056623bc0d480f10a120b6403d881915ea09f40ae804f0c0e026c0948884979724bc4a18205174e3b8c7728f4f133b26744bd897d201e2f2c4bc499d934226744cf864917971a1c1864ba784ca0194034875f040a0b1c31c4b338b763ca429f463980d21d742838d050f2e08a46fb836d0bae412c30286071e9a18e2102cf4f04ca019403482051dca2ccc6108b9b92c224bc4a1890112fa0e8c4734b3380d20814569ce191dca25844978919128624044be8f75066e3d444738acf8a1241aa1d1c33d074520d62ad82b711b508160348d0515061e5c3ae89ef0dc2141c713836d020e08143a084c9098e20d400649fd8bae27f2559c5d70d3a18143038f4d02e205a472243b99e9a1812132c26500d20ee2132c26500ca143468a49fd82e636144088a150e8a1a9477d472b9f7218e66ac867e87730b643af4265925e01a41dc82650a160ffe168876287a32df448c42658772099415f825f1ae63f8c31c853c84cb099480d896111ce25cc3a5854f1286291c46587c91c1624621dcc92f04ca3b9403483b90a1641aa1dccf4f12c2239c82f8fb51eea251c482872b13250e261688cc484cb24bc1c4806500d20ee413289611bea0f443a084b320ee3c9c03483ff076a182430281fd0d5e116423290411db627f21ffced11d9d0f468248f751e9e3c9c1e888c5103224047ba825107fe239a132c2bf04be33146f78fe31ae609942eb8b32954b05746384a1f99be1e72132c53d0a8617ec22b85711ca61abc073828f0e86099463a86048f8f038c08843ff913e250a1dcc3891e4e0194034875d0ebe1e6c3cb8c6d1bee13cc114896106da040408382cf0e96175c158876d065a0ee425984c9098e35c400681690c0e18244429027076a03ac4628545189d0ee62eb876d0a7a150c2a286691fb6181c46288cb02ba20643e49032871301a43ae850b125e1e6c3cb86df1c4e1e6c03280690eba13cc3cb86df0dc22a0c1b68101020e25845b2874b12720cb47ba82050e8213242638d71001a05a450b86070c1203ac34183b50a8a1e1446487c709661352102c53d0a86115c22183ff20b106a612b82b320a901964ba892f00ca25da095c50918810196032820503523b4c034812b0eca25ec66a8d050f2e0d6c1c4847f20e104ae3b6859700d225ec069868d12fa34143cb835b20e2121423f812b07721514512890112c20c245678aa4840b08144ba4a03904a095c5be87df05c221b40ef817f1c450816497820512ed20866dc88bf10520c143b68337101e0b840178d2a89530afc3af4205840a25840d48ed320ea)) (q (ReplayFast.packedGroup 6 0x11dc01a821095831e3c3c583350d6a1ab2559c767049e0cfc1599078947f178c6dd4a3d911e09aa4f8c43d1ea627c2221c023016e14f42a1845717a217ec2b882fd01ce10744b28443001607624b2c43f03aa0032447cb6313de166c5b18f0b0f3521b603285830e761fc672889768e7701942c285810e760d561668c8504be0d5415385ab1a7e00a239dc2cd0caa25921ffc92f12021cec1ff80650ae61fc42c18ee51dc63f5c46888c112c2250c4bd874b060a37845d6868312f2175c327881087ff191c1ff47f180ca160c4be473b92ee01942c18ee50b0216142b98ed312fa250c4ba80291bc23134341868912f21b5c19847299f522522391c77304ae306a31cc173082206c60da81b10432065a1dcc5d7196109ae048826b0771155e6fc802884d725dc480892f04d6155c31c825f00ca2f947738ee51e360b342b9876d12c21d2c4be897312f6330462686bd12ea1e2c46888c1083e3f7458d8683060225e414685d70aa118e613580650aae2f947738f1b0ae625f44b0897312f6330448c8c4d0e961af453f89750d061a1c4bc8dcb096218e22abc92f1b2a019413585570b2a122c23e89610ae625f44b989190f422f9c32a88d10e2e2304341841e8aaf09ac16680650ae6043c086810314920e4c1808de51da625f44b98cc112321e844368fdc84d701942c5858d0aae25844b9826b12f61eac32c87051df9155e391806487730ee449741e18b1616340f043b9812225842ab8ee507720192382c2cf0cae1d7a2abc0650ae609942c5858d0aae240401483691d15156651a88c110b22c4439445579e4e1d2c2ab8973198225544bd8e4115f22b9a2abcf270e9624044b989431232390426e88cb0a161f2470588e6877315cc3a5870484cb2d9448041e180520da4755409180ca0244132892f0b0616042b981e112ee1c942e087330b86172c4be8203111e311c77b83091dca193c4bd89790d7a1e2c46888c10efe1a0c1dc8ff48407141c16a8b8083c31cec39287330b063b942c085850b2e15cc28781e10fe200a44d0894b04063f4c6f78de10f461e3c2ab855911a223044158c951dea1f5440681de8fe315cc2c187250b8216042e185cb0fe2223c771897d12ea193c7728fd711a223041398d330d0618147a68ff512f1223e4ba8647156625e23f8c5830e4a195c28382730eca0b1c56940d181a23402132c26512ed1dde32a906a84cb099449745cf87161d82132c0650122160c2b987771dee173c4b087a50caa1db418482511dca386c3f8897d11ce25d464382651232403c1a28a3f0e051fc600982730bd21c723bbc5850b02160c2b985cf0eee1fc4836886f8c9e25d23f8c12b05aa1d942d58507002600a411e839714b606ca3bbc3090b9e25843d2877704a225f44738975190e24645f38a3d0e051e9632a812a8eef19542f482731c36004c38ec2d510de351a2e7c2731e9e094477285970a1e07844be89430ee637bc19e83030f46155c2ac8cb711a6234440c87df118220ac25c84b709a2325417082810fa204f43dd45cd9292227c4764331847e36820f0c2731e9e09444a0896f06061e8c3b98def067a378465b845111a2230441583308123019404889770e5a170c0f085cd0b9e1ccc2b98ee712fa25ec35e8aff1f8d173e4ba864705aa09245e38595021e2e922e6c92f03c21cb439285730e0915466ac867a83c3172c2c5858d03c209ae4bc8e3b0051078613589610ae624bc79385cf0b9a172c2e1873b0e5a1c94399850f0e3a25cc4a18e410606231445f88cb181e206441288290f92246457a8ac1156a0cdc15981e1023615443f8471d8e76223a135c9610b1a162c2e585c30e76170413580290dc23aac10d89750c8e31b4267c71f16d61c62135c02912f209ac4a488ed1a32262a135c71d1d550246048897684bb234465b409180ca15cc139825d15de0244772892f12fa25cc4bd87730d7a1e943c588d11182411a048c58b0b1a133c76682c506b2321401487991ba2087415382ad072e09ac0488bdc899f24bc577858b0b1a25842b98c2905ae00a41ad8799043a1bac1cb839102260c044bc877712f625cc3a98cc10f561a1c3c2838119123bf446284cf198a220c5a489749c770d6c6fc4c298b1a162c2b98ed104a21d4c4b98cc112f600a447383090f560d6c02c8b0f19121e644628113043a2064614839695df2bbc3918ee495df24bc2b98e3b0e4638fc79b8aee9c7f0b5c688c50b1a2138ee2b98ed10e462bbe4be897319821dcc3d08fc7197a22fc24782490caa28bc577871e90db2a145f347238b161634014835b1d550976032857304ba1c8c7728ecd0b16163401483691d5621b4607c2c912e6250c4bd87b112c2330472088c910f22b9c4aa850b1bea3c043b1409d8a16004432b8c0f0b2a0434081809c9bbf0ae446e4a1b85b22c1a436c2c70ffa14343b047fd8cae364a38ec69d1e0d097612e806489a707dc38e425d925e097476a857312c2286c269897b19823f1c4b988c910f22b9c636895489a71db476a874d04e6250c3fe897b097233047e3897312ea2a7c464868d09a63d0443c84cf20591ff63b682510e9a0e043eb8991131622fc435425d925e1d342b9825d0e0b33044be8def128509763fe880b12c21b4c3cc8a1b10da286c19a82731eea25cc4ba825d0e09368632a871894370944447cda112e5) (ReplayFast.packedGroup 6 0x6400b86b2941740046f149db88ca1aba4d8c2b515d1254e0128023016e00340e581d908ae18720f8c54f03e1204e2ed8de88feb408417e47918a9e1e423ddc54f11ee1e4446e476f9da61e045d089b10d123b7a0f8c1f11bba1dbc4a447a984da32a23c8cf2518f115f648f88ed0afa241a3b7cb4b18f207c434489068e7b238c4788e5911d915ee2bd8fe10f1d1cde7a788e511fe1b3618987c28d3f1a7c4a984f711c51a7e27a84fb11c918e61278dc48afb093c68c457b971e34e225ccc8d11b50c5e43c8316896f193c1678638862f0c5c4a6449987621502238c2c7170110b64a38991131e2e544824429858e2c1a20fc5431c2e14f218bc98f20ba31242d1418984ce0d7c0c442bd85662ada135c7911fc21e445c7900681ab07fc19940358bae2c1406a8540802309ac008896112e600d41a9888f0f36306c3cc897b0b1603cc3d586f51dfa087416a8b8b170d00d60088035053f19545214035806a1fc211ac3cd0019070e572878c8363299c3c041998fea2ac20b1c43d13b500d65b780108043008401a40d58166221201ac9d9085900863518baa802309ac287803504e625844bb897312860044447897b00422a7c3d889750e9e170c06a897917aa415c660903b0ed2268c46288c71b3a12642498883164a225c1de86f30d2a2fc45058429027a058a06ac88f1622303a042cc1b005100861358011006a33144bc876912c21d2c4b989430f5e33042f4897704c2143c4bd8efd0d0e361c58d8389118e23244738ed1112e21e408e8bf10b4210842b9847114323b3c25980bb0e8e150c2ec8f328023250c4b9897712c209ac01a82611dca406c4be801112f2403c2e5876f198200844ba8c4d1bba1a2406a88c7117e356c2b98897145e2554331878d036e0cd419f87fb05fe246405b82bf14923444042402192c21d2c660897d002225e43b789772036250c135803504c2008415e8919067e34b446888c10f020c0403ec1731df100863a5897d12f21dbc80d894312f63bf458d864d117e12a45178919067e388a008c97d20363b944a18977006a09ac6608da112ea313434f819912320cfc4bb89750b861d9c4b0874b0cb225cc13082db059e19540108d5b083e20244aa88c5117e15f42bd8883104a28bc3c686cd0fba1fac03e87df028e096c12c8ed10f7600441de81b102ba17da03ec33f0e7a12e4730829f1a020adc03e414790be1f7c26a825b04b2346a010c0d30b861d9c3a586970d32008446988d110be230469887811b820c043e887cd1aa60a34403804f02ba051c26d87df077a1cda0a3c7eb104a0cfc39e84b70f7605f414f8d01028e0adc0e1801f00f9008619f87670f1a11dc5ce8a810d9a1ea44d9802111961ee440987c902360c5c11a419984d61a7c130819914e13686135803504c2175c69f480386c637523c8c6490f211a7e13085e503aa36ec40186d5005202dc17e869f1b11358605c8741167e36842a14a23a0361d9c3c541998bc609ac006819906be3a2a0cccdcb1cc60b3c2f182610052358421e81991df23ad430b803b0cfa0b9c52441999b9600a405c8741087a150c23e8e630caa0b3c2f182611bc233c4147866d00761c6c0cc8a229bc3372c01480b9087a150c23e8d611cc6195430b8f870e360b9c0cc8dc69b970d840418a489b771b5c0e988029b4310dc6c44a71994e28fc00646a78d4e29c26c5c019002e1aba298c2611b12362c147817520e614c26b9c8d10ab31d2c2ac42bd8c8e09ac15f8763057a14340b98d8b0d4e0f5c5ae42bd8c8e0afc2088f590bb205cc32382bf08220af4030800c80d70b44035442d8bae1a8c21b8fb91fea2c147be842d0a8602e47fb4d3f8c9e0b3c6c2406b84c236246c5828f02ea01ac00e41398c1612c4303403584d600d44b089731286240409c87af1a7e24641278d1911ce33144478c6d1df934fe1b180f3111e25e44b987af0ea625ec77e8b951bea231476c88e6827325844808753128625cc4bb803504d63b9480d897d198231e418988c510be20645f688e702721ad480786bd0bae25ec32383b90d3a2e6430389af07ba05746fa8af5123104e64b08973198231e4462885f17da239c45f8a2f0ece1d4c3c5878d0ae615f42bd8335067e0d043fd89b31232348c6fa8c6f12aa082c7c684b3098e135400683b702721eda691cf371bea3b42668c0290b1a1e6a662c0f30f8327cc2c58dfa81e72dac07987c1005132c61058f8c9913215c0ec4c2984ce0a9a1dcc6470771034612782b301a22aca60dc58d06ce1e6a3c3ccd11aa100d648080350fe21e1c4ba4c0f93e61f040148b6b96d609bc05c8d228f8302dc24b8c1a8f0f1f0401a896104d625dc793897b0d1a303c4628e1112e61da42a787871aa20c044a68b1113e62e3460d802903a633c45b54c1b804616345df9034981f250c4b9885f17da419c5c588e6978f195c8354bbf887e072a5b5c6eb03a635cc2f18b49887e1a02588c58b01e610f43748a0d13b22efc2a185fb07560bcc33e4aef892e0032569c24f13852af62fd83aa947b09bc5db88571bfe0132108c267058e0aa201ac901147a406c77287c112fa1d9c4b08cc112ee25cc4a1897516d2170c46288bf1106217c4128a2f17da239c01a89190592344479b8955078618bc6ad84911e261a640af8abc806b1d9c127833f05662acc5ce829d0f1a))) (q (q (ReplayFast.packedGroup 6 0x842b0855f0a5214ac29385a70b0a16042b985e9009a01e44be806b04c236243fa802880f3175c0e688850cfd01361338c2d14aa1d8442b80790546013465840cd8a12333201ac0350fe101ae7a78ee11dc63b94734806b0872234c46c8f8308a238ac3bd8819104a1f24582833f1aee0acc57a813b06fe079c0b280cd1d2d00d600880210b0a15cc20a8013085200d425b8ee11dc63b944be900911a223044b0874b00d610e43bd897b175a25e221ccc0f20111056008834f8a122ada01ac34f08da1ea401a826f19490d3e26384c90a6a14cc0068a0d1a4a125a010c0210fe10af616a864f048605c409582af802606d2108c07513a21812010cb6f004107ee3cf818f8ece33aa0c2c24f0e05056647788f301a623b20aac351069e00a2040c17506ed01ae7708ee31dca3d3c2988aef1cae401c3578b1a80c32a8c309402180c200447718ee500423b4c0358b8701023b845ea897d151e3c7c3be83010a8a049462481551aaa27620aac26113ca14f429d80b31fbe1d1c0a78bf681032e1c7698ee301021d043a284c7099200340ea81551a4a0dd43408db30a721fd20aac4c9098e3b9424b86ad171a14e435a83011fee1a0c4be8767174222fc517878d024b3f8472b833f082902067698ee31dca1ea4040826f01721fec4f28747066a151459f8d6106020494027804d00f625f43b38781118a22fc4418825145e164c15e8c630f19020600685e3087e36dc2af83e5116e22ac6d883f880d700440108ed300c23b8c772806b1dc215b45ea897d0c92020426384c9001a055419a8c490f1a23444608ca91e3d055626481590a7214bc0aa415984ce0bfc0a882111b9230a20aac4c707ee13243a082670a7e02cc0c78f31093e00740e482f703f60614801408180d600844be864917aa3b8476980611dc63b947c68081066a0d7c624878d057e23444608f1f0efa0c042a28bd90a76219c2f340819f1a01ac0108fef04ce0204006815902aa0bfc15784391851020600883b10a860b1c1548ac71a8501ae13380211da63b8c7728a3f00d61d04264800d03aa020419a8f93087a3fdc34086830d6a25f43b3878d191a23444608ba119530c046aa4c8d8ece1e3446988d1110623042c988270e531ca44a5441581a62522040c4c9001a125c5c680b30a723fdc06a81851b8d01ae1338a3f0f52003405c87fb0a8610f47c9402180c200440408aa3082a01ac1ba80210e8227640b58f0e80430044040855f0042018420a806b06ea009c56a8aa3102600342ec874705e2150c3278f4d00e901ae00880811546157c133806b0e82131c29789d9039205ac17e8617198501ae20a8335002202042af854500423b847718ee5102601ac298897d15df19243c6453191a223044a18b27120101ae15f806b0a61105600880811546151401087fb082a204c658800d0bb21d1c130864f02e2181c341897d1e9e3b847718ee50efa1abe54789188103008403080810e822bbc4ec86af06ea05a478746af8022276426383f70e8a1d042b68f930d5e02cc29c8f31093e0f7400e8c578c9e01d2624c6490f1a303e46888c1128627e448046af93ca14fc7a68479085e1abc00b81c902d60bf4661837701a91abe00e86af0c1616ec0a580e105f92bbe04084c707ee1d144f280210ada0184008800d15de02cc29c8c0f05ee07240e7801d0052127c7984c0f898e1d0460783330a06035400d8cc2981f1d143a08d3e960b25044a78913129a1d2c5478bac95df14fc42b82ff1e9a073c0a580291b0210bc357418f8e8a3e640c784398592350a040c8130a7a02cc29d89e500c200440068439086612b42dd812f0a1216d2010c0110bae00842b08aa3110a3d0c7c58f85102610fc75e402193ca36dc0408021016614e44428ff6804302043a280211b6e0f744f285d700c214fc21e8aef160a3b141ba81d313b205a40ad4b058bae0bfc33789dc95df3e4c57740819b6e2794409800c80eb18240fe860480c3004404080b71dc63b9403a8ed3170e01845ea8ee11dd225f43248a8f1e3e2d2c180854513ca3ffc29e8f0d086612cc3a28019001a0be417e814b066a3f7c3c688d311061f7c1278592951f22fc51789430c922a3a030c075004a008c37c801115d22c440308b0520c6157c2b08aa30f5207340068cf1083a362403c4b0595d202dc4f28edb0a7a36fc4b287451b660bf2030c01116222ba403a8081170e009401186f90a122c142a2906315461ea40e6800d19e210740308301009e0492582c101004a3b6c66d85b6824b3b8c4a18ed3024a23144418593160a2e025c3c9271f5624825c0c24f056606c2582c76712f904963c087671c8e344c4cd40758022020405b80251dc63b940928d15160a3b845c08335020236a44be89430c921e3446888c100ea3b6c78684530b752e0605b87fb010e04442d88fff0a7a3c347a684330e8a116400682ff02963602582c01100422ba41ee8b0496232ba405b87fb15dd2c1657485d70c9e285462b816915463d7a574c023004a2efa03ac5450abe15845518b270f022b5403a8901060209840ba829295cb02dc7ff853d1e1a3d343a0899c824b00442848025024a395255bc2d917ad020605b826706c2084417f88570ff60be40408aa318223f04006896502a23c346e38019066529c60128442917b22f47d7468b9212243c34589069433) (ReplayFast.packedGroup 6 0x279467d41c3867e070a2b0c623032205448028028894718a47de81512009106e7fe89011472239a1ffc6251ba2188211ac3f501232824006404b804217543fd804b02d60fc45048090809700843fd816b0c6e1754382804b0bf62f441ff89db0c0e18140b4823487ff1fec5c6800d04f30fbc1e688aa80971fec01086370baa09e402580b70052164c0c588130a7618941bbc3ad001909e63fd8b111b6e00a41ff800c82d700845148a1b0a1901962ea83f500ca285204bc48509021882040c62309121892032c8810c49012e29f8b5508aa2672010c0210022160c0328d0506ce1e5c5098bb10096141c3ae87610c9a194c4f984a30dd216d42de86ab0ac212c409780970835012e00880210b06019444780110042160c03280810f2e34141b38bb1019a05ac4f986e9090a11fc599855f0ac22a8c025816f06ed05ae76983630b061e5c1b389f30dd2121423f8bd50d562ccc4a185450ac22a8c480897b025e0c4c3d685bd1aa213cc46288cb10be20643e481c912c205ac2a184b309b2016439e88ee82d70cd417982e902d5072641a8dde82d70df4116820102ba2bd4759827881030044010858300ca3414040816b13de27ca040c0210022160c0328d0506ce0d945d88797039200a4242847f1666184c2af85611546132404041c985a220e20b5c0110042160c0328d0506ce2ec43cb8d150a1227cc374848508fe2ccc55186130e8a131c4ec852f154e05ac0e48d81025a0bf2309c54301720bc410587468beb256c4ac45e79a860aa22d9c655159d15b62b68f1c83130b1c0c443938036157c3094021802200842838a4f072516c608085bc80f3349403c83748b5f172c33145ab8866119a2d4c7f519e238ca2c9c023004e27640b487d28adb3ea44a5439387261fc21ffc26d19aa1ab21c9c02118c20042096cd8b01a9024611a83ec806b09bc53940218022008401a809107fe1cec48040358022008401a859304c20c7c166828f025a0d343d280130caa15b2096c31f13820e4c0969072871b091c55185bb071a1d7a2c9c021002200d42c985a78caa1c7456780128b27004464386470256004c2b6c2d50e5e351a298cd8905d2185c22c853e894f1c7c20ac5a90eb90f763b3878f06632a145d041e78b5e1d7209dc7671b9900d601080110caa2b3c009813b0b021614014823f006a0b3c3b281b30b52089c38f4035804200446ca8655159e04ec2c085850052004c01a8ee503ce0cd41ee897c83cf08fc2c285810caa1d742d4871f0e4237440f981af04da060e0fe8176827700440108655159e004c6ca813b004608fc19882cf036606d4762818302de1fec0f3435595463042198c021027608fc01180110caa2b3c0098d95006a3b941aa83351a4a3b1419888a7035e05740fe8aa3003a1ac405986131d3a12cc1808415134225bc4af89511336249c48783c30c5e170c2fa4355804204ec11f8023004e004432a8acf002600d43ae835501663cec2988bb501aa129c6e88709035e07f455144a78e3e16bc15182f70e8a14ec210897d12ee403c2534531847e004432a8acf00260cc439086b50dae07cc2d787450a761084293c97d094f25e44a18901140225d21aac35508722a8c30b89f488730a8c5c1853c86ab08fc32a83310e42088c0f985af13ee0bea0f9c023004e088c6e882ff05ee06bc0598502827700845b2813a83cf2a8c0f3413b8022008432a8acf0026365409d8375005212941aa8561154609145e281f303fa03540d78dd705ed04ee01086550022009405b813b020210e437d849f094e16ec38b871f03f22a8a253c4a70b5e3c3224fc6550eb910e6008802102760cd432a8acf1b2a00d4772849f0d4210e4826449f8022008424f813a87bb24641ee8960893f2ba400880210caa2b3c6ca80350eba1d7c24f82450346067c551904d13ca3ffc6df87410e8a25940ad449f80220cd405b8ee50e4216bc29e8439896625f420aced312320f744b4894112ce23fc2e18ab287bb250c480863911cd04ee05b80250caa2b3c6ca87fb1622021c37d81110eba16c42d98fcd1e1a116438b407984361c7a01ac011006a16142c084290042191c5678013096e00a411f8a6902761584059807906021fd4137875d00ee16ac07540798042004421480350b0a16043238acf002612dc0148079047e15cc4be83dd1a4a3b1419881b30d0610521eec021002210a401a8647159e004c25b85850b0200a403c823f14d204ec05983dd0d0610e220ac2b1082a3ff448c44398ae62b3c4be8029047e1d743af85a905621c7c11182ff049a10567708ee5082a250448b87a3067e1cdc54044159286240447387a31d410f7611f86470e4216a468a40798d3a175c5ab403588520084008803500f2009c1ba84a50c8e2b3c1aa856115461aa41228bc486ab16ec79d812f0a7a03845d74079804200d403c42a393ca073c0e281e79822003203cc01100f2191c5678013005208fc534813b0ac202cc5aa413b847e191c354801d066205c46e881ae80f30ee434e8f4d1eba2a9c1ee84a70b6a142459940358c8e004401280230eba00d457286fb0ac216bc3548716806b0ee45748b111e9a2a9c76d402180220084048806507fe16042c2890106aa21b4008809107fe240401a806b802612da010c0210fe1013616a8fa6806b193c095402196de1fc400880351546)) (q (ReplayFast.packedGroup 6 0xa2c006837706aa157c0e28e6b048e079c01483511536049a0e2c04b0042018431e81a513b20a2c006835506ee079c0e583ad0389079e31e823b03ce2a820e2c02100c218f44ec804b034a0a2c00683551e42188435a86dd039610845a880750a4d069631e86d1046606cc1aa81a483670734350867a80c300845228060834b1d7428383f480c300843218021009606cc005806109460fd42838763059e09b40c38e370dee087460286a9034a07ca0d9c0210c860184025802113b2128c145800d06ee0e941d683ef0abe2a8c0e5854300461abc0c58075036639ac4e741b380961aac5ea80210c46087435a8aa3038a15144ec8f211e9e3b8477182a305ee0804126826702ba033400981b305620e2c78e877d118a220c40c90610626243447f890b139223f21c5c3711e9e25f43c0813b118a206413d8fbf20c10a8e0118ac50e8d0186010864300c101961368ef080c3008402580610716075413682a30d5e0d841a880b705fa0c0420586b500ca10bc2988bab1b1110be01083350016001c21785070ec60ac47698ee306e2061c0ad815d12fa1d9c3c688d311a220644608ba1117609ec21c824f0d1a2492217c2350041101e346897480cb00841c586af0202002c00380651bb2141c32f86070c0a14b40a485b7080e1892205c1d504da0e2c35780b705fa04040058a0d0c42188c6d9852d07ea052454e85070727101c2db438b96221922151c59300c3276401082a30c6e012c1c980610716102c4f2902f0052185c6a2440b8c72003421f88b68547012c01089d90726018420586af0ff60a8c00686a5087e00a437388b6881727641c5cae92021012e010804b0e8217842ee8cfb0172279414585430bf6009c2178570851702e430f89e480970084145863d07160f842218021051618f41c5826d0016012c19a86af1f260d4405b840b0df60fd400382cf02ce194a37dc26d0c7a188431286b50292054417e8301064e285c4be837120363b843c688d111821dba205c38b00963e4c145826d004218f43578351016e110c00583350df60bf40db814b02a218941fa863d0c461ad41b8901b1dc2102c4be89750f1a25e446886890b8a3662205c63d0c4618943538a9d1986102c38581ae8df72f445aa86b180322f3a221c38b0516008431e86d116550e2e010828b0c7a27641c586db012e18842a183f31e650e2e145804b004218f43578351016e0e2c79084431ec6150c1378421001a0eb431086250d6a149c20ec63d153a066c3af438b804218f41c589d913e10e2e01086af06a21072145c0210516009c1c587410bbe17842ee800d017227942a184570bf615c62b881d901d233c21c5c28b00420e2c32183e10041106e21e841a8b2709b4778802088371b94506438b80960a2c4ec838b0e8e3574006428b8042106c3a085dd0516164c05c861fa07e2b5220dc0210c86012c358826d00421abc1a8844308361aa4595441b80421abc05b835100463e4c13681d505fa357c20d8edb0c2e19fa20dc1d500421d7c158875d096609b400584371b121bec6d98a0907ea187c285815b128605744b0897312fa153c20d87ba8df71d74005800700ca28240c38169081e06ba221cf2108851ac602581550042190c02580210d5e107425189d9016e3c845388543075a275a20ec0b715d20034264841c8d5f0ffc52d8a130c451076790853d0a862f4422b843f0ae20034073826f0fea1072354c2290ded0e2e2648fec8097012c3fd80210c7a33ec1c586db010218841f98187001914be2a784d507e30f0c4aa438b8ff6008431e852f07e209b45558029016e0be4141875f05ae0e2c72143f18ff6008431e83f1001a131c1bb85fb12a60ffc01483ef04821b74267452f8ff6008431e852f001609b4555856100521b4405b885705f20bfc0a581510c4a0fd4354801901d22d52354c3331b8e194c168808713cd194e6888b708a5f1fec010863d07e20034263837707da0eb40e585430dba02cc31185710432119422e871a86ef14ec29e80b706ee0ffa1f8c7fb05462ed400680b313b2218a1f6c5fb004218f43128621001a1b746e884c703b202dc7908bd105f50d261f989b6851733ec010404b80422914025409191ce2ac4480404b8042012c2ef85e11d79012e145804b004202441f887fb1412276470083ec838724644a188350385024679b828b00963de401086530a8a1aa43fd8ed31dc22f5470e8b4b12ea231c44b809107e600344eb8ef1096614bc17f81b712f625545a3834912d5024602580210ff6009c0128091098e219c70083b28d532af45e046538516194c0138025098e219c29d465380420a2c4f2800d0c860f82281c24f123110e6483824f123d0f860c38080851700843fd8cfb0ff6012c010828b157a0f8432082a309460fbc4eb800d0e8e15842978d170ded0f86025828b157a15147bc8f3707c23b844ba897b12aa18cc4b08b4707861ce46ce43e180420a8e5888d4500510a2e3fd80210ca60f84320875f09460fbc4eb800d0e8e158437b8c8f08720a8c05982f70516140a251c6250c42089c37b43e187c20fd41d684c70a750f86257804b0ca61aac3fd802107c2131c29e80b70052190c0c5862487c300844eb800d07c21d1c25186f708720a8c64780b30a720bdc2338a908ca71fec0108b111b6e0034324c6ad0c731b9c01445938042) (q (ReplayFast.packedGroup 6 0x13b2136c1f3004608a46e8821d044600d43cd8bdd07f209b416382ac84db004c2608747049a1e6c026816f04c209b4480800d05121aac4ba838b09623a941d9875b0a6e06ac72d82fa87172f54774874d002613043af81af056205740bb8e5b002e0bec039852b09de0ed42fb8887103e250c172c31304f50a2632783d300ea27f20b7c01304162f5435589750e920b941678ad7035612c40b782891cba3432105c64f096e326413841f387ca008c1148dd1043a088c01a820b0d5601343cd87431ada004c257831713960bdc17f853703e62b5c80e8d8883e7087411481f31ade12c46864317841625d43a4801317aa1d0c01184c105ca0b3c0d5814f02de00344218e5d09310b96497804d1e4e2404699838b118e151459289431d960acc4078d9f013e013c1724035809a130401a83170e8e26ec65383ed807e0124172854507160f9628083e18cae1d721c5cecd1e4e24e44978f7512021d347ed88c711962c943e489431d962ad45c08337167a25e40468bfb11d50b9626082e51a190c5e0268f270f3615cc570835b002610a43278b07035e12dc497875d056205742ff817109e63974686804f120228846cf8317102e3e0c4a788f3132220ec70543179442367c40e8687062d0676260875d033a13b2026c38b009a0f362c58a5c872f35f41c6c2d300510e2e026858b176239f21adc64d144d06c63a681b0847b1aac258404d85a6307416a8cdd00520b541ad804d047a1e6c1cb80e1180d0b4e2c68d7e857b1b9c24a42ab87ea0ffa151c18d058e0aac5bf42418c86364a11dc6e70d01064e0308c1b032508e6005802907ea1bbc601419380c2064c2c58021005206563778b608327008403080b914ba00a205cc3651c61027637683f30c4101e652e89f280c30084025809d0bbe17842ee8061016e043c0f84061817201e403080210c7a012c2ca84870916063431340b980f20084030863d013a177c02585811a8238841fa86dd032a189a03cc061053e01e401080b9013901e601080610c7a012c03c81931c4101e6010804b00c218f420a858100f208e40148035042e2a8211cc02119f60272030c15100c107763218020817333ec05c85dd0bc21d0c0258f1b03b9087e69d891e83bb0dd412340618042190c025823903ba008404e85dd0bc2177c3a1804b043e009c245800d0c4e02e4123806106e908e6010809d0bba17842ef804b0b0235041fa821f843e296c3548626843f08e40148627001a087c01a423985a6088c01a800c83e3008c15e41938dba090455088a70b5a3fea0a8ca450041052e3b38b010f1502760108a45009615cc010809d0c7a079c0f8800b04da2aac0148585016e043c0868bb720360bfc24b856103260c040db814b02a21ad431283f5047636243538ed3047225d458b89a484773d3c4be823986e23b8480d8a2311a223043b7877f0d0631520f8c0210096027431e81e70ae6276479081f10da206cc60080b3047216141c5800d087e328c33c854517a21a0c5db826712fa406c3b38f4f150e2464540894284731abc151802883e3008404e89d91e42012c11c80230b0a02dc1c5800d03e20eb465185fb17a2076467e41f18042012c04e8239016e043c6f383710c7a2764790838b0b0a406c7708f4f03ce15cc310862507da1ad42a0842118a610744be8a2311a22304449907b0ede07c478e8947120a28044c742398c7a079c01485950dba086425341e7890e122c31041cf934e266c319895e813b079c0258021013a1d1426385350472073c011810f05fe125c0a886f71785073e01481cf05fe1abc11486411e2108e64ec809d804201940108643013905ae10f82230c5102760f38021047202743a3826f001a05ac1f783cd1156128a04ec23903ce012c2ca823b04723c8402580b7021e0e2c006843f19462af45e8867905f21ad413380210eba1d7c04e83ef05b214321c5c10d021e28f204ecee30ae610fc4558ca30a8a11841f2809d12f63d3c1aa838b0e6a1d9c7b5438b8efa0dde3c0868d1e390d561b888bf145e288c4be423b8472079c025802109463c6c7708f211e9e3b8c0f3804b0ae600a405b8de7021e25f41b88adb11a22304216823b057b275c123cc8905fd08ee5ea83ad194615146f1423980423c8477181e7009616141ff86af04720a8c1458ee1048e00d4658800d074a1814341857306e208ea151c6e703a61a0401a8ca4848f012c2c281e7005206241234219843a0864311428b843e088c311424780960dc45ea8ee11e423b8c2b9823b92fa303c56d41e780960084243848b024f190c310404b80422914010804b0bba1d04093828b19f5049e010804b0bc2177c3a08025004e003405c87fb0a860dd424284810c86189c030c2a10ebd012e025802100c2049c31e86db094a025c38f871703f22a8c2dd85b50a7e14241c68f3a824f0084321812700420f8403041c38f3e33aa093c02100960184093864313b2008404b853b0a86157c55180b9001a0fcc1d98203057a0f92093c02100c227640258127038618dc35584b106923e420e2cc6512f9070e025802100c2276479081270102025c2a180b9001a0fcc31086b502f23b8c770818d06e21d1c066824d038625f2093c41b087a1b9444c89d9154614ea030c04b0042018431e8127000e002c0d2c75d0a0e08d2093c021009601840d2863d13b2) (ReplayFast.packedGroup 6 0xffc20e8065006a00843208ad6883b019449787fd12862e2c20e8337097d107648e88f7171639bc46e833514a50ffe01a896087c70afc12f8e3880cb190c032439b80ce13ba121c2430a850e2e0ec846a869304743c343158572367a185c68d121909b63288e7a848712041d6841e847b1da433089ff1e3d08e634388c7112e2fc204ec09d0ccd045e08b8c0a846b1134224859e842f242c5d6890c838f175c03a418b898214f464f8d0c82d7335c1ef867d08b6085c38d414d861634dc18a412784862ef204ec7330cc9021630084b080cb1bbc0c58623009b10b431340499e5e24ca023c5df069200a201fc5d507a6204c8084035807e14046138034807f00d4026838b009217743718065010a162c2c6803f00523cf40b58c37008e19ea042c6e30bba3adc22183e307ea049a01fc04900ca00d426089df0dc617742c5858d116a08e42778f9b007e3292032c0350982277c3d48b6b04de071c00689e3177d01261c58035009a130425280850baa18dc3a38065013a0f4c0a68443083e012411a414d8b161634155409d898201d43048e5d050a0534277803f04e1019626080350baa1d1c31b80651e4209bc00683d300ea18243028e5d03360844277863f1b1601ca042c38b006a013404e839b013a0214252838b006a130411e8eff0012002c2ef8f68847b021411e809d071600d4026858b0b1a00a4377836c813b00d41368a57010a335c01a84c1047a0ffc05c8eff0bbe02740e543ff810a08f4260803500ca335c2c5858d1e7a107469a8e8707fd10762b18d9b0d5612c41ff426d806a021466b84a50eb613841e68c1b1a6a3cf467d83fe810b0e2c01a804d010a09b41cdc63d0db20db2136c26d094e00d2136c08520de12941c58035009a13cc282875b079a2f54793897b06da1ad4377826d0a8a00a42c6839a86db0f343cb87990b1a0db4112841d0d5d09b649c826c895f247410589048237046c1bf44a78c861d72252c41b006909b613688c71192232c59288790f9212944a38949127e18cc56544a592e6129424d86ff0b4a18cc08e88ec894b24544718e0b1255128e1d68bda893322846c7449587ea1882221c6ed143d10be3778796885b177c1fa4085810a00d40ca89e2883b189c2ef8c74810b00d405c83cd0109106e321875e8417093c189820a871700d41c5858d0b16102e01483ef86d239ba134c2691de10fb60c68e8e871700d41e690450f2d0b962608cd2855b0c4c5c042118a0a2ada105ca671aa1071e26081c683c3220c37941c78b161ba421e8a1d0a86178c799419d8bae222207ac62d1b3903ce4608f651b7101a628084dc806b00d407980f51bfa0b1c3af89e300d103ce01a80f30f8200d207ac1f307ca078401a804d098203d40e3879b0f2e01a419a86b50dd61d743af836d09fa0ac40838f270a8614f470986690cea19c42a2856509c20844733819d1296253c4948947127e2524316876d1eea126c3468b84833b399c793832d041608b4100815d055a3c547d78f8f0d1a0672156ce19118a232c40c87c905ca2782105ce671e4e082c41d883f11822c9449b8f151f5e3dbc7c7868d1c122b22105c9e106260df20e3c0350b1616342ab8583009a07cc2c6813501ea0cb41f28013006a13043ca836d038e088410d85d70e8e22d433d86810416221429b803f01d5071e1f2804d128600d43ca804d0b1a0db45fc8cdf14b6088410d8013055a03d42c181e11e4e0fb41f781c712ea09fe346897a838f004c07a8e671c3200d402684c107161d7c0d5862b02ba05dc0fe81c709621704277804f12ea17c4443881f0f9227840e4827e8717004c07a8e67009a0784793803509820ac43ad81af02ee07f400d89c707be13bc027838b1e7d0fbe260852b116a138c3a185e31ee50fb673384c10ec222cc158867d0d06011c27484ed0a8a013c1f689291b3e23ea1f6c38b033a3e3a1c5ce19118a232c40c87c91b5a2782156c4c10bca3e843a388b5008e32640a68d6909d103d601a8705059e2b5c3b08b0700d2162c2c683f90aae13045f1804d0b1a1e541b68221055a03d418bccd7008e19f207ac8ab01ea0032156ce5d0a5222d4271867d0e8607f482741e1806a27bc65d86d3150616342c18655099e08fc014419d9a66364447c404799ae011c3404035809a130401a858b13de1e6c3cb8335090a14ec2a185451cba15740f083630c260ba41798bd50d560ab473381f31e4e327c0ce85011286240418981c91aa2231446388cb10322c943e48ecb06fa2bd41168e2e855b0b3c7d241e1806a162c02689ef1bee01a46c94035806a078437a859b0f2d0a26282849e83c300d41448ea703c21e6a144c035010a00d402684c102de2d94668828786da1e540838543083e002400583b1165905be3cb87990b1a0db201ac16f006a32ec3708eab04361954267426d9c1a1e0c3a4893482df13042ae906f0b063d1201ac023006a1e6452d81f304360da41b2833509820a1c3a383e504da05ba143c33506ca0da410d826d07ca0c5a136c04d098209b43a389bb07d909b6570835b125e004c793864f160e12dc0d782b112023dd40ae874d1442206c40b8819164a20ec4628943085a2f4c7764035806a07ce2828ccc833b1d7426084ed033a08f201ac223043a008c6e88229098200d40f9874704da14041ad875d0ec21aac2588ea5050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e647284b511d11636324892f12e6239c80d8901128624642c68a808973241447c84b911f524462d4879a872f24441cb892c92471e64087879691ff00a429686e10f2d238e80d85f691bf043c3cc40838106003245dc345125d229647e89c911fd21c672a801901c631ca37dc6b502751afe37d88e48817047415b86be822f168408b859e836b17541678173081606d40fc817319dd10b6216893e8feb043c29647938c9e2b5a364c19b0d9116a62c385a88a2b14542d2473f8f3621c43cc4703891614b22d1c5a5023a144c2d146ff8bae1a7462146bf914a16922d4c5890051055e2d487f502ae27522f0c00b0bc239ca322cd3707050676280819c8b6b1c342df81030b6911a63228d92882f18b435f84690dfd0eee012870287331edc1dd87b8865b098417e426f8da61b445da869d0cd21b5c36a8029065a3654083870b0e0e19ac1cc836f10360bf40cb826104de060c006875f0eba103e16c81af0026103c20b85308733040438583988e13095c39f8bea87330b541cc43578f1a2a14699432d8202043c38386b50d06185c76d87090f260d5c1b084a906591e4e7248301066a3c6445d8e6718261e4c5dc87848f2722fc517879312f9233e4bf87a1131122ee193832b06dd22d63a0867b090a19fa459c67b0d02116422048ab8f2e1e645b18f7e914f1184276435f86be349a37ac9950e9e1bd2450c87510e6217c4608cff1be234ba44dc95d12ae034c4ac489395ce23f45c58aed11b51bd64cf89590dea2652447c95d16be2662443c2fd05ee041c1ba488192f624044a187b118a118063008a8090e3122c828852c8b4b1ec424d85a490db06bc385862290cf21ec4ba486390f2312a42ec7a10aee29fa421c56500411f0627e87c109d631f47ce483f849e26c22b6c3130ad920e677090088a57217c79b852b12c120c66d2881f94ca33fa40ec4c710c5206e0ea8a30902315246728b968ff71314261800d0e820f6413647d38bc2064460286228f83159c74447bb8e8a35aa3d2c99b131615dc4c0479597ce24623c3c9310efd1bde31180810ded1e0e05685408ef339ac1a883948ee719542828d9517910f063a783c08edf1774679475b8ee61de44be873d806a25c239cca03125d1cce2bb8b9d0197084c06545238a4616d2392c5fd0d0119762a487390e4a1ccc46088451bc6197428f473b9cba40c2109c78b04261e3a39bc49b0f5615244d1472f9ae238ec390c0290b0e37ea38ec2c712450f8628383e08e37337c3cc848b0f351c6609a80ea8e07009c1ba46fb8786238a37acae710ba2d7a373c7ab0e921a345cb45a5823a13ec2d246c98c76175431245eb848a12aa2b0c74d067e0acc12785608b07097c6c245719c9a3032291c0e3025d113e1638bd684ef10943648660819f130c1e984ef0c2e182a001c8c1146a1dac25a8d2f0efa13540f580cf089e1f343df80150fce212444d85230006017413b85710b062162001c003006217ac1e44523946a12d426a844f0ed621141e183b70d3615c402e8031005e216432e85228ae328d426a844f18de15c43da4085810a41ba36ec4fd19c517fe2ff88c88d532f7c7bb46a786022bec2fb44a390e22a5224ac4a319f2025c24a46678cce25ca338c2bf1575199e2a2854912e230447af466592fa00d43144653866a0bdc324cc6b174e3e8a320cbeb125d18e67f9878c8c6b15344b846299d72258230fc95507863aea309c63d15ad180646b85ff90f217de473897315d6250a2e9c54d128116f618287828b5b367c7e28d0e8b37215c6ff82f88b271d9c5a58781088e031441845918ea209f22c6cc451959162e1f383e91369160e67b85d10d3515c60f182530d36174c42c45618626331a2afc5dd0aaf190c1514537821a14b229ac5d514c226b41ab8a128a631d0c3a283b28a5b164401a85948a573ae45d484d8885f11fc24585bc879b130c65a438d859a302215ec5d50c6e020415e428796f22a1449e41ef8e8a31f20eec82501e1054e0a987450e86020431186e70cd2328c01441a583de3a52032c9410f5a25b201ac1dd00ca160c3cb803500420f3482281a483bb01942c1803500420f34217838c834b0774032803500420f340d28065006a064c2c180211c520774682842f0f2e0f3456b828683bb00d40ee41a5898e13240d245278d42233c38c44a582ea181a205c63b10210e5e46f818511f10db61b1879a84371a4c684416f82da04e2032c03500ca05bc01083cd081505be2c68b5a80cb00d401083cd072e00d401083cd094a019431e8a57165e1b641b6858d02de1e6452d821b1542103431340659daa0192252c035032510763218ad685a70eb41fa4065806a008403284c9098e00342528a0880cb01943cd852706d60b4c01a80210f2e1b8c52e8193083a0a1c382852b0a1a129a295c6431515149e01a802100ca297420e8028894b00d40c9806515521e6c01087970dc62844083824314ba131c1fa8c5f066a2cbc4bd8705097d120615a81b0847308e46d5441f816e107a235c5d50c6a1882226c5fb07563a52224c18d1855110e59589d8885b0474471441d806a0084032842e87ff0c1474942bd8baa39c2032c58b0b1a019401442258bba190c15e4065806a01946be802080cb162c01a80650dc20084755863d044a086c52b8627099e1034550406592f600d4010858b0326) (ReplayFast.packedGroup 6 0x2e5a056c08106ce0d9439040818f361e6437585a880ef337c746407192320cfc4a140679d8625a2025c6a50096019c024807700e2004203bc0490c6e2894352804b009201c46d485d7164618dc01a869d00ce3b9c5f0868314361d74254850d06e219244be8279001a05b454e8409186e1ad46608cea80e3175c2608071137601da024c5d7009202b426086a5009601c41528e5d00ce00d4442863719661d1c040815304e202c470980b30b2902ee42f881909ae2a9441f40ad80ce012405d8a290a1a1a7401a8067009228a40258ee70d0602ec23480ad02f225f45f08cc106e236a43be88c5104a240448c892f11ce0d1415a8640815b00d434e80490bae1a9402586370102019c7738683044a00a413c846906e222140568da917c20af431286b50cd2102413689d91946150c2a2857312fa2a1c3c54081887a1b9439280808177254c02440b3910a02b43c1853d0cd231d461b40498d3a25ec010869d00ce012c35288850d0639740388977006a25f401a8ee717c224bc3aa86bd098232cc05988d111aa23045928d8d0092369c47e40b389821e2c4de8573119a02c448c8f03001901de05d800c80e3130421f83d30e75019e3528aa3110a175c033800700121324058853d1f921f042c280210c6e352c15540678d4a2a8c2eb8067001a131c6db843f1c421f040108637051608ea033c04b006a2214351807700ce098c0b68d8305a20b3415f836f0166008403886dc816705b413185d70e8e18dc3e984c10322308c043824b0246044203bc6a51546012c44286a30bae26a405686dd004218dc0a987470a7202cc3728e810101019e3528aa3110a175c03384c1004218dc0c8853f087a19a424a8b29186e01dc283814900522a740918392832316142c08533016700a40e8823a80cf1a9455188850a823f246908669005201dc01084ff00ce1b7203bc00b03220af2033c88501be1a945518fc90d461a7403b8cb309fa3a6a025c6a5110a02cc18a81930982397402584ff0dba1f040338d6f10350d5e24b89fb1419012e025888501661a942608e5d0a8226e421f866f13ae1fd417f404b910a02cc01a86a51c26012a18ac88501661a8c6c4881b04c22764236424b80521b9454b42458b7216fc2c384ac83ef335c0fb42378a9221720fbc8c31ac619e20eec1dd1aed073e536827a8387043c35741bf908e212440387d90f6a00540df8579097a152a0d1c06109fa127c039418b809a39b20c1c65505aa351c12485010ee6009c2674125824a15b41ee4073806a1fc4026c64315ae291403081f5094e140400984fd0c8600d476b901b12d617840e488350836013403981af045a060c4a888f5121e264c18a8313023a19120c1c04d002606bc11f85e1048a076472e8035106a0dc480d8e670982062c34181a30d62060c3a188871c32070c66b82e509de15cc0278b79050e234c46c877b10321f2413e84b88387177c29d8ca318ea281c31341a39cba13040d1418b802606bc1228e5d1cce13040c581a3803a068c3118e730c4a281c1d68ca2834733ec6cd839a8317004c0d782451cba08fc0c5886d08b2118c64f8c9283171ac401a81830e86177c443865303161ad43138e850e2d062e1b883568307188c739870f079e16aa039c1a3030605dc00d84aa809b00d42f0901b1cce004c5ea804d035e05743f08e5b02ee006c00b80730e86062c4438e19120226144a1407397aa00d480d8e670c4639cc31286b500120e940398d0d0a8a1df44628883038626944cd81cf1b5d070e5ea901b0efa2314441837119d6255472b900712ea18cc6d7418b806a3c6c01383711cce1d0c2ef8d9b0ca60fd40c5897d0c4e25ec2a286b5038501360fb824b004e0874026821883ef20dc5ea8035106a0dc480d8e67003608dc0fb86f70e86366c44386531c3225ec480897d12ca16b4468804f118234342a28b6c8393190c16381c892d7129c03081f502f206344808035106a24641b8894309fa00d476b896b10462094460901b062a0cfc078496b849e34044be4835906a237447b82b91225196e47d833f121d0c564a8890f17ea209a0fac50505b23472030c96b062a0a7c03041c999ea07d4556406192da0084321803500c23b5c4c4801303920b1c0c68cf5155a17840fac1f502ed0726480864906e225f47f989611c32250c0e488e70626016444f85ad103225e432d892e931325b44ad8315004226242838a56931b188c0cf871e9313239c4b0897312861e44480431582a226245ea896d006a0184480896111ce01644a18315125d26260108035148a3b8a1abc357125d2616413831303922c224b7c241004125b620e802092d7254c01049659a3e25e24afc2c71a392576058800c92b700d44be495385b2106a03cc0790f35087e3968757122a087c492481f9752207c593493b868a322a35fc69f1b522ac426a86bf11d9148e4c3895d11e6243449d84f91a0d10be217847f0a4504be097893d820239522abc7450e82155a438c15911e904be72a8871025d24d64a088e1127e13e449a493992623f6a49bc941128e2ac4470492d925a263a39bc76b0e6d24d64a088e111f628dc4a249339b520c4c59388c510be206457a9052914b24344528906925b24b44b54835906a156c47d492d91e22614695890a925723bc4c1898d1d5a2422494c3370e11249e4c184b512d1)) (q (ReplayFast.packedGroup 6 0xce0a4897700ca1d8416a890112ea170c1f080650ec20ac43ae862b029a06540a4817d125e00d43a88655019a00cc39a891912e225ec473894312aa12ec181868d10d61eb44628d0f092a220c02b815f09222082019cecd125e25ec48c894312aa1d442e180650ec20ac41e083e907ce1d6c3ef8859125220b4411803287830cdc18187510b8601943ae862b0eb62bdc064419582fa053470c417d8f321e5c1b285a8829b3a8c49190390051052603284a681931d64159814d0f5a1c2442c87df0fae05fc0be883b105a231440a8ab505c2209c13e80c903821a4c65c406580ca38a42c140ad8baa18dc36c863f186e066c79e8a9c80cb019449784fd0a1213cc01a897112c2239c05689190292240415a8d068293019405684fd12c200d44b8850712aa1e2433287391d9a24bc3ad897709e615341e0857a815b25dc27e8961006a25c428389550f1219940a4854d08521602040c54d0f5a291a032c08106ce0d9401485a90f2e1b7c4bd8507032a02041a980ad12860d8c3c484fd0cca36a428480350f5a25844aa88e712f2246431a86870afe0194480457f92ee1e4c2c0408181021e2427e86650a0e1424279803512aa25c44b088e70b1a25dc2a685810afe25ec323875f056216ac4978d070b731e4c48045ab96c624422bfc78909fa1994040850712aa25842c68977006a25c42a685810a12239c27985ab120215fc48845ab92f200d44b8805919fe217c46282630b3b2dbc4a14595885225d22c6ce6f1221160e0ca892f12f213f44b0803512e2141c4aa8ed71b5213cc2a68583020a25d41e18ebb10c2217c3e288c513921e144bd83090b0f184c4804583832a24bc28488e709fa258401a897109e636f41588d07083a24022bfc57f16ca25ea2c0c4f3020a219a2bfce6f12ee141c4aa808112f213f44b0803512e21e2433284f30d0e153443d857b8f2625d20cac079032a16a2001c54d000515b679982428ad3141452b456180f211f445543ef816e27021b5c63d07de1b645978a410e2e0dac23e80288abf0d646e3454b84be27aa082d01512e9010e0218105000d010e0218105001114e62bf83430f1d14d61898d2e8a67016440f452f89ea3eca295c5dd054907ee35a81fa8a4714146e744ff8a02309a26bc8ad0abd13263268a6a8293052404044c78a0a3102208c58320b61044262c5d91e95130e3958138897b14143b143418d8a0d043c642c18c7614d41604003946a000c67f4181900a060225cc3cd0e8d04a63cf812887ff1db41ff41478e9e051a143cbe1050d12be3a5852e89531e8450540d18eb20342058c6290161077615981dc892b09cc4c244698f12163211ec659047911666d4852a83331d4c0cc44178f12288a0e7c74d039d102e2e18416875b1e2441c439b8eae158211cc74b04710e5e7828fb684d73c1413543939e0a15ea0b5c6d702d50dfe3d08b90829b1eb40a642ad8e9a0ab21b7c7570e45048e1e6812286bf1d5c49d42778b9609da1a4c76d0b790c563a78b5e84371d2c10d42b78e9636aa0f8c0b503e10aae3168690851727647ab4047898e011a131c74d1729092e58a89d68463099c1af420b8dc62b8a05ec4c318f902be4df88ac801b02bc006406380c60032020c041001900f601e800c805700ac0064009801202f2043c009010d001e00380bc82a7239469788e8828b174c4a2411f910a22d2032c2b700b2082a02ac04b110a02fc34e86830bae1e4c070805500ca0244327811f12f604ac102890112fa3b947248144823f3b94724811f0a0e080c227897b120225f40a2c9770d7a250c41388bf145e1e3419f8918823f258480b897d12e2239c41880591201024603285d70d061a7444280bf00961e4c070865900aa165c3148da90c9e1d743978081015a13cc2838509085220d419a8e191d9a24d44988fd90f0e231445f88cb10be20643ef88290f920e5c4b082e305c20dfc1be8523028a03bc1178231038220343fb87d5023e0efc44f88fc80cb175c341869d110a02fc025879301c201543278429159e3bdc3ae872f015a141c41a89350f5a148c032405582a601543b5897080ab25845b7897b175218a46d480550efa2314463885f164a024463689431e6e25c44bb897312aa15e42ba8631077e359c56840918c5236a476884d9012227b202acba91b521df45b7897b175201544b98d23119221e457385ff032337d44aa405592e625ec464887917522b9c4aa8c6d12860154449415396de3c9a02ac8351b52092c327897b0322054c02a88c510be380a0c8cda9128a098c0c840559b52054c46288c71196217c59287c917da23a447c88dd0ed624cc3ac824f0416057470a80550c121ecc1da8ab9046213542ce861081c308443278a2b085203843c9804b0d3a1a0c14584f316de3c9c4bd897312022ee44aa88e71286126c1a4428b8c9e0a2c16a8764851725cc34e804b0f2625ec793828b110a298c1e980e105560af64eb846c85573f6448c8bb912aa239c4a1892f066e102a145c64f0bae1314261800d02d2182426f875c833b382c4a140e18c9e1fec0ce40d781c2035c40d427990f216844b94271925625a2136c65b11ed098e4a284b51281092e48288eb128e01642574191972e299449b41539aa22e5c4814045808a021a0a4cdfd06d61c82091c5690f8102ce19b89e8816336a44b88961155e) (ReplayFast.packedGroup 6 0x5d41e985d51ce6063448c40ed91823634341881706121d344c589910c6e17543038175175a131c0ae83d3131e23ac5a782b509ae2472033c0c700ce008446080ed01460b543af863d12f503b6063806700420b546de897480cf019c063c05f1285019e460806717523cac587406785aa230403382731b7a25d4051897b1a92169a051c79f1f59019e02f8789102e230403380a312c626044c18945018e03b4474817d0852246a076c75512c61db43a68ac70256246c32386290252261a063cba9018d028e033896100be230418484b51a5e1e7c0518c210b8225ec25a854d12ea2304184876d0e9a1e143418817146a191c3028607076a057426a8b4f09e60ac43b240a38f121d544bd8f19132a321c4a540678f1223043b683090e9a03b44b4898300ce249c3c28ee50d121a5c34c882b102e1db418482511842078c2e385ed014608341838cb881db1db43a682510eaa170c3148858818f233c587405f905623043b6874d04a21e8c4fc833d18f21a0c77a8a7d036e017c0ef85e9020a054c0ad80c712d200843aa85c30a2e258a063c7a3067a20ac3a688c113f2077c2f481050892094426083ff0ae629f404f8c790a8a26e428786831dea06dc02f815b018e114464a8379102e1db4184827305b619547758cb711b21f2425e84fd0a0a14b477780ed0b8621643e68039173512f63b184eb05622e7a224c05f0caa28ac4608bb918f1054e40b88c1061209442668d29113e34bc0a9802102b717740ad415391820c244bf85b302a5077e46089f90e9a0944415833d0f46325463c845114fa031c40b81df0faa288477a87ff0af5077e4608c7913f21a0c02f844905720acc1588655099216cc0ef84bd122d077e5c584bd12ce2ea40ef80208993237447288ed1906113a224c2b905660de440b88c1061209442668d290892237421485cc889316cc5d4898b204600846fa81df935a11240ba83a51871017e4608c7910560cf453e80c713f2114477a874d04a21e8c64a8789102e1db418484c9005e1f543e887cd0ffe20343f287ed0aea25ec435857b169e0ae402f808109a202a400f81df10b233041b8897511ce1424227457b827a05922bac8c113f231e4228882b067a29f4063874d04a21e8c64a83090eda205c77a84c90fa21f943ea87ff005e133402f82b9144204f413f816489931d34140813d12f61f5443584c8855f351c32a82d50492141428082ae8a2f145c42c44e7809e0a040ae81390c1a175c27345479e660bf2281c0350d06012c770877c851727641458c530a81124e24985750b3d11d62eb8495027111be651852d0a750fae1f5846f08ea147a264c7ff02c913164ec80e901ca1e0c21f8f728977157405b85851199129e03184ec8923002c2f2836887eb175c26481390e5610f40d283f5086e124424ac16902e200744ae8e128923175c09c872b087a00d478d8d590cf61be431b8dbd03361892225c0710f190fc681287a507e215dc0698982885f39240c98be087e3261c2bb899082df175c025816f1681078637381e111890fa61e982bc819f01bc06743e7809e38f21f0c06309d50f1e08380068783098435481d513a6206a1b4c67b0cfe121422043439f260bda150c7570f3e0cfc1318a85167108767a384a8837f06fc1e34201859e2f5a0dacc65043a015e02b8c6504021ad40da897d12e600d44b887970eba317c2b9850111ce19944b08547148a2b5c44040b9804e008c29680b8852b1e5c0e18798838b25544b08b4712e906d614a820112f6015c0e282a11e4e00d41b4897112aa25cc48c8bb912860d0c48083c10026239c2d2887311821b9c0da8974868725544a18bb912f23b5c189874d0566093c0e7834302ba3cdc4b08b45168e333c4ba43c1977225544bc8ed705a212f479b8961168a2d1c1da8b2112e90da614a897b00ae0714793803518ca1c9c332834392f225544b98bb912862c6c46488790b4a07d447342a1838a015c10086b50f2e1e641b4810f0ebe00a415084870c4d0a565228056851f121c3cb41158686045474f427d8a8e223a122c863119108a62798760844f0f0c27c84d4844713f4528421d806625f2100c64300ad069e2a48944832b099c51f84c11f1a32ac7b08f33046215044dc80291b7e2cda0bec309030905d631b8c3282b71b4433d414d8e8a13a2067c0cf02ea292c276828f07a62e8a067c291019e0a52000c05f0002313a067c743019e2e8a0a4c5db098904be0c9892e819b0364021406581ca0bea02bd05712f100ce01980651a2900ce0198065029100ce1f0803300ca015c36c86ef0dda16342d48029004a24f202bc03300ca1d7402b879b0452033436f870d0b6200a2066c0650ec20f8401980cd05aa04bc012842e80af01943b083e1006616242d486eb0dc2089c11180cd05aa05340ad890100ca1d843ae83e1058e3ba476b862b12ea015c4b083f117aa05f202bc0650ec21d740d382c71dd23b5c315897517aa05f41da84e90e821d1402b417d8ea23b34281844a82b700d4259862909d613a47168ec1048905361f080330b521b8403287610eba0b1c76681a705aa1bac7748ed704460874158862b12ea15145ea86ab1cce05342b3820106021e144628883103217bc48083b50a061f7c59d827c829b3ba44b0897b12861eb41f88d9c806701940198149859e1d8202bc15b0799))) (q (q (ReplayFast.packedGroup 6 0x23e2eb872b0c1501d62ea813880af1ad463381b48047130401180b703e2002c04a805704c2091c087854307621d1a02bc095012607c40058075097602dc260803500ae15cc6f3808f03b2234446081ed051613a20f6cee12036399c2a282c083b300d41b8897d1dc2406c69c818b082d023e0f8800b012a02dc0118057021e091c3a18075004a13042808505011e328c27083b3009a0fe2047c09503e20094260852916a213bc0ec80171b9d015e05b8095006a25f477080930976406c03a8e6703e2009426088cd0a86090c2a2856516a20ec47c68371011e041416088bf03da141409b8111066a063c68186b500ae18f45ed41ed806a25f426084a509d9023e0438505011e1d8204ac1f109822ba421f85e3194639740e68f8b03fe33f2049c0b706a202544668e130ac60c8430e81ed05aa0e42047c093011e13b204ac32506a20fbc0f8800b016e1304081833319460a2c21984ef09d20764735861d002e07b46e78095071d0cce0818351016e39742b1861d03da1de2192c35103e202dc260843f1946324c72e81cd0c390b06082877c83e302dc1998e13006a275c42b835103e20734160832506c2042c260897d0f523dcc252c04f1232107e2378942866707c44eb84c1021e04344e58333194507c64eb80b7004a130420f810f05fe404c0f84333816e0be442b8437092e131400e41d98016008c2608e5d03b2328c2778cfd08660394735833280eb02dc01184c1102601d472e8e131946043c18884ef094a10cc21f801d03b2039467e44a590260af40f8431189820f4c15e8ebe80eb02dc260807507a6275c15e8f6310ad01d605b807510ae1d0c62b40758982043c327802500ea071c2ec841e8143213442582ab02be005405087b682370c4408d4475988e25da12cc259184903c643488c511a6148428f8be70b25034615980f1104a0342237c39b1201060e0c18d4705aa092436b85010ee5114632f845709211126019901887bf1ebc4b9434782121c0a1a1c681090622ca186c30103850c1e3b587a10a922e5c3c0851f0a4207ac22380c51af10b0601180250686221a157c54d03890a962ee862120860b4c45b4295925e33840a2c0a911a104be0e2897a81db112c46888c1015204bc147814510d603b2147c37716950a0630483a51429083637389568413190c0f1c6e30bba078a0f4c6e712e9078e310828f0529077e0198bb10f361e5c79381d786ce1b7c47f41c38ca205cc1468743061902be05782c083830f2c27441a79776010a0c6c69d02b505c62eb84a48247181430383db02d205c4091801c82fb21fc45f85f10efe05741808ef882cb193c208413d8bae04e2076c9670a9a2602054c16b01da00cc7f2876d02ca230407680a906121d343c281050d0600cc41586d3027905960b280ec82d703b4460874d0eda0c243c08165806604ac5dc413d827a1e5a0a9c00112fa04ac054882b11821db4184874d00662ea43c28b0f0d0604140a98a830da61e6419a810f1dea06dc33d867d0bc6120c014844108a63a620a9c27f1bd504f63cc8335021e3bd429681b7090619f2095c03501db00044be40a98002256c0548970818f079c0e140a9918200044be803316de25cc4e2894280cf0b545eb40018002031c033805f89fa00e616a8760803f13f461f400192e603b4033805f105623043b683090e9a09443d0831b1b1a1e0434184510a8a00042f4801f02ba07a45ae86ff0faa1ffc1578165034e04f46658ebe803f03b400088c10e9a1db418487a10f0215146c6868305b628b4033805f102e09445a78281009e25c415888a91a1a0f6c4a18647049212aa000c8c10e9a1db418487a10f0215146c684510d060c6c16d8a2d01da1bf4033805f1056205c12881050cb200044a489811af207a464a8281068a013c48f8d0d09620a0a000c8c10f42363408286590e9a1db4184878108a20c6c16d8a2d01da019c02f8209003e25143ea87bf101a1f9c000815d055d0006266882b102e1db4184874d04a22d3c1408001056a365448d401f91821e846c681050e9a1db418487810a8a1a0c0768067102e094416d84c10826007c140804f09de13ac258850107be335c0b58eff0032006c2378c931946122c6e181d7062d007e46087a11b1a1a0c3a6876d06121e042a2841300ce1304104865908a20c6c16d8a2d00be20ac128815d02be17b43ea87bf101a1fcc106809f0a7a15cc01c8153195600ac054801f068e070477a40398e9a0d141b78ef5007204aa0a9c2af122503b646080ed014625ea095cce9003e02a2076c8c10f123b9c6c686830e9a1db4184878100ce017c16d80ed128e253c4a481a7175a0fd44a640ed92e603b4460874d0eda0c243c48ee70f0215146c6868300ce205c12882db145a3fe432789710982139c27783db07a604ac2eb84750c0e2f9478d85508257019c460874d0eda0c243c48ee70f02151416d8a2d0256193c4b884c104a2205c6c6868309ce13bc4158f8316fa027c75f412b92f60c243a687891dce0b6c4608a2d0eda1e042a28d8d0d06019c40b8bad06121d3412882db0c9e25c426084e709de0f4c4bc81298bae0a92076c7891dce019c076897512f6019c184874d102e175446087891dce363434186370c0e05745a7825105020d6c3b687810aaa1144266882b175a33642a987bf100e1f9c00082b50c6e) (ReplayFast.packedGroup 6 0x1e240268c12816f006c2b980730022184c0c982cd0bba02c45d1828d02ce2d02058c44d1b6d0296343876b112a23145f885130ef902762eb80910c0d011e0238e3c80eb0c041828e3d125e011e1b18a5f019a2922013c261125d006e2b983b10036009c4bc8a831826011c49781930eba14041d14047804e25e400d85731506304c4be83b112860dcc16d833d1b2a24641b8804704ae1ad43688e350042234426088c1105602a43ae83ff1202141405b40479286006c2b9802712f22a0c4be833d0ece0ec41b9891906e2095c5b28901056605ac0238823107623444bb8c3d16ce03e423b817f0fba25cc1cd87eb1c163322023c2db06e617743b7852702f217f46f9815b031a208c34180f2804f006c6ca894300ea00d44be8027125e0cf400d8b650cb20ec41b98371008e004403085d5145236f450d80b10a1a2ce435a846b081a2632023c075006a0dc44a1897d004e24bc19e801b16ca19641d8837307ca07cc3af80b1167234b435a818b12ee2c7423585d518622632013c075006a25f400d8b650cb20ec44a183730ae6064c260802307ca07cc6ca837112320cfc7c0809d004e02940588b391a5a062c4bb803f186e204c023856c816324647c08943067e0dcc48086cd11cd029626087690cb21b6c2428d030a7622fc2a28e5d0ac60b0428185ea813b250c48c833f002619641b98029047e133c5038dd11a0606bc40a815d1bda240203ac01b0ae6304c03a81d7125d01d600d8d95123225c45b283b112860cdc3af82b105b23e044b989e911cd006e1d88d93076201d400d809d006a19640da837f12860dcc48c8ecd0161006e03a8659036a250c00d892f06fe0ec44be875f012641941638370813b00d44b8860f00ea19640da801b125e0dfc1d8894306e615cc3cd8a5d066a389c48c80c91b7a25ec158809d0e9a096204ec76d1b72203c2b888c5118e1474052822f104a225c04e8661037a1cb42e886410f7a0602064c30506e625d43a485c5101e147411e40758ae625e406480751686304a03ac0c912f225cc00d892f06fe0ec44a1803512fa01d47b2875f0562381c4a988e6819325e400d80c918261fc40e38020819325e44bb897b1286006c49783050eda0dfc1d883730ae600d43cd816512e22ee419a89190e720d2456b88c51196240440c87c90e9a0acc2d68eaf039e0c3c017851b0f66032203ac04b02ea01d451483ef1b790a163c48c130ae6307c14242e3957a17ec2fe8056850b1db4171824d13bd08e600c8ec7086e2b647408ca2838f012c1fa401b86fe0ec44a183730ae608e401a819312fa25ec260875d0a02255414289790c2a1ea400d8f610a8a13840e389750c661d240698b4b12ee231c1528b250d6a2b2c4b94285847200d44be875f12f60a141638918850b1ae4150825995ae240211cc3730ae6304c2cc80790f361e5c1b6836712323b340ec86e912f202c64b989710ed625ec2a4857912ee172c20485e90eba13cc1428da912c218a405883ed1b0e08e470a80310846109c12c44099eca25d454f80530e6e25841f28954850b0d6c641828512a90fb64b0862916890dfe1d885730d060dfc4c886870d1a263c4c585d70ebe1d74303860507da0fbe2eb83ef07ea1cac0088f4d08121b221f7c57308210dfe34183b1128615cc4bd86870d1a25e44ba83ef0bae1d7c303860505620dfc208cc130f2e1cac37486c086ff24bc2eb803507ea25f43958da9002233047a68c5f06fe239a1f7c57312f225d41f6c24b18261e6c3cb83670dd20762125c24b03250ec61d8865507d9092e260824b08d90fb6321864f0fe10ec632a894312e60ec4497803512e2152431583730ae625ec32b8955093616641d9868d10dd0ece5798348876300d44b885730f361e5c1b386b503b21b7c374897b12f21a1c1d8865712a90ec631587370c9e3d920ebc79b03ae1e5a1d1c023098218543d48e630d4207347c4824b0cfa151c64884d286e7202c1d185731fca0d363cd87970dbe38921a3c49b12b10cce3a084ea84d325d44bd87f10dce1cf20dfc7750d6e2fc42d7868f037e1c0210cc9b90a5908560198a3b17620d1c6e941a7858a29341a681a71cc9072613481c883db155c134821882d3175c32780e10c0e18140b481ec83bb1d5c0ee416586da2a0c6fe879702ca1e6a0a1c53113ad05061308c5a812b05040a1821481273d940498095123105967b38332812b025415f8f80812b36a40b28f8081273e047b280930c9a0252049cf65052e0dcc049806a816f3d943238da9012a004c05b439184c2075425c437386e636a47c0806f8a0a0b44037438f80661fc21b9ce671b52141454643618d6a1af43cc897c8667265c1b943218a0213cc4b989711906250c4aa87b1159621dc19043258ff632ca190c49b0b450a165b988770b4904f6025813c819f3d2c275406f80de033c63883cc8127190c7b28f811b5217543ae80930e8e2e8c1e98609050a36f2049cda909be024a04ac0951b510aee3a6890485171b94340424391ce250c53d89548433072473f801283e3175456e821907d907b61e983cd1f210766296802908321e6a0c3c149079905b61ec846508ba2dd464040b7816e12da056c5d515761b64056846b08f626320a4c1870bc102562808094816f192c15d8410812b36a41ec809309da052444440939b521d041e6816d0c11)) (q (ReplayFast.packedGroup 6 0x9c45f88c9105e21e42908ae7013e24544e088ba804f1b9c01340f18aee12d43d0854f0e9609f4492885f01e1009e4be87a10a9e1d2c266842f0f02378c0f585770f1e255c48f84f50e660d1401388a082d7153c3a588d311a2235c42f88c110f209f4573820c82cf06d457f82c0826f032c2668193125e059c0b580bb12e625f43d0842f0a9e0a7c09b89150a5e249209bc973026e25f20b5c167099a064c49780cb12e625f43d0854f0e9623444608de30d1a05ac14f88bc82d70084309897a82cf13340c9892f004202ec4b9897d0f42153c4ab816711a2235c0a98879120e184c4cc805715cd059e4be891f099a064c4978973026f1e8402b8be6819702ec4aa897512e6153c4be87a10176032c4b88167118a217c27a8adf12e625f43d084cd0176032c4b881930c9210bc09b801b0f1d032e09b897d0f421334217854f0e9612d42bb8ea902de13d418a885b146a217c4178873118a14842d08de30f0205ac07781eb1e32032a0b7c915152a24fa0b5c60f12fa1e84266842f0a9e1b9c5a6816f02d624920b7c577096a1d5c5ce8a950d9e24fc42d8314826f25f43d0854f11a223040b3813712e105ae30980f882cf1d2c266842f0f0200840c98fd90c2640f209bc4cd085e153c4be87a10e96234446082c10cb21e046f181eb11ae21e442284b50aee147c2908447018a04dc0adc95715ce35e209bc54f11a6217c08bc31512a903ee2d0811d000503e647b8b69122502ee05d80f90cae290a07ccb8b01f102ee05d84cd12fa25cc07d8021032624bc02b85870f4225ec48c897517ce1a346a740fb971602ec4b9897d0f42133421789710aee03ec14f8371022e1e3c19a815b026e24020adc97d0aee1e843ca892e826f270418f826120e63e5208bc8d1118207a44bd40fb92e22e2c32b897312fa1e842a78ad70aee236c47b88fb09462bb205dc97312fa1e84266842f0a9e1d2c63680bb053e03e407d813712e215dc08b88dd11ee13dc08e82cf061a2bf209bc5870041045e63687a10a9e15dc54a88d111ae230443c8d2f15da0c0446d82cf038503ee14f894281f325f407c8972817731b44be897301761c1448080f992861e4447340bb98da195c4b9897d0f421334217854f00ce0b54279805706e203e40108629017603ec549890103b60e5a07dc7a10a9e1d2c2e085d709520eb46b98e2a817713341b8897d085e153c3a5897b0176175c10e40f98baa03e44bd80bb120103e60e18b2107ae0ca205dc9191796239c12787a10a9e1d2c15a80bb036221d44698b770632084c08b40f38b861a3442d886110be1f5c3e288c50de609d43c240a38096028c7a6817481a7155c0e440cd81be04da064c90d121622943d38a6f167102de35a8a89036902c65da81cd1e6619f4118843d005102160428a2a815f1d64316888b1146186c5c9840b183102962ec83a70c09028e02584c280af015c5b7801a80af00444bc80a512f61a1c0da80a31b523b5c00d83730d56015c4be803512e22ea42b5896112ea2c6c2e288c5118e220c42f88970cc2108405782cd14a22894279862b1d7633fc4d185f1076a013c247815d08ce3dc2057c01b0ae6029402b897d176224bc008897912f61a1c76b81b5006a25d42e280a31b520dcc5d48b1b118e225c33181b9037625c4330851d0846109445f8829118a20644b0866506f2240480f8a7d01f60d2c14c87d918b21f32052c0a30022006c052878918262dbc03040a592fa006c2b9834c8147028c5b2801b014a25f45b780578022015a052c0a3003600d45288a250a0218ac4b8801112f225ec0da80930d0e25cc39b8954814700444bc8ed700360dcc2b989010e9a028c6098971176224bc184825115321e6c3cb835d0d6a076436f86ed12f625dc76686870b96029444885110fbd028e00d82d500220a7c039864f1152084400981271cba06d401a897d098224041b9857305ca384c1e983db1cbe007414a8f0312b9015e06489748023006c2b987db182625f400880cd009604f42eb824b034a1cac21b84948023006c14f857300361f6c6098193125e00442ee897d06e602dc48080a911a2028c02486370c0e18143958f4d015e089448c8d5900ae26f2051c01b0ae61f6c4be83731826064c49780b7120202a4468897b002217744ba80b10146190c45f882909ae24644de80d30d6a0b8c31140d38ae6006c3ed8c130022190c4be8373032624bc05488d1061217741a289bd050a1ad422140b792f615cc00d87db1826064c4978da912fa1d9c1b982cd01a62e8c0b789750d1a02dc180832b06521dfc21b88bf105203cc56c853f004a3f4404f854b07a103ce2b9801b0fb6304c0698ba302de25f405b8329086e0c0400885dd16821d1c1668193125e36a41b98545157a3b1c5e0872b0cfe1ad43dd81d10f960b0c48c40d3802217740c980b1103a36dc025863718ee1812066c975019a24bc3c48c130e92006c2b984c101a617743a3829f12f61a340798ba304be10fc6db891906e215142b1834503f622da079c97506e6006c3c48c13019a1304069829f12f61a34497890101520c246c688d1117e20a416a81f50c8622c40f68919068a26f414286b50ac60a92069c01b12ee034c14f897a819b1e2460985730326185426081cd019a25dc069897b19760e8a066c5dd1f2210fc145823b039503264bd80d312ee) (q (ReplayFast.packedGroup 6 0x148404f8a5f125e3f6418282bf113a24fa02ec3011e4e00d44b8876b118221143be851f0a421a0c210809f14be3f645b68a75159a180c047403786023c9c02b8003006a25c425a89730a9e1d2c4bd8ae7006e34ac18988e11bea24fa01bc05b09ee2bb426c83e711f500be0178d9500063214793803512e234bc464887912e6015c2a7897b15ce231442f8037120234ac02dc19111cd00de001803512e225cc2a780571b2a32147938d2f119221e44bd8ae7057e22744aa402f9b2a25ec23a8003006a25c43b58057096a25cc6ca8c851e4e34bc45f874b0fae016c2668901057e00bc2388f36805f1dac25a854f1e4e34bc45f882f0a4200dc28f88c910f2231442f88c70e962bf426c84d5092608d406080ef009e0e747aa815d004e00bc6b387e30fda21443ec87b5018610ac35d83390129016e001803512e21dac02b84b512e636546428f271a5e22fc3a5897b08ea0e043eb892f049a0d8c163876b096a153c69788bf105e148428f88c5111a220c3a582a702f2016c27a847512ee25d454f85f917de07841d080a107d5016e3b584b50a9e1d2c6978afd118a22fc464888310be2234417887909aa31bc02d851f0a42124c11a839d08ea25dc4ba8a9f01de0aac0bd4027929e25240f0894a802b3c9c3b58b970f022da41858f1c800725f400180151dd5000e013829f004e1bf400184cd085e25f44b98943017625c405182bf00ba08a413985770f42153c3a5807d0f1e1e2c10985390d6a031443985a118d20dec3ee8d2f0fca00ba062c577096a1e842a7874b118221142ac8de30582147c2e08683194101f62a7874b11a2235c43c80fa80bb0afc25a87a10a9e191c53a84f300ba234454985c10ab10176139854f0e9615dc6f7892f0f42084c29c805d060234bc464802f10f21f8c63487d880bb099c03e402f896a231445f88c910be20bc43c84d90a422bb46ba802f00b9028e00189730a9e25f43a58943017625c42bb8def125e099c266842f0146240205fc2530f6d02ee00180a7899a25ba051c577096a1e842a7874b099a31e418988c5117e052c42f8a2f105e1e3c10985390a3e1484685833508e6027c35887d91366215c42387ef10a6007406180bf103e136c05384f5073a111412a83c918f610aa013c0150fe210a400140158482000e1b884cd12e6000c4b88193004225f43d0854f0e960054309829f00360a1a00ac057099a02ec0138973000625c40158193125e00544be402b804217540c980a2802b1e842a7874b17e623444608f491bc5000e01380bb12e625f43d084cd085e153c25a80cb000618dc2ea8f371525000e4b9854f12fa1d2c06588d11182378c266842f0aee12d4422851f088e1e843c081eb0a42031446b887911a6223401385e91e32000c015839d002a21241e484f515ce10046d1899f060e100c378402b8196234c42f8973096a009c05d84cd0a9e1d2c26a84f3156e1a7a001c0cb11ae21e4469885f11a212d401380bb12e6153c3a584cd01ee191c37e854f12fa1d2c4608de3099a10bc2bb84b5108a147c22387a10f0207ac29080c50d0617a41da839d0f9a00541838b5d0c0a1fb4424865d029e17641e487df005613d416f80a71b6a000a065c97312fa15dc25a850f004e02ec3d084cd085e153c3a580cb01e23ce426a83b501f20ee41c98de518ba0b5c1388b8f125903e64be8f19075a175c02a89dc81e325cc05d8027019612d42f484cd0a9e1d2c1b880f10d0605d41da80f79e6e1352078c97d0aee133421787a104261e2c3c784b50a9e1d2c5cb8811117e11cc417852101ee1f644d988470fde24645f380c309b613641ce844509ea0f22061c02f0186029a065c97d0aee12d43d084cd085e153c3a5885b146a217c4178873118a378c3c080cb0eae3c1448a8ae7124a184c14f80f8819707ac29080c50a3e111c3c7878b042603dc23987ce804f02ec4b9897d0f421334217854f0e96032c09b8971096a15dc0138f19028e245448f892101e213d42e18d970c5e216c42f8b770d961a5c34c8a2f105e1ee43c782130a4203dc4d9414792e625f42bb84b506f21e84266842f0a9e1d2c0a388d311a2235c42f88c1108a21e46f182c10f02147c29084470cb203140f5815b062a25643ea85c310661f7c1b7824f0639051e4b9897d0aee12d43d084cd085e153c3a5878f0f162f9c19a86b5125e051c42d885f105e231428f85211bc605bc160414792fa25cc3d0857717ce24bc266842f0f161ad43c78335096a153c3a5816702d6051c43488c50a3e14846f1816f8f02108404f868306022c320b5c5770dea1af413e414792e6153c4be87a10aee1334217878b02ce19645ce8213096a1d2c37e814712ae265427a83bf14ee13544d983b710a62194215851f10221fe434d88c903d61e020a3cb9d0aee084c25a84cd062a25642e18a770fba3cdc0a341678bea0c5476e402792e604dc4b880cb01760a7c01340f1922a0c5448f4027804e183c4be8577096a1e84266842f0a9e1d2c10f816b02ce1e2c109865901e205bc13e892510b62e74367416f8f42153c3a587811bc607ac36186e70436247c4838b9d06361f3a078c97d0aee13343d0874b0a9e009c25a88c51192217c43c827d15ce255c47e86bf05ae347427984ae804f25f42bb84b506f21e84266842f0a9e09cc1668613043e05ac3c7833501e2) (ReplayFast.packedGroup 6 0x13340018033085e00dc4b840498d6a05e471b40478056000c019897d008e142402488f711f609b43ab8777005e000c019897d099a31940644049805613340018033085e25f43a5804912f631941b880ec8093000c2d98047805613340018033085e00dc03089708057011c0158971099a000c019842f16de0d3c01b40478c9e000c1418205005624044b8802f1286153425a874b0a6a231442f88e700b2136427c89548057000c015803308520dc2015c00316de13340c9892f004200bc019897d0056365455d80470d6a014c5bd40478baa18dc6158c3703360a02015c4cd0326000c5b78fd9125e00bc015803312fa06d402388d1163e250a023c74b099a23040a98216805f13340018033085e25f4283802f113a30fc033847109ba31fc02389710042064c49783710092112c029c8d102a62402024c5d50d6a31946158049033604e2023c0030a0e00cc0178067187e133426e847112fa31fc5c5842f006f2404473854d00b2250c1568918805f000c6a680030a0e137448080030a0e137401780371fb224bc5e388e712f60944001803312fa31fc02c80470572101c6cf4047800600cc4be8c7f099a10bc394894912be1a3441a8d0e806f080c001402f8006080c26680030066141c6a684dd032625c42a6842f12fa1d2c63f897b051e231440c8901178e250c001803306261fc4473895f030a2462013c1b516160b02002c4210cbd000e02e897312f61eac3a58973000600d44b8805d00ae009c4bd892f0a9e1334002802f1da2250c2fb8af9010100be5c58973000600d44b8804700ba25ec2668f370f261dac25a854f099a0712002c04700062944002850b09e625cc01a89710ed601744bd84b50a9e13345b781c4800b011c0018a51144a25cc01a8971005e00dc02e897b099a14343268004804f13340138f3700ba011c00182151e4e00d44b8876b096a25cc2a78793025d009e0238003042a098401a8971096a25cc2a7874b099a009c02983891da201d426c804f059e383a029c05d1e4e015c001803512e225cc5c5876b0a9e1d2c16088c910f201f2013c053099a000c01a80470996009c02e82151e4e098401b80570ad625c44b983890c9a02442eb846d1732023c0b88679003a02941d78041001a009438c402780ba011c00182151e4e098401b8057006a25c44b984cd004e132c37586e900520d9c02983890c9a02442eb846d011e181458183a90169023e2668ed10ed6153c3a586a680a7000c01a805d006e00bc4b8897312f6001648c897712ea11d4002402797161ad402e804700060854793826100ae00dc01a89710ed612d44b9854f0e961334768807509b2013c1678d5305220c040ae817315fa009c08e811920ba25ec47788ed0c5a014a03ec4cd1da217da03ac4cd1da20174793805712e6153c51a885f10e623144a1897b0b420adc82e405d96ca011a02dc71b11be23fa002c7590ed612d42a7874b0f561b9c297868d0c5a078446288c7118238546ce813f111a2c94103825b077a0f1400287b7081602bc42a89b30d6e15e42158810808f00dc0178003006a25c43b584b512e61d2c02d80470dfa3b3448c890104d211d4569404780b6011c01780371d9a000c01a89710ed612d44b9854f0e9625ec02e891912ea240423a8943049e1f5c71f885b022d017602d802f006e000c01a89710ed612d44b9854f0e963b3448c890108ea093c4e18b6880b7286c023c901000600d44b888e712e634ac2a7876b10be23145b4894316de25d4001803512e2239c4b98d2b005e153c3b5885f118a2da44a182d5096a00dc4bb8ecd0e96170c079819912f62d64124834d1ba60d4c5d28702806f254c2668ed1000600d44b8876b12e600dc5b7879312861ebc480853311cd00de00182090c86254c2668ed100ae00d44b8876b12e6153c3a580370c26289479385ff058100de001820912a613347688057005e00d44b8876b096a25cc2a7874b148a250c3d7857d05822314464885f103221e426c84d520a62bb446d88011bd900be01780370592106a01bc02f000600d44b8876b12e6153c3a584cd00ba01d402d8d2f0efa0c04341807d006e0f8c56680471ab22db43718c66806f25cc2a78003005e133402e807500b600d44b882c7006d01f601a89710ed61df4341836a80b70174793863d00b61d7203ac4cd000600bc02e803512e212d44b9854f118a217c03a87af1e4e24dc33888fa80eb232443c84cd005e0174768805712e6153c2fb405d858a321460b850c806f00d43a58d2f12720c0413383630bce297a017c05d005e142c4aa8595000600d44b889730a9e0c5442f88c50dce00da02ec02f099a016e3fe850c806f36544bd402f80ae000c01a897112e6153c6ca8c851e4e00dc69788c910f225ec573802f00b6022c27b85f6805f25cc2a78d9500063214793803512e200dc697897b118a220c01787310e5a1dac3a589750d1a2954480805d00ea073a02eca55006e25d40018c85006a25c46ca8f271a5e2404462888312f60174266880108e2116203ac5f1056232fa02ec68d0e9638144bb4037800632146ca8057006a25c43b589730a9e0c0401b805d1fb23c7452f809f19da20bc4bd88bf0dcd0176180803512e201d4566815d004d00de1808003190a3c9c02b803512e21dac25a89730a9e1d2c02e887312f600dc573885b105e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c43b58919009e138c24f8f2701db2404070c2ad1285034e4b8876b079a02bc41a808912e63dcc2a4804f1f3a007423383b509ca127c3ae8f2712f618ac6ce84391e3a06c448340d1819e0d9c06289d701860f34020804305ce19f406a86171f3a02bc0448f72819f030c02183cd1f22177415e804100b20cd405d901b12e225f43b88f19002225cc197854912022da44a140c5879a3e442ee82bd13ae030c0208059066a010c35a8673017a0bf41b38997060225f406280cb89fa127a062ce6712e20dc480d89730a9204ea061c3cd008201644b88335008624640aa835312fa1d5c06582bd1f22031473385dd060239ac1c284310ec213f42c7897301861e842a486fa81970d4c4be8155008201644b8804312322f7c2f1843b05de1a0433f828b0d6a27ec36a847f0d0601547338237204a13f45e640c580860d4c02c835102aa0f344eb82bd1f220bf42ee81cd0cda19dc33980c51ee6307404440c9879a022428288a7015d03167ce801d018611f406285670b1d031623384e51e46163a061c7f1012f32ec250839e808309845ef8097063e3e5440d80411fcd025e02c89710ed60cd402180970e8212cc1e6839110360c046c4832707821ad44fd80bd02020d9c4be83710c7223444608845017e114432f842108a603040088b310a3d030627e85b6817f1a0c5da86a31e4e3d945d0409784c22f7c02187a91e423f9c7b9810b012e02f405f82e71aa502fe196867d08c6362205ec9cd1a49025e33b832d1b12115c22a84ee80b3010c01a84c100461ea404b837500b208841968d89086e324a04bc4c102aa058c21e85631cba150c73581cd13f60bf43a1889880b313040118035066a010c1dd83751a4a01644668541087e0af47c885dd012e02ee27e8047093e1a2a04bc0230a59016601a897d09821d9c02189190eae15142ae8e5d20363e2415e81571cce0c043c088bf145e02ea021c2670056010c01a84c1012e2f7c295846d00b21fc205dc0570f1d025e02182c70ebe020e327865500e5010e133809706c60b1c0c488030552020c1238043002e036c1c54083812e0d8c13382c7055200ac4018bdf010627343cc40b18bfe3d943c0405381aa014a057c3cd0a0a0f82052c0ff0261025e04b897d085236547fc40939182024c5cb409784ce025c05240a7972e1dfc4828313128d0296015841d014730bc0f640a1976604b417d40978baa18dc151409589d2148c2774031866e2ad464d8f16805b00c4016409181fa0e52047cb8d092e042406d800680fb0f340e0807c81030c4c0ee824f03c901f61e684e909d60f547cf4075879a033a033c0230826275c79982ff1372074c014406197e209dc21381be80bb040c09981350032037c071850509e10166133802309821ea4731819517be210c0588e5c80a707545c686b1092101264d582bc808f250c023802b09fa127c1c74047862600cc4be87a3005613f43b3874d003e08442278bd71e3201246328053008e267c15089208093193c07085d70245011e019802b09fa113c78c8211003e0c4c4be87a30ece1d3402388f3124a395c02440478e9a00cc4be87670f460c4c015801f042213f42278bd71e32014c2e58c6504e620d434382630542419446288c7117e232c46e892f1032225c51787c900a204540238bf104d60d044b88427084a146428989b3017e3852029c71d200e23c4024c7c315dd011e27e855d20de130418880bd10263cca017c33f0e9a0e6c068804f096613aa015c961000700bc001803312fa00ac3d1859c806f025c169402f806e000c019897d005600bc02385a71fe5011e00180331dee00aa01bc003006625f4015879f16ca10744cc8c4d045500ae015804700a500ae001802b009200dc4b885dd008e068a01bc047005601242ee8105005e000c019897d099a3694462885f006e13cc02c900c806f011c4ba8003006625f401b850f005e0182024c003006600dc02387f0805701245b78975000600ac024802f166a405c01b803312fa01744b880618a9a1d2c030827f1b490186462885f0c3d017602484cd02a1016601780370056000c019897d096a1534519874b02b2089c44d4049808e00dc015802f000600cc4be874b099a012415f897b12ea255402c868d0c660f0c4b886291b4a1534462888310be17cc77984da80b3029c024c0470092014e001850900560b44019803700a500b6016829c809301240018033008e00bc266842f202e01644b88629055d01660018047034624644a184cd032624bc12b800300661924010804906e2011c01b802f085e25f43a580590d6a325c468878f0ae6190c71b823905490166001803306e225f43a5840720c9012601b897a808f1e4c015403796ca00ae0158d95006d00ae0178047002600dc0158003006625f4266896f01a625c40ac889b0d16153402c84f919fe217c4628b0f18f234bc49787290602069a023c037158e000a01bc003006e00ac019897d008e29147fc4047806e00ac01785a7000500de01784cd000600cc21780470092017401b89710042177431e8abb0da208cc293898d154610546db8e8480bb000c2d98049800600ac02389010092142401982d900a734743f84049800600cc266897b085e25f441a80530042064c2ee892f1c3219240a9882311a201743ab829b009226f202ec91f11ba1a3402c85ac80a7) (ReplayFast.packedGroup 6 0x7dc065879912fa25c43b586830b1e406c24680a7091e1c44464875d10f213cc6d18972807701043378025001a275c130874300161ab41e680430076230c5fe81430f3a0fcc02a87f08077013c48c803b090e1e74031c41f12f900ee29884e5093d0096020800d05ea0bac4eb82610e86002c356806503a607341e680431ba600942c7803b0a0a011403184e51b9e006406f8111005210ec33c814307e6015414f88b680c7010c006874300161ab41e68041039a01944eb82eb04c2009401d8505008a374c2c782f503a6018c27780750cf210d421d801d0f8e00a203ac00b0d5a0f3403184ef008600343a18041039a01944eb82eb04c2009401d8505008a374c2c782f503a619bc2328143003a038c088802907e6015414f83aa80c7002c35683cd00820734032800d0e86275c1758261004a00ec2798dd30b1e00444be82f503a60f3c27088c307a60e9c1d289af003a399c07581210052123438a87110cce0fec4b9403b80b20f3c46189af0076007427580e30eba1c4c1ca405989d22afc23284570cf100ee1e788c3135e00746ab87130eb9009627e85671456307427484eb1b9e230c4d787131aad003600586ad008201940e981cd079a2f7c25c846d0bba19dc00682f9004a016403a84e909d601f46cd845b00760fdc3588dd30b9e018c760858e80c71234088802880b3002c35684b90bba2f7c00683cd08da018c7b98fe70b36374c02c406389fa004400586ad008201944b884b90bba010c2798bdf004a02bc1e6846d039a0224086879d00b225f43b580431232406c4a186670c010096005800d05f20c0435684b90bba0f342368bdf008201944b881d3039a15140748567003a11843b580250052018c7b984ed00fe14dc00884f30f3a016480d80b080c701040e980250052002c3568065039a003417c8567079a2f7c7f3803b09c6166c6e985cf007b163c088402580161ab4020806512e207343b5800d05f203a400e85670a8a0c0425c86770bba0f342368bdf00862464012803d009e3f9c031859b1ba6163c04b8ee70d1621c41278480807b0f340648f72801b010400586ad0972177433b83cd17be01940e981cd001a00f405a801d005203042b3846108ba13b428080bc8183002c35684b90bba0f345ef803d00820734006801d03a602d4014867700ca0ccc27784fd0a02116c05ec3f7091a02ee3cc858e80cb074c0e680230c2a3974014848313723cd417a8a3e8083002c356804100ca1d0c5a489d680cb2f7c79982fe8083002c356804100ca2f7c01e82fe80cb02ec020800b0d5a0f343a1826113ae1a041d384e90a0a373c64f806481770104027800b008624642a28d65017a007405d81ff176a0bdc17d856f04c2327c0198c1d1dc6034205dc6ad14f219ec6c48e6b0e86178c01e859a808302ec02080bd88ca115c33e4041801602ec6b286ad079a0104735856f05ee29e427e89d7176a230c27640bb80161ab41e684eb09de14041f483168083002c35683cd003a01047c881b3118613bc27684fd0add0106005801d11721ab41e685dd0bae033c2b780330175002e00582f300820f341788bdf007a12e42368043020e030405e80cf001a3ccc06183bb006615bc21884630cf9033e19984ef0a020c5a061c0c10086002c17982f117be01041e68f33007a003408380bd01863c9c25c85dd08da0ba448c89f312fa3c64067867d0d06118c00e81fd052602ec733868b07e20492061cbb50cfa030c067c4410d82115c27740c38776120c3cb40c180160bc402084b90bba0f34236835300b30a7c3f8404180160bc45ef82f30f52179426083c700320da4020815500b209bc3728055143101663d4804300820d4c1b884c11c9225f400583c705e2055406e80d712e212cc2f28bdf05e6027c5068343084211e40608c130a4a21144688f2b1581010600582f30f5213041788bdf0bca0f1c00c8369020e010c05e88b3068603b41dd400b80b2010406187a903aa206c0058491116a0554358400b80b2030c40d80c503aa17943d4804112e2010c48c8683001605541a983231cd60e1c08f897d13a62ed422f8e670d6a27ec37285bb046e4092005c0c310361a0c18081d50bca002c020805912e20cd406a80cf01a627cc374834301db2a0c0b48a1881a700443b5804312fa0dc480d8ac107ba234404982ba819f030c40d804101aa035c3588059018a07542f2800b008600cc1dd844111660d5c13780c114320d6c25640c583aa185c22840c3818a2f7c17785e301860f34020805912e20cd4021876b01a61a0433f86b5017a1a0c13780250202043c1b38f2712fa0dc4067844b11a22304076854509d207bc1e583cf1cce12b406080a681db3e040c740d3818a2f7c06183cd008201644b88335008624641d3843b13e625f4067814d09da15140278ff301a325c4480876b01c1033e021837112fa1dac27984fd0a0a004480d878f11ae21e44b9854911c5031606183cd008201644b883350086275c15e8f910bba031433b82fd019e1ac401983670882120c54181df166225c43b5891901a2013c07640d192e21dac2e083cd12323dcc03d8ecd12f6022428284a7076a034448480f5120d034659e8942818b0164067836706ca00a401980c5079a3e442e082bd13ae030c02080430f2e11f406882fd039a19b406980ef1ee607cc04440ef8a8a)) (q (ReplayFast.packedGroup 6 0x246419f8379000e3b340028ed70032234c46888d9103223043e4802b003a24043a68b2705660c4c04085450f86320c017401d805601a4021801d00560014082806f000e01aa00ec97506f2010c48c833f003223440028ed71182209c2dc401980061e2400380431d9a001476b8aef0f1a2ffc1c98d7b003e015a00ac005036a04140038ed7008625f478c80152049005e64f8218802b15dc0498c3a800f190c56b8006801325c4049854912f621cc0044007948a001a005c0051dae015c0da878b11a223044bc890112f62ee43a68b1a8013167c2d0849b0859001e321802b000a1d7427e800b009a00544be80071e4e002200ac0050016013401586430eba13f47b68008801700ac0fa80431232190c3ae84fd1f02006c0028ed70016001c4be901b06e2003648089431bb6239a005c02b0c861d7427e801b09fe061c0a480051dae010c793800b12fa0dc456d88d112f224044a1897b1182098a005c5d500561d7427e8005017201e401f80c703ce14b40ba8109014100260028ed7005607d47c08971020a029c46488790036190c5dc85f709e61d72003c63d0db22cbc455856115761c7c243819f0c4d00160018961000e002c00483cd092e13045c680db013e0c04047897109660034021876b0022001400a87db12fa0dc400c80170cbd00663418bb5110a3b9c73383311581005e4be80110ed61ad42108525108a2344795878a800b001c0088009098225c43b5800b079a125c5c680db013e0c0404781d50966003435a8043028236243cd897d06e2105c46888c1108a02fc0028524800f002c00483cd092e13045c680db000e03f4062808f05b9005624b8b8d01b6014a004c7a9001200547c8800d016a27342ee8e63057a1fc2004c01500162f7c2f182f5001219fc1d380171aca327200bc01517be0bd42f180090cfe0e9c21a87a9007a098400b856f0129005e00a8bdf05ea178c004867f074e098427e84ed009e00646e74009802a2f7c17682f504c2003435a800b0086246434180171aca11945da8885003a399c0fc8029007600242b78025006a3b9a004c6dd0122002201dc54512323c9c012803312fa0dc4038818e8053002c00a8bdf05ea005c6b2888504c2399c5da84650d06003435a80431232013c6e78c1d1e4e00ec012c545002215bc53f895a802f2f7c1308015002e13bc27480d90a45005e34183cf07a6005c5da801d03f2009401484ea807700cc031402997be09846668dce804b2f7c1308e67002a0bb43d4800d0d6a002c02184fd0a0a00445c483951e4e009401187031ec100964b880090ed60424053879b06a9005e0068015002e02ac73186b2802b1ea4006800b008600ec5ef8261002a19ac33482fb03fe185c01283cf07a60074359817701ca281436b870b0e0e13ac0cb840f0ebd009627784e901ca148a00ac00b001a00ec5ef87a9002a00a401284ed09de13f42828040804b0f3c012801c80831404279803d12e21dac00880430bc601145ef800d0d6a002c2a284e10ade277421a8fb9028612241fc86e30da225f41b8805d1dce044c3c5827911ad00a63d4800b001a00ec01e801517be09840278dcf003200a201ec065138d00a65ef826112020034021891912e22ee4014876b0da6307479380e0805325f40218bdf04c224642378c1d128500665ef8261008624640198c1d00c50056005800d00762f7c13085e30f52010c00c804101ca039c03680df05f6019c02281d30cea00f41da83cb07a6139400a804900523a6c2da8a2a8093122c23f85b6802b01745dc8014807b002c006803b17be050c531848909fa14041fc80290dc600f2020c00b001a00ec02083a70cea359427740418016003401d8bdf0bc619fc17580490a02010410589cd0dd20fe429884e101d6040c3cd40418086002c006803b0bc60124282804509fa13cc3d4867f00ca25c45ef82eb1f721ad44be83710b1e304c02c80eb09de044c1e980410242105c80d807d11ad016627080e30286044450740498f52002c006803b0bc619fc0328fb9002e2f7c1308a6309d601241da83cb0a8a159c0718059002a01762c781110083398c01486e50fe1005673389710d6a082c36987610eba18ac16a897b1e4e010400a88c480b3010c666808680831dac1bb80a6802b220c4b98015118e2c944ba8ce70d1a38141a340158dce00544a4403b93ae2bc47c840258e86275c1d38f8a801b010400682f513ae1d0c00586ad00ca074c0e683cd0086009433c89af086a10ec00e802914c613f428280450f32163c08880e301be13ba012c00d13ae01741d2804103a600ec014802505ea1d0c00586ad00ca0f34021805909de13a427e8505008a033403a4059801a275c02e83a50082074c01d802905ea1d0c00586ad00ca07341e680430ace119402c801d0a0a038c02280758176044202ec0410cde1a0c012800d05ea0bac4eb82610e86002c3568065039a30d429883cb079e007403a81f700ba138424f405d92e2127c3b584f309fa139400880eb022601743ce901b014e232403ec87914b225ca03acf97001900ee020866f001a275c130803b00ea30d4733407587e60154733403b80761a0c012800d13ae01040e6800b0d5a0f34021891900ea0e9424384ef0f3a15142b3897d002220244a14075808219bc012800d13ae09843a1800b0d5a019461a85310796) (ReplayFast.packedGroup 5 0x15a465d81e3001200d44b88549001600147ec892f0eda24647c080ad020a1e1446587c9033a239a012c97d004a1d5c6ca8918804b3654000901b004a25f200fc01f004500960058001000a24bc02b8901028a3052011cee50002406c4be800b00ae2404002892f128602a412e401f805632ec6ca80199232005e0038976802b000400d401189f62552006c1b51dae0024000895512ea25e44bd832109322b2a005c00b16ca3c9a005c00b0022002401a89710a92000402b8005125e1db4167879316ca1d84279800c802310743c98b650fe100367b285ff2079002e1688761000614144b0400992e60006224802b019613f400280330016002422782111232192441a80008013002c27e8005006600240518d1d03ea246432482b1000300147ec803312fa24bc4a1890111ce107c00081a9011a2c62005c4fd006628cc10087f0801300cc023868a800f0a5c019800b0012060c0034009801600cc4b98955006a25ec00487db183a2dbc5dc82690ae6239c7f2824480130a5c0058035000a00242eb80550c9e0274302872b0d82120c03b4009801607cc4ba897b006625cc4a18955006a239c27d87b100221a34004400b806600d44b88005125e25544b9800b053e2d94144894312023e042ad80b311cd002e019897312f200d4002892f036a25ec318849b0016250c3d88bb90d0e0eca005c97b0c6206d4019897312f200d44b88b6f12ea1a147b28736800f00cc0028a830da6016a002c02b003e0054139800d000e010c7668005004a1414280801312860b5414f80191dce25f400584c1004601cc0418127102639747ad8e5d1a1a005c1724025801a00e44a1401f802a001c0238003003b017c4b04015802a007448080030446258200ac015053e00760068942802b00344a18019003a001448082cb02e6005403989708033001c0028018803b001c0028f271dce00661a9873e801b00341ef80330f4625f2006c00312c200940068cbb12a90036012828911ce009c4b98057000a00642f481050e9200740038b5306f2010c7668ed7123218bc27d801f12fa0cfc0068d0304c205f2013c0cb004b00642f48007071e25cc0028979003200742f4807312f618b40128971036a13340038b5300863b3476b82691eca2ee404988c5118e22fc39b80271b3a228c4418897040e20bc2e4869500c100964bd8019000a39da00ec00712ed0066003897712ea007400c897d005630fc2798505003f0de4019801b006a001476b8973177217dc43988c116d2099200ec02b003225f4019803512e200144ba897912e625ec343809311462dcc4aa864f0a020c9445483d90ff605b455f40198086))) (q (q (ReplayFast.packedGroup 4 0x255428a8242801f003448c8013000a24bc18183370016386400f800900463dec3ab800f105a20f446982e1195e388c58f81b711ce190c35a81b5016e0b642ee88af006e1a02007c0010036007c4bd800d1232004c159800b000a38644128d0102f224bc61e807b002a1d441818819169e057c0b0815d066e1d5c2c8802d009e213c0048f7b0002008c5f3846911b21f0c16c87c90676046c55a837d041e33246058113045a2e2c3f4809b013206b44aa839909e6003c3158404802b25d4004801f1ef6003448c8005125e00545f388d3001a246400982b30016001470c88251a0205e440c8009003e3dec4978303066e00040118be708d2236401287c91a7900963278005125e0b6410881ad1b5205745a74023800a1d6c497400d801a00aa009c00b12010036005890100122b0c00f897b03e600144978251004a009c73f82c700160024009801100461d7c214862b001a239c4a18e670486255423a897505720c0c08e887510fa206444687c900a209ec656833b070605740af8335067208b40d583610b1605e430c400d858e1d7c31584290ec200d40138e7f003e15cc4ba81651cee0032011c023004f39fc0fa8013004d009673f8025002625dc013c2c7003e002c32181f1014500960fa897680230044473401f8056365400f863d004a) (ReplayFast.packedGroup 3 0x2342007c59700ad000e001896112ee00544be8011001e365448c800d07fa001a007c00f0f5625ea008c971001e15242cb8057001a0ff40008c1d0022001449780171b2a004a00bc01512fa00341fe8018802b003c4b88005125e005448c835f120100565f484f31b2a003c3d089710a9215dc0068005125e004e4bd849b197a2402007c97300060074000400d92aa195c52180008017000416282a9014a2c4a004ca450003250c0068919001e25f400082d9000625840fa86c7002d0006004801f00160014497800d0002003c4be803512f61ec44b880130606246419b802311ce12fc5e9811d108200c443c83e50022)) (q (ReplayFast.packedGroup 2 0xc010800d07fa00040428c1d09fa1272002c003006a003c7738057120200d44be802100460014497812b11a20e5c3f884c1000a04f402581a50251003e001800f00420214039400f800600d4772800f12fa001449789051dce015c09588d10759003e001803512fa008c002892f0f42003c70f89010256) (q (ReplayFast.packedGroup 1 0x22c3078001000600ac111800d07fa001451280071232157c12f835903420e3400540058c1e00140008b6f0fe100165b280038012000414f800f000a) (ReplayFast.packedGroup 0 0x1225dc0008003005600146418a50800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h60 h84 h107 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,Z1801,Z2579⟩,⟨⟨Z506,Z3776,Z506,Z506⟩,Z1294,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),(R (R Z4053 u43 43) u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R u124 Z2263 124),Z2881⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4133,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1611,Z2410,(R u62 Z3181 62)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3572,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),Z1852,(R Z2641 u123 123)⟩,⟨⟨Z587,Z3826,Z587,Z587⟩,Z1353,Z2040,Z2783⟩,⟨⟨Z768,Z4071,Z768,Z768⟩,Z1509,Z2299,(R Z2911 u128 128)⟩,⟨⟨(R u84 Z984 84),Z4157,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u1 Z1653 1),Z2458,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3618,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1198,(R Z1900 u69 69),(R u124 Z2681 124)⟩,⟨⟨(R u6 Z635 6),Z3874,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u84 Z1406 84),(R u121 Z2096 121),Z2813⟩,⟨⟨(R u1 Z806 1),Z4091,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1543,(R Z2327 u125 125),(R u121 Z2942 121)⟩,⟨(R Z1027 u5 5),Z1705,Z2488,Z3328⟩⟩,⟨⟨⟨Z450,Z3712,Z450,Z450⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2721⟩,⟨⟨(R u70 Z673 70),Z4019,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1450,Z2154,Z2841⟩,⟨⟨Z863,(R (R Z4113 u43 43) u107 107),Z863,Z863⟩,Z1572,Z2359,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u6 Z1069 6),(R Z1743 u66 66),(R u121 Z2529 121),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),Z1827,(R Z2591 u122 122)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3784,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1303,(R u71 Z2003 71),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1488 62),(R u124 Z2268 124),Z2888⟩,⟨⟨(R u84 Z929 84),Z4139,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1619,Z2418,Z3211⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3589,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),(R Z1874 u5 5),(R Z2646 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1371 u123 123),Z2054,Z2792⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1518,Z2304,(R u57 Z2918 57)⟩,⟨(R u84 Z994 84),(R u65 Z1675 65),Z2466,Z3274⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3641,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u84 Z1207 84),(R u6 Z1918 6),Z2685⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1411 124),(R u121 Z2109 121),Z2818⟩,⟨⟨(R u65 Z821 65),Z4095,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,(R u62 Z2332 62),(R u62 (R u57 Z2951 57) 62)⟩,⟨Z1035,(R Z1716 u2 2),(R u57 Z2497 57),Z3339⟩⟩,⟨⟨⟨Z457,Z3737,Z457,Z457⟩,(R u121 Z1257 121),(R u7 Z1965 7),Z2729⟩,⟨⟨(R u70 Z679 70),Z4023,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R Z2164 u122 122),Z2846⟩,⟨⟨(R u84 Z875 84),Z4117,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1578,Z2368,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u6 Z1076 6),Z1752,Z2541,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z3546,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1129 7),Z1836,Z2595⟩,⟨⟨Z560,Z3801,Z560,Z560⟩,(R Z1319 u122 122),Z2016,Z2766⟩,⟨⟨Z735,Z4063,Z735,Z735⟩,Z1493,Z2277,Z2897⟩,⟨⟨Z937,Z4143,Z937,Z937⟩,(R Z1635 u128 128),(R Z2430 u107 107),Z3236⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1178,Z1881,Z2653⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,Z1375,(R Z2063 u72 72),(R Z2804 u126 126)⟩,⟨⟨(R Z787 u72 72),Z4081,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1531 u126 126),Z2311,(R u57 Z2922 57)⟩,⟨(R u84 Z1001 84),(R u65 Z1685 65),Z2474,Z3284⟩⟩,⟨⟨⟨Z424,Z3661,Z424,Z424⟩,(R u57 Z1223 57),(R u6 Z1925 6),(R u84 Z2689 84)⟩,⟨⟨(R u6 Z651 6),Z3882,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1417 124),Z2124,Z2833⟩,⟨⟨(R u65 Z830 65),Z4101,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2342,(R u57 Z2955 57)⟩,⟨Z1043,Z1725,(R u57 Z2505 57),Z3375⟩⟩,⟨⟨⟨Z466,Z3758,Z466,Z466⟩,Z1263,(R u7 Z1973 7),Z2738⟩,⟨⟨(R u7 Z694 7),Z4027,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2169 u122 122),Z2853⟩,⟨⟨(R u84 Z884 84),(R (R Z4123 u43 43) u107 107),(R u84 Z884 84),(R u84 Z884 84)⟩,Z1583,(R Z2381 u126 126),(R u57 Z3117 57)⟩,⟨(R u70 Z1091 70),Z1778,Z2563,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),Z1841,Z2617⟩,⟨⟨Z574,Z3811,Z574,Z574⟩,Z1329,Z2025,(R u62 Z2771 62)⟩,⟨⟨Z749,(R (R Z4067 u43 43) u107 107),Z749,Z749⟩,(R u62 Z1499 62),Z2287,(R Z2907 u128 128)⟩,⟨⟨(R u84 Z978 84),Z4149,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1639 u128 128),Z2437,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1191,Z1889,Z2676⟩,⟨⟨Z625,Z3861,Z625,Z625⟩,Z1387,(R u57 Z2074 57),Z2808⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1536,Z2320,(R u57 Z2926 57)⟩,⟨Z1013,Z1696,(R Z2484 u128 128),Z3320⟩⟩,⟨⟨⟨Z437,Z3706,Z437,Z437⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2700⟩,⟨⟨(R u70 Z664 70),Z3886,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 (R u84 Z1421 84) 124),Z2140,Z2837⟩,⟨⟨(R u65 Z837 65),Z4107,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1567,(R u62 Z2348 62),(R u57 Z3014 57)⟩,⟨(R Z1053 u69 69),Z1733,(R u121 Z2522 121),Z3382⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3762,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1290,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z4049,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),Z2238,Z2857⟩,⟨⟨Z898,(R (R Z4127 u43 43) u107 107),Z898,Z898⟩,Z1587,Z2386,(R u57 Z3124 57)⟩,⟨(R u70 Z1099 70),(R (R Z1797 u67 67) u107 107),Z2567,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1110,Z1811,Z2583⟩,⟨⟨Z512,Z3778,Z512,Z512⟩,Z1295,(R u71 Z1999 71),Z2753⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2264,Z2883⟩,⟨⟨(R u84 Z925 84),Z4134,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1613,Z2411,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),Z1860,(R Z2642 u123 123)⟩,⟨⟨Z590,Z3827,Z590,Z590⟩,Z1354,Z2042,Z2785⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,Z1510,Z2301,(R u57 Z2914 57)⟩,⟨⟨(R u84 Z988 84),Z4158,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u1 Z1655 1),Z2460,(R u62 Z3268 62)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u84 Z1200 84),(R Z1901 u69 69),(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨(R u6 Z638 6),Z3875,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,(R u121 Z2098 121),Z2814⟩,⟨⟨(R u1 Z809 1),(R (R Z4092 u43 43) u107 107),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1544,(R Z2328 u125 125),(R u121 Z2943 121)⟩,⟨(R Z1028 u5 5),Z1707,(R u57 Z2490 57),Z3333⟩⟩,⟨⟨⟨Z451,Z3713,Z451,Z451⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2722⟩,⟨⟨(R u70 Z674 70),Z4020,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1451,Z2156,Z2843⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4114,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1573,Z2360,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u6 Z1071 6),(R Z1744 u66 66),(R u121 Z2531 121),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1120 7),Z1829,(R Z2592 u122 122)⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,Z1306,(R u71 Z2004 71),Z2759⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1490 62),(R u124 Z2269 124),Z2889⟩,⟨⟨(R u84 Z931 84),Z4140,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1625,Z2422,Z3232⟩⟩,⟨⟨⟨Z368,Z3591,Z368,Z368⟩,Z1158,(R Z1875 u5 5),Z2647⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,(R Z1372 u123 123),(R Z2059 u72 72),(R Z2800 u126 126)⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,Z1519,Z2306,(R u57 Z2919 57)⟩,⟨(R u84 Z998 84),(R u65 Z1676 65),Z2468,(R u62 Z3278 62)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3644,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1213 u72 72),(R u6 Z1920 6),(R u84 Z2686 84)⟩,⟨⟨(R u6 Z647 6),Z3879,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1412 84),(R Z2112 u107 107),Z2823⟩,⟨⟨(R u65 Z824 65),Z4096,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1559,Z2333,(R u62 (R u57 Z2952 57) 62)⟩,⟨Z1037,Z1721,(R u57 Z2499 57),Z3341⟩⟩,⟨⟨⟨Z459,Z3739,Z459,Z459⟩,(R u121 Z1258 121),(R u7 Z1967 7),Z2730⟩,⟨⟨Z682,Z4024,Z682,Z682⟩,Z1459,(R Z2166 u122 122),Z2847⟩,⟨⟨Z878,Z4118,Z878,Z878⟩,Z1579,(R Z2376 u126 126),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u6 Z1077 6),(R (R Z1768 u3 3) u43 43),Z2547,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3550,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),Z1837,Z2607⟩,⟨⟨Z563,Z3803,Z563,Z563⟩,(R Z1320 u122 122),Z2019,(R u62 Z2767 62)⟩,⟨⟨Z739,Z4064,Z739,Z739⟩,(R u62 Z1494 62),Z2278,Z2898⟩,⟨⟨Z939,Z4146,Z939,Z939⟩,(R Z1636 u128 128),(R Z2431 u107 107),Z3237⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3603,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1184 u8 8) u20 20),Z1883,Z2659⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,Z1376,Z2064,(R Z2805 u126 126)⟩,⟨⟨(R Z789 u72 72),Z4082,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1533 u126 126),Z2313,(R u57 Z2923 57)⟩,⟨(R u84 Z1002 84),Z1687,Z2479,Z3317⟩⟩,⟨⟨⟨Z428,Z3663,Z428,Z428⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R u124 Z2690 124)⟩,⟨⟨(R u6 Z653 6),Z3883,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1418 84),Z2126,Z2834⟩,⟨⟨(R u65 Z832 65),Z4102,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,(R u62 Z2343 62),(R u57 Z2956 57)⟩,⟨Z1045,Z1727,(R u57 Z2506 57),Z3376⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3759,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R u7 Z1974 7),Z2739⟩,⟨⟨(R u7 Z695 7),Z4028,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2223,Z2854⟩,⟨⟨(R u84 Z886 84),(R (R Z4124 u43 43) u107 107),(R u84 Z886 84),(R u84 Z886 84)⟩,Z1584,Z2382,(R u57 Z3118 57)⟩,⟨(R u70 Z1093 70),Z1784,Z2564,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1847,Z2618⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,Z1344,Z2028,Z2776⟩,⟨⟨Z755,Z4068,Z755,Z755⟩,(R u62 Z1500 62),Z2289,Z2908⟩,⟨⟨(R u84 Z979 84),Z4152,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u1 Z1644 1),Z2444,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,Z1890,(R u84 Z2677 84)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1403 84),(R u57 Z2081 57),Z2810⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,(R Z2323 u125 125),(R u57 Z2927 57)⟩,⟨Z1019,Z1699,(R Z2485 u128 128),Z3321⟩⟩,⟨⟨⟨Z440,Z3707,Z440,Z440⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2704⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2142,Z2838⟩,⟨⟨Z840,Z4108,Z840,Z840⟩,Z1569,Z2351,(R u124 Z3098 124)⟩,⟨(R u6 Z1060 6),Z1736,(R u121 Z2523 121),Z3384⟩⟩,⟨⟨⟨Z474,Z3763,Z474,Z474⟩,Z1291,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z4050,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),Z2241,Z2858⟩,⟨⟨Z911,(R (R Z4128 u43 43) u107 107),Z911,Z911⟩,Z1590,Z2390,(R u62 Z3178 62)⟩,⟨(R u70 Z1100 70),(R (R Z1798 u67 67) u107 107),Z2570,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3505,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),Z1825,(R Z2588 u122 122)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3780,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1297,(R u71 Z2000 71),Z2754⟩,⟨⟨(R u71 Z723 71),Z4055,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1485 62),(R u124 Z2265 124),Z2885⟩,⟨⟨(R u84 Z926 84),Z4135,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1614,Z2412,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),Z1866,(R Z2644 u123 123)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,Z1365,Z2045,Z2786⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,Z1512,Z2302,(R u57 Z2916 57)⟩,⟨⟨(R u84 Z991 84),Z4161,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u65 Z1670 65),Z2461,Z3272⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u84 Z1202 84),(R u6 Z1912 6),(R u84 Z2683 84)⟩,⟨⟨(R u6 Z641 6),Z3876,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u124 Z1408 124),(R u121 Z2100 121),Z2815⟩,⟨⟨(R u1 Z811 1),Z4093,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,Z2329,(R u121 Z2944 121)⟩,⟨Z1032,Z1710,(R u57 Z2493 57),Z3335⟩⟩,⟨⟨⟨Z453,Z3733,Z453,Z453⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2723⟩,⟨⟨(R u70 Z676 70),Z4021,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1453,Z2158,Z2844⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4115,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1575,Z2362,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u6 Z1073 6),(R Z1745 u66 66),(R u121 Z2532 121),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3524,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),Z1830,(R Z2593 u122 122)⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,(R Z1317 u122 122),Z2005,(R u62 Z2764 62)⟩,⟨⟨(R u71 Z730 71),Z4059,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1491 62),(R Z2271 u107 107),Z2891⟩,⟨⟨(R u84 Z933 84),Z4141,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1630,Z2424,Z3233⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z1879,Z2648⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,(R Z1373 u123 123),(R Z2060 u72 72),(R Z2801 u126 126)⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,(R Z1529 u126 126),Z2307,(R u57 Z2920 57)⟩,⟨(R u84 Z999 84),(R u65 Z1679 65),Z2470,(R u62 Z3279 62)⟩⟩,⟨⟨⟨Z417,Z3651,Z417,Z417⟩,Z1216,(R u6 Z1923 6),(R u124 Z2687 124)⟩,⟨⟨(R u6 Z648 6),Z3880,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1414 124),Z2117,Z2824⟩,⟨⟨(R u65 Z826 65),Z4097,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1561,(R u62 Z2335 62),(R u62 (R u57 Z2953 57) 62)⟩,⟨Z1039,Z1722,(R u57 Z2502 57),Z3372⟩⟩,⟨⟨⟨Z460,Z3746,Z460,Z460⟩,(R u121 Z1260 121),(R u7 Z1968 7),Z2733⟩,⟨⟨Z686,Z4025,Z686,Z686⟩,Z1460,(R Z2167 u122 122),Z2849⟩,⟨⟨Z880,Z4119,Z880,Z880⟩,Z1581,(R Z2378 u126 126),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u70 Z1086 70),Z1773,Z2548,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3563,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1132,Z1839,Z2615⟩,⟨⟨Z569,Z3805,Z569,Z569⟩,(R Z1321 u122 122),Z2022,(R u62 Z2768 62)⟩,⟨⟨Z745,Z4065,Z745,Z745⟩,(R u62 Z1496 62),Z2280,Z2901⟩,⟨⟨Z942,Z4147,Z942,Z942⟩,(R Z1637 u128 128),(R Z2433 u107 107),Z3257⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1186 u8 8) u20 20),Z1884,Z2674⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,Z1378,(R u57 Z2070 57),Z2806⟩,⟨⟨(R Z790 u72 72),Z4083,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1534,Z2315,(R u57 Z2924 57)⟩,⟨(R u84 Z1003 84),Z1693,(R Z2482 u128 128),Z3318⟩⟩,⟨⟨⟨Z431,Z3670,Z431,Z431⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R u124 (R u84 Z2691 84) 124)⟩,⟨⟨Z656,Z3884,Z656,Z656⟩,(R u124 (R u84 Z1419 84) 124),Z2138,Z2835⟩,⟨⟨(R u65 Z834 65),(R (R Z4103 u43 43) u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1565,(R u62 Z2345 62),(R u57 Z3010 57)⟩,⟨Z1048,Z1730,(R u121 Z2516 121),Z3378⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3760,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,(R u7 Z1976 7),Z2742⟩,⟨⟨(R u7 Z697 7),Z4031,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2234,Z2855⟩,⟨⟨Z889,(R (R Z4125 u43 43) u107 107),Z889,Z889⟩,Z1585,Z2384,(R u57 Z3122 57)⟩,⟨(R u70 Z1095 70),(R (R Z1794 u67 67) u107 107),Z2565,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3569,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1146 71),Z1850,Z2621⟩,⟨⟨Z578,Z3823,Z578,Z578⟩,Z1345,(R Z2033 u8 8),Z2780⟩,⟨⟨Z758,Z4069,Z758,Z758⟩,Z1502,Z2291,(R Z2909 u128 128)⟩,⟨⟨(R u84 Z981 84),Z4153,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u1 Z1647 1),Z2453,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u84 Z1194 84),Z1892,(R u124 Z2678 124)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,(R u57 Z2083 57),Z2811⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1538,(R Z2325 u125 125),(R u57 Z2928 57)⟩,⟨Z1022,Z1701,(R Z2486 u128 128),Z3325⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3708,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2706⟩,⟨⟨(R u70 Z668 70),Z4017,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,Z2143,Z2839⟩,⟨⟨Z845,Z4109,Z845,Z845⟩,Z1570,Z2356,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u6 Z1063 6),(R Z1741 u66 66),(R u121 Z2525 121),Z3385⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3764,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1292,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4051,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),(R u124 Z2261 124),Z2859⟩,⟨⟨Z913,(R (R Z4131 u43 43) u107 107),Z913,Z913⟩,Z1609,Z2392,(R u62 Z3179 62)⟩,⟨(R u70 Z1102 70),Z1799,Z2573,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),Z1826,(R Z2589 u122 122)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3783,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1298,(R u71 Z2002 71),(R u62 Z2755 62)⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u124 Z2266 124),Z2886⟩,⟨⟨(R u84 Z928 84),Z4136,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1616,Z2416,(R u62 Z3184 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3579,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),Z1869,(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1370 u123 123),Z2051,Z2791⟩,⟨⟨Z775,Z4076,Z775,Z775⟩,Z1513,Z2303,(R u57 Z2917 57)⟩,⟨⟨(R u84 Z992 84),Z4164,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1673 65),Z2462,Z3273⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3632,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1204,(R u6 Z1915 6),(R u124 Z2684 124)⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 (R u84 Z1410 84) 124),(R u121 Z2107 121),Z2817⟩,⟨⟨Z814,Z4094,Z814,Z814⟩,Z1550,Z2330,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z1034,(R Z1715 u2 2),(R u57 Z2496 57),Z3337⟩⟩,⟨⟨⟨Z454,Z3735,Z454,Z454⟩,(R u121 Z1255 121),Z1952,Z2724⟩,⟨⟨(R u70 Z677 70),(R (R Z4022 u43 43) u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2161,Z2845⟩,⟨⟨(R u84 Z873 84),Z4116,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1576,Z2366,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u6 Z1074 6),Z1749,Z2537,Z3417⟩⟩⟩,⟨⟨⟨⟨Z141,Z3540,Z141,Z141⟩,(R u7 Z1127 7),Z1834,Z2594⟩,⟨⟨Z556,Z3789,Z556,Z556⟩,(R Z1318 u122 122),Z2011,Z2765⟩,⟨⟨(R u71 Z732 71),Z4062,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2276,Z2895⟩,⟨⟨Z935,Z4142,Z935,Z935⟩,Z1634,(R Z2429 u107 107),Z3234⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,Z1880,Z2650⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R Z1374 u123 123),(R Z2062 u72 72),(R Z2803 u126 126)⟩,⟨⟨(R Z786 u72 72),(R (R Z4080 u43 43) u107 107),(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1530 u126 126),Z2309,(R u57 Z2921 57)⟩,⟨(R u84 Z1000 84),(R u65 Z1684 65),Z2472,(R u62 Z3280 62)⟩⟩,⟨⟨⟨Z421,Z3654,Z421,Z421⟩,(R u57 Z1220 57),(R u6 Z1924 6),(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 (R u84 Z1416 84) 124),Z2119,Z2829⟩,⟨⟨(R u65 Z828 65),Z4098,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1562,(R u62 Z2341 62),(R u57 Z2954 57)⟩,⟨Z1041,Z1724,(R u57 Z2503 57),Z3373⟩⟩,⟨⟨⟨Z463,Z3756,Z463,Z463⟩,(R u121 Z1261 121),(R u7 Z1971 7),Z2736⟩,⟨⟨(R u7 Z688 7),Z4026,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R Z2168 u122 122),Z2850⟩,⟨⟨(R u84 Z882 84),Z4122,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1582,(R Z2379 u126 126),(R u57 Z3116 57)⟩,⟨(R u70 Z1089 70),Z1775,Z2562,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1840,Z2616⟩,⟨⟨Z570,Z3806,Z570,Z570⟩,Z1322,Z2023,(R u62 Z2770 62)⟩,⟨⟨Z746,Z4066,Z746,Z746⟩,(R u62 Z1497 62),Z2283,(R Z2906 u128 128)⟩,⟨⟨(R Z950 u67 67),Z4148,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1638 u128 128),Z2435,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u84 Z1190 84),Z1886,(R u124 Z2675 124)⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,Z1381,(R u57 Z2072 57),Z2807⟩,⟨⟨(R Z791 u72 72),Z4084,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1535,Z2317,(R u57 Z2925 57)⟩,⟨Z1004,Z1695,Z2483,Z3319⟩⟩,⟨⟨⟨Z433,Z3689,Z433,Z433⟩,(R u57 Z1229 57),(R u70 Z1940 70),(R u124 (R u84 Z2693 84) 124)⟩,⟨⟨(R u70 Z661 70),Z3885,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1420 124),Z2139,Z2836⟩,⟨⟨(R u65 Z835 65),Z4106,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1566,(R u62 Z2346 62),(R u57 Z3012 57)⟩,⟨(R Z1051 u69 69),Z1731,(R u121 Z2519 121),Z3380⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3761,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1275,(R u7 Z1978 7),Z2745⟩,⟨⟨(R u7 Z700 7),Z4048,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2236,Z2856⟩,⟨⟨(R Z896 u66 66),(R (R Z4126 u43 43) u107 107),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1586,Z2385,(R u57 Z3123 57)⟩,⟨(R u70 Z1097 70),(R (R Z1796 u67 67) u107 107),Z2566,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),Z1851,Z2639⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,Z1348,Z2039,Z2782⟩,⟨⟨(R Z761 u8 8),Z4070,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1508,Z2297,(R Z2910 u128 128)⟩,⟨⟨(R u84 Z982 84),Z4154,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u1 Z1649 1),Z2456,(R u62 Z3266 62)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3617,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u84 Z1196 84),Z1895,(R u84 Z2680 84)⟩,⟨⟨Z633,Z3873,Z633,Z633⟩,(R u124 Z1405 124),(R Z2086 u43 43),Z2812⟩,⟨⟨(R u1 Z800 1),Z4090,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1541,(R Z2326 u125 125),(R u57 Z2929 57)⟩,⟨(R Z1025 u5 5),Z1704,(R Z2487 u128 128),Z3327⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3710,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1246 121),(R u70 Z1947 70),Z2707⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,Z2145,Z2840⟩,⟨⟨Z854,Z4112,Z854,Z854⟩,Z1571,Z2357,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u6 Z1067 6),(R Z1742 u66 66),(R u121 Z2528 121),Z3388⟩⟩,⟨⟨⟨Z501,Z3775,Z501,Z501⟩,Z1293,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4052,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2262,Z2880⟩,⟨⟨Z916,Z4132,Z916,Z916⟩,Z1610,Z2398,(R u62 Z3180 62)⟩,⟨(R u70 Z1103 70),Z1800,Z2577,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
