import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8389615723) (lf 155655) (lf 155655)) (node (lf 3837174991453258285064) (lf 125356808634426) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 8486466154191170060422) (lf 61029942616135)) (node (node (lf 119307280507029) (lf 12080021511) (lf 119307280507029) (lf 119307280507029)) (lf 12416639127) (lf 15906480325) (lf 62129722712165)) (node (node (lf 12819095703) (lf 92369177608216) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 14564384919) (lf 62129856946281))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 139650862661696) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 1220629) (lf 3277117) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 119311039013063) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 786439) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 14966972619) (lf 139104127639757)) (node (node (lf 11476967587) (lf 98967321215016) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 6510288981) (lf 141303419347153))) (node (node (node (lf 110512261243017) (lf 17249067231) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 53332690051161)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 1080978823360118928) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 119311240331416) (lf 1007715))) (node (node (node (lf 1679533) (lf 141304291786944) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 4280131071041755430980)) (node (node (lf 118209782145171) (lf 786437) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524836) (lf 981897982156300482) (lf 1080992019110461608)) (node (node (lf 14832607389) (lf 14630469649) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 53332555817045) (lf 7852433461)))) (node (node (node (node (lf 1335429) (lf 8523833435) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 138550948364346) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 1135028616763703500)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 495453140528414758)) (node (node (lf 119307280507017) (lf 12482723847) (lf 119307280507017) (lf 119307280507017)) (lf 12282290327) (lf 5436465223) (lf 68726792478765)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 14430036119) (lf 508967238012370992))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 128104984289417) (lf 13422559304) (lf 128104984289417) (lf 128104984289417)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 86321931657363) (lf 3195205) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 119310502125705) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 16040845519) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 5973385241) (lf 141303419314353))) (node (node (node (lf 237585) (lf 141304358756543) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 436900847076180000)) (node (node (lf 47832447000599) (lf 11274616837) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 58829979623499) (lf 7047028777)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 833265998702641304) (lf 6107603027) (lf 69826572574767)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 4501428942933745877018) (lf 811059))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 15435874400) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 4280131071041755185188)) (node (node (lf 7896026205551489900678) (lf 15435874309) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163456660) (lf 6241787981) (lf 1925227)) (node (node (lf 4228128799) (lf 15301640209) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 118761551593620) (lf 131407411994831)) (node (node (lf 127005338427555) (lf 125356540198966) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588483047582) (lf 68725718605901) (lf 1892567)))) (node (node (node (node (lf 1597575) (lf 8255135803) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 117660629778496) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 1135028616360984732)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 3837319128084159971396) (lf 15638257863)) (node (node (lf 119307817394325) (lf 13422362631) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813337) (lf 6375989319) (lf 68726792429613)) (node (node (lf 106113677910173) (lf 119856968712216) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 48934106603593) (lf 132507192107185))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 131954818023496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 128107668906181) (lf 7047274569)) (node (node (lf 120407194837147) (lf 16107044871) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 11275075624) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 5973286937) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 140203773386943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 128657222615126) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 6913040483)) (node (node (lf 87421443301523) (lf 12214255621) (lf 87421443301523) (lf 87421443301523)) (lf 4279914871868140961828) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 10537361557) (lf 12885426193) (lf 10537361557) (lf 10537361557)) (lf 4501284810151336230954) (lf 1744981) (lf 69826438291535)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 122610245001371) (lf 958565))) (node (node (node (lf 1695889) (lf 3260681) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 17046683744) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 48930482233367) (lf 16107217008) (lf 48930482233367) (lf 48930482233367)) (lf 279253966913945638) (lf 14027432139) (lf 130307900137643)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 52232775721031) (lf 140203773452495)) (node (node (lf 8486322021408760414342) (lf 138550679928886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356228129) (lf 53332555767837) (lf 7852597305)))) (node (node (node (node (lf 873787397950718084) (lf 563017031415988284) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402121) (lf 126456722931776) (lf 128104447402121) (lf 128104447402121)) (lf 141300197630113) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3326241) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 114912455614661) (lf 16040911015)) (node (node (lf 119309428072601) (lf 14362001415) (lf 119309428072601) (lf 119309428072601)) (lf 4362543159) (lf 14027448519) (lf 132507057873069)) (node (node (lf 864779649745649808) (lf 128653061865496) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472877) (lf 53332287348761) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 69827176546366) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 119860995244116) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 1004422578034032798)) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 128107668906121) (lf 62129454227529)) (node (node (lf 102815008776339) (lf 17046683655) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 132505178595533) (lf 9298240007368015970476)) (node (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 119311307448473) (lf 1007733))) (node (node (node (lf 1286277) (lf 141304358904001) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 14630518874) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 118208171548823) (lf 13422862408) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 4280040988602572242964) (lf 132507192090831)) (node (node (lf 56628540203047) (lf 139650057355316) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 999920078253801626) (lf 8389566549))) (node (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 138553766936676) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 129757741613220)) (node (node (lf 3246879176145877778440) (lf 10200743943) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015777091735) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 16912449553) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 423386749323493398) (lf 9372026984762365821102)) (node (node (lf 31338833174565) (lf 116560715481146) (lf 31338833174565) (lf 31338833174565)) (lf 292768064398032928) (lf 68725718556701) (lf 7785349176))))) (node (node (node (node (node (lf 548883) (lf 8389615707) (lf 548883) (lf 548883)) (node (lf 3837174995301750325256) (lf 126456320278586) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 139103053766813)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 8486466157489772093574) (lf 61029942616103)) (node (node (lf 88520954929289) (lf 12080701492) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 15906611405) (lf 68727060930667)) (node (node (lf 14966579351) (lf 98966247473176) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 14967038151) (lf 62129856913457))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 116561655005256) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 7969822190145161576584) (lf 1106016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543157) (lf 16040714443) (lf 139104127639725)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 53332287332377) (lf 141303419347121))) (node (node (node (lf 6198790635083801870468) (lf 17249067199) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 53332690051105)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 8560262142083443769480) (lf 7584161865)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 1080978823360086160) (lf 69826572574827)) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 1794139) (lf 1007699))) (node (node (node (lf 918828892453732484) (lf 141304157569216) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 4280131071041755430948)) (node (node (lf 6715326495144419672198) (lf 1089632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366442524820) (lf 1053955576194228418) (lf 1049465172316979368)) (node (node (lf 8117414157133615939732) (lf 14630920282) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 120960776315076) (lf 140203907735759)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 68725987057755) (lf 2089191)))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 139650460008506) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 995415378645057692)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 57729259987013) (lf 468430992672604198)) (node (node (lf 119309428007063) (lf 12483354682) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 6376005711) (lf 68727060930661)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 999917878962077846) (lf 508966138500743216))) (node (node (node (lf 73735) (lf 140754468700348) (lf 73735) (lf 73735)) (node (lf 128105521160329) (lf 125357748158536) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 99516071190675) (lf 3342661) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 119311039013061) (lf 7584161895)) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (lf 4362543145) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 55528894275619) (lf 116559507521576) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 6510288969) (lf 132506789224625))) (node (node (node (lf 368657) (lf 17114718431) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 14362083414) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 436900847076114464)) (node (node (lf 47832446984211) (lf 11275378728) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579221) (lf 58829979639883) (lf 132506789404901)) (node (node (lf 6241394717) (lf 12215001142) (lf 6241394717) (lf 6241394717)) (lf 864792845495894168) (lf 6107619411) (lf 69826438324327)) (node (node (lf 8412526037914533249156) (lf 119858847760436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 122610379350219) (lf 679987))) (node (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 15704342624) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 7896026205551422750854) (lf 15436128358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 7315529805) (lf 61030076604459)) (node (node (lf 6375612447) (lf 15302008932) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 120960574849172) (lf 131407411994799)) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 68725718605853) (lf 1892535)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 119859653066816) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 1826911)) (node (node (lf 5570207763) (lf 3293463) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 3246987285079943315464) (lf 15638257831)) (node (node (lf 101715094446217) (lf 13422878792) (lf 101715094446217) (lf 101715094446217)) (lf 3825655861) (lf 7449731143) (lf 132507057873125)) (node (node (lf 106113677910169) (lf 10201333784) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 5973401685) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 140202699612319)) (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 119310502109321) (lf 7047274537)) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 101553310987325458780586000) (lf 9298240007368016167116)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 119311441764553) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 1153061708313116862) (lf 1286289) (lf 1286289)) (node (lf 1053944578930204834) (lf 131955757547606) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377247941) (lf 7181475939)) (node (node (lf 100615582834835) (lf 12214902838) (lf 100615582834835) (lf 100615582834835)) (lf 4279914871868140961812) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 12684861595) (lf 12886089792) (lf 12684861595) (lf 12684861595)) (lf 4501284810151336230938) (lf 48933972369429) (lf 69826438291503)) (node (node (lf 56628540153895) (lf 128654940913716) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 122060556427466) (lf 958549))) (node (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 129757943210180)) (node (node (lf 31337759301641) (lf 16912523388) (lf 31337759301641) (lf 31337759301641)) (lf 279253966913945622) (lf 13758980293) (lf 131407411765419)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 423386749323591750) (lf 9372026984762366017742)) (node (node (lf 8486322024707362447494) (lf 139650191573046) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738222010401) (lf 68725987057741) (lf 7047159865)))) (node (node (node (node (lf 73733) (lf 4612235521360850026556) (lf 73733) (lf 73733)) (node (lf 101716705222821) (lf 128655746220096) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 14362402902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 14966989007) (lf 139104127639781)) (node (node (lf 864779649745617040) (lf 131951596797976) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472861) (lf 5973401673) (lf 132507191877809))) (node (node (node (lf 40134926082057) (lf 69827176415294) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 14227865684) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1144036915530088606)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 8560262142083443769540) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 119311374647496) (lf 958563))) (node (node (node (lf 1679493) (lf 141304224686273) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 125358956118106) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 57731139264549)) (node (node (lf 118209782161559) (lf 14228168788) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 96218610196643) (lf 102266795671606) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 120960977551514) (lf 8389566517))) (node (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 12819308727) (lf 14832771277) (lf 129758144315562)) (node (node (lf 10671579287) (lf 16912621692) (lf 10671579287) (lf 10671579287)) (lf 95507501207548606221221916) (lf 423386199232135190) (lf 9372026984762097385646)) (node (node (lf 31339370061863) (lf 117660227125306) (lf 31339370061863) (lf 31339370061863)) (lf 292766964886405152) (lf 121510733455565) (lf 63778654453816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8389615675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3837174995301750308872) (lf 128655343566906) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389105) (lf 139103053717709)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 101715631349911) (lf 12214255623) (lf 101715631349911) (lf 101715631349911)) (lf 12819292327) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 14966841503) (lf 100065759117336) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 122609976533143) (lf 508967238281003088))) (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 117661166649416) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3309887) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 114912455614601) (lf 7047274597)) (node (node (lf 7969822190145161560200) (lf 15301640199) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639465) (lf 14966972615) (lf 139104396091621)) (node (node (lf 93469629776035) (lf 102265856147496) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 5973385289) (lf 132507057660081))) (node (node (node (lf 7379382255801213173892) (lf 141304358887647) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 53332690018385)) (node (node (lf 30238247673875) (lf 1187973) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 8560262142083443753096) (lf 7584161833)) (node (node (lf 981886983952629915) (lf 12080021521) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845495992488) (lf 1080978823225868432) (lf 69826572574823)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 52233044189259) (lf 1007667))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 3984965149814424109092)) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167217803412) (lf 1053962173398221003) (lf 1080992019110232232)) (node (node (lf 1302559) (lf 786449) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 127005875314855) (lf 119858981978166) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548574) (lf 53332555816989) (lf 2089175)))) (node (node (node (node (lf 1204359) (lf 8255266907) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 1135028616763703452)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 495453140528185382)) (node (node (lf 88520954912905) (lf 12885426183) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 7449747535) (lf 68727060930605)) (node (node (lf 87045020344130017658339344) (lf 116558433779736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 1777753) (lf 132507192107241))) (node (node (node (lf 188423) (lf 1153060608667254972) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 126457259802696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3342663) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 128107132035269) (lf 62129454243913)) (node (node (lf 87421711769747) (lf 15704342535) (lf 87421711769747) (lf 87421711769747)) (lf 4362543129) (lf 1712209) (lf 139104396091565)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 53332287234073) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 17114718399) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 436900846807679008)) (node (node (lf 47832447049751) (lf 12080021509) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286613) (lf 113813212455107) (lf 128108608659657)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 864792845361676440) (lf 5839151171) (lf 69826438324303)) (node (node (lf 8412526040113556504708) (lf 12080382004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 122610379350171) (lf 549502932790951986))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 16107044960) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 1253401) (lf 15704342533) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 6241755205) (lf 131407546245323)) (node (node (lf 2080595991) (lf 15435874321) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 990910679573102740) (lf 140203773485263)) (node (node (lf 6715398561535624495238) (lf 128655075131446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1581121) (lf 53332555767885) (lf 1761463)))) (node (node (node (node (lf 1597587) (lf 563017031416119388) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 12885688384) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728417) (lf 53332690034775)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 3837319128084159971336) (lf 128108608413863)) (node (node (lf 119307280490633) (lf 14227767303) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558569) (lf 7449862223) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 125354526933016) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 53332287348809) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 140202699579599)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 120407060603027) (lf 16912449543) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 101553901283135817486237712) (lf 9298240007368016167084)) (node (node (lf 99517145063587) (lf 126455112319016) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 119311441764505) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 141304359002353) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 138552827412566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7822338331541218279556) (lf 7181492323)) (node (node (lf 118207768879251) (lf 12483338298) (lf 118207768879251) (lf 118207768879251)) (lf 4279896855820162596884) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 14832345243) (lf 13422362641) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 4280059004650550607940) (lf 132507192090855)) (node (node (lf 30239724199971) (lf 131953475846196) (lf 30239724199971) (lf 30239724199971)) (lf 105015911309471) (lf 999920078253801626) (lf 958517))) (node (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 129757943210148)) (node (node (lf 3246879176145877778452) (lf 17046741118) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 252231819058266134) (lf 14832738507) (lf 130857723322570)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 423386749323591702) (lf 9372026984762366017710)) (node (node (lf 8486322024707295297670) (lf 105565599039546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533936) (lf 68725987057693) (lf 7785480280)))) (node (node (node (node (lf 172037) (lf 563013732344234044) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 131954281152576) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 128106595147973) (lf 15503777959)) (node (node (lf 7969714099905612644488) (lf 14630469639) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655849) (lf 16040730831) (lf 130307900350669)) (node (node (lf 864779649611399312) (lf 138548666662936) (lf 864779649611399312) (lf 864779649611399312)) (lf 139100905971885) (lf 5973401625) (lf 141303419347177))) (node (node (node (lf 79791760533807327459983364) (lf 69826371108926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 1144036915530023070)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827363070096) (lf 7969930299079227113608) (lf 7047258185)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 125906229436579) (lf 139649252048936) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672799) (lf 119311374647448) (lf 958547))) (node (node (node (lf 1417373) (lf 141304291885296) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 59930430971973)) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 129207314800843) (lf 132506789159081)) (node (node (lf 12684861589) (lf 14362001425) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 121510599237781) (lf 140203907735783)) (node (node (lf 100616656707747) (lf 105565330604086) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 122060489179290) (lf 7852564565))) (node (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 128658296356966) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 84122774184073) (lf 11274616839) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 15906513101) (lf 130857655943338)) (node (node (lf 12819095707) (lf 17046683665) (lf 12819095707) (lf 12819095707)) (lf 95509714830349899919622172) (lf 122610110881991) (lf 9372022478413690945710)) (node (node (lf 57727649128487) (lf 119859250413626) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421881) (lf 139103053766869) (lf 6980042808))))) (node (node (node (node (node (lf 1204357) (lf 8523833451) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 495453140528414790)) (node (node (lf 119307817394327) (lf 12214919222) (lf 119307817394327) (lf 119307817394327)) (lf 12819292311) (lf 1695823) (lf 68726792478797)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 14967038103) (lf 508967238281003056))) (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 119860189937736) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 69825364418591)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783081) (lf 128107668906183) (lf 57731273498697)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 16040714439) (lf 132507057823949)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 48933972287513) (lf 141303419314385))) (node (node (node (lf 7379454313395251101828) (lf 141304358887615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 436900847076180048)) (node (node (lf 30238650343447) (lf 10201636888) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 1663051) (lf 62129453998121)) (node (node (lf 981886983818403986) (lf 12080783412) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845495992472) (lf 5839167571) (lf 69826572574799)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 4501428942933745877066) (lf 811091))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 15301640288) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 4280113054993776934948)) (node (node (lf 7896026202252887867526) (lf 15301910628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366241058964) (lf 5436448837) (lf 1080992018976014504)) (node (node (lf 2214846487) (lf 1187936) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 120960776315028) (lf 140203773485287)) (node (node (lf 100617059360931) (lf 12214599734) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751483038) (lf 68725718605909) (lf 2089143)))) (node (node (node (node (lf 1335431) (lf 8255266875) (lf 1335431) (lf 1335431)) (node (lf 101716705222823) (lf 116561118134336) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728441) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 57729796874311) (lf 16040927463)) (node (node (lf 101715631349909) (lf 12886007872) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558581) (lf 5302214727) (lf 68726792429645)) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 53332287348821) (lf 141303419363565))) (node (node (node (lf 319495) (lf 139104060407996) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 128656283091016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 114912455598217) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 15704580202) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 119858042454056) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 6510288921) (lf 9445818464107210014896))) (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 436899747296051232)) (node (node (lf 84022336846697872777953286) (lf 12080685108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 2213861519564692815892) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 5839151123) (lf 69826438324271)) (node (node (lf 8412526040113757855876) (lf 125356405981236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 121510733373595) (lf 1024117))) (node (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 16912449632) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 31338296188951) (lf 15704563818) (lf 31338296188951) (lf 31338296188951)) (lf 34638441930775) (lf 7315497029) (lf 131407546245291)) (node (node (lf 4228112407) (lf 15436226662) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 1761367) (lf 140203773485231)) (node (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260921) (lf 68725987057749) (lf 139653413519542)))) (node (node (node (node (lf 1597603) (lf 563017031416119356) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 125357211287616) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695665) (lf 69825498701915)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 3837319128084159954952) (lf 16040911047)) (node (node (lf 119309428007061) (lf 14228185172) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558553) (lf 14027448523) (lf 132507057873101)) (node (node (lf 725166411895472272) (lf 126454038577176) (lf 725166411895472272) (lf 725166411895472272)) (lf 139101174472885) (lf 6510288983) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 69827176546398) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 1144036915530088654)) (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 128107668971721) (lf 7584161893)) (node (node (lf 120409073885339) (lf 16912539772) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 114912858317001) (lf 8855504637150434525356)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 119311441666201) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 141304359002305) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 106993846205060452603936802)) (node (node (lf 100615985504407) (lf 12885991488) (lf 100615985504407) (lf 100615985504407)) (lf 4279914871868140847124) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 4280059004650550607892) (lf 140203907735787)) (node (node (lf 56628540137507) (lf 138550545711156) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 122060556427418) (lf 8389566565))) (node (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 131956697071716) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 127558718357668)) (node (node (lf 3246879172297385738248) (lf 1187975) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 279253966913847318) (lf 15906480331) (lf 130857723322538)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 396364601467912214) (lf 8855513644349823500462)) (node (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 68725718556749) (lf 7785480248)))) (node (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 138551351017536) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 84672462880915) (lf 3260721) (lf 84672462880915) (lf 84672462880915)) (lf 91882494649641645491191824) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655833) (lf 13893198023) (lf 130307900350637)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 53332287332425) (lf 132507057856689))) (node (node (node (lf 79791760605864921497911300) (lf 17249067247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 1144036915261587614)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 8560226109437932765320) (lf 7047258153)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 941365585509941392) (lf 1957999)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 96111964126363120197550110) (lf 119311374549144) (lf 958515))) (node (node (node (lf 1679517) (lf 141304291885248) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 57731139018789)) (node (node (lf 118208171532435) (lf 14630821978) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 129207314768067) (lf 1080992019110461640)) (node (node (lf 14832345237) (lf 14362484822) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 119311307415701) (lf 132507192058063)) (node (node (lf 127004935774371) (lf 109963377180726) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 1810525) (lf 7852564533))) (node (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 61029942616163)) (node (node (lf 101715094462613) (lf 11275395112) (lf 101715094462613) (lf 101715094462613)) (lf 12416639143) (lf 14832738501) (lf 1941613)) (node (node (lf 14966579355) (lf 17046839422) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 14967054551) (lf 1974385)) (node (node (lf 3837174995301750325284) (lf 12483035194) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421873) (lf 121510733455517) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c4218a9910520c64398872d153a1fea065c0cd0196075c0ec886700092c361ad85dc960f02842ab4afb95f628ec5868a710fca2ce45254afb966629bc57d8b070486259c4718b1b09ea181c0314b1b966629bc5868a71160e2bec37882490496090c4b3892311c620bc4138b1b06b20d541c383910032018c26884f300fe15ac4208099015a06740c34b0d966629bc57d8b070492092c12189671246238c4048b0d14b2137c26e84d7003201fc031813f0c062cda59cc5510ade2ccc5378b0715f61bc412187b912ce238c59c83870722018c27a87e30fce209c54c8a6913ce21545684b39966629bc5838afb0de22ce44174b3d81420b5259ccb3314de2c1c57d86f10486259c47184f500c6055459c4b3395f62c1c124824b0486259c49188e30ffe200c5388a5909be137426b801900fe018c599813f07b62cee0b0835e967320a4421835e966f0d7c59ac1850bad2cce57d8b070492092c4b3892311c61ffc4018a7114b2137c5948019166304fc2eb4b2f878a0d7a596c0c905e52c560e982f0961703242ba4afb960e092412189671246238c57d8b0b14e21ffc4048a6f14b204f409b807f15de018c37a86010a52174a585cafb160e092412189671246238c58a8a6f1006296409e813716522c2c03185d31647140c37a4b15962a1ee4591882f10561f8c38a885714d229b450a87e7165d2c8e57d8b1512ce238c0aa8aef16462cae41f88289647259c471815515de1bd257dcb2d162a2c8c2ee8a59101229c44018a6f16562cc438d881f0e2a2bec4294b31965a1bd2597c9e706322b32596c92312ce2c5459185dd14b220245388b0b07b60d7a595c35f108620aa591cb15160e09241218b2314b220245388b27909e0d7a591c9671246238c2ed8b2914e21ffc5378b230c06018a58acb070492259c4918359164e29c458a8a6f100629642ee8b298c6618c403f4b15964e29c44b388e3070e0e345908a15139a2ca453687e316292ca63ab86f490cb00140d88864964f2c1c1ac824312ce238c3ff880914de29641c88063164718042ed4b198c02018a583cb0706c6248c4b38b1914e22c8c58586fd0dee2c1c4718b2114de200c52c84dd00fe2c961ec836496472c645388b0707b60d92590c39115dd2c6e4b388e309be135452c880314de0e441c7806296332c1c4b388e30ffe29bc58c8363161b1ffc537839116192c6637d8aef07220d8a583c9671246238c58c8153160e04f458b8b0b14e21ffc5868a6f15de1bea58bc6f70dfa09c427b8062960f2c640a9896711c6296458b8803160d2c664b3892311c62c8409e813706ba2c6437b86fd15de1374537807f0ffe2c6a590ca591012200c5388a6f06ba2c641eb83c70dee279c50a87150e360c645368b1f9596299a58ec28d03492c6e1ec8a70963305f44b3892311c60a4403f876d0a4629c437d87ff101229bc52c813715dd2c5e52c880314de20245388387071a28544e686f70eae1d9c5368b1594d22c4e3dc8b1186462b32587c76f0ded2c364b388e30ffe20245378a59071e135c0314b0b8ede1db403f4b0990fe21a6028886910e92c1e5778a6e960b1d043444b0386462b2a580c4df0df52bfe002886580a2219445f887295fb1adc3314adb900e29c409b813f027a259c49188e315b601fc31885d309b2133c00c8063047e1cc4396835d15f7299c53683d7078e279c57b8a1495b7201c538813712ce238c1ec8adb09ee018c57cc26506b92bde18c8aca95b7201c53883d915b61f0c09b813f0ba6184c316835d12ce248c471823b048a018c00c8501149628ec2c98af58ae62bce22f843295b7201c53887b90dd22b6c4158af31082174a579c82b10aa29b44b3813711c613dc03184e30e6210bc53385630d6e2bc62c687f495b7259c49188e315e2137429084d9099e29ac2eb8801100e203c5378a7113fe04fc09b801900c608fc1c7835d105620bc1eb88550e6209bc4f38a6d14ce2b6c5654af192ce238c2ed85d30c6214a4538880b100e1ffc4ff8a6b14de04dc577882f06b21be2577c7230e42018a576c4dd15d718c42e94ae987020d7a573c7d505a12b9635587f495c70edc41c4ae186ea205a56fc46b15bb13642194adb861a0c4c17089cc90cf01ac43388c110fd2b6643f806a95af0c643fb4ad5858e1f32569c42f0de92b463fa87f90d560c6450e4acf8676048a566c6ab0fed2b2e3e88ac98d6e1fda563ca9914762b163e987f8958702e42b44ac195321fe255ecac3143228744ee86ab157a2a7c18e831f0fea0c344d389890fa21f4c50b8ac1141d2b0e56189ef14fe0c643fe87f90d422a7435887d30ce628c42288aae95872af4186831906560cb419189eb137e268c4c286ab0fea1f443e989e913c22b060e18abf81720b9255ec7fd0ff21a8454e86ab0d861f4c3398a3f08a228b255dc4511573070c33b4ab793a21aac4ea4aad955a2a8255ac32313b92ab65518aad03862ace4ee8ab18656268a557ca3f0d56290a556caa3063a0c640e189a69557163454c856308a22aa65538a4b0b562892553c5970b3628a2552c9df0b36278a551c30d05c22a8654f89dd064626fa54fc3130632270a54eca9d14e61aac53b4a9d8d4a1adc53f4a9b949a165c5334a99952e28dc2cb8a3a952f16842c98a4a952b1fd4549c7d10fa628f2548c025013605440a0806d00c5) (ReplayFast.packedGroup 6 0xc7c6304cab8d6e1ff2654c2c7194f151c3e64c9f80ae014c64f4ca58bbe155a57ec7d115f9328e2f085569943138c2ee4c9f8aba182a64ec8551051326e42a88269933023404486a10d7e08dc4a14c9787622eb264ac74b0d0d324e30d88369923151c2f78556991f0b1c179478b8a621e2a646c7d119171a943fa4c898e961a22643c3310849321619787fc99071f44640c6bf0fe931fe3e8880118fb1c1440b4ad5901e2b5207cc0c901f131ee3e886530e0231e635b866096132c240354c778a621e1263ac2bf05e531ce403874b17e93156046808b06460c4c62a895298e30c8c160836915cd2d66047808d10aa2d62637c5490bc21552439c87300a131b618987f898d70234045830d0626106c1e0894a98d30d9c40c4c6786de2062632c30d0ff1318e1e3842098c308d462fc1e512953176051855698b70cb43fc4c59875a0d7262bc4630ae53156628894a98a71adc4bb4c51879a108a627c32516a53136381881498971c1433043a5885e13cc22d43a3874a01741d14b7d90b631245b7872b16f9312641588290c0e2eca623c7ff1031311619b8c4383ca08d25b7c39b16dd310627e84f90ce530fe5a084e0987b13fc22a46c189fe116a35cc6c10d7226a435d8a2a8d731b1c35c89b298771d843da4c3980aa015c047873b0f6d1b063608a76986730bc3978731186530de33b88e6986b30bc396872b18672c640318c31873620aa617c82710520e6458c46c194621b044dc46a78d4e28b436089b48d4f1a9c35489a8985b05d40c084209633180c58c4c2b88ee10ca614c5230a2e1ed2613c7630a761ed2612c39705c5308e3648c2186561ff260fc32b0fed30762cd87f49837202441d4ba782b6140c5d34c198566107260bc7d5182b0c8c3fc4c138b2e1fe2608c1db0465303e35887f4981b202c41d4c0b8d421fd2604c6ff0ce5301e3ea87f6980b1a843fb4c038e7e20da600c58d0ff92ffe36487fc97fb0edc5d64bfb84da018a5fcc58d0ff12fde35f87f697eb0ecc41c4bf38d8a1fda5f8c82b10520b8c0af8aee97df0ecc1784bed87662eb25f5c3b31075228e03583bf110622ec4514be98c0a20ba5f3c1c30db219d25f2c62117c70ec441d4be18e5a0e744144bdf8caa2f763558bdb88c61a1a5ecc327172d2f5e0e186d90e2619d25eac88b117e2252286c50b0a192e3e19e8b8e96ef0cf45bb4bd38d561ff25e8c38105c12f3e19e82b308352f3636187fc916f0c7c3fc4887916e21b6035886d110d2f2e1b7835297930eb45d64b518fb62d425e3c3ad10752f161c6882e978704fc1b24bc18e4e018a5dfc6b30fed2ef61cb882a8ea31d4441b4bbb8e8a20da5dcc39705c12ede2288672976b1cac3db4bb38e562e9a5d8c6510d0d19a6328868a8ccb19943dd8668975f0f5c1af4bad8c3620ea5d5c28d00fd143628688369753184c41b4ba78e5a018a5d2c7cf15992e8e3a288389743114433b4b9f889a158a5cec2c705e12e6e309883a973306141f44b978faa1fe25cac38706bd2e4e3e787f897231d1c41b4b8f8566108a5c6c38d06bd2e2e16f86789713188441d4b8788a6018a5c2c36b10312e0e31584dd0bb92e06223856296ff1cc40314b7d8c0a209a5bdc3c715d12de630b883a96ef0acc2124b758faa0b525b9c4df0bb92dc6159823496df0e640314b6d803e007416a4b6b867a2da60e1822e96cf070c1704b658fa21fea5b1c7d10ccd0b5e2f18818859f0b3c3df82d696c3215c4134b5f88a213125aec71b10512d6e22f857296b31d743da4b57872e10925aac857072e20a25a9c7d50ff52d46160836f05a12d3e27f8062969b1f7421c8666969719443314b4988a6157c1738395168f0e4c0314b4189ea2d025a2c6770cea1404394806295f7149c57d4b3984961bf2594c7d30fe92c4e3f48b130862147c348847d00fe138c29e828309ee1ec2589c52315f70a4403f4ae18fb62b8256dc4df04960062433c4f704ca018a0ebcafb14d620344008a5914de075c4338adb15f629ac59481d7101a175c52c48679652075c57d8a6b101a29642eb8afb14d620045378387142a2ca4433880714e20d5c42987e310aa2c4a594cafb14d6203452c8b29026e201c538896703ae200453788e316720e3c0318b45070e209c50a87e30e562c4e5348b1314d92d1657d8a6b100e21045384b3995f629ac4068a591652075c4008a6f15b72b6c4174b2995f629ac4008a6f100e29c44718967101a29640eb892316520f644208b3896871d045344b3986be209c1c8838f00c613dc2ed486795f629ac4038a711096219a599c1d30d11219e0eb8afb14d6201c538880114de203452c896712462ccc42388670a4617641ab882a9667075c57d8a6b101a296459985230ba52c4e57d8a6b100229bc1c68b1313992cce0eb8afb14d6201c538880114de203452c896711c62ce4599839100c620fc2e98b4189ee209a59fcacd14d12cce57d8a6b101a29644b3892306ba0d7c1458b3296732bec535880114de203452c896712460e3c1ae835f04762cce09e807e963708ec1b0486787b60f6403f41d795f629ac4008a6f101a2964300896711c6180c031838f0bfa201c53881d706ba0994414885710aa1f943f187e703b32a6455e41d795f629ac4008a6f101a2964300896711c6180c031838f0bfa201c53887b9078e0f5c50a89e70fca)) (q (ReplayFast.packedGroup 6 0x359e6b4897f127e156c4b3858d1ad616cc4af854b0c2a359a6b5c7e50b7d35a649f855b12ce16342ef86171ad216cc4ab8bd9128e02340458d110c9225dc0c5895310b60e5c2128b77061a2ffc4a14d6992ce185c49f858d12be16fc2a58d67811e02242b9845f097e1a843fa87fd0fa20cbc4b586db128535962a585749ac7216c6ac4d618e9620da6afc7250f6535761db883a9ab71f443314d599a2225da630c32f18c2250a6abc6a10d621b0c4b78b5912ed3556061858d0b02257c6a9c54b0c2a15d26a0c8431a81353e00a813f1941353625e89569a83350442a885912f6259c4a987e70fca252c4af83191a4d35066a085df12ee20fc3f1835d06be25bc6a68d4f12e635444bd85fd12ce33d44ad4d518f9e31364008c4c9a9f1f9c6a0835f107e0d744bb87e312de1aac6a685cf011a022c02b80550dea207c4bd873d0f9e1fdc186841b15593536038806f00da015c02a80530286004c00a824f09c21bd440f860e9a9716843fc4d41904601540298d41128e0eac42c8977104625ec3ed87e70fc6252c4b78d4986262b326a0c7e71296208c4b3838112a625ec18c87e512be349e2cb8b929a3b030c2bc4d1b8a962c2a68cc8031031344e385881c98bf200c40a4b279a4e25dc68e897b1a26257c62f87cf164e254c6a08d491a3624fc04680891a321fd418f832f0d421aac4a58d359a6a250a68dcd41164e254c693897718be184c2ef808b011202e419f81250b72346a6a4c08b011216342ce8d47927e02e419f81249a8335044a34c67900a319a6a0cb2712a634744bd87cf1a26257c693897718be02340448d1906260c944a5894312ce165c3fa86a10d5634d6622896e9a33023c04487f915961fdc2c6859b12d61a8469a4cc586320cb4668894b127e034c05c8cc4964f34744bd87cf1a4e25dc68c85df00e201b402b8053170a253c6a0881510321bfc381836712e6351442586f509c200540a18b269a8b172c6a1c84b0de935062ef8d1d12f61f3c5c2894f1a4e25dc62f86130116022402a88c51002200c4b989630b9617344b38d1119fe255c49f85b91a8220741b38375128e02e4092856905ce0d8c1a08451034207226a0c5b9011e022402a88c50dfe1c2c4b584510df615a433c84c5049602e436d81c69a7f0c645c94b85900a2e12693cd19108234646938d3d8fce252a693c5df1a26257c68c8d1d12f6023c0468d271a7a1ed2693c97b0eae34f44bd897310021f3c6934d3d8d421f3c3fa87f70b360c744ab86dd128534ee1b7881a9a7325cc3ab87b29a6f1f3c694c59d0ff134766898c5f00e201b42fe86389a33344c038806d0c7d344e69c8d190fda252c3f28d1d12f625fc62f86130bbe1f3c6968d371a5216d44a98d1312cd34e668c87e51a3a25ec4bf8c5f0c26177c1868d3912ee34dc2d98d1b9a36259a69bcd3912ee2b2c69b896a9a731f3c60287ff1a4f023c0468d269a6f1f3c3ff808f011a02243fb88150d421bfc3db89770d8634d65af89569a671c2c40a4d318ef61bd268cc7e512ce1fb44a58d1d12f6317c3e7885f1a5a34645c987f70b1a16bc2d5893f12ae0d0c4a18d2f811e022435086bf098a11444b54d1998be1fb44a58d2d0fca34744bd8b930b5e16ac49f8d1912ad34b60458089061a0c4c18f8947127e16d4695c0b9024934a63ff808d01162f1c2114d278f6e349637f88149a472eec4b74d2186ea347e3ed88189a3b317c038806d0bfa18f268dcd1112ad346662f85b3011e022c0448123024a16142b084bc98a30234045885718a1345e3a08d158caa1a1a689ccff127d344629885ab0c8d343e15f82d09a1b02cc1734d0b811602241868319065a252c49f80db0b6a048a684c5ab1a0f30844a94d058b561fe267fc5af18b533be35287f699b30d1405c834a99af1f7c0d78b4a98bf015c0298cd718be18b43054c5f99b2335c4ad861300ae014c4bf89670c161734677897719fe317a681c1af0ccd33fe67f86a11a0316845944cff8e2a023c0468cf70e7e1edc4118837107a202c1d6835f129d33de047808d0f6a207c3d84c5f811a02243e985a10fea1fe4350830d19fe25ac35e86a50d7e255c4b7894308ea08d467b8c5e99ff023c046807100de1c943d887e90ef933be66b89670bbe33bc3f6894a996f201c65b4cfd900e20da677c97f12b6184c6774cf98dfe1982677ccf90f721684677895719ea33dc67dc47512dd33e65dd896f0fa61684677895708ea33de04780890fea1fe4350831f098616dc49f4cf58fa616845724cf383161922678c0a305a933be2cf85310c8d33b615f87cc99d71f74674c1af05a1339e045808919cb036c19c812299c71f4c6714cdf81160224186832719bd338e2d487fa99c30234045830d06322d5c4a94cdf927e337606d812299b71f4c2d48c5a99b3015c029861099af01c4036863f12b6257c4b3858f10821f9c427894b0fa602340458c650846254c66ac3190ff1042e08b810b013d334e2a38c5699a3022c044830d065a333e091893e999b1ed43db875d0e4a25bc352896a999706bc16a4cc988be12f2663c0c319813316045808900da23dc07280eb066a0492661c5931983151c2ba4cbf85361e1a65ec73f0f6132ee38286629973151c2aa4cb78e8620da65ac6530e02198a659c7d119631af43fa4caf8bde2052656c5470aad31860468089061a) (q (ReplayFast.packedGroup 6 0x38b621a866695b728dc06a8e0713c228f47168a470b0e38cc522838706ba2b6c3a28e2e95b7245c4ad88db100e20245208a3904862c6456d85d29c67291c718c7451c0e27843ff8e2f90722b2c1768dfe9c5b1f9451b4e2986262b2a712c98d1c370c7c3fb4e1386261fda703c95b11b60cdc3f587ed147e38943508aaf0d4a1ac47038a3d1446384c54c89c71c52386a715c173029e065a714c2b30082065411b873503823812713c59b181d389619b8e111c471fb4710ca990fe9387e26d84329c3b152c51c4e1b97b2263270cc95b11b6108c20d885b06ce0e141c18a45102e018c37f853d0f61385e39a87b69c2b11ac22284c09c270cdc7054e118fa21f54707ca3d1c1b271c705c1c317a13826099835e9c0f28fc4ad88db0d422abc35286b30d6228f44d58a230566106c1c283830e6a38160318e03889e19ca700c36506ba054c58b4bc1861a0c4c4e3838108351cd63948bc08e671ccc03087349bff19443a28688997f1aec65f4ae395c620e46fec3b113b937ee02f805d0e6d37e62fe882b07cb175c2e9827102a62d0403143e387ca01e41f14df7877a189c41d4df588fa146429387b09be70a2c1274df18c0e18140314def8fa633fa6f6c05f00c20e826f5c5310e821ab46f4c7030f09379e2c78cb89bcb1f446774de38caa1f326f0ca0506d6286a6efc0290ced377627e853e9bb719543444dd9858e375e1d782f09bab06dc33a4dd3858e2c525d5c0371755374615487650f69373e01280290ad1373613483a09b970b0415f89da9b931f843ef8a3c9b8f152c3e64dc58ca2194c53e4dc3835e198a43ec8bf10f9370621784e29b7f00940ae8bb29b7b118c30a85729b730094014856a99fb164c5944cf78fa21fd2662c96b16ae259c6dc896f198a1a8435b89770fc633dc4bf873f0eaa186c67e89729b771f8c4bf489180d6033c44188bb112136e65ac85fd16ae15bc54c8c8d12d5338616082d098a3215c1868ce118a2252a6dbc7b9106d36d615f8b2c9b4b20046d24db38ffe324a6d8c7ff102936be21a86609a9b023c044845f08c635326d6c7d9102936ae30d8cb69b53062c1fb4da790162b8a6d2c7051029313e3ff8d2096af257c5ab87ed0fd2313a696c58d1725313e4b7894b12f61f3c02980570c2234b46d187f696af257c627897716b217f44b3895b0fa616843f6894b0ff20234045830d06320c4c4a9894710b62d5a6d1c6a50d6225ac4ab85b3193d348e49f80db1295313e5ac8d23189e16cc4ab86c30bfa25ec6d0c7cf15e1367e0e186789a47256c4b387e91a45367640388389b37070c1164d2399ea25ba627c7ed1296348c4bd87cf189e1fdc02980571a5a18426ccc3430835348e6278cc596b217f44b38d0112b5313e3618cc512ad2d6602980570c16313c4b589670fa22d644bb86b71b1e258c627896b12ce2d644bb8d231b2f1f944bf4d958fa22b32691c6b70fa2202430b8d230fd2363e6c9895e96b336545ac8d7b8fd2257a5acc967189e25ac3e885971816363c4b389630c2a365467b8b590e7e35ec4bf4d9592de313c4b586a50fa2259c6c9895f0fda252c69687f69b27165c3fa4d9185361e2a6c7c05300ae183a627c05300ae313c3074c9f8d421ac464f4cdf9a5a337c4a54d8b87660bca6c4c73f107136062d887fc9a131f3c5c24c9f96be255a627cc4f1b02327c4bb8cf70dae1b6442d86a112ce255c684894299f716ac6104cc5811e022435086ab19f6130a64fccc512ae362c4bf8c9f12c6014c02b89670c162d7c3668d8912dd362e64f8963011e0224029805712ce182c22884bd08be1f944af8d638a9618542cb8572998b1b0c6c08c9f00a6015c6b1885712ce182c4a985ab198a342c3fe4d638efe36044b185df12ce25fc30b8d6310c136066278c9f12c6014c02b85df12ce182c6af89771b162d7c4ab86c31b0136360e1894696bf023c0448b5e9abf023c0468d5e9b171a846c5896f0d9a255c4b38d819b0225fc30b8d109b17259c6c0897f1b131d146be4d8192ce1f943f3895f1296165c67087fc9aff188465b4d5788c612462988490989f313c4bb873f193e023c044806f00a601c402b8d7f0dfe1c6c3bc877712ce182c6c08d5712ae1b342624d8188a2255c6abcd5718ed35fe39f89631b0235fa6c3c6c30b4a2ca26c0cd810fc625ba662cd570ffa305c66289469b03014c02b860b00e2313c037867d0ef61ddc4bb8c9f12c6177c4b38d8112ae1f944af86151a2136160e189471b071f543fa4d8180aa231422886730cf21b6c6c081c70ad20b7c5954d8180e2015c00b81a109c21bea627c73f12c6313c3ab8d7f92fe259c6bec6171af7202441b4d7988a2255a627c73f12c625cc4068c4f0eba25fc4b38d078c2e20da627c725011e023403780710efa21543db89670d421b5c36c8957128616ac6838c4f128d341e392808f011a21543db86d712ae16ac36c89430d4232741cb8d069aef070c6bac6cf0ced35ce1d888389ae3194c3314d6f8d9e19ca065c2f301960bc2670c30d18aa33844a34881910201aa6b3c4630aed356636187f49aab1b2c3394c9f8b1a258c045808900a6015c4b3860b0c1e327c6aa8d67023616e418689571ab225fc6ab87fc9ab316d44af86150b72255c2ef8d591012163430a88370e7e33dc6b6c6a10ff935a63928c9c999b023c04686a11999) (ReplayFast.packedGroup 6 0x2abc35282b30a7a385c51e4e739c32381c4f08a3f08322abc35282b3147a10744168e3386860cf44c689c70faa39ca70cce0713c228fc25284190d42256c46d8aaf0d4a1e3c51e882d1c320d9c1c083850706271c03182bf089e38ca70cca3f08321a9451e84a5155e1e3c350891712b6236c704c6730cea382422781c100c512963c084190d42129470c8a231cc628fc3f18a470d861af45218a3d05661ebc3928e7b90fe2912731c6b1083138c631088369c331e047188387148a398c1598e191cf31f8c523887f8fd221fa731ce31070e29141c089c70fb60e0c4ad88db070a018c1b384a508321a8472b8a431c321f8c52387ff0d6e28f422786730dfe205a718c4a508321a8448b895b11b6398c15982a7055a290c70c835f06ba1adc51e8e31049e077c0db869f0cee11cc2278e7780fe04bc0314e63894a2302727c44f0e71129670389e1094a0acc52184190d6e28f44168e4f082e38443f48ac09c9f12941598e19955e106243fc87f1475383637885da9c1319cc33a8445036e382400c44a58832381c4f084a514461b0c35e8a43147a216c5228a3b0f9e16ac3fc882d861a0c4c70644a588321a844ad88db1cbe291c2528387070a103c20a8383148a384403187ff1c32291c52287ff06ce1a8452186b71c9e28f2252ce63105a28ec20c86a1122e256c46d84a506860cf44c689c71ceb16bc5ec44a586ba0d7c20d8e87094a053c0f181df0f6239b472e482d905a0cf44e387d5068626341868e6317831fa45e04e739d1228ea416c41914861adc51e882d1cc5399e0e08674905b1064350835d12b639e44168e870082078c0ef82370382093a731c419155e216c5228a3b0f9e3a343e78e0713c2106451f86a5147a382c4e38313083628ec55786a112b6236c73387b10a7a398a733c95b11b61cd40ca8e8a9cc7106c3d88e6303823a140314e63846e12bc33d4e5f90b239ca719ce330cf5393e73e8e5f148121fe6d98a368f031064350891712b6236c39f887f0f020acc1568a43155e1b0c35b87e3144628f45238743148238c41c28063089e1c743394e319c02092c15682a71cc60d7c73d869f0e3a083c0318d29829e107a3c0c41910fe1cfc3508d29070a256c46d838300c6395c52187810702271c1c38a450fb60d9c55787e31d0134a643f88c1883a0d0c4604bc19a5228da460c42112b638c243fc4190d42381c4f08e7514860acc42c885b148e291451d87cf0ffe21fc2078415178223046828a2291831cfc70c487f9cea290c42d8a450f9e28ec72785ab18ca3a4243ac7ff1cd21d34035887f118221d473b8e669d23106473a8a431c9e1af451e8a3b0b56216c52287cf1c0e27847058e8f98da271a73bc7090e0e0142727ca231cea290c51d885b148a216452382b30e7e1064350891712b6393c520874b147e39dc25287b11d0e39040f18e5d06b93a1e11a804110591296159853b094939de3e78e8c894b106c73b81e30d3e129411a4e779cee01fa727ce751486216c52287cf14760acc39f84190d42245c4ad88db1c9e39b47438e8d861a0d0c745c98d1d1316bc3fc4e8788363a160ca882c9d0711142194e7b86ba092c731869f040e19d2731c47308de398a73ac4190f0239ec1b38381070e271c52287db1cea3a067288a469cff113c33d4e7d8e3a1bd427986729cf71cfc73a8a470e86290473cce750efe10644ad88db10ba1adc51e871b105e0d7437a84f50486018c0aa835e9cef05cc1af4e758efe39ce20c87e3155d39c60bf835e9cdf152c51b4ba790522e9c4154e6d8e2e1c640314e6b8dfe1e1a732c24306b921f643e806a9cbb099412744198832288c7328e5c9a2b118c68a4e5d9c223972734c5f506f22062733c817102a0de41bb85f300a10ef61de861f8c3e20ea732c343067a26344e385b117b1398e03f8e6306bd21ee02888b510f5398e09c80189cbb106472e8a229cc3200472fc703102d397651d8e5b8b561fd272cc5e31471395e3d784fd0f69383e3eb87db1c1d39560c4864c9ca7185c65b4e518ffe205a20cc419061a0d0c4c6833d138e1f5451d85af0ff5393e37b82430f62092429e853b00c601fc097835e9c9b09241ae48b181420b4a454c8b1118222a2725c3871051392618987fa9c6b16743fd4419883215bc71a4e47813605440604e4583420732721c041023539060d1835c9c7f1d146d94e3d9006178c40a4e3b996e290271cc367102d38de130835c9c6b2a6470887f4883328dc20c8e1b8fd228fa20cce0713c238d470389e1083226347088e1a9c6338ac1af4e258c2e358256dc24b06b920b61af8e2b0835106651e8adb146e236c2db80410246064c20c882d148a389451b8e310fca291a20cc5b70082048c703867d122e106420a8e370dba08d411b819f03ea0a1c1ae4e3791b616dc02081210246055c20a81931c0e278448b895b14861f9442e8acb0626271c57480ab06ba050c5e881a104c22c6400c8063105e11b422084fd09792b6e70389e115b638d670589c71c22384a719c1a715cd38be22286729c4b290c15986dd083a08dc11a83810706067c0e6482d808216dc48b895b11b60e1c20e841f054e0ab40ca807f00c611c429b84bd08821b04280882c95b7381c4f08e111c4a28f47088651146e245c46d85b70082035456d8a4305661b7411b8235034e067c00c846d0982)))) (q (q (ReplayFast.packedGroup 6 0x16bc4c74e4591ee165c483493b802624ea708c80518ce205438589ce99d327342cb89c899a7017c0a04c918dea249c39e4c5f8cf2248e0d0892296a306bc5a84b958b9617fc4938062927702cc49bc2e505c609b40e4491b9236317c4fe493385820c84674492f889624ae26f8432924f1bd413286fc924709840e3491f858e0ebc18a8b14923727fc2f189fc9227163c648490f8b22334a485c7cf0fed00664788018920f2374489490391b6243a47fc8d7121523ee469890691e723cc48148f791c623fa477c8f511f5237e47788f6917f236445f48bd919e22f245dc8c7117522e647588b8916b239c45a48a79196229a44fc8d5113d226646f8898918b0f045ca407f918a01fa449c8c5112500ce0118032922f009c72248c384fe3842023c023008d010e0118042808b008c022403d810200f201fc081007d00f6015803c807f00ac01f407f918601fa008c01100fd003e007807e801b003403f401992660062489c91b0031243e48b80189217243c00c4907920e0062481c937003123fe491801891f724ec00c48f7925e006245fc913003122f64818018917723ec00c48b99256006245ac9270031229e47f8018913f242c00c4899923e0062449c8f7003101d603a801880e701cc00c40398072006201bc037003100ce019801880ef01dc00c4035806a0062002c8a70009223e453889880d722d4035488b916a224a43bc8bb10ed21ae45d886a910b22ec44f4871917621c2441c8bd111d21be45e886e90f322fc44546579172195a035c88500d521de441806a80a321dc028486b90f20142002c86b00093a3e35586a10d6626e40e186b1174228c2745c50300c52d260148b4899231f646484b1380722c4a5d3c08b174d37d601c8df499c70c9c6714c3590b630d2734c7db1cd130e60468c3897fb202c5fe4bdf8e822f7a6ffc6a31bfd319e3ed8c6699af1aa466b4ccd90aa333262ac30d18a939e61898b9688d3165c60b429f810a0a7a0c6c0830319029e00e80a6853b021414e40cf805a033a233c03108cd10fe01884688043008421f443d804210f2299c0870a6500f600d803c8a6b021c29a403f803600fa722c2611c8938460468e109c170cf47054ddd811e377261ec02918791b0601486c08a87023c2a144858072121223ec03908f9120601c8480890700e4241447f807211fa22cc02908b1011e01980468a8b023c2a2453f811e14fa2a0c08f0a8102f601280bc817f009405f40c1804a030215bc08d056d0ad604682b48577023415d42bd811a0af20cdc08b0335010e0198042833b022c0ce4045806601120cbc08b032d2bee01c8afa81c700d407140e5806a0392074c03501d1039e01a80e683e700dc0f941ed806e07b2075c03501d5115601484548573023415c41cf804e073a0ccc08b033107c601b81f083eb00dc0fa41ef806e07ba22dc02908b5115e014845688bb00a422e41cd804e07320e4c0270391072e01381ca838f009c0e34e2b811638aa723c0251c8d37062798dc0874b00a41d24e61836a06fc1274e338b3a2c2a708c25f0571381e0b08611178301841d5441988320c34719441997820acc4ad88db083229145f8c85b1cc1106620c8e8b147d23060208122883310641e38a47122e256c1e183c500fe28ec3ff83ad118220e25e0cbf1061a0d0c19e898d138e1f545e08e8e97e339e420c83c113c2256c46d8e111c0e29145f889c706263a3c3f48a37182628ea747ca431d1b2b3451f4e079c0e3a2e3f48a37147610641e38a470ffe2f22703ca431c0e28fa743c4dd0ba539e620c84071c22290c1e089e11cf21fa454c8e8f0fd22a647088e0b147a3a1635b87f49cf310641e3885d080e384452183c113c228fc3f78e791a92271a740c4dd0df539e648b895b08320f0c1e2807f078e291c3a28407075a2f440df8e79107139ee29b84bc9cf3256c46d88071012290451c84dd163239de31585d29ce70eb441c4bf1870e382c5f8882910562f446fd8503037e018a731c715105139861c38ba70849397e26e86f49c9f065421248c18e7e1d2c52083ad175a20ec51b86171181385e294851b0f69383e3d7851d0f6d38263ea8acc9c0f10641e38a470e8a1e0263ec4dd0ed21bd2460ca3909ba2e0c1ad86fc90ff0104261482d89ba14aa3c0c3ad094b1ffc41c441988321e0451184a505661b0c52144a58f02288c7318a3f094a10643508e0713c21fa434c8a370d7a166c51e882d16d62e5c4e347818f02385c43f83871cf2291243fc8db12b6245c20c86a1094a385c43f8c7d11820acc52186b7147a086c15682a71c12393c1af872f105630cc0aa860a918321fc4604c7d9c2e21fc20f841d0fc6291c20c82b314861adc51e87811cf6256c46d8829105630cc397815b0c1521fe70b84a508321a844ad88db10fe0d9c1c38385081e0e0c5228e0f00c631f451e844f1cbe1e3c3394e5f948629141b3885d0ece39845204c7d8d6e290c42c8755148e29043ff8c7c90ff397c42c885b148e291470b878110fd393e7048e4f0e3e1bbc38e87691cee0d8272fce0713c2106452186b7147a20b470b86a1122e256c46d8e731c22397c42e8e09103e1fa455587f89c9f382472786769ce728ec70389e10832290c35b8a3d105a0d0c19e898d138e16bc5cb4e198082049270bc4190d42256c46d8a3f1c3239cc1c2838300c6) (ReplayFast.packedGroup 6 0x3c266ae89dc9c4b26ec4d589af0c2e20dc39f8e2513663d044db8d611eb9389630b883b0762269c1d685a118ca3c2262ec5a318b9357e6af8e251362299c7ac89cc9c4b357c5ea8e251eaa273a7b0cbe313853d564d086bf1e9f1fdc3f68f009c4b3d3c6af8f171c4a3d547ac8a7912d6239c52d8a750c2e3c645f18a169ebf1fb44f84f559c4a3d3c78b89bb1286232c4d789b70c2e3c645f189a69c4b3d3c5ea8f171eaa26bc7128f5d8fd226d27adcf010fed3d566af8f5517a93d6635f8f389eaf25b44948b089eab3ce435f86b30fd229ca7a9c6c914553d3e6af89d9137a3b7c79cc3250fed357e5ea8f391abe2f547a78617135e272c19287e9177e29727a7cf4f17a93d460c6864e9abf2f546af8f4f937a276419287e91e8b2efc5414f438b6a158a6afcbd51abe3ce64d889cd064a377e3f48bbf14d1357e5ea8d5f13ae26ec6e3c3250fd22efc5404d5f9e2e3d1479c867d107620dc6e383b10e7e1d2c3928d5f0f5a1ebc7a782b11bbe3d0a79ccf450d4219f478b883b106e371c1d8874b0dae396c79c4f4f91ae30fc50d4f459e2e2f8c78b87e91e893d3633b867304de071a7a4cc410a7d3d16475896f14322df46e34f439be231047a14f399e7228327a1cb6f106130fe38d8c3f1be2209a79ac1d319113c7e4f9891f14413c6e5428531145d30fe398882904da098c33c86f70df6112c2918c3e9b8f20ec41b83b11e6a32dc3a58a7e97ab2f546e38f1b148a29bc4eb8a551e3e26ea78dca991e3626f477f89d89e372a6477c8f1718163d0c78d89d31aba20dc4df874b1e3b1fac4e84f1b9df22a646058f431e3a3c6c4d88325158d3c6e78b8f1b1ac23d1278dcf171aba20dc39f8f45196e3c6c7a385e11e921c943d68f4b8a5a191a7a4ceff13713d1e3f589e09e8b3bfc4db4f418e361bd4413882916823d027a1c71b104e20a433984ff1e8305843054f3f8a8e15ca79ecf3d147616445144f3d8b1e16545114ad58caa2b5279dcbe314293ce651788d912ae3c6279acf350e8a2a1450e897711e23c6279ac8eb12de286478c8a7c9b8f2f546e38a6f13ae295479989ba9b8f371c4d08ce91e0a3cd44ea8f378d8a1fd279ac8cf128e2df26e3cdc714e226f452b8f33864a304a795c4511469371e77c8f171b8e257c46e883b1aba20dc1d889e314223c64528874b0fd6293a6e3cef91e2e371c79588cb128620ec6ae83b11346269c78c89b70caa3cc63f589b49e5b112c2194dc785823c5c7958dc7135d3cae19287f90fee2fcc2cb8aa70d4229b422887250ce52f565ea89cf15fe26ca5eac34f17aa3cac4eb8aff13753cae79589ad15fe2722795cf2b134233a46404f2b9e2e3cac7968aff135d3cbe1dd83b916113cb61608dc69e57194c57f8943119626dc78c8ef19e063bc257fc3251de104ae0958afe9e5332dc4dc4f2791ea25fc5448f1914413c9629884949e47021c041864c9e333c5430386051e1f2bbc5b7882897ab2f544ff89f9134a270478f89fa97ab2f5454c8f0f1e3a3c6430a8eff13593c865338a4d0c2a296a5eacbd5102228e452c89af1396292478fc58f1dfd258e4b18011001a003c44c4bd595322f544d98eff139d2f5654c8bd513563bfc4e34bd597aa26b477f89c897ab3c645ea8f0713412f565ea8f1d9dfe26ba5eac5470bc219242348ef117b215d42e4831317a93c6e77f89b49e3326c477f89cc9e2f202c4088a649e2b209c415839b15dd2f560b38129025606345ea80ce9e27063443588969e233c043fc4f0f939a3c364e5861513913c2e6808a469e1317844658943106e1cfc3fa86a10d6e26e432386490a5a06243d6841f07362eca783c6bf1a013c163fc8f039e060cac19189a09e07269c19289c29e033c0418e8325137d3c064d0831313453bfe19287f892670da44994efd901620244fe4efb901637f277ccef91df629643108a4a9df7185c30d8a489df329c452b861514c93bde11e86f89deb146c29284c29de7092c7004ef18ff21fdc54d86bf1ddf26c42cb89ac9ddb12ac25887b09dd723fc69f88fa9dd302ec1ca82e29dcf3b9c4d1832f13093b9e18f831d13013b964f6870513d13b8e4d885ab13513b8653885e314c93b7e53d86bf13793b760bc81969db71cd403184530cf13b66145828f03493b5e1258e6d0ded3b5673686f49da701f429086fd124e0932768c80510022812767c5250a4210ca766c18301d13b2e28d85429d9314942424ebb9006200452f4c898caa32226fecdfd1d753b1e1d883b713b937f641d8d5d1bf93af675e8ec595121c1453d4ec39aba27bc760ccb713d93afe0bf81409d7b2a2475b8a7a989737146254ebb93ea2fac4ed4eb991be22d475bc6530cc13a7e74f8a850e0a29da6efc0271bbd3ad6294877b1d6701e431f463b804e009417246378c7601ec31b4eb180ee01cc31f4eaf8f261e7437a4ead900a1ffc5054eab83060392754cea90b5616c44c94ea9945216bc4c54ea7889a12f2752c44309793a8e0c180ea96872d0c53540478112011a750cea113460c5c4c04ea186520c544c24e9f8e061c2c53a4e9d94ce16bc4ca4e9980260a1c126805500193a467488a4b0b3a264a48dce9712363a6440a4e9b972a183c2b14b958ad2057c2b14b27964e17ec5ca4e99902e0dbc4e685e313953a5e401880513f93a5615b826b1d27097c37b4e918b2e)) (q (ReplayFast.packedGroup 6 0x16d47dd4f25806200ac79289109f6b277442d89ee9b8f186c2868fb51f7a26ec6e38a549f7b163430b861305820d3c7de89af1cd23eea7dec613064a1fdc3598fbd1f5a3be27dec2c1069e3eea7b9c3b11ee53eee2fe8db90ac6159c2eb85d30142054404d8141085e13cc169807b00da0d9c2718aef105d3dce1db8f7310b628443f68ec69f6b3bfc73487f89f471fb45084f7393de24ce3f68a528a1b14344994f5990760ec450a885b17e629b2499c9b114763bfc7b98a96911b1c6c41745f386d20d4a286c80b0a1a17cc6ae89a31ec627822f9c5f31356168478845f38c363d8c2f9470d8e3619e2286c80b06e214344dd8fa3107620dc1d88657934e216c4dc87451e6117ce7ac8a368a1b3e2c77f44eb810e020c32743718cae24cc1a78ead13b227344d08371065e2db21b9c5b90a9d0dc628689c7128a240446689cd06e617cc2fa84eb1aba20ec41b89bf07760ee439f87ed19d22724446886906e2205c37f87110e121c344e789d313aa1bdc49186790cea114436589c51c4e2742275c61b0c8227243f68f1086e7251448088cd139a206440a8b8506e20dcc7da8d5d107626fc1dd83b909d63ee63f68ce89f6f1a8435f86c9139e2edc4e24fb59342186c4e487ed1e021fa44e88e058d66242a286c50d061a27344d08f031e020cbc70289cd175a1fb44e44fb389e214fa702c3ad130617bc40c881506ce1bfc20f841d032a16844a388cf0fea1a8435f86c50d92273c4ea89c5056238127a8c36b1b5135c64a3800d0022003c45e48958fd22742286cbd5139913ae6b8887d0a1a22542758f509f63165c52b4e598bde39627d7cef910753eb63f48a5c9f57056c0924fa9947e1d1452146578cae26f41928fa90cae24cc78acc670bbe0dbc52382c11e29195e7d489330cae26c4670c32514760dbc1608c670bbe3c5232bc933069e3ab432b8ce115b239a441d4f13801e229a734cfa31e0133861a78ead064a2b6641d8c670c821fe243dc3250ff2242c70d8a988caf0d3c4998ead0cae0edc4d18b51064e21ec1db83b9077623264d18fa306de319c40b85f3106e1bfc73489a31f4623f446489410e7e21d44db87ed135a2234434870d0e2226e44d986f7124619d436586d7136a389c4d4488d911a2b64289c513012f15e42b98097019d2d461db8b5113452db62d78b9296a32e4c43dc5971f0d1436434850d15b1195e499834f1d5a3ea419280008a1b18746b8850d0be63c4c32641ad89ae14fa0d4c4510cf5024e06d812080030ee41dd82c106de319c73485df0be63eac5b68ce1035a0b4c5a881a910f621ac4448b930c8216bc053800301261f34000890b0d66195c43a88369f570dbc4ac8f7d12d22e4c2c685ab12aa153e2288562812b153c04a85749f5324cc7b089b1064a3db64d8855112163db45634fa783a237fa7d2c5130ae5189631287509f47186c7c3c7ed13593d862f78c669ae318747c34bd58b422e4a499c34f17aa24cc4ec88cf128e275c4058d71138e17f41f286131ec2357e2fe88271056357c1f24fa193aa1d144e84f9f93a61d0c4ea4f9d8e7e369a7bdc82b10521cc458c4d7193ae27344d085a11e0e251c46789cf18663c12499cbd5126629c453788e312ce26c44058d71147617f41f28613064a3dea7b7c74b14d535c64d88d71142a0c842a88ac7136235c450a83211edd3e6636b87ae9ae3259c4718c3314ce06bc61a8c2f1e1e29b437f8a6b0d7635c27c6ca6d0e8629aa499c9331f1a3e627cdc1a304993e667b189ba9f2f202c5d64f95818615d27c6c9331f1a2f527c9c54714ad3e4651083af13e53e366a58f631f1a3c0a7c7c61b19813e364a188cb186626cc2d08551186a26e435b8a949f171fb454c4f89810202141024f878a1a191a7c2c1890c913e0e3a28a189e4f29dc3a18a7486db286c3a18a1c835b0db40d68ce09523090437b493397aa24cc405880f137a2a3c5238a890bfa20ac4138f2706ce1c6c1908f7d14f524ce5ea893315213e06008800d006d3dd601d8202952326ec1928a909e531c7c33c4df98d9619d2548c7f70ff21acc2cb8a810fd22952499c34f126623d44bf89bd148e17f4192882b104e0f941b382711efa29ec619871b1eea0e82499ca9113560c94499861b1eaa28da548cf29064a3ca42fe882b104e09c41b38db9069e3dec3098df90bae174c02b807115223df42b5896b0e3637027bdcf290bfa20ac1b388271b720d3c7bd8f7d1f0230cc38d872512e632dc4bb4f818bfa36e44b58f19186a3dfe53a8cb714ed3df60d78ce09ef717f4415882704e20e840ae8f7997f2159a6afc39b16de2d0428085db1abe15aa794c5fd1b72250c1f2861310760ec44d38f19186a3ca44db4f1585a61fe4050858d0acd0f9641583e5104d24ce46d895b126628f46198be3141d24ce46d895b035e24cc5078c3514861aec65a8a411e1f3c5430086031e1d3dde57788289eeb054c0ae85db0ad638962908dc09abf026c75f4bd59abe2f544e389a1139a168468087f90d663c747804bd597aa38947b9c9b1064a3dba7b8cf6d13613dbe6ef89b09edb1acc7b5c7e914d13da63f689e69ecf1d0c6d34f65942a247c4f34f5d94d21d145364e259abe38944de8f63148d38966af8bd51e2e38941928d4b1eb93d8e1928d4a9ebb38947acc3251eab1fdc70dc6b31c353d062f0854918b9) (q (ReplayFast.packedGroup 6 0x1b6c692867a9833002c004800711e6306483688ba8cbf1f542ac82d50cbe2d4a836ce7511c5419e2fe856a9143185c404883b0b920eb4093835e86fb0df4435c86b1141306646983130faa002c00480070686306400c8c370fed306646a83870046002401382b320862fe411686d3078607d25fcc85b18312356469905911aa419c83688c7001600240038bf911e541761a1904297f30024003800b20ba22f418987d511ea0edc1638025004600041a182f301862fe4090506d8016002400388f311c6002c004800720ba39d445e4f418fc23d02596c2c71659419e46a800b0012001c4719067117a36e46335067804a002c0048007004e0b94186833f0f9e3a2445d43fd85ca0ff4173506586262f5282cc0070012002c83388f311a61f3c82c9064a0cf234c82c8009000e002c82e88bd0faa41963f288dd20ca419a835c35d0dee0d9c37f881c86f721ac450837a986f1a8401480270d6e30da832c00b0012001c3f19065117141a631985d2a0cf1fec014802500160024003858d0b264122832c029004e1a843528c36a0c70c745f95061878e417e1c3835ca0bb0094013905b872e0b9a82cc30d0626415e31d88cea0ab1e143fa848d0d0d414e1c0835ca0a316343fd461f90160eec30f4cad8fa632b2827c857105141360f182a70525412e0f083c9061541262b48902a08f092437b4db98016002400385df0bde36e448140f18312030c01280230b1a03c408e88c69ae7202c6b950458d7e1fea821c023004e40ea820c7d517ed40fe0c2817f06c140f62d088e2a0770acc11b50398bbe2062194c29b065140de03d847ea06b1d143c35033804a008c049503186ea0b4a817c125024205d40cc502d8e2a1bd256cc4c115b21312327c18b0c9d2f6e3288bdaa0571f64814c5ef1709409e1ba881ca04b163c2a38b0aa04714842ed5021862e2cb280fc11b203b05e40cc4e8b85c60b84414882b016a09bc745501b8f9e406619787f8a02f1c7c38e8062a02b02e4171501380be017439d5011873a0e7c0314b4f9052209c1ce839f169d2fee41488270cea05845fd500f8d6a1a2a806c38f072237c40318501104d402e2168484a01305541b1500786be0d9413183aaa00b0d7c1318364a0070d7c1b182891cb940060e186749fff0a6c36287888d771aec75b4ffd866a3a427fdc3d706b921960eb881113fd1a8e0e1871f0e3a0b84172815d00c51446402848983ae27fa233c967001e003447b41ab8356219213dc6510d461d1434387ff0e8a20dc2888489006220e413d81710d46194438587d71fb21e1443e886d115e22b433085110852139c233861b0a6512263a286a30ca21c2c3eb87850912198213dc27b1bfd3fe619f8bd09fef05ec0714b878ace15a40b08b86968f3ba45a34ff580821302582c65516093fce336866f0a093fc62268fc29fdf003c00880348c47188c3a84f7d864a3df27f6c4531aa9125e0438081092e25527f5c2b108413fa62a485c89fcf0ac43d94fe58d6e26ca7f1c5a917b13f862a389aa9fbf09c41d04887893a10b422b4629910e18a264ac65519293c264058f089fbb202c6ae89e89fb716943fa4fd9810e02143c44b7f8e5e2dfa7eac031005a15da102c205040209dc14f4fcd8e9220e2437c37110de27644e68fd50c3627247e689a10d6622527eacfd518193f367e6890a9fab0edc4df8fd51f721fd27eac3b7137e26843598f1c9e2b33844e143298652062c1fc437190de27344eb8f15138e26841b88fd51e06216c4ea8fd78d8a34027eac86f139a275c78a8d4b138d3f4e2b18fd1885e3f3e27984569e2b21bc4d08f15139e1afc3fb8fcd8fea3ee47804fc79e061fda78ac86f06e23c547818f0110b627547dc886f1e6e268278ac86f13b227344d083711e2a3f1a7e4cf730ad53c5678a881f1f6e1fda7e3cd0513893c564e6880b08a23f0c4e4861b175a20dc1d889c310b6275465b874513a6274438d8aff8d9a2eda437c00115fe26f4538832517aa3c52028c86f00a12bfe00089bd14e22bfc00089bd064a2a3c53883711f8e216c51083691efa29ec3928fc89f9711442df4fc98ff21fdc2d586a1176e28d27e3c001137a0c945f98a8c9f8b11447e1c5b30ac53f060d38b3c9f7f16d42b34fbb8bfa159a7b6c5fd0a9d3d6627985da9eab11442b4454d8a9a15ca734c7ed1231377e3f6895c9b8f04840918157033133861d88c0c96a3131433984c109fa2b6628c854091931fac50c48978a3e138a43dc8970ba5190622886d70a1b1c4c33940018a1a00044d883250c823db451d46418aa23382000c0010a1a0c94734832706263c04405883b07720eec3f689ad0b2e2322000c50d0002202c5a8883b1726190463340018a1a2f5443d850d0aa2202c0008ad8982719e449186fa95ff0c9477f85a11eaa2a6232bc6cb0e4a19d2286c50d0cae29bc4d883251826371c57f8dde9e67030c1794aff9326184c4d8832514de0b041a78fbb14de26c477f85fd15562bfa6e3c613064a371c6efcddf1df1371e07685fd0bae3dcc2b3858d17b1304e4d8832510163d641b845e58bca04a42e446579016371c6ae8657137627c479987ed14a9195e4058dc7106e20ec1d88d5d06e2304c32b89a2912f05fc2ed4877831a21dc44b4c13864a202c6e3883b06e2304c7dec32517e53dce0a8809b0179304e6098f729f77) (ReplayFast.packedGroup 6 0x40325a3c007168d404600390109fdf001c7f74b7f800e2dfa80bc007202d3dde0038f769e33001c78c46a3800e1a8a5fdc00717f52e1e0038b8687cb001c1f24f7b800e3dea787c0071e1d30be0038c2e9f03001c7c04d5f800e357a76dc0071db530fe0038c3e9daf001c76b4ef3800e3bca03ac00700e93ac60038eb09dab001c76a4b27800e2c9a039c00700e500d6003803480ef001c03b4037800e00da01cc00700712e9e0038ba697e3001c5f84df1800e37c239ac0070e6938060038e009cdb001c7364c49800e31225d9c00717652df60038b7c9867001c6194b6f800e2dba61ac00718692c660038b1890cf001c4334b45800e2d12031c00700c52c5e0038b1695df001c5774b21800e2c82845c16102aa0d82844c50108ad36f62a58dbca1072f7c45c4e31901238c283ac5b9017941ae2dc811c9f3b13cc2704da9865a36a2745c1530281373e12a82729aeb1b1435b88a7038622d20d5c007006e00d4745885711de23dc83581ab06160f041d687ed113e3e5c48341ab800e3a2c42b88ef1b9e0064039807511f606ac44f83eb1aea420c8428f9d20e9421e0af860b0ac2157425e4f9d91de3e7437b508584c20932841c39720d60b8283acf6711bd35d6835839705c2001c8358e8b10ae23bc6e7839700ea224c21b826f05c635d445a81c316fe0adc0ab841a835741ac745885711de23dc6e78019072e2f44171800700e6224c0d5882f02be41d41d69083175a20e448387450fd222e2841c00711261ee44048899163217f40df8903114e1684840c31d0ff141d60038b8d06ba050c1308b18835710dc0d5874311bd41ae47b8dcf00320c3419e833f114e22ec82ec6c52085415e13082e69d17001c6e7839700ea415c745833d056e09ac4144e8ba0ae0e5c5de800711260b84171826702be37c474580be9aeb1f446ba5057872e20ac003839720ba224c82b8f771b9e20a45bf85030e6e09bc170505d800e0e5c44990571b9e0064186882916fe2b2c45a5057800e373c00c8397112601748228425067a229c3628bbd1be2412647b8d01120541161cb815b1055410e2d787fc9b9f0e5c42d8dcf0e5a20a26e7c85b072e373c415503d82ae10826e7c0071b9e0cfc45d833d114e0c34449885b072e37c447b89030b5e1f4c4148725208a22d2819c15b032d373e42d83971b9e0acc15888290e4a07241704dcf800e216c1cb8ba70849366e19e8d9a9aeb006432c86b70e661fdc00388df100e1d0c41c83ad006e00d4186830b11f60edc1d9889f11fe0e1c0d54437800e1c6c45a889315de0e7c38a8019086e23fc6ba8aca9b730c343fe4d75861a0cb417180b5117534664158c5982be0b8a21bc8b50fa21adc47b87f71a020c3477489028357001c03a88df1cba31646ce40f58c36191a011c43b086e06aa005c3370615002606480f4800f008c81e80230016002400389030b1a373a689c76b208d2f964088be4986f05ec0724b8984f60062478c8f103dd23d612686f691e30a3c83a48eb883e106c3d4885c91cf152c310857491b7062472148d78bde379a46ac809171100963508b288047008c01288e7191a1fac47548d38a8e15da467c5d302d714a437a416982d205ac41d463b86de205a179c3230fed016e2c987f8804f0a6c3578786804b002c0048007004e229c02d905d004900a64028816804b00a4012800b0012001c3fe87f70b1a1f4c824405b861a0c9482b402780160024003863b117a1f5401388ff00b60bcc00c8c370fe90bce01183370db2410a02dc023066e002c00480070b1a0bcc819805a85e7002c00480071c89016e45d85a905e5009e014802700b61b6433b405b8012001c005863b117a1f5402d88b9118f0c8c56680188c77008c012802700ff0ccc172405b8052009c6ba402380b6239c011858d0c7641743fe405b8fa2008c2c6863b0ff1008e00380090016231c46788d300460b1c44f805b11e61efc3e28025004e0b9c6dc8c6880b700940138059871a0b9a011c8c7119e235446b88d300b200a4012800b0012016c003802700460eb41d783b3113e23d41738367071a23cc6e786111b72236c3ec881d00fe1bfc33c88e680ff0d9c0058009000e206440e8d1318fe200c37f88f111be22643ab8d190c6618c403f8b250492174437c4d19a0d60d642eb4023804618ee46388cf061a18ea179cdcf120503c63ec85e71a31008e46982f305e2231c46788d511ae009401382e706ce0fdc1fa80f100461ff283fc5490bce155a83bc29b0a621e22471c3d906b923761b3835e918f231c46e88d511ae11a4471506d9012185c5f548c7a0da231c46a907711b61f8447188d711a60c3c6a5507d8b6a15a283dc24906c941e62c284bca0ef16d46e75075850e1bda799c2bf061e3cca839c29107d12c961248b2491970dd41fa41fd849e0d8a011c29503a2008c01386a103fa08c446550598e86367246cc6151c65235646a8025004e2364467838105cd236646988d920b141c63a6887ca0bb00a4013905ca0b3002c0048007114e41644738029004e306482ec6a10ced416635f8c198626301a46ccc1911b236e66dc88e291b3306482c88f511a6238c46c800b0012001c83785ab0b5e22fc46386dd20b941be1898b9291b31ffc18987d500160024003801920de2364361890aa0df002c004800700322b2c4738029004e))))) (q (q (q (ReplayFast.packedGroup 6 0x254a647c3af191d45261a085b9017238628a3c34112ce022c2c685a11c3202e44ad4c39987225da69ccc6112fe1c2c69c8976a28b3aa43fa51438702318a8a0c5af191530e6630897f0cb2023c04687b50eae30e2014c425129e0d9c014513f90ae2ef26ddcdbb12de259c89ec5af191944de15f82f4a26b0cb46c05123872e25ea6ddcc611b7532d63eb870b1d6d32ae2d78caa99331adc3e88cb498c301c4037806d18c235c44b387d11cea24fc64c87f51a021fdc66fc58d0b2e256c66f895e9933318488b89530cb2015435086bf12860d0c8918c9898c31f4488b89530116022489a897b226e256c6a38c450fea2e4c64689570d420c344b78c61127e02e42dc81249a8f259c04580890b1a16bc6a3513792ce16843e8913512f617bc02b80530aa2184488b8953011a022c89e8381226e259c3ff806f00da01c41d684a510761cfc309861712c6175c1ad87d11b62369437f86f712e544f689a897b12ce168489e894b191a1fac4b7513d92ce1f443ff85ef222e254c419808d011601bc03682eb07d644f41868c69083544f64b385a10fa21fe289bcc65083544d64b3913712b6168489a513b8b4233da89bd11712a60e5c89b9139867e405289bc967127e16bc89ad11712a6196466287d121fa3a144bb5133802a02f288fc61b1e7d445e88f896722621a843f6895f0fa21afc3528597128625bc8679116a247448c0e646898ca21a22898c7d119a3259c3fb87f50b1a165c6684f8f8b1e3e3a897c32b17ed44b63ef886ea2571944894c6a916652fde3e88bf6997f1d0c65f51278c26175a892c85f0f65448e0468089046e067c11a5121846e08d40cf81cca23f252c6bdc3190fa2259c3fb87f90d4a165c6bd896ea23b1c54413511b8f9e1fd288cc375057e0b4a88bcc5b127d44566ac8976a2270934888c77b0ded443e41d816f0ae93116046808900de01b403887f517261a8435886bd0d920c344b7896b1286311411b894b03860c4c6b8510d8d8a250a2fcc5f91031442e3ff883aa213022c0448053024a048c04c80c085330c6417b4297852e0a627d2c7d9197134d604680890d421aac3628d348a2b14547d25107837a0b9a882c7f90fea3184355896e981310d46045103900a0dac40b5101817e0b9a285c50b0a2a1e1287fc7431ae5348e26f85d299a30c64668832d1a46257a87ec85b177943ee055811aa1f30c9c3fb4b598bfa2d6287bcc0f12ad43d609f83629af335e45ab50f3993e1fd2878c08d01160224037830d0236034c4a581f5063a0c64189894312a6366c4a350ef8ad6026c2eb50ed95e2158a875d01b127d43a62cd8c569b5b1c0c6d650e78e161982625c7d7189543962f78db0a1bb04fc2ed50db8bde313286cc1f5046134e6047808d0dfe1c1469c4c63811a022c63150d58d621fea869ce4103d934ae6bc8d2aa19f023404481e5067608d26a6c6cd16bd34ae6a6896f1a56030c86786a121a61b3c4a187fd199f022c0448ccea1a7434c867cd2b018643644ab8d4d12de433c3fc8b930ffa1f443ea897b0d861b244b5894712ee250c3929000a19f022c04490d49a5743644ab8d4d12de15bc046808b011201b486e8d2b12b61f4c594805b0d920c346308943127e08d4092812303ca433a86bc1250246433e04c80ea9a57437486b85750f7a43644ab8d4d12de15bc046808b011201b469587f90d920c3463090db128608d449f801503ca03ac0914d2b9a9a25bc0458089219e1ff43ea830d18c2251c695893ea1c72ca44ad50dda1ba435c2ba50e18bbe259c86fc61b1a2143766a6896f0d421ef486750d38d4235344b790d312d543666a6896f21b225ac3e890dd0d42433a667c30d065e333a86ecd4d21b225ac3e8896f0ade023c044805709861314216845b0ff2436e046808b011201bc0368071061a318449f8123024a026407580b9112607ac6b88235064a250a86ccd4d12de023c04486cd16be130c4ad845f0a8e435c2b950d5861a048c630893e9a9b35346bcc59712cd353686b856f21aa32343fa8b2912d61ef44ad857308c635e46a650d78c36259a86ac67d011e022403886a10d6243344ab50d38fa2433a868c0b90acd433e2b7808d01160224037806d00e21fdc3fa830d0b2616742cd895b127e255c0928123017202b46b880eb06460c944a989430daa3112866c4c320161312865c71d08921bd42938432a1930f04863815115d1431e19882e2a18b0acc3d750938d9e424a861c39b15dd43061c6835c9f9f2b4c7e750bf93b6282c79a8a04a17b005405f50bb84961bea859c2e505c2057485950b985c242de1c4838b00c542d617282e10cea19dc0ae8501216709c40314fcd8d4225bc3518674963b1bb41378b1d1c012c3e1248b0e84f309e47e650b186be0d940b0826300c542be1c2813702c542b614883eb00f61de2855c50302c2018a854c38f1051429e415882707222eca852c5a516a5428e577839f105542862b5909f8ce20b9a84ec94b001e003400888faa1371aac36289eb1aee268a84cc85b212f0acc3db50958f9e2064321c64307ed375e50f8a091bae27c2849c6d30e79424605980bb0285408e81185d6a11f24fc0078011001a22ea846c2bf061e0bc2666c15d0179314e4d089d1137e270c48f89c0969f12c461e454d999a314a14cc299161110a6214854c800f001c5a7500d800e) (ReplayFast.packedGroup 6 0x2d644b9c861104d0dc64b385ab12f625dc3e78d5881e7121c685897f01e625cc697896f12ee0dc44bd8d0b1722014c4308bdf16ae209a867c861105103ce037807101e6342c4bf8b9100ae121c22a8ad30ef634be3f4895f0b7634aa685cb910fc6259c2d580530fce2af2622c4691ae12e464b3805312a625dc2bb89730b561b0c6228b9112be1f8c5ef896e988b25dc361857712e631144bf43718e06318a029c05312f6259c3e78d0a80a7014c1b8894721c244fc3e98b5912b5014e4bf80531a8e15dc4bb89730d8631163a190ce80a725fc1b88947188a1f3c3e9897b12b60e5c5ac883110b6014c4bb4c4586e2251c6978977188a43c61cb90eb90b620a2622c9670b5631144bd50e58c2e178c3234d2f92ce253e2d58d5880a700a44b58397111a014a1b8c9670b560b243ea8d2f12f64384872911512f600a44b5808f011a01bc038885b0f661edc36c86cb06e21df44a7838716b9014e4b3897300a636ac4af50e592ce16ac6a39114a1c3259c2d58c510ff1433e4b386ff1a8e31dc4bb4d2f92ce1f54685c5ab188903ce697895f01e600a44b586731a8e25dc3618d0aa0df1d043c24d2f92ce00a44b580f30ce6351c4bb857712e634bc4b787e31b5625fa697c0f3005225ac3398d470aee25dc5ef897281e7259c697895f0b2a121c014896b00de01b403880f30d9e1b2c4a189770fc625fc69585bb0b7e43846c28eff817215aa6c2cd2d1ae135ee3fe8b29061a0cac197895b12a624fc1cb90149a5b1f5477f40f39a5e1a844b78d7b12ee36140794577805225ac37f871b1a5903ce4b3853112be118c2ca87fd19ea1fd424a830d12b61ef43ea8947157e15dc079893e9b0b259c6bd84870dca34bc4af85950d4200a46c2896a9af734bc4af89670b2a1a84014896b0db2250c6bd894b1bcf0c743fe4d7b8d4234bc4af8487005225ac36c8d7b12ce16543fe4d7b9286257c186832506560cbc4a38953127e1f9c4bf8d2b0b7640546bd91229b2f186c2bc4d8d802602f26a3c02912d61bfc3928d2c99e31f846784d2f8d42342e4b3806f00da01c42d58d0b1b0635c2685c9670b562e444a987fd061a15bc5ab802912d6342c4ad85630b6a24fc1978943038619e417086ff072e34b6631897a9a17259c2d58b2897231ff468590e28c3b18745c840538ade2d5c5b0897f12ce01bc036805300e2015c4b98cb70c2e184c4b185d70ba620bc2718387193f00540a04c6b8b6e1312631cc6312b61f644b385ef18d634bc4af8c9f12ee259c2c7802912d6379c3fa8cf5086a1b144b78d771285327e4b38c6312b634b463587d90bde351c4bf88592286327a6a3c96718c6256c6a0c7d921c934be631895b0fb2259c2f78db11b2d34b6696896712a631ac631895b0fb217bc014896b061a20741b382e103860cac4a14c6b9a5a01c4037806d1ae20c8c4a9896718c6256c3ec85ef18ce20744a7836718d534b64b38c6317aa256a64fc94f100a205231dc8050c75318e4b3806f00da01c46c68d7118c639d449f47518c3a1d42631cd411a8e34bc014896b193e06dc44980ad21e2318a64fc07100de01b46c68d711a82351c4b789671a5e00a44b5808d011234b40568893193e08dc11686db03ba255c4a585ab20dd327e3e7802912d60c3408b8c9f0fed34b6867830d18c701c4037806d1b1a35c46318d2d0acd433e3e78d2f011a022c0448125046e16346054d8d9a5e00a44b581c31b1a409e05c8da386820b926c6c02912d6351c4b789670f9e24fc2d790f312ce24fc2d7802912d634bc0e187cf1b1a157c63282e49b1b259c49f85af005225ac69781c30f9e302c33b4d419a8e25bc3e7802912d6112c6a0856f1b462d5c8764d41805225ac2258d2f1a82158c2b58d8d038602e433b86db0b7d3636014896b089635042b5856312ce257c2cb80151a8e25bc3e78053017a16e487b4d41805225ac2258d2f219e1b6c33b8d8d18c7177c3e78db1204e319c40e897f12a6253c1b38d4118c5433e4b3895f0b2e351c4b787cf21ed351e3f18d468c771f6c31d508d838636ee19e82e09a8f259c4bf8d4712ae34bc014896b0d9e0234044806f00da01c43f4895f0b2a34ac2df90cf129636ec11b81c320de35c26ddc7cf18c935363e788149a8f34bc014896b12ce01bc03680711a9a11442dc8d77127e39d46b84d2f9286351c36489571a5e16342dc90ea9b1f0ecc8464d479a8e250a6bdc9670f9e1fb46c74d478f9e34e44a387f519a2351c4a94d398f9e3ce266fcdb312fd33162cb8d5290d706840e4437f90d60dfa2a6c5b9097900a6038806f00da33146b880290a9a1f444b387f51596340466f4cc58a9a1f446dd893f1af21fd2630c5b90acd30e605082e8805325dc630897f0052216461c4c5584961bda61cd11712a515360148dbb127e31844bf86a10d4a1adc35f896f12ee250c8678859129635ec4a9402998c225fc01486a10d6e153461c40298fa236ec49f8c6112fe02340458cc512f634e462a914722860cfc01451479b7624fc6bc8953228e30844a14d7992ce16342d08d7921a2256a8a6c0b905cd451e8a38319229a252a8a3cdbb127e1ff44b385ab228e255a62acc6112fe01c4037806d18a93316630897f00e201bc0368cc518ab35c462a914f8fa21fda8a6cc6122971f9c4bf513180260302662cc6112fe1964662913f2262)) (q (ReplayFast.packedGroup 6 0x209438a871b0dfe459c8b187c11dfa280450587e305ce2a748b7c1a71ab52c1e01490a310520e74808838d09ea2c1c8b2c6fb0dea0a2c1264b07805245c48b38829071a428c8b18efd1416404427a8161072e004c0a386fb0dea0a2c3b6916b160e06743f287e71096039c0c34b078052459c414838d21460e744ff91631dfa282c80884f50dea1d5c8b286fb0516250c6f889f90b42177c3e187b922de2c1c172516f8f720cd41a0916f13b545c6014916710520e3485191631dfa282c80884f522d945be83189a4a2d700a4007800d0022227a8b3c0292146458c4089167073a40444128df109ea28e48b58a58a2db213437a516b8dea204478b87e314ba0d3c3ab8cf522c9032e1d78319019545a6144824ca2cf00a440890a322c63ddc52c860714720d3c414871522ca2d7452d87b90b423a128b2ca07102229828b1c0290c02180c8088f76a14700a485188269a3300a41c68d191eed458601484510a9e19cc33b8b950a0609bc031515f8c362eea807c1d3201d457628f843109c1456e00b84db049d45660db8ed8a2af005407251558d4a454e2d087f49a7b05ec69e5151830a452e0be85d6a28f04dc1b151438d4a2742891c74b13a532ce36e8cb2a23f010486b5117863e26fa88ac4a513ad443668089cca21301042de5105854a1eca87dc3d1079e35c287bc4b10dc543ce78087faa1c7037c03950e18302027a865cf4b0f69421628b8fb2a0ff369c4e0504b81a201ca820c86f1381406e13d89d49fef097c15a4fef97d626fa7f6c1df04653e6e2c7911e9f0317bc4b34f7d84da0d7258ec02909be135c09b813f00c62c7403a4f578ffe2f1a7a8c96713a53bee2f38db09da71ffc41b4ec3989a274a72cc9c1058e26fa6dac4f509c536b62c786150c8d369650081af134935ee0c083e09af317742e981550281357602e86109a8f281c3858a009a7b02740a04317862e0ebc7a84d35805200347f74d2f9cb228ec2f38a589a57035406081249a1f145c27885409a170e942ee85d302aa339e27f861099bf00a40078011001a23ca668c485199f130426184f908b5331e02082369967010411a4cad851e0156014805498bb07dc62e4c638fae3a1235dc7010d750006164800098971ba46254775862236d23b9c02902a2018a306c77300fa1dd2304c60900be183262ec83310dd31464008dac80471f5c873401f803e008a000c833000130de4038d60975716bc6794b9190163b0a5afc4cd21952d662d28cb296af1f447be4ae3864a410243bc08310ed23a64748f56957f0d3c77d497f90162b8a4bdc7271fd925de2ce901a92df1f8462e45e5902217924b5c5291da5259e3eb8da492bf1d2c6ce495b8b2632b24abc7d920fd016e3e9805a8c4720243114953901635724a5c3372095251e1438f9a92870684842493f813a3fda2bbc4c10a321312047c029001e003400888b881171c2c88140898052003c006801111fd01c604e8c3680df02b404f406d80522eaa02ac00f1f0100a6014807100de01b402a8d71064600a4038806f00da01546b88967011e256c5ab846912bd014e1c3882a805301c4037806d00aa35c40298957005225ac3ea808b12861b6c044895b16be16e44bf858d127e351c8828976811300a44b5805312ae022c4a186db12a601c4037806d00aa35c44b385a1011225ec2bb8977011e0c4c4a58d351651023e4b385a100e201bc0368055011b2e5c6b8408998c61bfc4b385a10aa200a44b5805312ae1b6c038806f00da01546b8808f011a02245c9830d06260c9c11a894b127e0794884896f0b6e33d44af89770f6e1ec442c873f19bd022e045894712f6259c63186ff12fe256c2d0807100de01b402a8d8492ff014c4ab8029176e25aa4a3c08b00e201bc03680551ae20c944a9805312ae00a44b5857712ee1b144a38c0116bd251e038806f00da01546b8832512ce15dc4bb86c512b6224e2d087fc8aef023c0468d4710b61eda045c07100de01b402a8d71064a1f540298957005225ac36b8bf312ed015e228856a80ab251c668894300aa0cac4a94055928e33444a1832f127e0c345ac802912d631444af897f00aa06f455f8ce712b6331c2bb405580ae251c6688943063a252c0298957005225ac449844500aa452c02989570d4233444a18c5112be251c197893f16b2022c695457780a6255c350894719a2250c197893f16b2333c045c5b921c50156014896b00aa19ca02bc94719a2250c197893f063a252c186808b0112034c87d405599ce33444a18b59005225ac02a80571a8e15dc3388739172235ea673c947061a00a44b5805500ae0b8433a83971a8e15dc39c4cd1928e0c340298957005225ac046808903861b6c11b4c51928e014c4ab831d065e252c49f85b719cd25fe4a38b5912ce186c4bf8c5112f6318c3e786ff1816251c014896b2002250c18e8d3c928f2d646b68b5900a6255c014896b128e2d645c887fc96af15bc5ab805312ae00a47e2896a982f0edc5ce4b91805225ac33986771a8e070c8868976928f11444a34009831600225acc9670b5e35e449f4947958a256a1b8c7db06ea03ce1878d0e80a70dc4014896b01e6259c02989530b56351c037806d00e21a8436489432002305c6b8437192ce014c4a985ab01e6351c014896b19a21ff43ea832b128e2f9c4a140f381e6342c5c8805306e2) (q (ReplayFast.packedGroup 6 0x18bc2c3857f255a0d7c4178f5719bd4ab60068033216e05640ae8d710ace04744818fe3211d3d5e7ab924097132e2445a52ab80c6135c76a5147a16e451a954c18102f60d92953c28d07d14a960bd809d01d54a8e02f806107514a864ec87db10dd4a7e3528688a53b2764538906513e607ac0ee8a83137a1acc92e529b8dae2eda94cc5a114e14a5e0e1833d05d1435619390d4a483003c92052958e16356a949c2b30da608d2948cb190732180c46283c1027a10742108339032d4a3e8118dc10bb522c63ea88b10ad54a362fe8f7b104e1c6c5bf815302ba4a2e81185db1b8215aa944c7590eb634d2943c7b30f5a09fc12f86d905694a1622084bf09e210ca909c0632412484a941c1b51fd94a0627f9208a4ff1b648ce527d9e021ff26c8c6c31b2149ee8fe87fca4f316d486852778b6a04ac05c856709fe37c48089275837e0ba2939c0d91a6949c609589e0a4df1c2c71e412b817241f2094c129025549b614681eca4d70e9425f526990aa47d2933c6cd22c149960bf83650a5e098c127526393621b1453652618b66458292fcb6110560e6c5bf525d864a224a92dc045045949662b48b950179495e0f0830aa4ab0a9c116525381ae0c2a928c47b0071493e19d804702394936364924b8b561ff2921d23f248549261e0835ea48f0a0c3d9523b865e48ea922c157032d490e0c2852905224906006801111dd48fe29481850522003a91ec7b50f5a09ac15a523b8d92360291cc75d10b2214a91bc4df22c948d60068038a4670044006800f120d48c636289b4a45f057c05f522d9d521ff2915cb8513f548a613382b6a44f3a443fe5225837a0b92911c1c5216619e2910c4710b15487e2d08ca2a43b011c2dd8120a4372a0c4de89d91aee29ea90cc75b242f0aa43d84e498d4a392290ac281056d41c63a79070a41f20949075213816a0b8a908c38d178a483e17180b517650fbe3e987ff0bde206402d83ef175948366808a66a4171ea43ce8272a4130e541c98062a40f074c3f689e8a40b02dc03152038bae174c09b84d700c51a163ff83b30d0a20e2900c927128d39961c78e64a3ff0ccc85951fda3f6262418c8984a3f70cb418f89dca3f326641968a1aa3ef203c40689fca3eb31248f391f39052209c30290109b5b17846d651f184c609428f7c39705c220a45de826f0a061cda8f6c1b70ced47ae0da82e0a3d320ac41391e78e5640428f2c763001d091e123800ea3c72aa43fe51e183d6077437251df86c605f40a151dd870a0e0c03151db905e47661c891d7871e018a8eac82b104e0e445bf4ba18db62e828e9d1d118920e3c6f851d190aa429a8e7c2e119b20b9a8e6c9ad065628428e5c14300c605f41c791c9847e0d728e3c30d0fed47163eb87db139d470e18682e51e0147063ac875b001946fe37a86fb05161d6478942d78b863a5c16b51bd815a31828ddd1b913661acc53951b98d4a1afc4da50c394f21afc4dd40298052430a855c029215542c601490b0a16700a485950b9805242e2853c029214d42d601490b4800f00a4003500d805240325a3c029168d4046014901096ff00a45bf50178052405a7bbc0291eed3c660148f188d4700a43514bfb80522fea5c3c029170d0f9601483e49ef700a47bd4f0f80523c3a617c029185d357e0148d5e9db700a476d4c3f805230fa76bc0291dad3bce0148ef29dab00a476a400f8052003a006c02900190046014801097e300a45f84df1805237c239ac0290e6938060148e009cdb00a47364dbf805236fa624c02918912ece0148bb296fb00a45be4c33805230ca5b7c02916dd30d60148c34963300a458c4b4980522d22433c02910cd2c4e0148b12968b00a45a240438052010a022c02900892bee0148afa80c700a40314b1780522c5a577c02915dd2c860148b2086f709741bd51b78da21d7c8dac4730d3d46ce0148055001a004400780390d3d46c632886a50cc1337619d8cdca35f1c5437c51ad805217fc2fd8062a357056480a51a9865a16743fe4d678b36359a588c7d51621469e19a91a58172463a65dc6531975468e13681cca34309bc173519f805237c439c519d8052070c80086770a0242ca8cdc5a51ab1466654683b31439465e4f381d314d1362e3df8d8aa32b1ee45d151938fb600028c8c319121542de01490b6a31f00a480a82e5168e46361368161074d462e138826f05d1462605a833f05c5461e2f78818a30b00a457786f6a30700a40318b192303134c2e94f1380520044789517f8bde26c28bcc02920221c9470149138b1a1f3c572877f143245e452787f9061a0cb419583230fea265c4da8ab70d862a740e18a2d05ca16e40508a3f122629a28bec32d0ff945ee3819102a2f316343e78ae5143234fc8bbc7ed13d545d60aa8d3c9ce327ac4f38cf513dd14be0c28e7088c3118429784948d531aa43288d038fbe340a8b9c0150026116c03081cc83ff069c0ff51718b2a315a8b3c5fb0bb537be3e1861b1615346668c8a8f1006299268cc7ff1012298a583ca8b0ffe2a32564c0292146458c583871b0e2a2094577872302aa057c30391671a320d8c0eb82e7061a092c0d381c9067a0d048b88def15922a344048a6095931ee45644def947a285c6f78994a2e3075c38a871b0dfe45c43f18a9ca2e31f043dc8663142e33fc4ca51678052428c5838aef02be) (ReplayFast.packedGroup 6 0x4cbe36c86cb264706943f381f28f8f1a5403e807b002e1a8499187c7099e115436d86d726660fac1f387ed265d4cce3f29332a66b1c0c3c3533395324c94417901116c24b1a998c1210246055c06053258fce4af695e9324a64f290c2a38a52a64b2a2c52289bb13e21f4c8315197a32e26c23e3c695264601ec03e8aeb07d60f9c33783ad0d421f1c993862b0a521bd4992844f265f4b6c996cb6f105d4cae904932986620b82992c01708aa47849925327a64e01f403d801700261a843f685d90282017c02e8153029e115424e84ad0db614ac15b873f105e2a6442e8b1f084a4be4186932917a62a2a994cead10714c9e337807d002e31f436681eb08aa4c960d2806104a11f1e03d869500fa2bac1f39323002e004c1d686a10dae30d422a805f00c205042ec86130c5614a454c92ab0f8d4b6696c8a3ca6471a5403d83a50026005c22d805f264305042ed531f905e100c413531b8c621762974c3a50bb51f1e98d8b1e8d2b01f43e3902306b61a5433786d90d964ba298eca89151e312c53d531ba62a20ea98bcdc5238a4c5a98cca75149a29cc515846319294c5e3338c4b13a606bc4db52fd8fea4a763e793168d2b1a548118357105e4bf429090bb0d421f1c94e862b26164c543098bc6a62f1f4453c53158ffe201c5435313880e10143d953119d224c3265dc7d719754c3677387fca5fb1f1c34a902306ae4a7409b80170d42174c267851f0a46145c22b84b10da21b7497e5309937a29ec57189d8a5fb018c4178435261220bc2b392fd10be1ecc133930d1e064b1c6748a9b0fbe1fda987ca8712be2a02986c0b921723a446dc530b951e3ec488d530980f6004c2c585670fda038c05c86a9238a3d6a980c83919ee4bfe53a874b14e54a76811813700f6005c57584cf08ae12c425a86dd0fca0f5c03183c70332159c66c90d71ee606e485c46958f8e005c35093010dae1b64365845500c213e498486950c5614a454c929d178a30d4963cf030ff94a7603e92fe963f2ca452346958f8e4c0498480170dae115427990bb00be1b2c36c866f00fa004c1d692c7163e176434a835b06ae1cfc0d292f503e60f0494e5305965228fa94ed305151e4a7452353098dae18c43b18b1f0d294c063e3801708b60e9422c806109f21b4436e9300a60b4c14983ca5514de275c2348a1ea60b4a9c41c53018bb6174c1ab862b0c6214a4980530399ee29ea980c07d105e4bfe97d92fd87821fba97dc2b522490c160d283050fdd4be653492f79a0228fa97ac07d00f60b8417380bf1ff20cd41f446a994f22a044dd86a913ad4bce5478a550c3629ba96bd2d714994bc6534861b149d4bbe5468a530c3629b2976ca8d14fe322454252eb94fe118c5184dc59b8a29d432a8a72a5d3069418281f2a57f2a3c5438c891501235e46b8a56a54f1ffc4008a888f8f4afc03d87c70cde4ba4811845108a60d6c1ab8137034a018c34991e1254e09cc15686e4a5d34afc35092e90c564b8c96d52e98f8e1a849638b1f25b72a6495e92d59652291295eca992235235e53888d7148d2c7e337807d002e1fb42e985d70fd2133c1ad8455034a1b6c0f947c7a57e408c1ad83570f8e174400b84cf08ae04dc03192d509ba20bc1d684350d424b6c37092bd036609cc1568b1f2576275a58fd1c525d22a345298a6d0c362c7a96dc6d525ba4b6c972ca7913ae2b8c4dd52db9d3e47141d686a125ca1a4c0d281a725b64b2a973c9b914ee2b8c4ea52d580fa01ec3f487ed0dc20fa40d982ad04e51f1e3e3902306ae20bc09b835b257e10d485d85d30c564b54226806325a20eb430986a1163e4b9c37081b304e6089c15690b9238a4ba63fa87f719d23ec454d832304f62862973c613075a1a8496e91c525c93ec67d88a70a5cb442c75e52dd83724b4a96ac6a10dbe1b9c0ef81a5034e06d496a92dd25aa471474f8ebd2596199453a8a670e8636ca96aca5314da165c96a47c7a57e005c21a845b074a116403087c6a5c720bc413838710c14b8613d8a68a5bf2a2c96eca87193229e296dcebd0cca4b5e30d8a668f8f42ec2e985db0c560d6c1ab87c7105e4b449668a990d421fbc1e08cf725ad4b662f78a66a5af285c53d8a4d07de299a967c2e105ce0d0405f4b1f951a2c1c41d47c795321a8436a92d3034e073c5e292d5259e2a6496a92cd1d3e4b2458f87c70a8e356c5264b1f8ab2155405085ef05c60c3458f52d599ee29da969c69303494b4654592cf950e31ec53c52cd947a290463d8a42a59729345298c7b14a14afe31892c7257d4b263eb87d914794b1e96384cf23b54b1e2ec8357105d4afe95f866f258e408c228845306b60d5c09b87e30dca0694031821304e54b1e95f866f0c620f5c03e87e3258e1b6c0f981a506b6175a963c01708aa4b1627985d2a5872a2c52a8a3315022f7c54352c18bde354234ac66f002e115427984f90bb214ac1ad84810d2a069295fd2bf06ae408a95fc6310fc61b8436f8d0b204611341ad813700c606cc139821303494af60da8d0b204611341ad81372172018c1138272a5772a2c50f8b0314f14ae64df89d5139e2a7c56552b78722018a95ac4f908a94ace09b815d06c54ab6008800d0066056c0af8161255a34d45c9830d05c6046c958cd71255f2f6484752ad802200340198d350b1a047484785af11ed3d5e09b85d70c26)))) (q (q (ReplayFast.packedGroup 6 0x115436d86d725794f0e90482e69f4b163c2f78fa4a73b4f8c9ce93c2a7db09cc0314cd399a6283a8c9c9fb232627229f5ca350b22295a9f4c7d30f9e29129f3ca890e062a329cec84f27394f965088a0d14322f7c50e53e380f6370499745f3858217ca9f0c05b14a94f7e5238a2114ae2764191805aa7bb047417c8124a73b1f9c2eb85d302fa370403e83e0a67304741a64ab58d2a0eb43509151273a4a3c09f8357105e4f2c2e98ab507860f1c9e693410c264ce29e6d3411d6f184c315883b24812ad655a939d0d2a4a3c09f93cb0ba60d5c4179151086a1a849e68eb707d241cc03e828300ea110c31f87e9185e4f6e42f87b30dbd3ade35083d915d6004475b53d99c8a4bf29e6c3d7086a184c1d69362a79737042178076a73b2ad48a893cb105e4a3c413938b08063eec2588fd10ba621249ce83e6a38b47149e64da59b4a27029ebca05140231ec50353b3861a0cc49d993d5a6e621ba891d12313a14f4e4f889d714aa1dd44ce53d193e60c4c4ec53cf866224da9e5d3cb15694f3653c87df13ad4f2e8a886a1253a4f245788566a7934e2c94753c7940e18ec4ea53c5a51e4e2c2b353c387ce4e749df5363a53a4d8a9e0cce114f54efe03e93bd9b82174a9ddd3730fe94ee64d28ae313814ede543874b15014ed661791249d6f337c46f88b50e0a1f5c75b53b394022b2c503535d86820b8a617c4ad09f214fa55acc2f074a4d7455a53b1839609ca9d6c7ed1d614eae0068018a727167c5254ab58d2a2ad49c983ad259210d435093ad27554ebe46f88b518f600629d6c61326c54eae1d285d2a7274b241d2932f086a1a845758011001a337c75cc8df116a1c1475c4b0583a62c1255acc2f074a0eb41ec85db0ba60d5c4179392953f2a7c55a53a9948e4e9e6808a70a72710d4964861327231a849b152e9941e0c644f04cd399fa16945124c2f874a4cbc9be8435185e4e449c983e725d2334c2e986130a524e9c9cbc80f075a4e5a9d3c85b27460ffc4185393874a4cbc5758cd3272617529c8c3a5265e0eb43509387274e4ba466993910ba54e9e1d28aeb274b334c2ed539f9a8227fa669c011001a334c22d53918c2618ac99c4c2fa7224e7c6178403105d4e8e42d87b2a7433a2c417539f80f20e949c885d327264e761f1939b80fa4e229ccc1531a79203e407880b100e2812407ca0b101e2a229cbc83b272b29ec5448c7b15194e4e4248826a7230e942e98613075a10d435092c9109e4d8a9c7c1a704594e369b789d8a717026c99d53898fda18fa9c3ced11412203c54353859d3e205a9c1d34b26154e065228d0114dd4dfe5228cfd14a94df625684f908b94dee9068a3ca6b313e43d950f780be01841d346958d2a4544007935926f24d1487b53798cde4da29adca1706ea273a990c1b904e543de9ac9321251e0d5c41786951b82174c3099151001e0f4c1ec83c3075a10d4350935b26d643dc9b99362a1ef4054868834121ed4dde41d8a8ea6d74dd453c87d126c14d6e9ac869522a2003c1ec928f06ae20bc1e193411b82174c30983d3075a4dac368935aa6d74d6434a932122a2003c9b483d9251e0d5c41793411b82174c30983d30786005c1d6845700c213e49b5934126b54dd63e79360a6b31a548a8800f051201b49ac866f03494dce3e793728afb15f423e53738faa275a9b8ca7b151e1f5c75e536f94f62a3471489f2a6db1f7c333535f9d3e4d7c53c536b85060a441d686a10da61ecc0e7885f080644e4754883b26054d669a280792642005c009928f02824cec02f933308ad4c8634a801726424d64337936526d2003c09e81850baa370426b824b08aa1bdc36686d70ef54da61469367848a06929b2c3d907b6003a9acd3210d2a005c22d83a508b201849ac85d2a6c74d0441d8ebca6bf2a1c3808a8aa6b3061400783d307b20f0c122806d26b22f140d281cf0dba4d7a9b0d1fd0fed4d7e2ed886106ae20c29aec82f06ae176a9acd0bb0c260eb49a093590dba4d6e41d8af794f628845468af713e54d661d690bb2682184c41d9357a68629ea9aac83b14f62a243298666a6a729cc4af8a748d7729fc35d8a7c9d7b3af45475341a54e4d029a8c9ad225e28429a1c9bd225e2882990c695268619bc9908dc1268a003c0c293452296003a9a7d34b269b3ab44058a08a69720ec41c92ef0e8a4bc29a4cc530faa38829a3c9f91fc6261a9a2c29105121bda990d321268e06149a24f45907626f44ec83251e8a26f29a3c5d502624d16007806d051206929a1c01708b60e9402f9320a6834c545475299a532291a964d2c914f21f745225321a6424cbe0c2817d0ba94c8600993208f8f0f7c1ee800e8d2b1a543e3932f096201ec00990232676159a896d341141229e489689d6a68347144378a0b1402280c13d8a06a67f4cac05d81b900c54cee0a88140a65f01ec34a807d265e0fac009933b0cde1fac99f862b0a4214a437a9023060a050402e8250a67f3a1c03d807d07d61fac009902302821fb402e825106094cde99b89d4a67b1f54437533b80f61a5400b801308ae017c0a09022a67320ec985532f8f8e1a5403e807b002618c457685d32046133c0a0805d02a2054c0a78251265e4cce258856697970b045e5532f802e115c337932f0fc64ccc372533793a227244e98bdf13894cce0d287e71086085c109842507c1) (ReplayFast.packedGroup 6 0xf741e78dc1033217740a0809d023a1a849b54ab5892213fc21a83a526fa1b0400a8695156a177442781850c262c649aa801107ce14a49cb82b127454d560c28b190d4201f414882830c7e509c30992cd0fa60a0c144880f075a4e6c1f18b6f04e6069c9aa539b830a4e6aa13d3a30fda0f8a8b4c667165228f255ac4910d820e9421a8ab5248645a29c8d35f10291aee4da86bb14e5490e30992c9075a4e428b4c49122971b041d28fcf802a2f2e34a85dc956b005434a884f0bb91a560aa817d028112461d68695156a12445e5866f268a452c7e7844b22a2490ca13941b00ee23cc8b488eea84f490c9a28b312406175c03b824306ae1bdc139879728431a3c3bd5243909e480c121884d0ded452e446838f07220d5403184f30df53f3e55a8bcb268a124434a83ad1f9e452c0c2941b24861114a135243a296061455a93451f9e1a541d693f30dea14a49218011274b337c8b4c7ff22d1452e55a84910d2a1a846918b310ba6240c01a803927e612c42c58cfd120d3f3e427849107b60f1c1eb8ab517964d1434a8d231662174c481807711e623fc47d93f30fc61f6436d808f114e0c645df4eb7a16e0b9a5e5c4911d6e452c5e5915109223f3ca10941b156a1a541d693a50886509e47788f327b31ffc5cd53a59fa2176c1ad86faa29745442488fcf2842506c55a8695109221443168ad3104e1a849ec4fcfa2a2124455a86951a462cc490185d7116a090c1ab882f1f9e1bdc477807500ee337c873c3ad0e7e12927e7c695156a12445988d2300ea01dc8a885d706ae20bc66f920304861a84691807522a201dc3f1808f0ca21f5c21a86f70eae439c00c4bcb89222ad434a83ad074a4cbc86e85d317961bd442892430a5200447e786fb06aa20ba7e7c73f094a23ca5e5c29115a601d2248cab50d2a10d47e7866f268a452c225915108a2114c5e593a51f9e452c225869508a2454455a9345086a19bc2298bcb12d600348b583ad11e620142489169801a4efa248d14b22a22ad47e793450d2a10d4337844b08a2114c5e5896b001a22fc350884910a218b43f186f7120e30bc233808f049a118c2ca825f0f66124400c4bcba68a0eb435085d70ba65094093938b0282137444f856700ba054c2c69169105e1bdc4798805284e0f9c1f58b47179635c2a13d425117e174c26e87e50fc61d5c483808f0032118c2488466a2972ad47e793450d2a1a848a5818512d6004498f844f284e337c9d2c827265a4e92a13c185001a00448b58613075a20149fc941ea75b2a64594514b956a3f3c9a286950d42348c98f84b1093a1b6c227914b284a240c01a858b120e4eb42c9888d265a404496354259d0e00329d6c90311e6241c3ec85930fe94c7e9f9931f08a94e9642483e69f9f508434a8ab5274a4544a1193ad001a408c294938b26663f3a9d6d4210d2a2ad49d29151284a0faca1384432759509e7e885db028201748b254258d2a2ad49d29151109e508a7e7cfcf0de9508e2e985d71fa24e2c9995421a68a2ad2a0ec7d50fa2273a6caca7b15063654546540f8cce1fdc9f1c9e9063e26529d2c3a5265e3d649d2896b0ba54e961d293a4a63f01848b24f5985221bd255ad31f156a3ade4178357071e0e447ac8062956b1a5455a931f075a3adc225928f27fa04fc47988df1002213c9dfcb9b11dd4bd647d88df0032229c58288b89d6f1a5455a866f263e50749f183ad0d424efc9a0940f07823adc9fe861328364f2ca0f80110892176c1ad8357026e2a6497a806304e60ab493e541f907623ba75bd3411d6e4ff2a07c6a1277e4f8ca0783e8a83b01f414482831b8243742ed807506ae04dc22493eca81f503ca0bd373282d506e006852121b9505e3f686a11c41503e33793fd0c265064a07844f282d503e3f693f321ba1faca0754198892505e17d90b8a81f240c48388bf121e22e29fecb312796174a9dfd3e307b24efc31893f98c5a004400693ef95322ca448153bf87b24f8c59887e527962bac008939da46633f4481531fa73a4c7c55a93f908a6112c9f79387273a4f8c3378695075a1a849fe940f07d601d4a049373277e184ca0ac83b2821504e3fa858d1d5202b42b35411a7a21fda9dfcab527f24fbc9f193fd277e503e2289387075a1faca06c7ed28174d2ca03ca89146a2a345418bdf14ad501655487f4a7fb2ad49fc845308964fbc9c3939d27c619bc34a83ad0db21b2ca0283eb00ea501c30993fd281348246865407a7c64efe9df83eaa80b4fbc55a86d927f2114c9c3939d0cde0eb4a028613168e4dcc41d886f14152d1e1988b4705c1501634a939d0792095455a93f908a619bc2e9928f1b82148c28b93cb026a018c7f382b1080609ca79aca8713e22a0479a89ba9bd72a245478a35151a2a0c6f58a70a7ff4ffc52287e113ad4ffe3ed87d9138d4fe69f793e327f20fac03e8dc1273a2ad433783ad0ba6176c309938b07fa4ffca01d387280320ec960d2c1151d4ffe30993870db21b2c9fed3731e894b065448a47151a4b0453853fb821208b285fca03217e26929fcc6a127ef1fb496d53f5a6e6388296ad11b25a94fae9f58a469f3f3e7c4ec53f389e610bc22a53f195022a2c4eb899d064e2f4a62eca09151e31744dd53efa73a4f8c55a866f0d424fbc229928f2716159c2c693c327754fbe1e686a10fca213c2e984f3085e)) (q (ReplayFast.packedGroup 6 0x4dcca0a546d946616ac5375311830a0eb436c931107fa516aa35d4671eb206143f4863f28d31faca1b5467909e3d62a31cf59030a124417c866f09fe1a8461e86db0dae213ca318b1928ce51943f693dea8cb0f8c1f58c3316de102ca325467a022001c430932b08160faca32c28904e5518e350945fa8be4ffca308c5d1eb633f43fa92990fda464aa17ca450a8e29529fcc07527f13d66248942f1eb151864fc8a470002271aa1cca412872291a761cc671d862752a2fd0f30c21515617382e1066a02fa2c8d3e9281a02fc19a82e118d229145198a550b222ca2a1cc95f147d50368e382e4a1e7057c0b082e69eb30be42488f5921e651542fe93870ab617fc22883ad28be5034a1b847f2872502aa1bc07b286d50369c3940ca8bf17f42b0866f0d421b3c3f583e307fa51769b98f5aa8ab43cc2488f590bfa158417c866f075a1a8436c86cb28b651541fe83e2a8ab0eb42fe945b09fe2d1ca2a545ba70e4dcc4378a051406282c3a58838a8ab17f4228855b0ac217fca2a943915524eeca2cc2fb05c9515623f807b0a324c42879cf590fce43cc3f287e3092217f42b082f908a213fc35086e515524e5c9e793baa88f313450253cfa4124a5a9cbcaa9157943ce24882f91eb21f9c9b585fd0ac2114433786a10db21f945549397185e01f41f083fd26e643ca9cbd1ad279e0f3ca139396a79f4dac1f082910506210c3d953638fca12027acc2f90cde124427f83ad0d4230f45a7849d0d9a1b6c36b8f5926c6180ca1c93cf18662dbc203943d85c24f7e54c93df10de50863ea87d3138d4f7e59489f8a79f203c430800726964f7a9b1d3f709fe18440aa92db0b1606042ee83eb00fa37029aac15f0c214d260d28074a29716a42c9898e9eb313fc3f28f5916321f9c8a5932590ae30ca8a5d36b07c20a24141827320224d22896c7d319713f3e5948a43147626ac4c68329141d3d663f293249d03470c3fb4de3858e378a55aca1f15022a2c3e3cb1113ad0c1619a82e485f3124455a8305030a172c7ac82f915a6100e294801085f32ad424883050b963d640c28403235a3a042fe855b0ac217fc2e6935509fe177c22b84b5095a1f1c7e7863f07d60f9c7588c7d0a521be404f894304be0be41819409045a44b27e7c851164d1f1e0c28e810d421b7494e87c707d60f9c75893cf013e21bc069943d14011f1e0c2884910a218c47f387c707c1100e360801712d60042182d355156a124427f88871f9e12c425a84ad229617fc2b085fd235a110ca238305080646b4a109362a89f29e45378a55289b165c67b44038806508603d8079288a5084548440390ba100c14883e71d024c0c0068c7d09ba1b842ee82ad066e34f40908e2b084a4d3e13186faa60722d4a2788f29d030904740800e88070eb4350945507921fac0cc93dd1d224d3c9814305a35a17f42ef86d10dba1fbc94e84030eb61d6418283cb22d6003c9e7886e860b4a749888177288a4f741208305037221bc4fd89ff13ea261c505861b1755100e4168a91288a4c441e48fe7262645ac20182e310dd51160c09444a88f124455a8fcf2296110c8d685fd0ac212b49aa84ff110e511ca2683d1079e515ea2a876d28a7003ca295455905a2a44a29ccdf001a514645a944f80323914631544d8fce46b4a21c84d2885512e748944b143e316c4ce544b9d22512c4fa8c5b130d512e402881928930dbc1b589c2a8872a448b693450b9e0f846bd9442a88f124455a8fcf095a12d425884ff110e177c3ab8ad308b617fc2b085fd235a20b4548944710b23f9aa23c6dd0f8e4d141f08d7b288b05f4a21c09f00e551065408bbf137550fe50093b3970a285a3e3c3ad07be0f743e3819919be00348b584671e2602249ee880511760dac195909517554d563f28ab509224d540c285cb1eb21fb41f55355956a124427f888726aa12c43f6858b03024d8e9a283eaa6ab13fc22e8fd10bfe156ca1a4d89a53a4d7c40a92d0956b1a8421a83ad26aa124455a85fd1b12184c9b1531187ce217c923c291248d4c2e90482e29b134c4424884ff110e2ad42ff855b26aa50e42fe93870ac20eb421a86a1253a50fc6c4938327ae1b54437930b241251049d982e2a6174dac1f34d89956a50fc2569355092213fc44385ff0ab650e435085fd262246b42b086dd1b1250ec9859441a6d60faa985c4ff2412431a6c4d30b075a217c6c4543f89223f3e27f8fd11f9e115a6c4d3871b121ecc1338269055e0b9ca1dd29d10de28145008a091b4a32ea988c49100fa37047e79310a6034c2c5549300a623124455a807d185e13fc44385ff0ab64d54a1c91ad0bfa10d422b84b5052201e49c386a1253a50ec1f1943f1b8a1b4436a93d710de482489c9310a87f1a8498583ad28561b447f3931326a6103486b943d9d2233daa1dc28305220eb41e4885f0f661fac9c15439a86a1fb42c58dc1030250de03e83eaa86b162c69e85dca6ab213c9aa5433a6be4e1c40a543199be3ae6008800f001a3ae29aac49126aa50be00a842f17954d5655a936b092246b42fe84ff086a115c2569355272e1f9435093a3284e50aca16c7e31b8950ae9af929d0fea198454d542994de165c52a542790b21d8c7f353a38fce0f829cdce910fe94e5e9b58dc1001a2f2a9b5c07b02fa37042ee535589222ad42ad84b50bfa15842ff807d00f2) (q (ReplayFast.packedGroup 6 0x217ca3f83e8a2774a7400a86a107b20f5c1e387e507fa00440cc80eb0f56146c3f185dd0dc637141ad835704e6069c112811d281d316e081842f05f2124462d8b1922764f7612186faa277316c17c8491163213fc22e86d109624df4081842d085e10d461a838f07fa1a8489d947715324e0e3508a94a2770eb4144828304e6069c6e2913b16c64d4a9bcc5a1136144ee53d8a712276291a62dcc5b1a1544b65238a57229644b2987d20b04e6491c3cb92bb8a56004262dc2f9020610bc216937d07fa10d40c29243268a2b4c3ac801087fb0f641ed80110c621d8c295410385f2124427f85df075a1a845a783fd0ac217f48d68c5b28ea522442e92bb0cde1144367945b1d6e4dcc98787ed26f240dc1e28383055a09cc1ad823f03ea471c212822d2066040c0378032a6f30be424884ff00fa4de403a813f013e161c6a7530fa6824d2ca4152bb89220ff462d85fd09fe51d4a4491ad0ac22d3c17c83ad0d42221c22b84b50daa4aec987945b27054c3e8d683c10bfa177c1d6947928b64a749a0935f271a205498752bb8bfa46b42ef93dd290e516c94e934126be4ae440a92baa7bb17f494e85ff07aa1fb40cc93dd27354e0e9a09382a9131b6436e8456a8eb12441fe85fd0ac20be427f86a128ea0f04a45866f1d6e5172a41ca89151a35445475475a8ea316c24883fd235a0be427f94832916114437287e9291252341f4936b830a4daaa46c07d00f24de431f8d4f00e9522e24882f907fa46b462d85df0bfa51d421a86e11b125226121868f0ded36269a08d88a90f42dc75b826103720d8c09e813f00ea0fa2a41d48308a252163f586e4a9071fac370547589220ff42fe856105f213fc35094750cde3adc9b9948307823d6aa41c49107fa17f427f82f90ac251d43378eb726e61b2c2288c5b169e1a8442f947f206e5012a40c95f25e140de3f69477206e0fa2a3fc07d185e491aa3ac49107fa17f48d68561169e0be427f86a1110e51d41e0838328f63adca3c913904c206e47488363027e51f667b88b4a8f74a747ad5479a35a0e0c75b913904c20d8c2e6893f0b1551d624884ff08ae1b4425684b5110e316c1fe85fd0ac217fc5a782f90d42217c923947528ee1fbc1ea819927ba3a4496354778fda0fa40c081850b1551d68d690b705c63adc13081b906c604f409f83e9116a1fb47fe8cf698b712441fe85fd0ac20be427f8c5b0cde114475b87e528e72aa49b98c0aa8d71a847ad4c5b89220ff417c83c70bfe0f6c0cc83d707b246b42fe8561169e13fc21a86a1110e115c94e84b5095a1f9462d826d04c251aca39946f0daa088ca388125105a3a448478d71213a0c443fc547384c209b40df9472a8d71b74a35947385c60d8c1a592a520d5316e3f28eb718b520b6318876d1059316e94e83db078e0f5c1ec86a128d651bc36a947104861bdc3b692330112119c69a8597023a316aa38cdc5285551be3f186e0a8d71a8436e8345024a519e74892fca8cb090c428c7570ded0ff624882f90d421b0461e866f0db61b5c1fe8850a8b74d1412186f70df613743bd48518d8235ec4285459830234d2428c851289750847ad538993da1c0c4f74d7b89fe43cc85c8611000e25ae203886090a30f043f6886125b6164658c838f1ef50ff624886c10cde0be435087e50d820ff49fa8b19071e210c7bd43fd89fe43cc3088843000d0be62488591268a0be400b8bcb12d6061400842f9892221442c8934505f20ff40c28b2707d614a49c442f9892221442c882f9268a30f436686d7288635ea8c9d46118ba33f48c98a56a887172c37a85290ef52d3e2ad8b4e87fb21442c882f9268a19bc24886a11af611442b0855b0bfa510c1f1943707d606041fe937328ba1b3c23f858b2809510e3509459282b4dcca05c7ed28093f3e6d989fa9af719bc27f86a1187a2d3c24e86cd0db61b5c6bd83eb03023d662c587ee9af71fb49ef932b21e621847ac48518b2212446bd85cb10a21bd26bdc4910b222f2c3f282f9268a177c3508fcf08a215842ad85fd235a2aa4a0587e70fc650546bd83d122da137488d8cde9af74dcc1f08d7b289605dc08e822b023d50569b98591268a12442ef86e5008e1d5c37a86f709ba097c61787b310b2512c1a28d7b0241316e62d908ea81712442c88bcb1f9e46b42b082f908a213fc3f387e328161b949e79442a8170be42c8866f0eae1bdc988c26305cd3f3e3f2859105f219bc24884ff0d4230f45a784b50db61b5c988934509fe1f9c7e783d1264a18440aa85dd09ba003c0068d71213a119c66f906512053f3e54c83ad068a0f846bd817702463f3aa01c31d177d4c4642190f31eb3458c3084bcb802a137c5e54591a8ce0be4988844b088a005c7ac8185092219bc27f946b2806164458c863f00fa0f9c12a8c3316de102c1394591901e0eb4a05880f002a0eb435086d9282a1644a2d5415830a50522c8c5df21e61642a01d46705f23d640c284910cde13fca018b190fda5192a31d4210fe9500e7ac946728d60be4988844b0c260eb4a31945b0db2500aa31c49105f24c4422584ff0c2219bc8795415a86e18fa988d4670922518c2fe82f908a23d640c2866f09fe1a84988863f155201f4a1b83e7168e4eea988d46728d61244a3185fd270e158417c84511eb2184c33784ff075a1a843158c2f26221b943f683e3279e) (ReplayFast.packedGroup 6 0x23cc47f88a7113e23dc5f1934d06d60cac1d89094a76b3a4c3d94ff792ce35ec7fb94890dba017c03084f3293a176c43d8ebf0026470437c824d00fa0aa49da54c3826204ec895d4a900c53fde4b38d7b297e1b4424e84b129863fdc43d83a50ace44aca5cc62f0fdd44ae2eb81511a7a3d627fbd4c31af652fc3688ff70e7e1d6c8e08759001e3c4c047909d225622d27fbcd7b297e1b444b394c309621a84a5c844d0ace508ca60861309ba3fdaa5cd29d28823ab41d285d30c2637f4a5c54c39af652fca5e87ed09624a743508fc7253a43449cd4c939442284450a934d19252f8e3ad924122d62f8c0444ff78dee530c12394c5047a3fdc66f54c580c609340588074a98702ec0598063152223bc47f889f17c74d345f154c18ba652cc2ed54bf9fa21b8c3aa86f4a97b116c1d2805f00c2174ca5dc5db1d7e004c8b2496792ce4a743f38d7b09fe1d5c36091ad2912158435086f704c2098c1738f5a9fef0034789916b1ae222d4a248b5692cf35ec3ab810315da259c2568ff710b2214c7f387b30c660aac37b800f04993fde4b386dd095a12c46bd87570dea1bdc26b83a50ace52dc42087b304fe3fdaa5bc5d728461dcc04d94a9952201ca7a2d38b05cd396652a8a8118ae28ca6e5cdcb1cb13aae5288a6b292a2eb26bdceab291a527ca5484b1296a116c03083a50bb6017c75f801304a61b446bd86dd02061a84a5b81f10fde05fc315947f104e1e4c7a254b994f626f44f992990fa20c743fd54b7a91a52bca5ad28f1f7652ce0bf938aa95f1fb4a56ca99152952a6755948d293e184c6bd880f02063f4422b84590bb6017c4178b7d1d7e34f46f6809b1f76523ca5486d30afe1fbaa54cdfd26ad523e3f586e3066601fc106830aa877263c2cd898aa34f4a743fb4eaba91e4a746bd81030d4252b425884b5095a1b4436e8eab2952469c2268f5b0fee43448c7c0b9061a463a8d3d4a9253a1b0422d83a500be176c75f8d3d0fee026c18681209d5752bc22694b11d5650ec8d390d09d571fb4a1d893b1d623aac185819f05ca158405d8ebf251d52c694e91c6a95f1b0422d83a50bb6017c0308ebf1a7a05fc00987ed0c7e01f429481ef25f60c2c198943aa95b4a743508fd108ae116402f84ff22ce504c75f54ab98061ecaa54d29d28f1529e55492fca94b27dc2d589fea94728241db89f0a91f35eca47949d0dba527494e8d0b294650643508561089a1fdc1868ee7231e3c02a51d49d1a161134350943b24120cc4a0c856105c552865048a81150e27c43a58da6a93f174ca0c83a4a93728041d88a16a91f35ec685949d0da21b74a4d929d2882203ca479418a9375274685844d0dba35ec35087ed2876526ca0c549d9fa2115c27f85d2a937469ca33549994120ec450f54978e9635caa4aca050762286aa49c1af13ad35ee6bd8c9b291b17f43604d7b92ce12c425687e70fca1b7408184350d4235ec42c948d28621d94a48c2ab0f6550c63188633253a50c2a46c8590fca1b7425a8d0b10a611343b287630f2e50646e085ff0ac2177495293c528fe05cc211906b069151fe0068140a78b482489c8e2b084135ee3f186a1291a18cc3188dc1253a51046bd947f278935ee94e9441086a1b0422d8d7b0bb643dc186938b05c63c0aa47c5df0805523694e94411a165064a3fc5df28fd51064dd89f1063a5102a3fd29d270e100aa0cc5d3284601ec6e04f458f520a4a6bdcc5b18964f3262dca41112629aa4b3c7e31fa2115c22c86e300be13e427f916715d641a42e98141001a1d94154884790821eca248c3af142d100ea1f881912ce37821fec83905f30be43a2874314f90be653f874b1509040e17c849109fe1a84081842f085a100c9b58c5b0cde111422583fd16320e3c7bd940100223d142a288471af62184205827306b6177489dc62b2485211e89d88470a553d1608182f908064dac62d866f09220ff458c838f280200442258445085a10bc3508c35193a3d141f4862b2832490ea10940487fb040c62d844b05f2100c9b5842f092213fc1fe9242a8030a241418272a61f28fc5ef8a36a4870eb430881370bba184c89d934128013d162ee835b06ae09cc3d5930e87fb316c365849109fe0be4081842f085a100c9b5844b07fa4d0436c866f075a184409b815f0bba3adc30993ff1e8907f61e981fc87fb0f641fe80110a36433e2ee81550c21316e17c810308064dac216842f092213fc2ef843518b6433c2fe84430a8a1b7ca3f8d88880710bc37d934515a60d6c2ee81850805433e248937d18b6040c216842f05f210d4350936b24865234a47860d2596433c1e180110c5614aa867cb19071e433aa47c7e52595523635094878fd24b2e9668cfd259551fe1ec80110c621dc4295524385f2040c9b584352486342aa3ccee70fed4f3651e930199fa2932921d24322770f64318801098b7040c21782f90922316c8d693dd0206316c2218491235a17f42ad85610bfe10b421782f909fe10d4350936b227651fc37182af26020f043f791ad07060f041e183ad0bfa371494e9479279a17741ad8273034e521aa45c9df0b56279aa43c6670fee503e4f48313139d4c062488c5b235a040c221947f086a0be4217842d0bfe15842ad85fd26d644ec9a083ad0d42503c3f69300a8ff124462d85fd0206110ca3bd29d0d4251d63f49404a81f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1994a468c7d1af6508c3f487e30c7d495e1999256a5bb0d2c49b512b8cca5234a4f861312ce10d489594bb101e4b72a5dc841104d44ae332948d293e184c4b384350fc620bc4138861072e1fac895938ca88727a44f68c7b13dd444e2f78a688bb3050412385290bb136966a284d7276a1bdc11e94c49a8b1bd414586fa996b0c4c193898498bb28046d389e88ccb32d44b386a10cca317436f84b11b4a3514a5d911300f601e4317877b29be3ac4a218567015a519aa6fc44d1522510c03194df0acd444e4b38cb50cca31746d28d4522263ad472f863ea227259c65a866518ba1b7c6d28d4510ba4a7488954f1a9de1d144f78953140d53be501895313d551be55087f6a22731743158b89096252ec22681030d42444c2b391ad0b9608f437d51138c562e24a379112a9d706cc116546f8fda51ba5c4c00d171151be02e823d0dee0a3ca738075015a51bc3fb4b8999be023c0078b89248153a611e94e900e9444e03180b702ba02c40ab91130fda53aa889c00f222553ae03a93b5050a10849b054bb8d82116c1d2805f00c252ea6a2ccb51b4a3514a7554ed8ede3bdaa75c6a112ce32d43328c5d0dbe12c424e84ad105a1f946d2863322be113494e856729be018c3fa8e91237a391412381b3001e53a60ed81a4a9530034a5454df816e519aa6ec76f29ab4ed403a54a999be023c00788b500321c2c8d8515f95324bf26d2c967196a199462e8da510ba1b7c685844d093a12d4258929d02061a84a6f85ff0ac246b4a5494dd22be3ab442e929d25fa3ec47488ce90fee4d2c18683130646048470c94d51a7a05d415685dd083a13741368d35045a0784a72c9e70b2e278a8afca09151629545408a6f151e202c8af54dd837e01fca6e54a9a86a162c3f684dd295234d411e86f7051e539c03a80d529c9539e0d981a4a95301e406f877b2951539669a819705421fdc9b0830d0845538e835812106860662a70c0790ef6530aa6fc5d309ba159ca1194b728af01e43bd4da592ce32d43328c5d0dbe342c22684ad093a12c435087e51b4a15848d687e72832515ca6e94de9c93165c72454dfa53a4bf47488ce90fee0c3454f81931c31537694e81bf05ca4f0c1a09360a9b7207440c88051a8d52865038c6713a950663b7823d0ded4b86a3f9057827601ca6d2ccb50bae174c3328c5d12ce1b7c25887e51a16113425a81030ace508ca5b8773013605cc0bd86f300e606cc3f3883f034a085c109812308463a4455e4c5d8daa31f46bd8fd108ae527437a916700be1dac0bf947e8ccb32d44b384350dc235ec62e8561235a1f8c37086a10cca1a3c37b826320ad317665a89670dce1b842588d7b0fd2113421a86a125c21f8c3328567016602ec3478eb11522018a332d29d18ba21bc5008da51a8e1992970ccb512ce1b9c37084b11af611342b3868f296d35ee63e86c108b60e9403086fb10f6091c8b24cb592ce4d7c94e84350d4232d46bd92e10bbe13fc75e84570daa3714a1587ed1b625282970d2e128321634a6854d9837e0b82a6bc9e904f627baa6aca192936287ca69c27b1439534635092fca97f2a7c95c546f861a3b748fe82a708454c0e31d89cca5c335ec21a86a108b237b636a8deca5bb4e548e1c2f9106d37b696692d126e2340453392e114d935ee21a86a11af613fc6f684569af7470c6bd84b125131f8c36f51c3886a1a8422c8ded8daa1f94a384cb5a53a259c21a86a10dce12c46f691c3283215848d6928910de31745008a05196a281a944c6a10dc24b743f4928926054b7696e81b926215066a0c928f2966159a9ebc5231b814a26a58893aa3871b8435086c108b60e9402f80610ba6176ca608ebf00261fac0e491c3234d44ae5c893d69bdb259ca374d7ba8324a3c2b386332715259e08186a112ce523464d8d7b29121b7402f84f308b252742ed94c1105e2df43098ebf013a3eec6f6948f0b1a1fd47fb8abf0fa228027fbc7d114f535ee6bd94bf0962259ca46911d186a20bc3c98ff7089a3eec808815d1eb30e84131918497c727d41d989da92cf4a746bd81030d42259c5f1912b09fe2d3c36091ad110e115ca4482b10da2533c904928929a21e4c2108c2d083a05e41988f58a9a3533c548807328124c8613086f6a51313fc90484570da21b048d682b1291235ec08192890f26108420e833f20654a2627f86c1235a1584548928909ba1bdc904823d04c2003404782e9114e0c345df52899dee1be44a193c2a2572f8c4b38d7b0d424a2443d84d7074a3f44a4484b122561e5c37994cf0ace02ec059920900c64c84039512b9af64a2443d8fd10962135ca4483a512ce1a842b394cf017602cc89554cfa53a21bc4d28a091a722702944cd7b2512522436e805f00c213cca5d949ca5134a746bd81030d42533c3ad91c10eb232b4944800f114e1fdc186831d06164272a67cd7b297e1b442588be312ce4a747fb844d0dee532e2b394c109ba4ed4a62823d04c20034047916b114e21bc99590d11dce2efa9dac2470ded3fde1d286f497c7259c6bd86a11fee13fc3608561235a115ca4484ad0da22f8c03c93b52996173c37994cf299a01cc04f893701ba03441a554cfa53a21bc5048f03121553360dc81a505ca0bfc0f954cba98e01cc09d85dd2993060c04f54c784821bea9dac85f27692f8e42f93b50eb647043ac800f11de) (ReplayFast.packedGroup 6 0x8f4a3f4fcf8e7e1d6c044916b1ae649026dcc665048e233c229810b157a1b5c33786a10fda30bc5548db926564eea6dcc6d70d42217c6dc8e95a50e1bda6dcc73f280a324c6d2c7cf151d324e6498d7314123f3c4ff42478cca2af436b93f3263e1bd437d875910f6091a55ec10b0cca19bc55e8db91b4a1b343678c7d297a114c74a86a118fa444434793b528ba4efea0493c30176050444f88ef11e623ec2eb8805277d3a5635086650cde042c55e8db91b4a1b3c63e81030d9a52f4229911110ba1a3c03c94c31d2944468e7945c9cef530c09886f327d936960858db9157a199433781030d4239dc37285d908a6233c6d2911110ba504c3f794e10bae15fc2b3815700c63b741568343083953869c58fbf1c55504e47582270841369688894131b4a18fa9ccc0b70acd36969cc857f001a159c6a280b11b4a018c379828504e5504e88885d72732003409a9412a73354449cc5111a2221fba73bce77119f13744674e7782061994337810b157a36e422886db1cee217422794e127d2544c31f85872a3200346a285d1013e547403194fb0152055c1a488eaaa3b08f4a8dc2a304e55466a8895179172229ca0188faaa27199408595130fdd538603d807929c21dec74ace95084205e42eb53bf876e4efaa8ac31d17a539de33284510d424b6ca8a84dd1ced54560858665089e1a846dc84510db64fa496d9111157a19bc7e382e105ce0d2c05a80ab00c6541c11e9348aa27113c888849d096219bc2eb858b013a00d4a88c247269136e63f58db8a82b00d401b800a9b7336e455e86650cde1a843728eb5282905ae26e816aaa1f27fc30d89faaa1b2aa49dd54f593b20c8c5104f839f062872a09c063047a0a841395397811245ac67092409d6b0ccc1704db9a72e199255ec6650d423ad455e8db90d9a1b3c63e9413297b4fcc43d94bca827114c9fbd20928b94a8e13483a89b732af408586650cde1a846dc85d908a64a8ca09858d15523aa42b391110c5602b49fb5413a4124eea951d20926e6174c2eb84dd29c2504c74545d9a7e6115498f86f50df6351402f80130bb201ec3bd4db9957a3ad433286a108a21b6c22793e924123d6a55ec6650cde1a8487b83a3157a1b3422a87e90d1e2aa437b826300c602ec6dc82e4957b43dc75a810b0cca19bc95186e508aa0e8c87b87ef222253d40598da31d522af2a84ca21232227caa7ace8b20464fda9ccc0752a0d4a8e87b810b1d6a199433786a10962127422893e925b6444492d862b07464fdc2c3800d1a8a174404f80ab26c1496e2eb93990b15444603d94e10c5e175a75ac7eb2222042c332866f02064974372833729ea4a8ca8487ed24b6137437a8eb50ba5496e92d93f6aa1301ec03c94e10ef6175c37b818304c6251c185525d8d42114436d844f27d24824a30886f134a27fc92e89c0a4b70cdc00681e112960a9c069925aa9eb482403f84f329814fde9a4824704c653d29a4c6f7195a4d243bd51118fd60e8c87b810b0cca19bc9cb84550dca01fca60815d016613741d3826329d244429cbc6a108a24fda085c66502164c94413882f19361f9c3f288410ba613cc80887e3272e1a8422886db2a11542e2eb85db0c623702a84ca99258d53e655087fca297452c51b859d13194ef609880628217040c08586330cca4fec9de87e300f219bc83485d709e605cc09d94c300e61bcc3f387e5107e0694991821704261b6c2119396a9bb2aa488d53bd8c6601ec9de53fb8c6601ec83485d709e637043ab94c29d33003409a8d43a832018a461c37513e909464ef89ef13d627b45ef89e284531d5c429410b8cca540422884530cde040c350825115da53e43f187e70fca350c37288c3045200343b794191b4a0a9c37b80630ace3a6409a810a84531a8408186650cde5404228825129f21f9c3f28d430fc61b944618aa915da03ac11485d710964ed488d88f284534e2c0a0856702a6053c11485be91872bb443194dd001a1dbca0c8da50dee214c4a3856711861744085c5bf02164fec04f54dda9ba541e66f808923224272a7cd50104a22bb461786650cde1d5c9da86f729f2175c42087b3250e0ac4155824ca9f31d5c37b93b529ee53e476d42518cca5404228866f0d424a3c9c585670b1a09443f187e50dca16fc6d193ba9a53054c69442298686046c114841a84a31994a8084510db2011c947938b0ace163433781030d42094431686310b7e30bc3f3884110964a943d9950902a6541c89c93baaa133b6c152947eaa0f054c0a782e72a0b0d1408d425188a21b6402386cb251e4e2c2b3858d0cde1a842e98dc1296e1f9c3f2807d10b24a940f985bf04a206646dc811aaa07277c62b89eaaa034fa4a7fc6a129fb1f94710503d82ba40f2a7dc0af278553e6a0c947ea9ef017409a94f580ea0932a79c9e11a7e283aa6fca4b0bde28da6a1cd430ba552f69f9931f1a8a003a9fcc63127f109466e0807d00ba04d412881a5279552ee20e8421068638aaa5bcdc127ae18c44295347a68e27026bdca1d075e27ba4b3d4bb13c11996332948d12ce35ec03d887b1b82135c4178b6f104e2184332948d1af621ec1d28fd109623eec413807b1b82135c319883f296d44ae3ef82d29af744ac332948d12ce35ec36f94bd089a209ca11932d10822182a62c099006952f6a4694bca9770ebc5074d7ba256)) (q (ReplayFast.packedGroup 6 0x54d637a8d450ef554ce9f4866f0db6113c85b8eb706ba0d7c09b877328aa08fc453801920c623eaa98c4f3074a42dc337835d06be3adc09f8773048608fc9e54f659eca27fa072d11101c93ace03e8eb2aa5f53042b3552980ea01dc0398b888d1b1d1434655158e8a2fd2950ca8f2542282aa88d4c1251e3704a6fc07b271552e650d89ed14fa247c4db4d319a8a233c6984f1f94162a0c78f89bca8bf247c4f854499372287448f89eea72726cc50b891f13d13cf679e8a25272628da8e0c47f147d444ea6f8a54a1bf26ac507891f13c13d967b289b08ccb2a2c2f78a6c88ff444c540410b8d421994337810b169e11fc2fe8c3d093a1b3436d86d721be17f4a848603163217f427f8007073a218499591c127860b84186833f017e02642c5862b0c5e172c0068d450ffa184c55e9298a3834cac54c87f50fa628fc52189ab2a2a278286fc665021611fc2fe8c3d0db61a843f28a99264a17f46a8d5011842091a23fcd510cca11fc08586cd0d96177c35087e915521fd46d287cf14aa2a2c53790df146535463f1847e992f00646a888de88ff470408584ff0cca19bc350847f0dae1b6461e8561192e4dcc3e793c319f726ec5378a3319f6287a64bd4b9192e4f0c4379510992f5034a964c479016325a616c367188d11fe8e0810b169e13fc2ef86650cde040c3509449187a1b942ff8561235a2174a2f9529055a4f3c9b9847f06ce30b45378e5b146530b6756881888ff504c20e8343032e3b7403d8c2d08fe162aa94d52926e61f3c03f8a811516287c5378a3313e216ac18c8bd2aa5354a4a96c7f72a571fb4550552980fe368c9b0545f95521fd49b98da500fe4652a24c4ff0cde1a8422886db28bd313e75688192892282c4e08c4f13e954863fb832b048d54065078cfd14214706332950108a21f9455486a12a421b643fa87e72381549e40c9449138234844fa55218cca540422887e5086a1a8455494050f9e355e5408a55151629bc6ab8a329187512446189c09bc3206440a8de10e06281c5c28a1c8bb32694503906313b5091e4d68cfd1355042e33286a10216091c413882f0bb21b2c3678861265a0e5c2299509a8424fae43795089ac3291c9f58b288bb3042c2ec8665048e209c41786a11ac2114c8088b6f10c21b64781931f0fee4cf63ea89c11386448c6b9531f94164cf44ec4d61901e4c7c35093f308aa017ca9086d9186a4ea46b087d32a4b27e450783b128713586a0285d30c261fb46b05521901e21841cb840f082a5484a91c2f91752174aa90ca4713b2501c7f185db2982174c4cf8d3d0afe047a2ecc5d90cca1b2c0858247104e218499684f32a331a3c37a54cba5d21ff22ecc6650216091c417931f29961b642ec845329dd53de3a28d72a9df209c4178b6f10c1532e413882f263e19bc35086e5186a1e4c75786f709e64fcc13190111db605747dd858d258d4c7e35084510db6113c8088b6f090350847e3424782161994350824709021b5c36586d929ee53bca658f350f9e4c7c7ad9279228953bea7b866509021b6436586d7048e042ca8c93e927e64e1c6b086130ba53586a778d612a3f26dca0189ecaa334fa454189bd2a27500c4f9551193ee26944ff89c10b5634b2a7bc7ed29ed525e53489ff292e2852a84c9a51e722702a7bc10b0cca120436586d70d4252e655493c90fea1ef43e78a6f15022954519861b21d152564de89d928770c9460353f7a87616c42ce8a24a7db27dc1d88a0ca79328d452b859b29714efe3508db995524b525c8c83b17225252649c0551a6a0c2a5c8c74b27ed12066dc824702161994350848119264efc5c893c927da114c3378dbb0d4249e4754930ca99728d46d28e5b14e14fb635093ed297b4dcca3753eda4f247f49164b9199264b045c893f30ba54efe64986a1277e1b3c9f64dbba41236ea9dfcc93277d497618682e89723184c55ecb91157a28128cac7cf15162a04a519194a4b754245474c938cde1a8422886db27d2324c92e87f7061a0b847804c938d421b6c22893e91eb652f436d845127d252149c38c93093a12c433785d724b63d12a42ca8d137a418c4f94c938c2637f2240c7ed021636e412386650cde040c35094cb290a1b3c240845319262d1c9e4d3c90ace16349dd4481a7e6115427c805f27d2501c17c84810c1a4e1c41b86130baa14ac69e86a10bb651fc3fb81e1061a0c2aa78ca0700022752a70ca050002274aa42d4cb2909027604e8034a9971994a5ec6a108a24b6a8c9d3e923253e467c88a0aa97336943fa545d941227fc2f789f8a7ef280c1d88a189b73091c6dc53eda9ba4b0a649d40705f2324a888c18322214efe350931f955250148e0c7cf0ffa26ec18e89f0a22305ec2ea4f939f26291a73bd4f1106d36e603d8dc110f52af665b8a06848f042c332866f157a1b2c36c824708a6233c6dc8e77263e470437b93b52222175c9f693bf26e54fb6467863f23821bdc2bf94caa3831d6c8e0909d011e337c7898e05863a381298fce770cca233c0858abd185e3f3a73bcdb90cca091c467845302162af436586d90cde040c617931f1cee530c9f64e7790f61a843cb87931cee175c0bc93f7084139de0b98e770846482418693730fed4c7e36c86cb00f207cc43d885f1d2a1bcc98f93eda972175a98fc13b034a01ca7e7cfcf10be3a52888d4f71db6) (q (ReplayFast.packedGroup 6 0x1f9c95c94bf1b921fdaab3d50b027a5594318800f03b604dc8e294ad089a018c0d982a1238e08b2ab2d55f0fce08fc1ae838f070647149fdd4bf0fed478686e88bd0faa44ee96987f6a24b042c07286a10cde523c8f086d90dae4494417838f07223b6caaf93f310f644ecaa3944aa24b340c337948f23c21b6495e86d70216039408186a127f638942ed887b2aca08fc1ae82690706559c3f795470a3614a489255678c5630bc42f9548aacb04dc76d8e471d021fb46dc4e81a6e63a02ab1c9d92ab3291c7f1899ea7f74dccaac955ea57b042c9fd92bd0c622104a49cc2f2a914af62e9955f1b8208fc03e9322a3c3042ca478d0301ca040c95e92e30cde1a84a4986db2aba557c71285db10f604dc031845323c24d9cab0c62b1b7147868f081db0fde18ac02a555f8ba6175c279813700c555769b986a1047e540c1ae91e1070651baaadc9ed0766286aa49d3730cde1a843728451089e524c71285db026e018caacc23f06ba54661c18fc6a9271b9425a84b126e6004c35085d30bae370409b807d00c6540c0f983090fda0bfc998914b0fe94af6085948f0cde340c07281030d42542c3f387e5027a524c2e9863110824d9c007882703b61b9422892bca927542c09b87e70d4213cc031823f06ba0e3c1c194bca91f042c9fe8e2521ba040c07288bd25a61f5460252d3806a00dc1868313061623ea681cd030216040c969868f105e399437a839109e6018a9d7c10b2a62480a969cd0325a64ebc36a8fd12a314ebe072948ea5a7042c3f186cb25c61fac07293730d9e51aa681c10b01ca1a84a4993af0da21b4c7e88457251e437403081cf1a065564417835925a55566a49810b275e1b44a4e8fd110f61a8407286d321ba340c22b8061039e552caabc62b294d55564e98c1913d9340e21a88bd116a237c45386531a054ebea49810b01ca040c3509555251e04fc3f193af2aae1b543f492e3238a5012aabd28f026e1a84373844d00c608fc1ae838f04da4714a8181eb1eb54ebe21a93aeaaab524c08580e5086a1a8422d8459074a018436a90dd10f6174c0e793af2a96554e31594acaa974d9c0f4800ea927042c07286cf29264a3c229813700c6523ca98c38f105d540e11f81a4a927042c36580e50fc64b8c3f486a127e9523e9b987eb28d550361068292a62f33dc60c89e88ccf4f343339317292626ea9f7cae313ad4f6e5458743151d46668cc89eea78b28641d989eaa6a7199452152fbaa9600628e4d50313c53bae0318383239138de11f80628d83092c1b240e58216040c36080e509fe15848d68b89a16e38dc75b4b4f93d2285c1d993528427470c9b840e582162f14360810301ca1634258855f04263f4422b949d21ba018427c8b4f17124bec01a807511e6093ca47835d07023baa97dc87b178a55443f185bf0d1e18fc03e8de925f606d46d152fba5f61b9a6f4c38122712e2643d8c7d0fc6554431f4b4f8b1a1a843718b4f036a51f25a7d29d0d42503245cd29d15e1089e50b87051435084e33784531d6d03960858bc50d82040c350856721a202ec05980e50426089c75494d0844f4a7421a844d216e018c1ae835f047e090c11d813d11e601dc75c4213817619bc22986cb0d9e1fac3f190b9216e018c66c885d06ba0d7c12f93c481cb1b042b380b3017643440858bc5020637a494e88b902161b040818bc521a2159c05d80b31bd24fbc27985d322ce38ac22680450dc621ec27c8b89036a2d3c575862b0a5203941098bcf05c2089c9ed42138d424a74371838105b64f6c109830b26c14fbe94e90b700c60d7411f88b9916a23dc45d9141117137a65c486a10cde11442298edb217242dc186835d047e22fc6c088ba971310d45c4929d0dbe1134aa090b72392018a5c4c6a108a2114c85b806306ba090c11f88bf11e623dc45c801911be14c43a08de8969f06d4007824503b60aa41ae82db04591b0608581030d422e2427f8b4f0d8230f485b866f093a0d741af82e705c243cc09f85cd0ee602fc07f823f0b164fba5c4c10b020654c45c484b10b7655462bf85d2aa9f0b9c08b82e0aa972f7c46f55338bde29025c4d53317121a843f494aca09316846314c1f8d1e0a4a5c4d53302162f149648459020654c486e84350d422e2436e90492176552c2e9887b0c56003c122835d0702553462d8c4b1376307c50f4c5b943626dc1958c5aaa9b26cc60f8a16aa972f148af5549801e4d9c76c82810f65551e00781e726cd55163f2915e8ccf4f349648666971354cc0858bc52592040ca9890dd086a1a843709541217606d46e295432856174c43d862b1711550e3f294acaa8301d403b8073295154fe50d912f136d2e269b381db1711314653f8a3f14fa11fc628553d951e1f64523553382162f14a9993e90d421fa47105367a6ce003aa99c66f0216040ca9890dd178a1a84a9986d70db2115402f806109f24404a9f95411b72174c315953d0efa3b6403a553d90be4a1c97d87b32a7a01d2aa0d3e921ba42ec47f8c1f114d44061c08ff9220154fe9fd86d708aa13e4337810b21ba1a842e9884b0c6221049fc87b3250e003ca9ec281034954ee3ab92aaaa67042c5e293e90cde040ca9890dd0d4254cc37284551c16017c96792db0fda174c2ed8587203a0d643fb830d23fa048c10c81a5006554e685d80772a6954de17c9341106d) (ReplayFast.packedGroup 6 0x184c21a86a10426073c2178d030cce18342ed813710f6040c35084450896112437293e92ac2018c00882a1281a08ec14990b723ba0784a374667839e10bc681887b0bb6401c33386d10d9651da9fcca1717d627a289dc1af1975199e09b866722764fe41c0885ea7f31a8421a885f23ba11049fc54ab83c20a4a89dc44923ba217a333c1030cce0d7489d86a12956110422386e310be1064a8cd2fd1a0253a62d28a28a9571a84031823b04c20044315885f2956532622194aca95736ec3714667a27610d435086670dba4fe69fc93730c7e1fb43fb9491062627b44f88c4b13d152464e789d71896274aa06c23b281a09ca9fcd3730d424c6631594048ccf44ec6e28017086a1a8437181cb0882110c031920b047600443158666a2771a84337844508961124ab08063002208ec9055007839e10bc68185db026e21ec08186a1200e4c6436993f922760e043f591a715672acc9d7c319063a269a9acc011056a4d6289dc35d275e09fc89d53af802e4ebc12753f9a6321b4c36881cf085e176c43d8d03200e04dc08186a127f2555c00887612956018427c9491075552ae98c81cf085e21ec35085db026e340c80386d10da6040c9fc955700221d841ac806304d21a4c14953f9802e072c9fc806309f252ac3b087b3297f09fc1ae54ab802e093c1ae53f9a75e0a9489d8272a75f52fc0085319839e10bc2ed887b1a06401c09b810326324ebc2208063216e0d7411d825f26b200429d7d3410c26040c21a86a10dc64ebc00882a922760d7485b931d09f252aa98cc1cf085e176c43d8d03200e04dc08186a127f2110436e80632632005c0e594bf002208ec1528272a97f4d64a47c25f06b94fe60e7842f0bb621ec6819007268204dc30984350d421b8c9b893af002230bc15494aaa75f55849ac8447055e018a9acc51b0a521eca98cd1dd2571478650d8beb13d944ee11d828b26b2018a803d341026e184c00a86a10cde111422586d90892011c0319561002208ec1528273216e0e0c0608c2f0c7e40743d9857f0b0e047439f88372ac5372667e8a469a0721ec4678d450021231e153884689034c6453d4213a682084a22cc15d200d073e0e7810b01ca040c3508459275e340c24088c70206042c0e7845927f2039421a88cf1b924374a9a86f5117a21143ea88312a813726081810b1b921162463c1030216073c22c93f901ca1a84463948909e64782463c8c70206042c0e7845901ca1a8489d53f9a176174436051bf983223ea89dd12509e647649b991250ba20d941218063070a3f1a463c1cf0216039408186a115b6231ca4484f321ba20bc89d48c788b2073c08580e502061a8441791be890311640e78d0301ca042c08186a1119e120436c86db118e4ebe89284f323b24d2689285d10d820d94121824900c6057489d94c9283544ee9b9913b1179231e44693731eae18b4a0244818cde11640e7810b01ca040c35088c7111a12048df824b1c8206928dfcdc926e6437443d91bf257b3ce445e4481839e231c467866f08b2340c08581030d421b9422884811eaf54d46e4c5d106bd231e22c81cf0216040c6e48f57224a13cc46351258bb60d6437d4f57919e042c3ab86f7185e090c9558841070a3a526e4c66f08b2073c681810b02061a843728451089e233c2409535118f174436088cf06ca090c12480631eae057475894c90c7d12063198481118e4fe2240c633027e2c94a0d4459839e340c08580e5020610d42e985d724064ebc27984dd0486120422c948906ba090c09e8b3104da4d249b9813d161e52a2463cef31db2003a240c0e5039e4ebc9b9810b2406090c68181030cde116436c835d0ba613742eb813d2406090c37b8cad16620e0ca7494e711fe023c4638d7088b3042c0e792030486040c1ae81cf0216480c07293af26e61a84a8c41cf9b92523c892810b01ca040c35092bd1c4a176c43d81cf09021b7422c882f201a0d643c987a9108e003c31593fb95524d9ea0e87f49d0353d43fb484783b60a4a240c1cf02164af471285db026e340c89280e50d421b8c417838f070e018c2268480839f042c95e8e2510f63724a47912502061a840e786dd108e0d741229557001d211e6e481cf2912018489286dd108e4d04072810b257a38942ed813710f6184c681948f020610d4350835907560acc98e94a70c56003c0ed94be839f4494072810b257a38942ed813710f6340ca478dc5020610d435086e3039e0d747208923047e4d9c031862b089a199a0e7d2b91c4a176c09b8013086a0e0c0e78063089a03049fd87ed1d0152fe6018292a7f7371433352bd9b92042ca47912501ca040c350949d2abe1b7411f835d071e0e0c95cd1c51f8d3df65a786a9189655526e4c10b020603946819125291e211c6e48e250bb604dc36f86a110f64b8c21a91c526824b449c2836706ba08fc1228063001e1134aa94dc98dc21a84aaf823f06ba0e3c1c191c529ce07749fd4847a91e449408581032a1604f46e488470dba3f44575800f0eca09140ed82a90525211e6e4810b291e449468180e502061a8437184ad1efa326ca858137086a50c43b2824506ba41841d582a5108d41863b2885929213df608581032abe08fc7be92bc9b93042ca858137027a523c8928d0301ca040c35086e10dbe12d43f295650c62003c122835d2ace0e3c8308063089a)))) (q (q (ReplayFast.packedGroup 6 0x529a960d25d039e46b427f81030d42042c8ee835f06ba04fc11f8e4528f9072e8ee824315b6072c63d525d839e17f435084510896441655480e52775366e8d686fb1b13173c8024c7b856247741394c4f948627543f094f0985f26e453f89ef03a64bb2333d1dd06c10bfe6278c2f0c5a040c0e785cd05fe2c649ab93171636199c3018d890c2613fc21a86a11b364b346808a6714da31ec5354d9b901e005422287e90cde1a843728d9b284244126cdcd9b23af21840034d9b85422dbc1398287252e0cf46cd80bf021a106a882d1050fea224c2d0919b145144168e18a8c985f36243338c4f086a1a849658667039e362462793570c26177c3508445185e1f8c8828cfd14a6292c6888a24a20b290c520930f144530be17f8d891532199c3508c2f10c2001ca314c2f989e073c17f8eb3020613fc9ab80171b1230bc12a866f16321a845b78c3304e60ab420b943c985f17348584667989e30bc08181cf0b9a0bfc58c93570cce4c5c58d8d8909fe1a84882845d0da230d4407861317224ea2882cc2f0d960bfc61a9357189e040c0e785cd1632199c98b8b1b101e184c5c88c2f1b12354635093a896370e3c58d466785fe36243334c2f839e0bfc58c93570c6218cc42a8c2f00221d94882466795321a8454a8a990d421b6461a8d5085ff362462781cf0b9a184c27f81030d4218440b082ff25b618b4960835f277e54dc96042ff839e13fc6c4861102c2057c02e9357002e173408186a10cce18b417f845d0dba07241af94cf24ba469a17fc667189e18b49ab9317039e13fc6c4861102c2056c02e80170b9a184c08186a10d960d7c12982ff23ae4ea2896ca2d0b4a28fa333cd890ccd3d4608e834a8ccf2a643334d89989e4d5c0e785df086a1a8422584430bfa3d446c494a69ea344b40e785fd235a15849ab84430896313c30984ff0bbe10d49ac87e51ea21fb43509371253a469c18687f527ca1b4ca09cee3063a522a9f2d3870dc606fc174920917213d4621a86a10fda4a748d387e9281e1fd4a368f510626312c4f65359839e17f49ab8443089623aa896c1cf235a173408190049b131f946c44c4fa6ae005c0e785cb0c2613fc2ef81030d422b4c580816b1a8a1cfc98b80110c6605e4627935922ca0174131825f0c224e84a9a912d08ba1b5454993df000e4f3643091c7083544b621a86a116ba1b3c43093df08360c3419f912d1b6e1fda9d0ceaf10514d6654c86330c26090c58c8b1f1da64dfa627d357039e172c6a2816b002218cc5698c4f0d1e54d2627d357039e172c6a2816b002218cc2fe8b01235a098412f82630486112c94e856102f2177c08186a11d5e108462791c705d1313e94e8c4f13ae0bcc50f4c4fa53a313a9abc1cf0b9a13fc08190b102154c7611f8364a62f18ac3178010a5a34f9450d519393ce17bc4f05007aa6629aa7a2c66f08923cee8ee900700c537b6155842084270eac1ae41cf839e10bc10985d29b73482437382e705c204c419f80be8dcf3a2c7a24213839e10bc00a82130dce176c43d93a09ac334044d84c5b863a278260fd2fd2a32224e51185ab14751b9e0e786a10dce18b460f87e31126532436f4c1f8dce18c461781cf085e21ec008862d1a0610d43509061183e23ac22186d10dba4f349bf8c4b18b523ae55494d0892312445004893888a112c6dc46e7839e10bc2ed82131a06530443d8613020610d4350889311d61b9c6b08443259a37b494e938726ae1fd42d08f3b13fd358694e86a128ea1b7a373c0151d7e053c02e8e8b0c26005c21a86a11ac21b8437381c908861fa49ca9193157a0cc41744d6190ba504a475c103039e084c217887b1a06176c00a8e8b1d7e053c44988eb00ba3584369885f25a24d626b0d3870c2610d43508b91263923ae47586a12961224e00b8015085e176c75f805d04a6053c43d8e8b0c261a84222844b11264c5c3f48d61277f1fac55e5317a70e184c350860d0dca55840089289172237aa944c2a70836085c14948938896111400b8015085e176c75f805d04a6053c43d8e8b0c261a8436586d92ac2004417f91d7148e29c451089bd0656224a8ebd38717232e4441b42ff8db21b2c155842108361e4c14982ff03e1084e0e7842f0bb604dc109928910f6040c8eb863100221f8c8e886df0dc21104031838f054220c4422940ca5a301f43f4863ea3af073c21785db026e084c9448bc510f61a848eb844725a20e1c98b863f0fda4c66a10946ea62f18ac54c9366a5a320bc10951d7839e10bc2ed813723ae084a944c44923af475c4174213839e1a84109862d183e4b44a56844325114b460e7842f0bb604dc68182130c5a21ec318801102061f8c60f86a1295a307c3b284350d42110c2238aa90dc6018c150823b281a0a4c85b81e1262e524260fc44508964efa333d3e91815084e0e7842f1a06176c09b887b0c264d04333821328ee307c3f5919915ed307e350813728ee4b44aa9801102064c641ac91dd08821b9c0f182a7183d4c66350813728ee4b44aa980110206550403184410dce0a9ca8d52d1826e51dc21a92d1253a4d7c9a08e39026e111c031947708864a7408186a126320044aa0c23b06b9546e42e94baa8ef4d0430980150d4219bc22586cf0fd651dc8809199258151de9f48f5aa33320ec8f08cb72331401e11d951a8427199c0e7842f1a06) (ReplayFast.packedGroup 6 0x248c0e781c6a7bf4e743fa53cd867e484a9d0c18127414efe8d68f44a743057c04f539d801e004400692330b3622fa9b8c75b208d39369a28e4ca6b313743ac86f49bdb0f0c6f653578fea1ff43e7933993764aee197899ca4874dcc75e5169a2d21b5c081924328e64aec966c5630ad602e42df52cb802604fc59880b31b1217ec0e28eb6a57746b495cc1c50cf1490e36b91690206490c0958ea90d421fb436c930ca4874dcc3f686d928d5226e80291ac853f21f444d829ea4170a1c18551698d424fa436b8ebca19f136403b4f7d89b200427a2d3e91d7b224c3fa4d5d80c23572449c8930b4253a26e7c61b11ed36e66f992869b13177427a90b719a70d7c1b18289049d325e7f3806295a71fd4a908cd28cdf2a044dd8a1f0b830cac5df425584da0eaa0ecc5dd027e08fc11d803908ee042a0e7c26d06c1040e07287e30205042e008813d0bb9040e07281cf03b217f427f85c108ba1b543688a9304aa042c30182ff085e177400a81410fd205cc58c8103086a1a8496593df1602001c808825f279917060e781d90bfa039412a810b05fe10bc2ee80150fd213fc350866f0d961b3c9ef80071b72218212ac1cf03b217f458c80e509fe10d43508255074a11749ee86d1290d09560e781d916320e3c2fe860301ca0bfc27f86cb0d9a3dec2a293f308aa21842ee842d1e8a04f4008868f0a55076607282ff03b2095408587e90d424b34685425584aa03940e784ff03b21fa408191ad0ac22e2494e86a10fd6529c36a8f5a84ab17040ecc1cf020607648d6844b021636240e781d901ca112c08591ad0d9619bc17f85df0bba4f7409f86932a06325c47941d981ca1b3475e40e581ca0764350954304a9221e51f8cfd149d095607281d9074a073c27f845b05fe2b4c2ee8603002a11742588887086a1a846e79435028201ec12a95352595095607281d9074a073c27f845b05fe2b4c2ee80150c06373c0a08079110e117425894351632095458082632741095622e86dd15322a4c22d8017086a1a846e2825527be001c808920b034e45a26e7c0e503b20e940e784ff08b60bfc56985dd16324df44438103071e4f7409e8dcf0dc218342958011054250326e7c0e503b20e940e784ff08b60bfc56985dd027a2c641c7937d110e040c41487931ef92b4e07281d90b830bfc68544ad8c3628da0ecc4ad0fce039456987e5264a076435086d910aa1f9c003944a895b12b40858015039e2b4c301842f05fe17740a0807900f62c6422280170cde039427f86a11b9e17048678861000e490a867c0e5039e2b4c256810b088a17042dd84ff0cde005c2178b19002a180c17f85dd028201ec03c8dcf02e634f408186d9008e07bc3f7830b219e030499c50cfa02251522e0c1cf09fe19bc256810b085e1114569860305fe10b407294350b1a170462690ce9b9f30d45b786e52a6a0ab46e750cf8d42518a7f5cec71f21366e5028a0b140627d463989da98f7011ca824c4da022553a595cfeb00c52b4e256810b085e039417f81cf09fe433a256c1cf0206313458c8e650206073c6268b19200a173c6cd8ad3189a0394256849d039e2c641c782ff09fe040c595835d0a5608ec63d4ad3989a073c58c8d9b15a6039417f84ff02064fcc22a8545085a177409e838f16563df67be835ca20b28ec2988a229d7b0bfc0e784ff27e6433a6cdcad30cde039417f81cf09fe040c6268b190c060e3c7bd88611e76441424e84ad1d7a18346cd8c7b888a1a846a78c7b0db61114258866f0fda4b048699502a20b4fcc22a854527ba10b430685dd0a5604f40084c4d839e13fc0818c4d00c604dc8584d9b9b1214aa63dcc7b027a4c740394c7b801e4e72626c0e5039e13fc6ae4ad38cde039417f81cf09fe1b5c9f98455085a17740aa813d00c62b4c1c78f7b0f4e1e4c7be920a95a703940e784ff0dae4fcc17f90ce8d5326ac0e989e081cb073c2fe84ff020610d43508c4d1b361f9407286df0886042c63d9470896b1d5c56940e5989a073c6cd80e508861f9455485fd29a1039662681030fce073c2ad84ff1b361f942fe929d235a15842ff84350d42042c0728457291242c425a84ad0d52173c09e92a527ba44140cc811d28cd441683094271d71366e62681cf0bfa1a84228844b0fca441263dd1ad25724f72626c1cf0bfa46b42ad82ff09fe040c21a86a118f6313444386df0dc212b4221810b1b3618346e29005285604fc2e7813d0b1654a42958d35047e49760ed94e6989b31ec0e785fd235a156c17f85df020610d4350866f08a2112c08580e526e63af4aae9005027e006446f92c1155231346ab4ebd9b124f7263dc1cf0bfa46b42b085ff0ab60bfc27f81030d42497463d88871d7a10bc22185dd286a1b8c09e92bb26ae06fc75b5357a53a54b2987ca2f0b5629aa976ca1f15022a1c63989f0a5770abc8ee94bb06ba1e9c3c98f7d84764aea75ed25d05fe073c2ad84ff18f61fb42fe929d235a040c21a86a102160394a4490b1027e173c96093dd047e3af41ae91dd1ef931ee92e81cf0bfa46b42ad82ff09fe040c33786d90896042c3f692b90bba04fc09e92c1047e069463d81f310be01f4a4952c1807200d42c552b98b9e42c292ec1cf0bfa497435092cd2582073c2fe925d09fe1a8407294892571366e8d682431b354b060e785fd24ba1a8496092cd8886)) (q (ReplayFast.packedGroup 6 0x1ce402f850309ee4374a1a9416a6374dcc9a09485284e4e846c4c38315f11e069a08ff30b0e4c6c7f9878126e61a846c489d71c2627c26c4d373287a36223c0cff30b0e1e0439c84f72693140c2e94781a19e0e0c2c3826521ea09ac02e8ff30dca4dcc9a0866b0dfe1a843c093490bbe520c17c8c2b14662a2c63b8a6ea69315ac2b180bd0686044442e84248f033fcc37290cf26e61064a3b858704d6433c9b98ff30dfe3624372838326e64d0461582f90bae1e04a8d50cfa6823fcc2c390cf0db64d2498dc7ed280e4c6c9d0c739273b13dc2819522a6370994138931aa6931a84a5e4d899b12276298dd3410fda0d74a0383ad07f9490e3508fc69fe7161c33686a10e261b6436b87290e4e1cd43ce879f026e3fcc8ee93492492490c75b8ae919a614bc05d83c32ac2003a921d1dd026e4c6c0c283c3248646b42ed90230022138a9a4d1dd026e3fec2eb93e902b6471c212531b883a10840ca83489fe71a847f98eb701763d12921c6a12485433e3508ff29ff746b42eb4ff3a6e63f1a6dcc137075522f651185ef14511eae45e858702061a8433c8ffb037a1eac1ec83d7078e0f6c6dc941b166136e686795068f57040c33c8ffb037a071445e86d70b0e4c6c85b83811b721e9c28287ab1082175a3d5d0b7099e0e040de813f027a0d643d54db98b0e3fcc1b28db909e2176a7f9c13f027a0d6486787ab8fce1b6435081f12a0e1d9403a829309a61eac7f9531b99a60d7409f8137049e433c031807509a610cc3f284829ff7040c33c88bd0db2161c4918ffb038e4e7498d885904aa04dc4218364a637071c009892326920f641eb83c706ae479415a931b0ec6145c3d95349833e0d9409b813d04aa4e84007863126914e863b282ab05254e769d0939c9ff71b64491858704da06ec87a8ffb219e0d748f2c3d907b64792867d0cf15d547969b9909d011e500c78948bd8dae161c08186a10cf2479445e81c5235a4efe9f487e528094e96519846314a922f642c86d9124622f48d68e072743210c1ae48bd8db209b442188bca6931d8c42951e5820619e436b86a123ca07149df51e58db2161c4919349038e46b49ce81611c0e018c1e384fb06ca41842e6813d23ca214a9cec36306ba04dc1ec83c726ca018c15a87630a721eca9a4c6d912464dcc2c3826704da06ec6ae90f51ff622f41ec83db2a2e00443b184d90f66146479653318db21e4c95ec9230ded16462c88826a2d3361c523460d87aa0f4c00745878c1a040c33c858722d2070495e51698c1a040c33c85870d421b948b481bb257b2c6497151698cf23d5c49181c704da20bc7bd90f50bfa2184a109169257a229a8b4c923038e09b487a8adf11e20f141e180108b0f1b64081860d0cf23d5c4918c350dae011c3509169002606ec0cf8b19104e20bc3d387930f520e440318505099e4ab41ab85d7030a18fc3f6857f0b0e0d142b1933128424d82956c365052604f400751698db2183408186791eae30d436b86a1038e09b441785fd11264b1a7abcbc5038a2c62478c1c704da22f6491835c8c1b040c35091690c1a23c445e947d11de04fc9d0816b2a6a135c7ab9345030a49027abcf57211742dc1af48f1a176092ca3a84d709ba1bdc0dd80630ef604dc9a286c0917b18348b48103117a19e40e181c5037a23c4a3e908b0c2605aca9a84d70b96174485b8e4d0a5e0d7ca0d8cdf075a1ffca0f508ba8fa4e8484592032a7201dc0398075235a135c9568610917b18348b486a1117a05aca9a84df1eae0eb49a28185001e4e927abc16b2a6a137c2e584d726923d5a845d47d274254e447984d709ba092c84581a4917b4dcc8b486a10fea1fdc306810328fa4e84a9c84dd0cf222f40dd81b7240646b47c58f5a917b163445e807300ea4b04192939d0db6229a845c1bb0dee480c031877b268a422a9d0c13f28962cc42ee945b268a135c26e806327420032a3ec4df08661bd42939534a8eb42ec12581a509ba1bdc147877a8c1b45a43068a8f1b4a36244ec81030d4219e40e1948528e31fb4a36cfb10fe936265448a83151a1d0432a93e70d421a1c3c287f70fea12341928a350db626f2306d169268251b430681030cf245a417c93411ce63622a0ad1ad0ad536260de81c5289636249f487cf235a15ac47985d70ba6134c3b94d8983861b940de944b15be07146c485d70ba604dc09e806309a6229c03a8019049e418c1ae88fb05b2324a6c4d44b0dca1a846c485cf235a1fd42c68a99258246fe23684328c1b45a417c9341287a39cc3065181a35a224a711c5d70ba604dc26980629857177c40a460d9c461b6c9b9934122d2183408186a128ea50340db821f041a46041b2835d052604fc09b813d06ce095403191bf28e230aa8dfc8bd282a46fa8c0d44b2302175c2ee84f5216146061278075026e490c03191ad230151de545919b146551c62699470a8eb388c0819473838219e2a38d0390ba530ae5408a87151628cc66f88f317be13646158a54a8db184c8e1544b827e2cc4802835f0bba46b40b084f50c2150f630995369c4745a4711942785f24d047394e23a81a040c8b486e5284e071c009892306ba0d940a98e23286b46b483ac56b20ea158aa15c9bb1e72275a711d3730d42388ca35542792460be49a0826d1ce60d7256fcadf00ed50360818678a7cb0e0c7209502839f) (q (ReplayFast.packedGroup 6 0x1fd4a108dc990c24a3248fc861251a224a123c30103f607f40f98ab50d421b941238b7f0c06203c8e18613123e366ea10856b02a2175a48fc48d29e1091e123880f2386184c48f882f07360e646cd942121de50d26cdd4e129e221bc4ff8dab0fda27ea48fc5fd189e5084246c86f13823ef44d2430183f607f40f98ab5060212340e18d9f0e5e247c19e90b2954b21847bd448d860207ec0fe81f3156a1a842468b7f0cda1cc41cf92f51b361fdc3e98aa513f1366e18693c91dcd2a9617c8da71ce2278248fc2f9123d123617c848d105e0e5c48f448da5722c62180c1f303f60c0436d8ab50d42123455294210faa158c4ea89d1137e4cdc2c685b517a60c7c4c14aa5956a1a8487686db12d71a8475e491f92fe366a246c5fd0773224ca3143018d421b947808f5b28421f547b689d513a216345e941fd83f607cc2c38b7f0e5e19b409b83911ef607f485c896b171907f60f9858716fe0e44301813703f61c6c39886a106020d8c1af828907aa07f4811800e86030ee43dc830087730c0440389d31c2627b2180d127238507ee0f98ab50e4a161c0fd83010cf207140de8b1922ca223426b9010860307ec0f987250b0e30d436b86d9156a1a8440783010fa612341dc9271123e1d2c52085fd0fda4b3248fc6a10db230d448f87fd0fda2a944db8b478656286a552cb911ae6525c30d8a10923f269461089f487730ee485f448d947e17f441783bb971615aa1dcc97f0e9626dc4f6891f14350c060f987250b0e30d436b86d90d42502c85f830113d62b5c50c43019d8e257ca8f41fb83e61c942c38c350db22ad435081fb048f4cf47e341fb8e4a19e499888271ef609b458c41f3860207cc36d8a35048e2a346d28a8303f6295c2cd8ae483f71fb41dc41f387720c040f982471b4a1a840fd94950d42471c3f68a57156a1a841dd8679038a06f48b284d700c64bd46e441fb937a2a3c5468a830d422a243a08ddb266a07ec5f943b9848e0c046d28ab50d42496c1dc848d28221a8e19e86a2891b1b6c51a86a1151e2a345418a8927ce1d0468b911b091a1e121dcc301048e3694a42430183e62ad4350830107722a949f487cf273a1b6c0e1807f146602e44ce8d81065a287c5a385fb298213dc33c539d954a1f3c12393e906022ad435086e514de46548cdc5b9158546564ce85af26ad1a8e0e186a30cf12a9618083b9156a1a843fa87ed0bb118a606980348bb3163454c8ac31d210ee612381f3232a0c040f9934d048e2ad43508aa50db6466c1dc85d8877719b438e90b287731a843fb8ee7061a1fd41dc939d063a4e243a289b487732ad42c68ac30d42170c6d38839106e25fc482894913c20ee41dd86290a0e4e84336871d202e48249e4c0b505d14e8633c9535038a135c909539d93de1d144f553899372500c53f519b8b863cd42ec87f50fee16347738ac323354c6e9c4831d13721c0c4db519b85f2470c1fe8da707720eec482894913de4e244f0850b0c5334042c98628954b0c040f98247156a1a843728aa5038619e43fb830d0d452a968cd82f90fea369c4ef8aa50b6226128cdc9f71406281c5028bdf13f61fd48cd85b113f204ac4c3430183e6091c18086a126e61b6ca0281f3048e0c0435093730db61fb43fa87f71f9f22ec2d58d15939a0c4c4f348bb938a0c4c4ef4781938e0c4c4f04301a6e621bca788a03134a27041928acc848f2ad43c08d150e2619e40e281f3037a459426b806325ea4fa436b86d90d424c6c3f68247037a0714389916509ae137c3fb830d06560cbc45d871322ca135c03180af026a027c1838300917723fc90988ba86031c4c8b284d700c64d6426f939d015e04d429f809f0602037417183951f9d4e7603988ff00ea0cc4649531b8d424c6a6e9c3b7063a374a98dd16509ae018c97a931b135626ec4d485a522354c6e8b284d726360c34773831d0656484c4ee531ba2ca135c031931b25eb02eca0a5223864a0cbc4c14d158dae1b643508d1524461fb49e45223950626f46d295129a2b1b5c36c86a124462a045438a331e6a1d2c3f68d1514a9488e3c086d70db22ad435092230dae1a843e7940aa4e31fb45545223a236242c7738aa5063a3b8a552c9df154a16949384ff3934a0c744ed4ab58cd603923c0c6a103e61b6436b937328564dcc48587f50f020c947714781a6e641020f9c6a10b0e19b47f981f30e3a405c9118781026e37ac3f6922325ea488c9b98ab51d0137ae8ee9248956b4dcc55a81370dfe1ffc71c8deaa5eb17fc9fa5223826e42dc8798dea8f03161c0f990170e3e1c743c086db26e651aa8c0d1dd1bd51e0609b86a1297a47743c08deb8bb61bc41b14781a6e61a848c087f483e73fcc2c3866d0cd61a843c081f30fda37ac36d92230a064b6c2b580b91d224d5a911c739216e42e413282fb06b937ae3f693410dca501c9ce91fe83e71e047f985870cda19ac3508deb0db6488c0f9873900be13dc28190dd274244020f9c38104ca362487a83c5078607cca8192f515be0042911d34124461ce427b850327424fa4a4285d30c264662911c06124460e2418691cf26374fa43fb4deb8f023fcc2c3866b0d421b94705931b0e7213dc2818deb0ba6184ca0bd34123314e862b195510fdd4c6e0309223061a0d0491650cf8b9a15fc2b147818b0e19ac3c090cf1fe61b6c98d83c11b12) (ReplayFast.packedGroup 6 0x7e609f944b17060d9431782490019072e0f7830a813307cc37186a103f207ec04c89b303961c5438c8e6d253a221c79c41cb813207cc37181f903f61e5c0e585fd22d24e74a0e9346839707cc04c89b30d424a740e58f399e72273a1a6d1ad2405072e04c81f303f6040c37186a123363a7497e409983e61b8c0fc81fb0f2e1a843e881cb0bfa2df438a8103105e45a42b18fc30ad616e47b9834d199a175c8118013013218fc75991511ac307bc1858f5a839707cc37181f903f61e5c0e587191cda1f440f986e3110e21bc8d686a127723f1c09b9180910f46b497a80bb2665072e3e881f30dc61a840e589b5110e3ce44e848878fa2221a0e5c1fb02061f440f986e303961ffc4dd93ef23364aec5df41cb8d4207cc37181f903f6072c0818d610fa23d3c4d88fb910de269441d83ad20813ee63e8919b228226027a7c6a103e61b8c0fd87d11e9e1fd43fb8f5b064a3ee2820c7971f0f47748934f4f8d42040c3e8919b0fea4e843fb4d618fa235847c389b09cd7466c7e34d618fa23f1c3e8919b225e1fd450a85af131115c685b912683971a843e881f30dc607e40fd8797039615c23cbc71709ae14f422685fb0a09072e0fc81fb0c261f440e58719235a3fec3b98651192a15aa0e5c1f30dc607e40fd861302061e5c9a687ff137644bc50f8d610eb21d6c66f83c5027a39ac0e58ffa8f2f040c0f986e303f61f4435087971362186c4d687f50fee4ec47a74f87a2823f1c8cd89808f2f040c0f986e303f207ec3e886a1225e1fd43fb830d063a0c947c3879720824ec68cd93a18bb24cc63f68ee68f2f040c8ee8d610e7e1e4c3cb8839075a10726b0d1dd0c26358499892030562090c54893b0a6634774998533b810602141fc4dcf8bae348c48f856b29864cea6b0c613216e4cc46918b3124063f0c5488dcf1ac14cc68d6824326621be29ced1d90e2a20ba9a3c86f14014cf60068f12a663173c1b153018a7a141295bd1271cca4ada8b4d011105d07ee35081fb03e62a4c3509169180a0c74a5789e0a2d307cc54986a122d20c743fa8d0124b73da454c520792b216844b2516983e62a4c6024c979cda325a735d2091cd62ba2893c35f1cd70d7409b8e6aa1ef39946444489901612222b8c571136942fe51d89e11f47186c3f68a369f0f28544ee861b1f453c6e90483c121920d74735c24300c535861218a911602241a65dc031005e1a2a644cb19240517e626b850486f30de42fc41f983e61b8c3508d61191207e453a8587136e1a84a9f87f7061a0cbc4cc919b1e36405264ac6a1086a33e4072486b84c221aa644cd6103e64a7454987d1186a17f48fa92ff142e1e745e28d73140107e66b081f30dc607e44da8a73110f1a8489787f714320c7419789eb132e1fb485f88868ae31fdc18e89eb0fda4bc20fcc8071ac207cc350874b1cd607e441b8571186a269c3fb93af065a268c4c087f50b1a1fb4a9085fd21a115c697e87f7191232544af82ed0ae23e1c4d141f98e96201c3fb832b063a07e461a89dd106e1fb4508861b142907e661b92fd191232540fc8571197629543f68f349cd707cc3508e6b186a5532735c1f31366358437186a114f239ac485832b065e285c4ca90bfa272466c78dd2090a020392735ca3d1912481c9804d6183e650746b08c352485366e2b585b91ee535860f986a1253a50ac0f986a11ac2366a21ec8ab087935866b0947b26821d2c73587ed192a4bf441b8571135a2b8c4e44e6b936634e44e74d9b936e34e44e94d61936a27445718a72954b11b401c49738bb21fd22c3ca411a0229aa180d1ff21ee3ad2112c32b065a26020feca0f1a0228520fdcd61135507ce0fd81f3156a07f4112871b0b0e19e4106931f038206dc58c9165048f135c996422583e607f41128397211a07ec0f981fd044a3c6c4f98a831512195461a8a8d0e821a8459989bc844b07ec53886a113b21f54112931f0db6396c51a422583f627643ea81f303fa30d45468a8315121d0453886a10b0e1bfc5bf8137118a521436d87850a6228d20fec1fb150607cc55a8a2103fa2a34112871b0b0e19e41068222844b07ec0fe8a8d03e62ad418086db146a08941238b7f0e624bd48b4491f816615aa180c1fb03fa2a345418a890e82288435089bd0536089473581fd123d08960fd8a2103fa2a345418223962227620fec1fb03f908361808d9a83fb1b644de8a2106561a8436b8a35249629c20fdcab503e6083438d867903f651f40fe86a112e6070c0db81c1044a088c8b28b1909ae2234996806302ba05640a98aa50ad6508487790bf1016227c9a380d3023543be7d082f31f0542fe8938836954b135c031815d163215ac98c4973956a07cc106871b0cf207ec0fe86a112e62a941cb8d9b838a2c644464aa58e36248c37d84d7265a17f4a8449738e362a941368b1912e50c06136871b037a404426b9164841b0c040f9820d1b363c6e198839705c219b40e28b19105d366e180820d03e62ad43508d9b16fe1cbc33687310fda4bd4859830d066a452c3fe4d9b83f6083448fc1f3048f2a94808860112e5083618081fb03fa203c0f98247123e30cc36d8ab50d420ff48e183ad0c2608345bf881f24e2366c3fa4ec794d63c6c3c2420d956a3b1c417839b217e083433c50bf801634f42eb4ec7a8e62c6248fc2470db607ec0f986a1123e))))) (q (q (q (ReplayFast.packedGroup 6 0x5386049809910c207cc36f86e1068201042db94e122c60f94413882b0c5e37ec1c6901103322d04a608124a9c30d043008b1920225362a67c5410979458e8b190a2a57706fc0314f5f9cea267a049c0930d4207cc94e80990dbe3d7c95d92fd299350443f68fb0a82b249c1a652bb94e22a3453d8a8f15064a746808a47282a520c7d88c629ebf024c04c8a8d15062884111809314e207cc53d8a83253a50540498a7103e6026436f86e10d420d047af8fb125f93d7e3508d01148e04ac9f380b92575024e04c81f31ebe29dc5398a790e8a1ffc04992d7106d024e0f98f5f253a1a8404994af8fee1fb4a07409383e63d7c533809301321b7c35092fd1a023a74a418a3c9ebf02640f986a11ebe52bc97e94bd04f63a042cb8a6ea97b29a42cb8a4ea9634f9c05c919b25774aec8d654af94da294ca4ac59725f9522e53785af1339450653485af132d3d7e0f980990dbe4a74049914129161a84a4a89d70fee0c4c7af549584f627448bbc7f7062645daa45d48b13a9524e73a899aa9171a843fb83130fda27ba8a0c6a129164504a4a8a692926265aa4ac6a104f629bc4ce94938b5e4bf28a0ca7f14da45044cd548ba906522aa48c27b14d9520e09593e725034a0489c5255947a16a44ca491383b649523e3c31318e9024e04c81f3253a1b7c37086a129221f1c53b8a7314f2285c3a287ff106e4b5c2d992fd0fee2c4456b8e9d061a273c04989e88f8f1a843e38a7f1502286453492fd0fee244c56b85af0b2e0c3419189eb132e293c04989d08f8f520c5458a1f0f8e520c5378a1f0d424bf43fb8ad70b1a16bc2cb830d13e2524c4ce54838d4209ec50e8a6d290609ec35092fd0fee450456b858d0b2e0c344cd89ef29273a04049c0b90082024aa48c09903e65242a45d48b29255246a48949394fe29cc5408a3f209229a2a48d48b14ee299c67a8a3ca9171a84984938104f652266808a6ca90f2c444e75485943a520e17989d4a8fb2a2c50f94f714114e860ab815905c54c26521827b14893a06529827b14a902667408c3501314a2e42d8831084a06545d9409983e602643508a7125161b749a38a34a517026453893a12516282c74081f314f62a0c7fb86e310de4c249f39415a282267a9f3c5b921a14c260f980991fee21bc35091ad25fa29c42d78fb1133e04ac05c833f2577462c072528b813207cc350928b26121b7495d5343864e267a95dca35268e29c2945c0991d0207cc53d8a831fee4e846f4899f228229c2740c09903e63fdc3508e81013207cc7fb928b26864aec35090110e56040c87693a1813235429a1d28b26864e76415879d105d4d0e04c92bb94e21a842fe8f0aa52339b4a13528b83e6026453d8a830ca23fdc350934325fa1fdc36e94f5146a51f42d28a46a14f0a241af4dbf8bfa312488e8827176636fc0a9928a9fb7151c4f04f158e5a0e6441844678022119a3cace6d0eb63bda3c9c33d037e08b20fcc613186d02660f9879303f202643ca86131e2a29cc7dccc3714e93c5630986dd0d423c54407929116fa2e4278ac7d10dba1a8494885fd214e1e7408190ec8f2b1e4c0fc80990dba07cc35087951e2a4bfc7ed8a011f722df46b98a169f733ee45154fdb94561a84853879d14ce2f142d593669e2b07e435081f301321b743ca87d12576174c7e890ec8f2b17f494847939fb607e404c86dd03e61a843c98f1514561e545008fb916fa4c5e6708a168f2b1c540819317273a017c03085f90f2a4aaa98bcb190b964f723c9c1f9013207cc3c98a930d421b743c98ebc9fb707cc0fc86130f262a4c04c86dd0d423c545158fdb14793c5638a81030dba1a8478a47938e2a040c2fe85d70ba620bc69188270ad6135c3c9877329860e3c9c5530f93f60b044e4527193fe0b044e64f158fa21fd42c68893183f17f42b141f983f2307c04c86dd0d4207cc9d086a103e64d0441b874b261e4bf20fcc1f301321b7435093e703f2307ca4181f301321b7435092fd0b5652944a9927113cd25ae78a89c083f3520c0f986a1282a520c4b58c1f03e6026436e86a10ffe20dc41d873f075a4bf477985ab155207e447b84df0dfa249c12493170699520e4b581f3253a026436e86a128361b74516865128fb1a8464a947b95861fd2a3bc6a107713f3e37f863a9e9f1c647a74c1f83e64a7404c86dd0d42307c51587f50b56299a60fc96b183e07cc94e8fcea8eb140439d4fcf83e6371404c8c950d421fd436e8ac31f9d51ae2c68562a8c70e24a6c5333941a16945074c1fa66639b438c861303e6026436e86a1183e46b47fd85d328b70544a1ecfd10ad550ae40a863b28b925ae0f9929d01321b744b55427a6b2509c0074c39834e30e291bc017246d509e3ad93b4a82b4d1c537533383e64ccc94e80990dba1a84a0a941aa83f27fc63389cca8371fd47e7c7f724e23f3aa0ac1f302061b7435092fd158716345618ea8a81706cc1208272a80f137c49353f594062e1450c53ef913e01cc03b8033006e2e14116833d01114f9e515934714cd3ee67dc8a3ca773135c85d53b189ae057c03153a1945a29a49a3c5ab25f94cce0f9809925771b74350929191262a52870d44b21c20032901d04109ae1bea8c0c4df26b24dc40855147826e1772820d14700c53ee62d28a949e9f0e241578243037e09ca79cd011105507ee58c82b12521) (ReplayFast.packedGroup 6 0x2df42ef85ff235a325c0d686dd0a76091c2e594ed22d6337c6338d70848f23fc3f38853079e2f2c1234887910e0d32a32c6a128ca07cca0e941a83fb003400881fca8ef30644ed54658d4207cca0e86dd1f8d06b60d686310a7d45b602f80612a7506b63ab885322da4d640d652f9a5f22c6464d4d0389be340a9bdd37b0dba07cca3b537b83e6507404986a126df1f9c7ad52f581261d5c1e392f50dea54ec26b8385224d4be602e8757230a098c64e52f5a8ca024a443c2430ded091e006951683e7024c12381f31cda1c643f285ff017648ac44385671fa21b8c2ed81531b2a16fa915c05d25e907ce081809303e645de3508f5f8fca176497e41fd83fa23ca6cac0b526b92ee685982e7016a0d2a47fc3d10c66214a123c09303e61a84aa2422394aa444c9158a1083fb227c5c288fe83e721548b1409981aa00d2049c09903fa2a340f98a7b01261b7c3508a7104462ee46808a470bfa091c4ec8d951ebe45dc4cf4f5f8b7231842b185012a224dbc39b83c11b1136560fe824713b2024c35081f3013229c46808a470bfa1b7c08185630b724d0c6ca4bb983fa29c40f9809901261b7c350824713b22ee457786031a02291c7af8d51816e31825dcc223012602640818bb903fa3542123c22303fa07cc53d8a830ca2024c04c86e10d42546a111c1fd14e22a0c04c8a8d01261a845108861044645bc78541fd812607cc04c86df03fa2a4c2fe937b14e650748b7824710c20e5c4178dfb14ea17f461b895f0c264be496b537b8fa207f297cc3ad0ba63f0c43390c1293d45be2fe882b104e0e34808850109ee3396a60856a848f17f48518861072e20bc5778723110d07f60f986a103fa339435081f303fa29cc04c86e10dbe024c1238a7526f645bca5783972a324be4417516f83e602640fe8a7314ee285c8b79486a6f74b5c61b516f83e6026436f80930d422184a709508848f07f40f986a1048e339674e87f4848f07f40f980990dc21b7c0498a7314ee1d14020916f139e54041238aef032a1c8c3908ce5106e20f440583ad256e2802672c61325ae16dc6728c8918b9091e0f98099012607f48b7937b139e54045398a770e8a091c41b880b25c62802123c613048e174a9bdc6a10bfa4deaa80ca732a0229da8b7c09303e6026436f86e12a0a45baa80cb11142d19863288660a5ef2bbc30190bf964220aa5dcc5fd0ad64b8c99684d7298119865a5801f0cc107f60fe8bb90d424bdc85f54899ee6159a97bc6a1177207f497b8c8d0fee3a443f68cb4a5ef1a8497b54859cea263297bcf690fe945de1938acaa1f316bc2d48a3aa17f274487c8996a0f3343c2a0851d0de93da64e685af130533764e08327130d209630091d910510bce14381a303e907f60f980990dc21b7c04981fd17720bcc4e8882519ba29f440392f1238533763509176904b1a8457886a1104a52f43fa482586860104412872115de180c0ca8125024602dc0a89078904b29a43508103104a3f0c97b48258bfa4bda179c6a115e207cc04c86e10dbe024c5dc81fd104a3da466e8651291232341798a9899bb19443508cdd290a340485f8c951f85522604986a10bfa3882a42c6a10bfa340485fc745083229044fc8c371b4e42fa66ec6a1139a33743fb4f698d422bc40f980990dbe024c0fe8f6916de00a430084d70206141429b95349ed307cc04c86e10dbe024c0fe834300823da4a42872115de06546468125024602dc0a88a9920f32e0c2a085db0bae0e9483c54859ed220bc0494f6981261a842fe8e2117721a8464687f71ed21fb43c04f698b42273466ec3131ed120963508af10132024c32886a12912290c2fe82f3992a158a0fecbb90d420bcc04c88612a661a840f986df17723374a4280932a2620941388dfb0742018c5a0850121ba5404a1a81fcaa27026443086a1177252140499513104d5406a8095132a7316e42b1553397721a84179809901262ee443086a1290a20aca89c6a10bfa544aa80c6a12a01544ea8086a103fb2c440fe5501a21a271a7d3c601104d33765dc809303e6026436f86a11f4e54cca89953915de05640ae8c6105e607cc04c86df0dc201045dc86a1191a1fdca80858d19ba2a82a9cc09910c23e9c4138092aa6f09b4134822caa272ee404c9512aa673e9c04980992a5b218441542f394320bcc4e85501aa5a2c44a80552d938e33f44e4552995de20baa89c6a129093e9e5dc809303e6026436f86e10d4217f458c95132a520e3c13491c700823e9c11650ef94320c8c4e84fa7aa4243bc7d38a191ae6280aa94c099012621843018f76aa47148c3bd552194da547e6808a42aa27026404988611632180c1368f76a2df21848b14bb9812607cc04c86e12a260e5c5dc9519105e0cf417086ff1b8a1a848b7551b872e0cf4a8c882f2a360b8297ccdfb00820cf42db82e1037e018c27e850109ee12f42c185d29773024ca89839703e6026437086df0d4254644178aef0e46221c19e8bb92a3e194497c551f872e5464417951b8dfe45ba706c1371c1a4102a8cc33d072e536458c5505872e0104a829163072e180458c881f037e0ab43c9951d2656502c0fa5513812607cc04c86df0d425384430939b2a135424413882b202214048cd85d9152954262fe94acaa0f133c2698484aa0b20bc9ae80b515dd538635094e129ef1fdca74c7ed23f9)) (q (ReplayFast.packedGroup 6 0x3d6a569c8150dfe19e40e288eb9d86511ca50479d89ba249a10cc7cf280903960728a6f01261a843f288ea81cb024c3509543012607cc6df8e4901ca1ddc70880790bbe3c4a072c0931c9221340f987e70fca36fc10c929d0dbe1a843b78ad325fa1fdc3ce90691d220c3407285010326107c138873c9c93024c0f987e70fca36fc10c929d0dbe214c72490698d421fdc9b0830d29622a82724c3cf07a22b4a6dfc07b1e26177c2fd8e110eda36fa708d29d286536fe26e8c9081970b1c0654d47a13a2b5c0444d0b962e098c1d34c95942e46444f44c5f82ee06040914b23a87e205440c8d470e160dac50e4b0f867a4c2a10cc21901261a843f387e51a161e723d5c4d7164508660f982190e66040c04986a10fca1f9c3ced29d25fa1fdc2ec8ce90a9b0c4ca72421981261a843f28219289d12e61e783d119bd086604981f30dc21b7c94e879d10c61f9435087ab043252f497e440f855a106a10cc7e50d4215343b78ad3161e348c2eb9069090a04ec0988d0f09ae1bb4379807300c6040c0d982ad04e6103c25c8219117212f225cd5370972158a587c54d0ede2b4c8d685fb055a1504a68858d1d220d0c0208193024a106c2b0827104c612f4580848495a70044006800f28a115363f3854d15a6348c2eb887b02e604ec09884d700e6018ca61824129ce0ab4138821708352b4e2ef91ad0bf6249c26f8b0f0dfe09bc40a8dbb100a2b4c2884b0fa9b60d9c156807928161bdc03989432812507ca508e1115a728044fd89db1c9227022a6cf130bbe46b449384df090a153407286ff102a1f044028c95140115362fd8541235a0ab42ef94db06ce2b4c37f826504de36eca439289052640cc10c854c95a7249c26f93b50dee50644a1800d27de544a3d5c863079e0f442058407002200340478055001e22d401980190ca24e3c94a479da9fa07cc3ce873302061b7c37080930d421f9403d87e7192e1eac53f8a73150252f463147ab90c64d7c399929d235a0ab403d92fd0fee163454d8e91061a15a45a580410f5602b40d3822d082a2b7c0d182728f57163488f8e908f3b07cc049876d09ba1e749a48c908f3b1374049876d0de9164642a8dbe848f1d941e7885283e707cc36b80930d42091c2c8879d0c5a2aa496a80930c5a164436b86d9156a317c3d587290e6a46b4443cb950ad602dc2df45918e4a16423cec1f3048e221c04987e70dae1b6435093e9161e2b4c3ce87ab0e4e1cd43c68d4f026e214c8f29365216e400a569c6a1012607cc36c86d7048e221c9f48b0f0ec653fc3ce8853078e2b4a3cec79d0f552c3e3ab8713161e460437b935904961f949ef900f87b6512c039488781263a54443859190aa1642443c0931d2a221c3d54e958e521cd409b8ffa910f1d5c3898886848f07cc36b80930d42091c39288551b7e326c64e8b19073a0ee2123c093048e07cc36b862d15521b6455a86a1201e4b520d6c7570e2645b40d686f7276a3a547f390610499403e3168c5f277e403a62fc62d0eae1c4c37b8b2718bd537651f847f27e94efe31694dc98bf4b3462f424783e62ad404982470e4a326c64e8b1919f709b433c424783e61b5c55a80930d4233ec3f2824710a61e34a8693beaa7f05cc0a7947eaa7717bc51f550d8cf25434a99c1c5235a4b3267dccfb27d2024c3f281f30dae50163509404aa3713d42ee55139ae20dbc8b54cfb81261f940f986d70db22ad4a8c8aa90bfe1cd467d947b201f2a0454389bb1466295423186550fce403c4f8547b8d42446a67dc7572a25091e0f986d70d423d14049885903e61b5c36c86a119f607cc55a86d70d421f3ca3d87cf0126216412355198bae15ac0be938aaa274d1437b9509928619e2a0ac4dd28294be638a92f8aa0b39b49ac550182fa325aa7fc7e5012507ce0f994fd95261a84371d4fd012507cea7f86e3012607cc42c8dbf253a1f9435092fd0fee3a4418694b126dd53fe04981f310b236fc94e87e50d421b74a0254ed948a164c52a54e1801e004445a5495857e22c244dc5cd1135519600a84e2a84715ac49b82e5037246b2a0dd007150d002650b8a67149a27a400489948f3f287c53789f114aa00244ce41f381261e7c0f98dbf25eb2a4ca7f43e18fce0f825edc73f0eca023c007800d002248cc45f8bdb11690f8603d807d0ec60f844294ca1a8fe004465051779efa138a0f9c0930d4207ccaa24e6b8fca2a62475d49514a907ce04987e5253a07cc35088eb0dba4bf43fb8e6b22ee3f1a475c0930fca23aa8bbce91061a039428080b923161cea735d29d0d424bf47488aa90dba39aa3cfc79f012621543ce810322ed1e7e0498855253a091e3508fc70dba506a0f9c0930eae07cc123879d0f3e1c54736871728ca4bd41e38f86a5eb024c47f87e50dfe1a8497a86312846521c1e794e122bd521ea438cdea9c3024c3f2903d0ad6159c25885bf0dc60654a57c3430845521e8b5863b1ae1508e2ff815b02c22a642128421061a2e5c87d52f58fca1a848af85ff25e94dee1ec8ef300e94bd62eb81311e27508c64b4247a8ca4bd4049875728ca216447f942726f62df408181f3283a45b41238d0315da521c36e94af1e26337aa57d061096e158a789c00d22d635c478988b506de2d5aa43c09310b21d5c37181ad05661eca64bc5d7271615aa123c09310b245b43ab88ff284e) (q (ReplayFast.packedGroup 6 0x20cc9a54e9982763a628e5c01323954f7e0f893dea4cb17f4a5a5189830a49928bcc6d722f12c161ca91888d5f1abc58250d58faa435293bc34124ed507e3bf941ea1930e2c8644c3fa51a30fa330c7df0cc13ae63e78eb8a9530044a5441adaaea06b2706ce0d00c546664199198a1c304fc87054b98b72538a8aac7dd22a950ce19f94b89da300cca194e9984323a626f0ced11bc1100e7688402a397472c0a34fcd83863f326cdc5fd1b350a7e042829ea96b52d460f478b8d861e2a932c07924c92c763788b1ca9f71f4474243e190aa0f821bcc7db06f12e260308b88a52b017ca7d524f8ac2544286ac5b121a92de64048b789df7493c08f4def8d6e4a523ecc7d91df516662cc8dee9aa317fc6a8479580ba1e529bdc76f26f51e4e1568792a83f19f4a0f4bcb9796348aac2c7d31a95560e3528b64a33f140c8cf55818b2a36f28d8c7d12361411620690449fd70d3c7f54f1590b63c52123c859048d2a7e1648a9eaaff0cc4612457d8a4a15f28adc07d22b54d36419934c9f3b10bc7ce50ab84e242aa663c343198d029605285f112b50fee041808507f555f638d8674aaf72b9450e557995ca2752abbcc8d142d55d63899358aae728ec51b9571941e11a44e3556f8e3619cca7ed4fd0ce903ce1b480f2aadb1c6c106867497bf2a0c5448a8d17be28d2ab5c8211cfe4042aa8d55113f555a627b8736aacf071433a55658a3e130aab1c7b71c1e14faab0cfa70e4a2fea356d5610d6a1ab44dc556194621abc4d4555daaaa070c11b8233054e07d2aabc1c31d6955560de90b4aaa713fc3395551aa8a2812aa6cda713cd551630d8c36aa8702ac171550d8386368aa7fc1a701e553f69f994e59a8a53864a186faa9bb264c810c3af058e4082a48ca6f14ce29a4a488a70a6134c2451e54dba4e21f32a67d4dd150102fe04d8151017d52e61718111271605f420f54b18a0613ec3db54a19c8e046aa4fc485097d31661ca8c58a90f1ad44d9538fa71e281aa3dc015057a1772a39c60116324044137882883e307c4a2fcf7b1f4e404265fc701197d479e8f3882aa8af350453454518c762762a27c28d03e951265458745151d511e03d9456a87f140c39e5433807201dca674c5d98ba29eaa0fc2f90e822a229d5c00f275533aea5c8a049873099c13482e6969b0034a704321935a28444e48321058233aa21cc439169a30e42ac5405833e00da9d9ca0125b24eca7f0cfe113594fbe3f689e081c7005407153638a3e41a2990d12313b14c2e517874b14694bfe97f8a7aa5c329043a58a46a48728244dd945f143d460e2c98a42a2eb17f41f24fa78e5e3e9a834c5d322ea17724b9cd2320ae175a2a2c7ab19210ee639881bb0cf107c658c881f25710396072809303e2490c83442bd8a46138a0f8c0e5012607cc1dc8973264a2ad4a7f924307ca175c2e993210a8a4d8c421930b1042054c1ce90110cf20af48c184cf037a07c4129829325c14c2e4178b7f0cda4c2a9efc56b24562dfc9dfcb8b105d4e3ea248a7ea6c72aac944534996fe20bc33c826d07414c86049924301ca175c4b994ff15560f949928ab50d421f9ca7c81c30cf22dfc410930b82a20b9a97ac1c300fd490e0728973156a2c6439892b9012603944b994ff24861f9c2fe8a9925131a8493e524396321cc455a94729e2717f464b497383e61b7c37083b901ca024c350897315261f44a0e85fd27ce4a243f38e9d24f525ce1dc80930d42490c789949f0fca25ca96aca1b063227b2944c857067a47ba921c0e501261a8478983e510ae46028f2c05b142146063f3946ea2db01ec00a84d9028217722a2c7e701250ee607281f307721b8438d8ab50cf2083449186fb09ae447c2fe94210a89447e44685d704da364e0a980628a8b03940f983b90dc2024c992871b156a19e41069242877303943508d93156a1c6c36d85450cf2070c1dc4d938126364c0728f1320d320fc1f24d9b9b36158a789c0e50bfa53f2787c8571e1d397e26b86f49b27024c0728d9325e936fe0df8eb49b2717f42eb8f131a46174c09884d715de530a569c5270a4610cc03b46e380f601e43bb45f99406281c4fb89fb17be281210cc76d1cbd039635080e527d21b8a072c21903e617e4834877700f236fc372938701ca2ad404986a1192e1f945698a6f14aa165c6c9937323364d5a569c7cf15a541a60f98dbf0dca086407280930d4201ec29187e525b62ad435085dd27163d162b48e498b1a16e49ab4dbf83e617e407286db29fe2aa4a3d92c28bf303942fc86db01261a843f28dbf14aa29bc4dd85970fce379c4f84dbf8126039455a85f90fca1b6c35087cf0fce36fa708c261160117e60728ab503e61a843728f450a8b12dc8d68ffb0ad6174c26b8772896f0704794421981ca07cc04986a10fce08644f88a8b150212dc54385450db62c144dd454583e6086425b94ff258512de0728ab503e6151437284b704321a849c044b7925e12dc64b45458432024c0f980e5156a1a8436d85450a8653fc2419381125e175c2fc8c96905b4ed474c80748a8b01f426e879d0dfa1bd4126871d002e15149b1882c843303943e780930fce2ad435087e504321b6c6df4ad38bbe2b4c8d644b7925e153c2eb84b7094e17e2497c5ff235a405c9908f288433024c3f282188bf304c480b892f0bf2530a6dfc7f50bb2) (ReplayFast.packedGroup 6 0x4dcc73c517ba41250ca675caa927ca59cc356938f1aae1f3c9688ceb22f617e2b39c341233959c650c8d3f15014f969b996509cf309449f28ae51cf227429f2ca7f14622a2c951c6b12235420e4e8836f15012be620f92a30845241e6af86330c6218b43f1966d2cd22ad4712844b08a64a3c86e813700c622fc0dd800f048a4d949f2867506ba2be4ae948bf91be00644839083117d59a6b3687e30c5a4b349b987e7109e21042b585630b7e02b408b8111155218c43199651084659c40079668ace34b3415386ad1eb559a631986310c5a59040479669246559b66af966b90824a326afc62d0fc62a74b36966b0c5a1f8ca538d5f10823f7e413882b22de37ec7ef54a7953a529a6afc8571abd59be1608369064622c2b35c7e3153a18b4b35966d8bfa529ab35c7e3153a18b455488412cd64fee9668a9d27f559ae97e900da01a20aab34d2fb2b15599e09d8db4accb47f43fc56638d8628aab30c7f911761af4a07565f95161adc53c565d855a106c10482728d731ae4963565b8cd6040a981d30313fd59665458a6f1a2228ca2f9ca090be6287ab2bc479002159561ec889aabbb0e0c151841aabaf2dfc41795d72bb936660c98d98aca714fc3d8565195421fe2b27c6bd0d7e26a2b26cae31371592e23784baac9341a42718db500be34f2b23c1e30d3d591675b838904c20d8a807c015027e403c0748b312c87157404f500ba0165782b20c6310c660042013c741004d56bead78b251ae25056318876d282958fe0068011006558f60cc81572c77056c2b355af80f656baa44cffb235a5222b1cc0ad0ad158de5338995062e27a2b1ac99513d228048108a4caa17542c2b540bda07a02f2b19c4df1af158c63b586fca2db17742e9815522d958be3ae91b2ac5b13ec2a0562b80f23e9ab14ca1f076627c2b13ca53264e15ca7d3cfa706c95876b0e8a42ac4b090c38c86f6ac4728c43a18a2e9e4f3c9c53d4d4f827e353c59853ff8d361ec25e0c05f178132be9ff8caeac4313743b48b38aa3708fc1b14d4faa36353aaddd0a721c11de6148877895bb56ec51b447988f22b72b0fc07d00f63df42e9561d8e8629027c6cf8d14e1586e59885d327fa00e40198d0f097d56a630091d91632180c57782432b51586651e8a4d14f64b5c79f561788de111449556158bae04dc5bf8673105e113c8ec530ba61628b2956c51f097536e6956835d06ca09a46dc5613abfa267257cd0b715f21ce265fca8f14f22a2c50f89bb197e2a1aa43c4d30a091a9e3538a2b290e29cab08c2b504be09a41ae560f84de0732b06d0b10bad582e13295d306c51dd652b89f30eea2762b04c71326e1581e59882450476388c03a5605a4120e4c26b871d22c9580e12190170df51dd63ba899eac0357ec33995ff89ee018a7edcfdb13c53a067408a4eabfb265c4cd827b1329534ea698a18abf719dc1378672a9af27cca6b89eaabf356ac09e944b0d8201caad5c07900f656aa970c1c505cd406e4e889d913ae406c4e74b09a5c228fa476c8ed125a25c458455f791ca24944b48b0899e301046638235122e067c8d1835c86230c4467855f587ce324aaf9c2a92be3078411a50a7a14e0d8aaf7c7b70f5a0a1415a55ed8c062ecaaf5ca1517d6279aaf4c70513a5579e96488191ca2506c38292d8abcb0aa411a51e194d229cc5408f8114f9168e8f093c51075167e2cf8a230b46262a2cfc59f0b5a26328f0cc3723c1578e39a8672abc3130c26084f90a811ab63568a7f136a1b1c5164db58bba36d42eb55df996e29d218ac30f062a2682aeec82f0a0a476263ac30f18e9576e4f489ed0e0227baaadd5c9278a572461b955aabb30ecc6ce55d789a64762aeac60316322dfc73355d384e20eaa22ec50108b957461368e4ca5ef4bdc41255a9ab524f72730ce6110d5573e26e85daab9b177409b8610ab9756c4ad7923298a331445404b4f969e29eaae4c2f91079571e05580d1013d56ee51d95bb141d56c6592800f26ca56c2984d309147d57163d58062ab871c9c70146af8d5e26aaae0c05f00ba1ce2adfc05d038a2d12aded0b700c604dc66955bb97da2782adcd0dd11dd56de85b90b905c6071405a8062a0831c748204b35966a0fa27abc71b1eae56d633c81030ce956a62e783609f4f40141274685857e0c3c34295a89ef73dec7d391d8904b209441355b399be4dee1ed95b0964b4dec09f8b24ab6304f436095af80f218ccad5900eab5b0f641ed8088ab57137c085537b8ede09249bd84df0df950fe6ae943eab531ffc676514789ba451ca824cafa682291c5388a8f1d8a32ba740ce811499535ea6b89f0a6134c2452355a7900a202c54754d3a9a6285aad2c33d2339568e36d919cab43070caaa959cab3f343cab2559d846e08cc14081f4a3cf21545f08b1923ce326a604c5ef102a30242aa4ca9900a32a2acdc7bb0f820dac8c34f8f81863e3aaccc0ab016a229c5bf8e2eab2f265458589e89f3325ac4ec41ad8ede216415587131f3206b2acac13502c51a163428beeab271f04ac8ca8f289220daac7cbbb148537763da8ddd0f5d56364cf8b0b13e5562600680112b11562e0068011001e22faac4c00f1205561e3a08a4086430da4190551189fa1502a71c2ad0382331aa5cc44f00c52ed629e8bb490eb064c211474f8e9e21d2a54d29d295152d602094b8a697)))) (q (q (ReplayFast.packedGroup 6 0x17fc2ef8bdb048e2164158956304de502465e876319420f44632841c997b21643da8ddd11fe145c6bc4bdba586205437f956726bd22fe2fc87e304a21ab4072884b0bfa22fc5ed87cf1851313615781bf046d30a68d685df2b7e100a5edc7e3109646b42fe86ad04a203942fc88bf15522a045198c0f2b7e4a7255ac52d197922fe2ef8ab5258517e642585fd0d5a4e1c3f1825101ca2aa42fd91ad0bbe4dcc2fc877710b20ac445f8d252ac522fe3f38a81146627c44eb86b106261ff23bbd3872a4e4c1a2fcc84b0bfa4dcc3f186ad0bbe17e476192c28d5b2aa442585fd0bf646b412887e30eee0f1c1c188bf17b637a41ae82611b761ab49ab4bdb8fc6094442591ad0bf61ddc45f85fd0fce39e245fc3c703e6216415888530ec614fc6c487b68eef212c2fd91ad0bfe1ddc2ad8561117e42dc5c496451d6e0b8c1ed83d7254a06fc0cc80471ea12b4e09f8d4f28f6177428b87b104be09a487a48bf909617f49fd47779552212c2fe85fb235a09443f1877703e622fc1eb93e5216e2b4c74a95330cf52b4e554929d0ff259941869014917f1f8c0f987e727ca42dc5c4835d017208ec130825f047e011486c91ce8eef2aa442591ad0bfa17ec3f188630eee0f5c67590b718962ab45548d6d2bf51dde12887e310a6512c3f393e5216e0d7411d823f15a61dda425c7e50fc622fc0f9884b04a2175c2e98bdb189a21643f392a522f6493c6e094b71852159c20282b3081216fc023811aa2f709442eb92cd15f3540442c85910bae214c3b1953f192e15ac2b181311ee6045c57c4c4d97b61f8c45f81f3109609442eb85d322f6493c7e893d71b8213cc03d85170ace16fc62695bf2ce6018c15a81350f6219c43734c4d989a22fa9fdcaa9286517ce50f89f113ae28241d785f299d74dcc6754bdb8fc622fc0f982510bae174c09b813d27f645ec42c83c710a658045ed53fb9fa24ff4aaf8735274706ec33a517b917e4b34626caa918993bae35286b114552f6e3b18bda989b1644a1948bf8fca212c12885d70ba61f8c62695d7117e3bac92784f30fce159c2df8e79241244e273ccaa91cf13bae3f182510ba6175c4258c4d2bae22fc07294a7192e04c4b0048bf878e2cc409b813d1efa22fc00784cf1dd5313642582510ba63134431917b27f652dc9b593a2a7f73134a85517b8fc63134431884b04a2174c2eb8b31027a3df445f800f0a461f9c429835722f63f4455692fb0f9e4b0a97dcaa90ff145ee55492cd27c9313612885d70ba61f8c97d80e527f645ec9278fbb0b7e13cc55487e72bba04d49e59669037a3132b34caa12ca71ff45cb8ab6abbb2dfc031882f04da19d29fdcfd127f54bee12891751096175c2e987e3166204dc09e95dd10863df41ae91d9099e023c919958b001e4beaaeec35910ce20ba425c7e504a2174c03e8dc100f2325c12885d300fa3704966884b079e091c2eb87e31a9e04dcb0396530ad6158cb008f730dca045c08882a72bba388c45f9159108d594e55482511096575c12396518fc6312aaebc85722e9212e3f2884b0fc607cc2c882510ba601f46e080790bae4b3464b876500fa0f6409b960706ba574c1d58bc1054a594a425c7e5109609442e9807d1b82542e55492cd28674dcc6afc7e72ca1312e54e92fc909701f42a182510ba6370403c85d70fc6419c60f8c9702a2026c2c683d92c0e430442495d716fe01d433c8673036e1b92424ca9d26cd094612887e303e618c442585fb0a7e46b42ff862d155218cc42488590562357c3db9641011e00340078735191a22d2424c2510fc607cc318884b0bf614fc8d685ff0b2218b45548c4b0eca0a946ee87b1109242ac39a826504de4a7414992fd0ff246ec18681e12cc25994a18c0b905d1312e31986311895212e12887e303e616443168aa90c6618c442593659abe312e047958b2546337a425c2510fc607cc42585910c5a2aa43098c4b22f6493c947844b08a64d949c7c7bd0f9e39629b2c6330c6218b49b2808f2466389cac553658c6214fc9b287350ce204d403a938f02a60b9a9c7c7f9061a3c0c0ed82a9045d4d963b288410f5945ee2b58563298216fc05b9600989709442c8862d0fc64a74554917b086a120c6258a73181e28aa625cc4b191a29f2625cc8d145a1af4625517b95524b348bd9364a63b1a9498e536594e628ac50b89cf0d624c761918c06a2f7323497e86bd1459357e3b2885905563772425c2510fc607cc2c8884b1abe4a72425c2510fc607cc3168aa90c6618c4420884b1bba357c8bd82ab25a3023c6468b4c9abf212c42082510c623d243d687270e6a04dc6af950aa2f7094431887e303e621044258ddd0b2218b4554863322f610d496882a9011e562c3589430a2f71f9c8bd52d18d4e4bf28bdc62d259a33aa5edc76517b62d34352808e9abf18c409b815d0bb6429cb2084e299d72aa4b284907855e08dc13787b091d7003c122936506b9120e5408c8d14f109463168aa90fc6184c6af89070bbe46b42fd85fd090659643f3825119d645ec92788eb24124b828bdc7cf1bc3302cafd4ceb9a7e4b4255ac7cf1bc123ae3e788ea8907241c2e691ad0c62120c9b2931c89071f8c31686310906357c48385cb1e5a18cc45f96550019241e6af862d15521f8c483966d2cd210d49278ab508a64a3c2b385bf10821f9c675917b1cf3) (q (ReplayFast.packedGroup 6 0x8c3cf85fd0b722a748d6941d2cf21b8456f823f2cf60f1ca37567b90a60d741c188628dc3149c28e86e0acf32a743cf85fb00461f949b396710bba58346da83db1ef959c62e7813d0216003c7224f3b8fc61f9c3cf85ff0bf617f454e8dc526be1ccc43fd41d0fee503c5508663034e3cea3cfc0230bae04dc2e98d0f166207f483a8dc10fca147c3f387e3153a1e7c39981031dde4d9c2c6887f1d213bbea0e8f5a8f3f1f8c54e87e7283a575ca37402383fa008c228862d0f3e46b42fe8eef0bb2466cb384eef8f3e46b42fe80230c5a3bbc74881fd08a259c6b3895fa9ddf1e7c2fe937303fa008c31685b922c21a8436d87f50fee33a41928eeeaceb18cc3189641001e3b42a29ce912cc9420e233859724651e7e0fe802308a218b42a7856b155616e4841922b28a61e7ca6096012ce31a8436d93569c671ef43e78a55133a38cc4f8479f8046420ca29863303fa153c2dc84512456065c48f86310f3e0f1c1c08e0b11d60d74b38964119be4b0c99e80190f9e418ab38c27f108210823cfc023210618b4555945303fa153c2dc84510ad602843cf566b99be4b0c04787cf15a11e7e3f391fd172647f43cf545383fa11449ef5083804607f4228854f0b7218b4555945326e61f8cb359082acdf0c9c45850838fce59bc8418ae5151627541b78a06a107420c501566b804607f4228856b0a9e16e47b985db2cd618b4a2987e326e62aac85383670fce59beb3789d513de32d4a4a566f8fea2b943fc8ab7062627aab35c6330c6207f4b20800d105a138a22cc45906bd514eb358022a5cf274450c966f1405366e8b48d9b0e6d209685b88ea8a9b17f48b78827105622fc1388736804718cc318862d104a17f4011964128a5008e01188250bfa4a742e685fb0c5a59542a680b3013e1f9c76691a5061a0cfc1a087f90fee2a6c931859726a1153641285fd2caa008c94e91ad03fa1534221924f00ea06e43f182e5153a471a2a6c8250bfa008c94e862d0bb24602011c8250bfa1ccc31885fb0a8218b40fe854d086a156c08187e31b8a2a7462590cd1d222a6c02092e700464b922a6d6710b721f9c94e9675153633a4b3b8041098a1a842a687f6acef3c0456592e6aceb3c440208c0b0989366e8b49011234120966cd862d03fa20949f396719d2259426cdcd9b10493b262188ec889db13b42738646acdb11bc219566980823d6a370c4bb097a01043704825904a18b40fe91bd2b673a443f3941d26ce54cc65a87f8aa67275435b89ce904b2094319862d03fa5404927928f18c23afc7458e911bf61f8c4178c4aaa0350742b1949d8b1a4602a1ac6e12623010c25f482d80be113483a48258c6618c431688252c8200340078b4d00323914a7d4825905a18b40fe93e71d222094b2851818fc643b654e87f4905b20941ec87e3153a20b487691dd230204fc1af50eda53a07f422690eca30307f4318863323ba23ac03a8443153a209494e90ec9d8702b42b2c5b90ac920b63f18a9d104a4a748c04825905a2104412482d8e6637ec4168d9b908245ba692ca9d0ff920b61ec86330c6207f441688bf09c6476486e88eb00e922fe22684f71b36176a416c015088650d46cd8b1a896b19d43d8827f1285094680b941883fb349412887e3117e1d5c0f995011d864c440fe87132aea1434adf8e7d0cea1bdc25a8ffb105a250a988c07b298617fc8d685fb1cda2a4429f87b104be09a41338b011a1a01ca0fecec3117e540412887571a4a52742ff91ad1cda07f48b6ca9100fa13748b680770df202cc4a1931083fb22fc12892f9253a07f2761c7e51d85530e69185d30bae135c0988e6d29853b0e12888bf0eae1f8c0f995011d861c4caba8f490cea1bdc3d889430552248a761caa904a222fc97c93731d8654ca0fed5010fc607cc1288d2525f21d5ca4e85df0bfe46b42fd8e6d152256cc29f81fd10b21eb2ad9d41904a15276691949d192d54ce5548251117e4be49b987e3145a32c4539550184a234943ab8f13ac4a0d3245fc7e5117d355e0e28f28917f3c4c3f18d25117e1f3cad980e504a22aa4a80929d2a662a044258d569e2722fc3e795b31e264dcaad9cd2504a20d345929415223e56caa99c4352a6619daa98ca812a4f2b9454555018bfa55b4691949d25993f267e485d6a94f59c44f54f138fc6349407282510bfa45d42eb8d230ba63c4c26b938f82622bbc41f94c2a6cb16ac5c9511f8bfa1c8ca9848bf8fca2aa445f94a69e2717f47898d23293a114c88f957c9a4b0944692950b0c5a2aa43f186330c624e3c0f99364a71f0944692950b0c5a2aa430987e3271e5402a85c8571e3154063168aa9117e18b4a53caa90fc628b46ac8a7ea8f71ef462b540995021f9c92153fb9dd61ac43598713200226a2961c7e7213945ee37c825f0f613b0e77587f4988b119c9198c45011134963f1862d15523494309938f0c5a1f8c5548d251d853d463e78ae49d8739e46078a33141a34fc3f389de9cf359c43f389ea9a4b09442fe8841251a209c4158aef02a605742ed8fd120cd33ae35887fc997b06fc1184bdb861a1fea45fc7f510971aac3588a308d5b4a74b3245f9838a1ca433d42518fca212c2fe85fb235a17fc12887e30d5a039445f85f9253a1f3c961885905621cd4ab145f98bf2212c2fd88bf241217f435693870fc609440728aa9235a) (ReplayFast.packedGroup 6 0x7f40dd8251089a110c01185fd22ea175c9c782510bfa175c0dd87e303fa11342288023179601746a894890b6621125e5c063223e0502128cbcb04a137be319863124ba003a128c1bb03fa11443f18251253a2a74316939a979706ec0fe84510fc6094494e8a9d0c6218b42dc8bcb1b9f402c020936e979707f40dd843508a21f8c128862d02061bfc94e8a9d0fea2a6c8d894bc909356c4722936684a318b40fe81bb0fc6094422888459d222122128c5fd03fa008c22187e30c6618c431685b91aa22bbc4138103108a402c9da80328377008c1288dcf235a17f43f18bcb037602cc2b4858d1e5237ba7afd0ab23413ca6592941521c106ee3f28bcb04a2373c3f185fd235a17640dd8def81ca57ec6254bb194f22ec454041bb8bfa17ec0118b25282a56c49bd8f5f0376023c0088b4d19be157432880191bde069c75b4bcb84a2373c79480230fc617f48d68bcb25960394afd87e51b9e1f8c54e81fd17964ac474885fd27754b2ea0a937b00194ac62dc9638979709446e787e3235a2f2c92c858d25620394afd8bcb24b216346e785fd0fc62a749dd52b1804609446e78f290bfa5054ad8937b211e2f64ad74bcb84a2373c79480230fc617f42fd81fd0b7215a47af80e522c235843f28bca9ac301ec26e8d7897972a7407293730a82433425d80fd0082044c2428017179635827afc02303fa5054ad8937b2b3d3ca601187e30bf646b40fe807d00f22c943b7854101ca1f9c4978f291ebe00543f2892701d212142e7964309753d7e011807d00f22c9479480e5047a1dbc0fe963324b201d42d993b5090a09bc1359435108e076c1e78347868e08ba794c0e503fa16e42b484bb015a58cc3f284849b9f094401181fd15da348c2e985d709ae343c7af93e72456247c2b18fc300c6163495892cb192e01cc3f181b90482039424287e71e524c8c0d28dbb097e074410a90b322d2373c39f8f3b26074a7ca5352cb804604f488f8571078e1f8cb3552b180f22c940a04f5f84a21b8e15d81fc84a3008c31686e31ebe09442e592cb25621764b2852cba35a17fc49790171e521dbca7052b184a24b2c128862d00463a4492e86330c624ac2965c5fb004607f42dc8569015a59d492ec76f164d09467af86e30c5a008c3f18251245617642b594c109ae018c6ab8c4a9d9301d411e925c98a7017c02e8c910e7a137ca6a42519ebe1b8c319863103fa158c2dc825119be45ac6b8908f2a260b04b3742518c5a1f8c7af856b29823b24687802309ae137c0fe88410fce213ca808c53016209440314c538ad6158c2dc9075199a01d40ab91ed00860d2425f841f0d423c046038c52a3db1b6c8f6518f972e274288bccb5222e260a7afc6e30c6618c43168023164a56c4b208cdf001a391400c87cf1b371f8c572808e8dc7008c2fe8c1f20ce163437194c109ae1f8c6cd922b15de45a26cdd50b10924d240ae888c8dc7210497b454da51a1532107ce2b0835008e0fe802308a2083c37187e3153a11346cd929d0fca3d7c97e87f7231e3a427afca9d27ce519a6cdd24f0bfa366a011c6e3041e008c7af922b0fc60394b0095fb235a174a7afd2cb1ebe1b8a965c1fd0dc6466c01185fd2bae3f0c2ec87e30fce4f7c8fe8d24a2ef1fe43e88f3bac6a285a371c20f22ee4e1c0fe86e308a24d7ca0e87e70fca3cec3f18a9d25fa4e149818ce90b2e0dbc4fd517783fa1b8c228941d041e493ca4e8fba8dc7008c0fe86e3057646b410788c101ca57ea788c1f5045d230636695fa8dc723042fe820f004607f43f18a9d01ca1b8c68785cf154622e425d4aa38a3e10c46da46e38fc623042fe80230bba1b8c04d8a9d117215a2371c20f004641a42ee87e3153a23042fe81fd1af21a5437187e502e61f9c4298aa310c622e4370925895474a747889677153523060fe802305751b861a188c0857754e47e4420f80461b8410792cb0fc60aec0ddc1fd08a246b42fd81c507121e7ca3781bb1d6e23ac008855d1da10aee011820f0dc207f4228922b05761f9c3f192cb0ba6175c2b5813d154601841c4946f037645da551c13d0ee6133c27b8aa31bc306f433c4aa39c4623ec47980750032586c3e786db20c64cf215dc5fd16fe2f12107c6e1285a008c0fe8de108861134551873326be083c8d685610fc6591475b8a9d027e069c0dc8d5b1169083e0fe844d216e4ff4aaf88e3047e06e41ae827321720f1c10782ba95471b840fe8de1089a42dc01185fd2bae2f149f3955f04de1f9c55187e50fc63a446924de18dc237847afc7e3153a3d7aa37c3d92a81083e10794e691c7581c4714de180461b843f18a9d03fa466c2fe95d71f861f9c8fe85d90ff921fe63180188dc31f9c0118de10dc207f4228887f0bfa4dcca379160ab3f0044768546f8d421b6c7ad500f83fa16cc2dc8013201d06ee03e81fd08a22b7cafd81bb047e1b6c9914de183fa163401186e108a221fc2fe93731bc246b243fc5d7166204dc83a479f87b604f480246e1a83a1f8c54e87e70dc21f949cd46e180461e7c2fe86e10ab61ccc08187e3153a37142b081fd26be17ec2ff887f28de01ec3f28eef008252d4952959f0bb951be0118d4f2cf13cee5458a7913ae38a44f846e18fce1b843f18a9d0f3e17f4a0e80231e764964a2583c726c13ceea0e8af08dc307f42dc8569015a1f8c79d87e703fa))) (q (ReplayFast.packedGroup 6 0x2cc8d68f5f1795094e31681fd00de02f49588e9100461b5c3188633001a1d942c8937304a617fc8d68735054a19ec3d781c110b23c12129c02303fa1b5c3b28015002608e42b580b129821cd4271867b00c214f490b81c6817b01bc31681fd017a247c059919b0b9a027c3f38ecc817b008c318863300de00343b281fd04a617fc8d682a5017a1f8c42c83cf03e61ebc855842125623b7205ec02300de18b42c881fd25623a4405e4253804618c4319806f001a1d9400a823904a61f8c42c82ab03e6395c2718ce484a718b40fe806f1d863a441294239802a008c2c881fd027e43741ec835f09c614f427b9061178101be3198631004616440fe85f9086a1144221806f00aa337c0078eb9169a00e43528973011d01be0fe85f9089a110c228806f0c6618c431680230b221d9403a8825249e21242ff91ad054a06e411c8f5f27860a4c08187b1203a3a8c257906b175f3a4435648498c6218cc0fe844d088601d4412924f1c4a11440118591251e4f9c3f38ebf1d1654bc373901305c612ac0da9061069517e603786330c6218b401181fd24561764424964100aa003c01c963f12e607cc25f853d00c617e45d74bcb838a19ea5d7c6310c664b424b9c75d0da21a7a424c06f2456008c0fe8849118f1cd494d484980de48ac31981fd2336065c31685d90046164442491ad054a02f442c83cf07261082424c06f245618cc0fe919b032e008c2b5884910b20aac1e7842305b61082424c06f03fa466c31685d904a7008c2c880bd8fce1ab2037c6330c62008c2c881fd00de10d422880bd19be3ae45a686a10d4a58bc04740bd83fa01bc2218451004616449b9862d0eca01d405e85ff235a158415282390526094c3f183cf118e10de8dd8f5a84a74dcc80e825328a50a4e1ee81e7052502f6011876500de38940fe844d08a2164405e87e310b20aac1e781f30f6a1ebc255873b1b1254ba05ec0230b224dcc31680bd1d221f9cb3242519d22094205ec06f251e07f422180751c4a16e405e952e84a716e4751811f20d601041a240bd83fa16e401187650c6618c4316859107b223ac09b82452ba60eac80e8db902060a940f381db0f620d1425790d680df18cc318862d004607f40379641001e35c472280392c7e094c5a686d70179094e007963f007235c457188a70dba02f626085b9255d01be318802303fa01bc36b91610cee570cafd858d0b7246b42b58f73199a176c2718017038e0aa41298859079e02f2129c631235a15ac7b985db09c6005c011859126e610dc12996650eca0f740cd443780463dcc2c89373175e5992037c0230eca01bc2ff91ad054a1f8c0f9843710b20f3c3d790ab083a108476e8119021e15a221bc02300de18b42c887e30fce10da422c33b008257ca21bc5df086d20b6a5a8345023d10de55080df14f24d6c53a89cf14f2200468f40df9bca037a128d3732cc9037e54094bd172501be01186310c5a16440fe856320ea20b42b585b900ba33340a885db09c6005c03782530fc6037c42c82ab079e40f206fc76526e6037c1ee819b037746ec7e3419b855252aa06fd2e70ac616349b386a51e7501be1ec835e8047008c0fe81bb08a2113403782510fc62a7421b80b30336447c422884912e604ecae3809f01be519a4b9c00d284a1db48b691ac909307f40dd8451089a01bc21b802304a2066c74c8845909e1cf20cdc0130bfa25cc0cd443783fa06ec22882510fc62a74037844d0886008c21b884518a61cfc5e5807310921f9c12081b90fca069499181d11b76409c7489303192a29e25e5c1bb00de094442281fd08a2008c221844d086e2f2c3f184352951314e0dd806f04a2211401181fd0886113421b8bcb0fc6114421a94a926f601cc42487e501ca017412081b9162e0b8417381a52646157c10a900a908b008c0fe8443089a10dc5e5845100f22c943b78075276a1cf4138826f0dce0b9c2b085d6886f07f42fe95d722d240449f38aef086e02ec3f385d185ce0b8c0da834a84a301bc0fe81bb089a008c31686310c660944059800d0ede1f9c42291bd1d9a027c2e8813500c63bdc427c27104de3432422d1ad0b963d7c77b419b816607f42fe950b22d240448de819b2b2a2bba128c6330c6201bc0fe81bb08a210d401187e304a252a401181fd0376110c226806f04a218cc31884510ede01d49da87e71bde1cf4135827104de314c420884f21664f9c76482e7032e108466c42519082458a037c7e50fce46840dd8dcf0fc607f422888450046094488f80e5253a2a74037876d001a04ec2eb855b20163d6c020939a80df468442281fd037611443f18a9d04a201bc74893ba80df07f42268d51237a018c0fe844d08a2008c3ce8c91001a173c068806ea34306ec0fe8451108a1f8c94e8a9d23424e6a74cce9928323fea8d0c1fd03761144011844d108a373c3f3807d0a821f8c128911f01ca4a7454e85b92cd243328c0d39314e5447e59292caa1c301048664f298d7e26e26e7c62d03fa06ec2288845253a373c74891809b9f07f4011863104a218cc006876f164e46f2422c02304a206ec0fe85fd2a1646f43f187e708a22a74a0e936084a3008c1288845179750546b04849a77a3fea422c7e5108a07f40dd84512b6521163f281fd037616e42288845253a09443f18a9d0886008c42480e51b9d212654e8848908b) (q (ReplayFast.packedGroup 6 0x466011885903fa1e5c3ab82ab079e04643da85ff207a15ac2558566827718cc31881fd0046164409d84031a6a119c66f800f011258fc257908f017216e4b1e811c895f1f3c67f440380de008c201806f027618b40fe802305261e5c3ab859127ce3a4442087e7023248ac22886ac84a339b403182a51dd904ee09d8250880746b42e5879484a318cc318862d188904ee01181fd052601bc3cb8757108204646a880230fce16443168250823339b403182a50f5d043e8de8d51252201d2082c4690111037e7368d42817b1084087841c80df008c2c881fd052601bc05e80df048e216409d84510886113408292090232174c2ee85ff235a0ac461388492a7e1a54210413b80de008c06f8859048e02f40fe82930b2248ac8cd87e51d2204ec8d685fb05620e4c613840319420f4420e830d2bf608e2201c393078e1e7c0a0d033084104ee037802301be21640fe80bd23361f9491582470526174c2eb8e2b027623aca8c875d0282482459541418a7a13dca8387b7097e0acc021413b83fa466c0118859048e0f1c1c0813d179e48e442984211efa010c3b1879b293d037e3f381fd0282008c2c88451253a100c03780bd01be17fc8d685fb03fa05042218561086e008c2c88451253a0a4c09d875d27ae1d943b185dd2a7e45246149440827702f406f91ad03fa05042b08023052604ec29d8f5f18721ec209dc06f017a037c2ff91ad0bf607f40a084430ac210dc01182931b6a12bc03c87e3027605cc0399149037253348f882e6895f110cb2485610bf646b42ff8199194241ac7af82a5095e1ec221bc1fd216e1f9c75b96450f3e0b8c0df81b9027e06641a58033006a41aa0a0c0df235a17fc05e81fd00460a4c0a08735179505063f380230b224a740fe80bd2336100a06fc0bd00de07f401182930ba6175c9f380df086e493c2b384b30fc6493c6e0807b03fa113422880230fce05041a582e312763a2a0a0cdc100fa01ec0a08135279606d4373414180c605040df82af0026436221bc0bd03fa4f9c03780df0fca3a44011859108a24a7422693fd2abe42dc0dc8c6505c1037e05e85630b1a07f4915806f0ba64f9c01182930b221f9cb0086ac817b01bc0fe8023052616449b980df08a2110c22680bd048e21643f381050232174c2ee85ff235a0ac4613947f2a7e21249b58073084648e421087e523e209b499183431545046642c93d71b8214ec61387ad05621cea082c02310b2091c0fe844d08a210d42c891dd078e48e442994b70ec6174c2ee91ad027a0ac45a68cdf1d7252ec8dc40bd905a041406f855b0bfe046492781fd088611440378023052616443f187e7017a010421b807b0a761b8c9b184c2886f36d4b2486e302e641aa08cc1fd01be1134011859126e601bc14987e7020a17fc8d68561109e0464371840282331f9c01185910fca4a94075960b15a5041603787e703fa037c22880230b224dcc14985d31b82147c3f1853b0fca514c9b985b909860104550825281bf01bc0fe80230526164406f8119020a21643f388eb0eba1d8c47f85ff235a17ec1588ca107a21f94afd9373086e2a8e74887f925fa503c65a9142886f4dcc0c98423068610da47fc02315f2175a475c02310b207f447f8c970bfe46b42fd82b1184e3282424d66719410416082882d8fce314c01144038fca514a082c105235a07f401182932bf61f9c0fe81050bf617fc08c80df00de008c1498591105a01ec3f180bd080606ea2f9caa30bb9100e01181050b22177c08c938726e601bc3f284850862177409384030be520b60fe85b90046328441692b11af10aee6468bd91329046606f806f03fa008c1498c91109221643f383c7175e214c3b182bb0bfe46b415883830f3e1084475841d002258fc0cb803902321302648c02303fa0a4c74a8bb69093008c3f3884918a71f942c88250975f008c2c881fd201e314a424c0df00de07f401182930b7221242fd8c53109e2eba629cd4f027e20b42ee4baf80de008c0fe829301be16e442487e70b224dcc9f28baf0a761f9426284bb19d201042398a9f04a52ebe008800f1b6a4b04b38484f827a0f6c85848498ba6175c598813d1efa20b400784e3007258fc29e8ea6905b14ec95646e3833216e441641bb8b723fd206fc023020a46b4037824703fa0a4c2c887e30fce1f94afd8aa127ca037c54d410580de1b8a05ed373037501be0fe8023052618c4319806f001a1d9405e8e25020a02cc42791ad10920a947af88590f5d21260fe8023017a1f9c228862d0b2221245d7484f889a4a3c86e952f026a018c152884f1dd921260378105004616440fe80bd08a24a7422686310c66003431693e70bbe59548d2830d0472100ca144239a53a1fe2082c0bd004618c4319806f001a1d940fe8293047217fc8d685cd0ac20a944248859079e1ebc8558421083a027c0828edc909307f401180bd0fce11443168591175e08e42ff901d0046164403786310c6600348d682a5017a156c0fe84510eca18b414988490fce21043da84af21ae0c3494e89738fee1fe454d86a529792126424929d1de1212615281e310921a7c13784990f6121260f185f9808208c2149c6d103e5094e8dd87f68473008c318863300de00340fe80bd089a4a3c09a8063054a08e471287652a5e12ac25888410f6902f6037802303fa02f436b8253123e) (ReplayFast.packedGroup 6 0x13c592859103e6008c316804f164a1f9c412c6950446209450a89dd143e286483289c3165232343fc86b327f60c344244825a99e2ca43fc86b3154220b49fd4695941e291469f89e08b234fa454c87e71cf212bc59486ab14da294c50e8a0713de2a2cacd8ca8895f2abca6540df809e4be402787e30ede037c3508a9d1cfa1c6c4208bfa81bf037c31684ab80464eb21d4c71b281a55f206fc62d00461f8c54c8aaf00461f9ca65404f8fc6008c3168a9901be0f3c0278a370fa612ac61a876510b20aac0f983a88957008c316804f08cb28dc52587e30956293a027c62d0fc6008c54c80df079e013c61a876510b20aac0f993e90753395c3d78c650233107421191dd241209c40ac83a8809f18b43f180231532037c1f682750c2604642438321095e16444ba893114da4d4c53f8cc31e7e1924323805b08ca059c077886d10ee22cc02785348b23164453585d199ea29f22c8c7d319fa1aac53490db150112be06f80230c5a2a643f1932500dd0c860118a43147e2abc54a932527d22b9208cc7e3004618b454c861302320c84518890f14fd0c863e98ae51b0e28b208cca43147e288c23184ae81bf046431680231532037c1908a370fa6088c0118a370fa6479c6af43218fc618b401180df064204640f98a990b224fa42e8869500b633f41868825191a1acc4168849942e269c15481c3046e08bc02081e12cc920b602d8cdb063220b4424902b134a261c42289da909326ec4ce884513e120b64d88993108a279a412ca1919b60c64195899713d621144da4695941e29143fc8d3f06560cb44f089ab108a26322c8c62d0046046454c91e72842357a06fc0230232037c19087e303e618b454c8591149e2944508911314aa200469089c90d2a1e7e6468a4c8b23008c08c80df27d20f64190862d0fc607cc54c86330ba2164434a879b00b633f418691bb05521f9cb3280eb008232cc6268237050e076cade835d00be0b7c80f479b947e1e5e6468a3c8d2b18cc31895c32b7e2094ade45d180461a54259d57114750c86011862d02320c848f393e90966088c011862d0fc6046419091e727d212cc2e88cfd0dc61e5c3588a0d13ee40ac519479794322a048158a028dc729a43588a288967008c08c832123ce4fa43f1862d153212cc5278c0f144912ce371832107b2008c08c91e727d218b43f181f3153218cc318879500b60c34aaa84b317860d741b28075216e17347a487270892521a259c3d915320a1c13f87e72cca2da42594795952a1dde7758a2d0dcf1af453946e38642008c08c91e727d218b43f185d1946e28fc7138a22864318b43f1802315321744a10957306424c1c9c387770dc6506c23f85ef0a8e1954a6d43218ba204643f181f30eca18c442a8ddd05521f9cab083208ba3008c08c80df27d218b454c85d10dc7272460a8a108ba3008c31687e30ba21a5602d87e71541037e1ec80df23a1174651b8a3f1446508471345918eca0f6409f8bc306be09fc85b853d0f6242ac27b90dc8643008c2c885d10c5a0d1434a8321139e3f8c4ca43219e06479402d832113911a56023862d004616ec319863121ae06640a7815700be056c90e85db28ca3a8a2e8ca0116b227da2c8ca0f13f228f44e389ab06d22d5a259c0470b76435c0cc814f02b20d7a08cc62d0fc6008c08c8a4f146e292c255ccf514a5046631687e300462a6408c8aaf0fa612ac3f38a7f0fa62b444f744ab8d5628643f38cd513d50466011811919fa290a08cccfd095618b43f1811900462a6451f8ae527d22104a2f44af8ae61ef457244ab8c5a1f8c0118437953201ba201c9e104a30c643fe41198c5a04645368a53143a11a44ea41fd949e33d452541198c5a1f8c08c8ab70d56293c53484691431046601194210c5a3882087c6d52c8d04164258a2d0d8629fa06fcb190b9a2c6a037ca9d1529008e011806f0eae07f414981050bfe46b473680df10b212aa06fc105235a008c03787570bfe39b4548940701be164408c8251021e01cc68586f712863432087c25103fa008c0378757052604148d685ff1cda043c2ef80df0b22022466f8d0922d5094608c81fd004601bc3ab8293020a46b42ff8e6d021e2a44a0380df0f2e16449bd92cb086e58fc01c85610aba130208cc105004601bc2ff8e6d03fa0a4c2c887e30fca4dcc3f38bb7154225ca087c53b09ba45ea082c0df023207f4011829300de1e5c3ab859115da175ca6191b319be023c3e7810527ce38ac08788590fce48245bb909d28064cf2087c06f0232008c3ab94c301be2bb40fe810527ce423c2c88cdf08ce12bc044410580de2bb406f811900461d5ca61859119be1f3c00781fd052646cca128d231ae2041442c87e710a60f1ca8b916b1f9e4312082c06f15da037c08c80230eae530c6b887e52466041423340df83fa008c0378797021e17fc06f410f8232008c03787570fce091c592807903fa1e5c69185d72716043c9f38c970ace094409a81530ba201d2087c06f164a01e408c85d7271607f4087813b8b66159a087c1fd0046164408c806f1a461f9c123937300f2043ca29411983fa008c149806f0eae18b431886330276216408c9641001a003c72284030bfe46b473684ab85621eba201c0230b2207f4149811919be1f3c3f3909d080635c49f388b7211d100e011859119be1f3c3f38c6d2139))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba41ae813718a744040de81c5049d31463bf84b38ff21fd42598e70988b1dfc9f490ec98732b945344c29878e088c0278a8115ca2a2c42c88530ec6337c5e5c13d2c1a36d426985dc975f278420c8b69a10226aa5abcc6314cd2cae4f1831313912c964f7831313a92c6e3c087f895f329a46468a6695a30ccc8ce42758fce09d247fc43507b3070c33d427580462a640fe8b1b0fc6008c54c81fd27d223fc56881f307b209d457c89f113ba27b48c988011a4226fc3fc96652ce612aa57cc023153207f49f488ff0fc62b440f983d904ea016c55091fd2ce64eba13acaf904ea27c44f389ed1f0227a257cca15143e2be450d4ad193de2b4453f4b1b94aa278c69f8a1095f33e0450b48ff804607f49f48a990fc61fd43bf86ab11fe2aba0fec02315321f8c0fe9325186a01ba0fec7e703f92b4e808955691c7098412744af83860d0417041fd804607f451b8a4b13c6142450841fd83fa008c54c84af11c627bc8f38aa100b5238e257805b15420c648f38a1c895f008c5078a4313c20c648f38ad283fb1f8c0118a9903fa12bc59486ab11c62862257c77f095d07f60fe8a3695a750843fc48d3806200b44698918892312444f44ab18d861b144d44aa391d63ca453b48eb8d8a3f92459c58f14ee1af4518486390c6168453489e7142a1a545334863947e283c4f08a3d0d2b1a9456b43e593f216844ff43d980461a52190c863299d088e02783d900460c841f287e527d222cc123822291671f8c2c88a4e9093283c56b89e088cb0e946878631221212ea1f2c04f08ca1f8c1f244658fca1192316ca4316b228c22c7c6b72cc51196190802308c90f66190804f00460f642c782470fce1f945088a9913c634fc52a458f8b1e0f6419080230fca16469f48a9915ca294a2c7c7e306421f9452744b386262ada1ecc7e70b220f64011804f096650843f183e50b1e2a846a58aa1004650845668a6c8b230f64011804f096650843f1858f14d243bc6a543d98046013c25987e307ca163c51f89c7141e2c4452143218ade1f8c011832127d22a6402783d901ca1644459862d048e1f9ca6788eb0cb22ca43fc96650d621acc1868aa1109234fc25589df121f0104ad048498ff20c344248a0c91d727c413a8a1e8c5b008c02783210fc60f6407285910ade2a649f488b30c5a15bc9f48a990fce2b9459487f91ce21acc1868313104b26e48ce89d48c5b15bc9f48a9914d229fc54087e713d641944e893050ff21b14186919d136916463f1804f07b203942b7802306424fa454c85910c5a091c3f3882523c2218e64687f913d220b618c8a168c5b20b42c8c7e30ade008c2c843d98ade1f8c0118321153201f40278b2507b223ac31681f310c6243c4b986731b8213fcae649738e6a1c9c09b960c921f01f42eb85d3026e3704b004863809e1f9c1238b25165247843528a1714f234fc4f4462d91d60c84592856f0fc6008c9f48a990c5a243c62886ab0d6626e44318a1d1c1627543fc83131081218e011804f06421f8c59283d911d618b44878c510d561acc4dc8a851516200433286a107da348443189d510a640040e1828b22b20d7485593fd0ced24ee53486ab14d9243e01188eb0ade4eb247fca6914fe2a0486d8a7c91d70c84027856f0fc6008c9f48a991167291431982470fce53ca3cbcb450382018a319c797147d12ae18c8ab08643013c3f1832107ca12ac3199325116518ce19087e30ade008c02783e50c6522ce50c8a1519ea2872316c56f0c65163e1c3862c87cb1d940f9885507ca163a255c3ed064215bc3f1802315321f4c2558a7f15a221063f389ee8957008c2b78a990fc60c8425587d31082013c57280e516521b0c3628a2d136a22cca2f81c32ad63ad4471c27513d522ce1f690ef00b512ce1c6862c89571f8c0278841095622cc42586ab0d6612cc4dc48b394fe1b0c3628a2d096626d2255c3210ade12aa420c321105b15bc3f180230c672a6454e8b2887cb0a0c3d795ed07c918c6687926a8c5b238ca378b1889671b6caea96148643008c2b787e3153212cc5078c35064112ce3f180230ade2a641f684b30fce12ba259c02323ce12ca2c8ca990f35163e3b2885510a5142618c9584809f18cc318804f2c82119c31692330fc6142466f92c30547023c01195890fa6163c007800d00aa0a8c0448cf5003207cc2c88b4d16521fe43598313267a35c41598b6a8b23163c6464509809e18c4319800f2c820034233862d2466142400c91e71ae211a461a80888a13013c318863308ce1f8c047802319ea5622151c58f1a7d09d618c805a835b0c4c02d40df8fa63352027c7e7009d03365348ae514d9013e2c8804f164a18b401187e301be2a6431980cd149e292c67a8a53035a1e7a066c591009e2c9431680230fc6037c78793e9079e2a643b786330c2620b40668859055607cc0d68e570f5e04641868972819b151c1f68275108217bc59487f91ce21a8454e830d06260c7c55b95551cfa581479f8cc31faa191c32480cd0a12062443b841b02920a8c031484f940e33d45014841951633d4540482d809e2c9431680230fc6037c78793e9153218cc5348ae5191a29b40d68a668b23013c31680230fc6037c78793e9153228fc2c8879795ca290a2c8c023009e2c9406f87e3147e18b454c8633035a1e5a06fc0230c5a2a643f180df27d2) (ReplayFast.packedGroup 6 0x153423a86b913b21f54a0846b98bfa0e5c9ef882f1c4a4a3c5bf867105ce04dca6045878d9a114433b8fc120cd11d6309802308ea2a3c5438cb7151511d62a68613004611d445f86b9153a184c2c38a9d153d1ae630980230d7222fe5468a85186e29fa35cc6130d72577c35c8a9d0c261f4465b89ed20c626dc45f82c9067a311245fce2913a51ae62fe8023150627cc53d8af71fee3ec457244758a9a184c01188bf0d722a3454289ef14ee29b4403951f0d7e1af44dc8a3115be18bc3158475161a300c0874adf80462a3452186131d66294c4a98a07070e06b44ea833d0a5e2f4431f8e61037e06d487a8b192b7a2b7c2808bc48d73184c01186b9153e184c2c3ccb70b0d2a7e01193a8917f153454f87e914ee314435e8a310d7e26e40118a8d150a201c3098eb3117d314e18f831313364f9c4ea48bf8bfa008c55e883b25c60eb445f833d17a2398486048bf8bfa22fc6c4873698a31f4453689ef0bfa513452987f7063e0c4c4cd927913a92a7e3098023153e1ae635b86b896d727a418f940f27ce265254fc6130a9a2dac54f4c458bfa184c01187f50b1a307c7dd9265251e4b8c280877304de2f445d7ccb713a52dae7608b6b063e0c4c55e8cb7133237a44e94b6b80461fdc3dc87d11e4e20da54fc5fd004627cc53d8ff7153e2bde56593d1063e49e44cf4a9f804651b22a6c54d0c26008c54f955b15192a7e54f80230a9a2bdc9768a8e95ef184c0118af70d56556c5414af780462184946945f26312a7e2a686132ab62a7a2a6c61300461534a0b8a8e8a9b15345d7802316d6184c57b87d3157a291a57bc61315ed30a6523958514e130263679672979728442c98a0e975f153401188611ef52dae0118dc88a9b184c0118b6b0c26008c35c86b70a992bde55e802313e6288494c8cd48d73577c53d454d8a9a2a4c35c8613196e2a7e0118af68d731ae44f6454d8a9a2a7c01188610bfa3f7a5b5ca8d150a28744f7880717d52a7e4f88a1f253a597c56b46b995ae286a2a6c02310c215345458a1d13de0c642fe916f201a20ac4ea83672929153630980230a9a163e5478cb7150d153601188610bfa15348b7900d25c620ac60f90670dfe0d9c8ec858d01422d0443d85db21ba0d647b985b51d66595c758858f034e06940ef86b88b1f163c5b58a9f19323b1a5b5c9e91832273a54fcf9f153e0b3a5b4c7191d261eba586c01127552bb65668a0295d7016c52949738d9e400247fc1c11689237e008800d001e237a43ac9a7065e2622426c5931a7d2006b2f92fc8f3b0cac5f9476399b6266a332c6b30ff517460c994ae8b231b5c29f44b99496279ca6e8a1480471f940114275827a36d2111c7290f6108665228a4318c628f20fec9e1147e283c51e83191bc907ce87c898d0b42264a037cf6514d1013e5038a0118c62822011c21903e6088c02780230eda13743ce86fd1ac2004c12640238fce008c0278223153207cc10c81fd27d209d403787e3064203942c884b90ba20f440078467213a58fc832940321f64cf419e95a08ba3008c54c81f3043207f49f4806f04ea12e402782230fc60394190859104520334738822920ca1fd435586b3156e212c4dc900103860cf480b86772aaa4a5422280188973013c11187e300460c8425c82292a4e16465348a8113d641944e887f90fea0c3418e8fcd13690c86ac483d1045218ca13ac06f004607f49f4821915321f8c13a42a399aa27c213ac023299e013c07287f90fea599455086b32ce612ac4d3406f8fce008c0fe82191532088c3f1827500de0f44968406f804607cc10c81fd0fc609d454c804f00de08a642c822884eb4fa454c832081e7069c079421983e6088c027802304ea1f9c10c95cb0eda137457585dd1aba04dcae2421983e6013c10c884d0546137458686fc854708641ed83c7004609d41118a9919be427469f95ac843307cc151876d04322bb485587ab224d0a8e13a804f03e657e411187e319be427400882a308cd09d602781f325ee32244218e6483e71f9c3f18275004607f49f48a990446013c0f980e50ba228dc5258a5513c6293c2c89065139219943b194031359199643a8a4e8ba31f8c02781f301ca07f49c3827500464fa454c82230ba2199440088ff0ff21fd44b986b30d622da44f389a313b61d8c7b089be96d3151c5b48763181226c25b4c31f06260c3478088bb13060acc6598b1b998e067c0fa497394d227ac832831d13a21d8c4da48ffa3c221d642c87f90fea0c348dd82b30d4a3bac4f48c27063e2d344ca83d110e9200654089f100b60c741898c8d1376275c3b18a788ccb013c0728223004628fc4f08c8d147a19945b4876385660cf45b5955503e919960118b1a8ba34e1c9f48a990c66151ca9885d100de199462887f9102a155437f88ff2635174654c93e92a6230e42e893e921b507ce011804f153207f49f482750fc62ebc1e3944b044630a46228bcb100207cc42c88530ec6324462989730ce5314e1e3802318a60e04574835d026e39848804c91804637042ee85d3026e339a629c7f90fea59841868f01281e0acc6468cf1196a2742400c5ef078e008c9f48a85100231441c08ae906ba04dc629939098a327bc63689d497970f1c111804f14da216442987631796119a622c023153207f49f482750fc6013c5d783c72896088c6228c510702)) (q (ReplayFast.packedGroup 6 0x108e680949082f714ac08083430082108c03d80d901ae064caae914902f6005c668417b82020d0c21181931c3202d48a480d90a56035c020955d00f643340bd8181298a1624ace84c1037e0b7c2188063179e13ec27e911106be5394417938725922a646504423809e14ac0808343008202e405580b501f6108ca628589098211ac2368d3501d6339e15395f08847005c0da95551822003c2118471199d1626a6284412412018c15685888a5704041a180410daa325c6738d3508e614ac05587eb0fd203aa673c6d506860104941810101a206040c980731c3211bc05a84c3098213e4666d209081e018a64bc1e3054e08d25c7c47311df14dc25f4107a79e113c6bb4101820e1b54080804e820f0d0c080810705c5214e42c8b76820f214c0208343020232d4083858d072e534462582b310b2309c6598b8f07a201b2429c0410686040465a85b70b72325c47782e9072e214a65ad2f50db6557264bc2b30dba23bc6634c5386863092477c1c30b6e16e40808343184a214c36e804e90a72a7421b8cfd26111e1e69785e114c516262c0823508360c0c0fa458180fa01e4153823500da106a295c3430082386426184c1032a13e423ad20924ea018a21bce8114ad108e01a80eb082b06d40ee8232809f01041a1804f046a325c1a182e30082013c11a84111c3216dc08d9149054e0acc17281b507022c3c612919d0fc61e1c20a8d3501a2314c01a441588e618c434f873f0a5241a4a568ef91da6597a027c34305ca06d41718381161e30948ce8041040e013c08d8e19061210543f181e30d321a7494288ef19120fac02a84230a6e217425f85011dd91056020834302360c2417281b50b0201e40fa404f86860b9410381b5034e0b8c1ca839307022c3c612919d0082064c20084150b120484a5a85b7009e10dc03e81e1051e1fbc232c0230c72214a21bd29d128e07d402a87e70a6e10dc25f8527162e395c9c3949126124b7c2f79390886f14043db8436809f01041a18b0f05ca06d4103819305c610542c481210b6e16341ca94b5184a46741c98381128e1f8c3f581e30d321a743c38055162e395c23285370a5612fc3098637086a11d4a21910b076e013a2c4c041020e16240f1869d00aa14dc2614589861207d403e828f1cae57842c4848519530054075458186860b8c1c98381128e0e5461280412292046c70c8a930b020c242c687ef03ea008c03e828f0c722c5c1239387194354c46979390992f0d0c1718c25233a010415984112292046c70c8a9d0b024b6a477c343008200d4a028e43082208d23c3c34300821b54941878711de11bc9428b0e8f0f0d0c36a919d1fee29ec0208c89184a2c3c547878703c6490429b8473098612fc2dc85b7086a235a3c3ca8f0daa4a4c11a8a8d052a0a9c38586b70f0e490439f91b49923117c3344c8981a2064c7214c5388de4a12628c6cd0ce531262288b94988b0ad413f828306b92ebe17190b9017609bc0314b6b98921e3c4174af793b618ec4df48d98a96236235cd0170cf207140de916509ea018a357c5fd13fa185c4ff458f9c2248da2a6c54d147e3f5c4da454d99ea1aba28fc0230a3e2a3c5438a8b26be597c3a18801196e29bc32287848a3f12cc01185fd0ba6343c2a68a6d0b1e16342d785ab0b2e307c7dd899b1462294c6e087e90a3e1ae207ec0fd0b15163e53b858f19ee22fe3f48a9c8b1f29dc3e885fd14da27bc529944d0d7a28c462987f88a9b12cc2a6858f29f627a22a6c5fd0ba645d42eb854d1a1e008c2c68c1f1f7637047e884f3249e557c28f932d04de36241d6840721723dcc9c6905914d6165c52887e90d73162c04980fd0985163e2c794fb14e9163e2c784b329f61ae454e87e9104b4b5c65b46b98bfa53ec65b86b925ae2dac3f48bd314e51ae62fe85d31fa2307ca7d92d7145616d44ca831f1b01163e01194fb14f515360118860896711d425989ef14da153452187d30b422ca43fc86a1061a0c4c18e88248b0f46744dc454d8966153423a8a8b00462a3454288070c2617f40118abd10760e1c97183ad16fe04dc1af44b38c26008c2c785870046153423a84b30fa6291c3098e3a8967184c01188bf0d721b1435586a109660e5c57b8c450fd22a645d74c45a11a26d25d7c7f9072e0c3418f9555233a2604acc82e295ef0e5c36186ab0d422ac45168d771c164a5c71295d5298112ce35c84b315321fa4555c93b0b422aba259c6b90d421aac3628aab15ee12cc5574af78c261fa465b8a4113a606b45284aab80462a0c4de95a500461fa452b8a4727a2016a35cc61300461ae445fcec113e51ae601186b90fea2a643f480930fee43e4449830d063a22fc2d0898d121e26aa45fc993121e26c235cc7f50d7216843c087f68d73384c4e645878c26008c2c784750a9a161c45f87d50c261ae45d748bf8c262bdc45f86ab196e29f245fcec10bfa22fc4a787f50fee163455585af1eda262c93c88ba95ef184c35c8af70d8631447608c450ff131462fe87e915553116189831f1176260c2dc926695ef3b0465b8e1313a522fe3fb8313063e0c744e6899313620e5c05c92968b0f11d42a6802314e2161c45f87d50d72276256fcd0d11dd22fe45f8023153f2b9454148bf804616342d58f6d1469161e01189f308ea153435c93d113b21f5415f88bf0d86161c51a48bf8046) (q (ReplayFast.packedGroup 6 0x44630884bf0f320eb437b9151195e4e1c7d741078082024c15983432526331c0ef80bd0326018c0e680d1280a11bc22284bf020e1744212818102ba046a083c7a118a103461a180a9191102f602f80610a7a0734227873527fe12fa049c3430082034430481110daa325c94182a700c6024c1599293198e041c02a8193023602ac05e846f2809041e29e8b8f0ebe14043d84093812616e41e793e90c120a9c03180d1022201041a186d5192e14ac0558c89001a041c721830708e62e3c31881a70a02104411a863506ce0e044a387710df24e1c31c47718c6a0d9c02081110daa0d0c64b852b015632240068307034e041c04983cf0b724fa43b88769268218e69c292de8c6b0d0caa1852a88231044171452b879e1824153806302220d0c02086d52506024c2c686391aee14ac23786348c73113c22086348a570f3c088834300821b5494180930b1a35dc31a80930082044436a85b91aee18c4b3643cf8c120a9c03181110686010436a92830c72314c05581ab08de110425f42a782221b541e74111812616e408886db0b1a4e0a088c04f072e182404985b70b7203441a180410a560ab4153806318a602ac0888ca103561624aa782070f261fbc1e5830a8f27215c1e8841e8a57013c1a18c250c12331c0df8063036a0d0c0208235009e0e5c04980ab022250142c0852b0b1118e61cb84fb09fa20ba31ac8f310fe22d22c4c441002211ac477430781a20d0c72182e90822331a10fc2b31965013e04985b70b7216341a18041009e117c25384a1043e32d462582b3060e1f9c42c8dd108e90c1e183879f149d0c1e183879a893b323451f430795f2586479f8c8d0c362a0a10fc093009e126c253858d068601040558111060e2ae410f81b505be00e423580110a56127411a452b840e14ac0fa421f8b1a1274663404f809e05ee36d9672809f024c0278111015618242c4817b00fa16341a18041043e127411a8475198e067c3f382df017a2174643404f812616341a18041196a087c027460981a20d0c05a81951c8516261a195a301a201041a18193023601e4049858d043e1274663847505be14ae1e58d98893b0acc62544758686010458d823482f7024c2c68343008205ec055800d196a11d4153821f046a32b4625853d0f62140425f430781a201041a1811b054e160416f8cc682f7024c2c6817b0db6087e36e8c4a82f701041a1817b012616e42c680d1017a312c0e1955d198e252ca2a83ff192502f61a18041189a018c1a18041056614f465984bf088200da049c0d10686010409086090dc202e40558193017a024c183817b0a56127410f849d060e0344370819300820d0c09080b90daa302464b8011199d087e10f90cd0982578427c8c4d00c5087e36d86dd043d127606880410686048405580930dc2064c183817b0a5602f405c849d01a21b840208343024202ac30480b9017a024c183819302f614ac01c846f0022252c866959d2aba06fc031853d043d14ae2c5846d25810c1e04980d124420c1c30480410daa11cc261853700c60f3e0df82ad198d0c1e05e80d100820d0c09080ab017212741839673043d0c1e1a18041056614ec11a8cc70986067c2358036843f2a646254093817a03440208343024202e40498ef50d421b6c36e86d51526162431a8e2081270344370819300820d0c09080ab01b605ec552804106860344370819302f6036c3048093021505ee0da8913001d042e05e80410686034409080ab0172240c47b88f30fd21fb408586db0dba22d4824801882175574667409381b6005c008894b0fd21f9431e80932b3a4a1495d410188da11ac06dc63901ab008c31f40bd81aa03440208343024202ac05c8609194206ac370819308d600444a5846d08de02f41e787ee817b034437080410686048405580b90c1232840d5819308d600444a582a708da11bc1cb80bd10ae1fba06ac0410686034409080ab0172182465081ab072e035403181bf259d035622084c1097a1b7429b951109f620ba068c34300820404295817b0db60394068948301aa18240858397194200d42368c2505c203ec0df821f00c6106c22080db060e12f2319c8290a06182a06dc0d101b20354295817b01ca0404304814301b60d0c02087e50c660a9c146822d0f2606d40318035088213548df46339a6a0fac238838106c6090c1258063006a110473d4609868602d4190c1951c310c1e9be843309e2145c272410b81a2520c0bd86db0a561b7435087e50b1103460bd834301a2034c0858321016a03ec304839728aa087c183841a8c13042c0bd849d8db61a848af432181a2042c0bd86db0d4255fc8af410b8202042a068c10101a2042e05c856927ce13fc58740d18a5605ec07286dd0db61a8408080c30686010406890d701f62a646128b57275a28dc6a98a3881cb008c04940d182f61b6c54992a50dba14ac0808343008201ec03c80d10302064c0c18e19014202d4678849d0946121421883210c6603940858b8d0c11039654c85df01ca33442ab4633953218ca190c181199a060c03c807b15261a848888505153234242c48b570e661e1c1904d09872e106c10f92ce99e3060466686db0d4233c4a628441097a13ec27e915f072e20ba678c6db0d4232848af478799a21e1c2ab4cd18a92151c5244b5794da2d5c5374ca1836a0e5c9674589a612) (ReplayFast.packedGroup 6 0x184132860b178923ee3f589e491e741b452b48a78a02158a44cc0bb0acd119e2b185670a021dca1bec38d23be43020d5c38d105220ac5ae8b7f0e62055487981bd19a5037e3eb926e8067185c67040198d7e44ea007c70906ee3942006c0331776006499e80330022003c00680df011206ac6c2425d96ea2b9c0a6825d06f9037e00c933d0656006499e80330022003c0068bf717fe1fe45a6958b0fa636e4481408f89da155202ac71b1825006600c84670faa373a00cc00f0022003406f890300322d3402a92410046258c6b881c3113242743f187e5204e023c919908f0a9603246b38ba12b15226602a87e72481119e02a9241161a0224008800f001a0c64233401980662eec3e8800f0022003402a9241006622646cd8018913301549208011001e003406f890310aa47d46b88b0d01120c8c3e88dce81bf01549208011001e003406f84678fce23ea06fcb0d011200cc06f408d8e42397a02ac46700732c340448033001e0044006803900aa226439f88a711e6023418c87f92b0a1ff43e889030d422d3434f8db9011e1ac4ac5489f84be08c244cc03317762c3444f8898811b2c34044883300660044007800d11f60234afa87eb011e1fb46469233169a11a46b888df871a555a046c033061a0ccc046489990660044007800d272e20dc41e8809100e0eb444c88df256e017c390860109ae44946e4489f811220cc008800f001a184c30d8617246622643f687e9213a0fa40478cdf11e635cc639889f21ee237a586cd7500662c346ba8dcf80661fe26e4d5a92a5135d6008800f001a1f3c3ea88f3035635c266fc033114d2eee4538cde96e320245dd44c18c2a2c2a187c6152049042e3ed830f223100ce5b880330b1a0044007800d01ca391496087e50c7900ce019958b0b56119a019c58d001e00440068039006613042338e450b424b043f48903011e11443f6810a96e31fa484148a78f9e0044007800d006601545c987f5061a1a8458680891b9e0cac191808f114e35c4352823303862d32586c7f50d420c34008800f001a00cc02a8d75011e2b943598b0d16e2229a6bac6a1061a0044007800d006601546e888a7252608cc00c8d751ae20c4c6e44dd18022003c006831d1b91373e008800f001a34fc6e4c7eb11f536ee3928c9a9b7318d403b807300ea11446dd923308ce372402f80610e5e044457f86790db6023c072933d038e258c0d58089065636e26e4c07700e601d422880390066150476884bf0b1a16e435086db211e321499e4dbb9f8616cc3028ed09b73016c481807300ee01d42cb95810ffa2e4cac586ab11e618d45864d4780ba090c8c248b590b6398a085c467001a003c00880db116a1a94085958b0b5633da085c011001e003445a87d10d4a427401c87f70fea351c18e8313063e16344538d710216423a6dac5630b9610ca625cc4b14dd35e668c9341235a1d54b124c4b989629526b0c7d3155e1c949f44d5f948e17bc5474d5d9bae282416389f09a9f48a420d4d4381764282697c3970e4a43aa327c4ff05ce43cc2b0860a8b5b16b43274d0da156058427f842f269e018a684d0ab0cf133c619e946299a3340cadc4ccf92c2008c4be4cb5900632d2666c61b0c2a32d64f9802313c932be255924a8c9f14c43274bbb8c422eea650c05d0c1d324e547861714c5312e625899c9813285460489e69897287c62589f099133b845474add95ba291a629d19313e1312e54792f30b322faa604c48917d512e625c89fe97c73e4c01188ee96af0d8c1ae817d20e523be4778cd1146d2c6e7c88feb17c52bee77289f0954b3b14547491394b6298c3828a5e91ef27941d98a1291df334470e48ad80fa0ad2448cd192b2121fe0ac8173033121b685b844d02551f768ec835e8f3f25fc5f188388f27201c4048a5e8ee353640314639838a018a31ac725253518c606182f48c2346c43fa843528d51826851882f0b4f0e5c430452b955249e475444a194ee29fc8aa8a6c887f34bc5318a6f0bc2291221cc59f1452169c4c9441186261af485243ffa15647ca1e7c36701e10c1e3ee8438820f060c06d400390da22b42a38cc10ae62244001843e81a3538ca5c403780820d0c64b80d10b1a16e42db803681a3130c62f846f246900de08380410686325c049803701a201540c98307055a331c1368424860f024c01b80410686325c0688055078a09340be818507a2079405e869d0d3218c437e85dd1df22af49c640d1846a08cc15681cc806f1f8ca7187eb00820d0c64b803723660f141834037a9c61fac02082a7020e02f41a18c970ef20f3c25f8435089e018c01b823507fe0c1c5ae83c50832337c2338fa5246500de02a80d1006d0f3e3f5834300821a6c57d8235078a0ab4183c041054e02f41a18c9701260fac0c98181030a05f408d80730152018c08893e9089e3144b0090170a06175477c8abd27a21fe2083c0bd00820d0c64b80930816103411a8cc700aa317c0c083c507a206140be858d0b7216dc08d894310ba041c0e6811101a25014153c46f088a12fa088c06316fe380a083c06100ba0704060801522e612fc22f869b230a138c2ee8ef92c4e53ecb0c40bd80820d0c64b809305664a4c66381df00aa064c05e810700ba09bc130826d038259742128c5f03020f141e8885b0b7216dc08d80c122e6044434d84a1120d)))) (q (q (ReplayFast.packedGroup 6 0x40ea3c6d42115ba290c51d8a9327d21ae4507904918a2224c33c9105072e20a442b878ca0932b745218a9328424fa435c8a0f12e626ac3628397105e13fc82486cd2056018c0af957f13c24f3418e906583e61ff2824c6c511261fac6f389e0a03b224c3fe46b9a03a0fb456e8a3b15264fa4a10883310c206aca2f89f9006628e2003c1ab0e36428c5ae800702c21ae281ec0af00e540ee0f98c85131940ae3989566a03f3104af74add8f72407c3f187e90fd62b72812c4992569407e54994211a5e4fa280ec7e3148d1b1e36390769d4f14a406d4e738c2e30da66bc63905c12d2e20f842505060ada4b1cb4109fe01523e3c6171d4d1e4619d92528f1f1d643ad800c8f1b0e5c0e2882f0bbe2c6432387e91df1198603d8962868f1b741a342f18e2639b438a86ff0e7e1d6c37787590eaa1e343c787910dda1d5c006817d02ee407c739902514f22a0494e902b203a05dc21283ad14f22a044f889d7061a335c4dd8343133a0afc3e393d305e203140e886a5126a25e40a491b11696198421a81a7148a08c402285b3172940ae32889f106c60f8c5bb9129137540963ab87550e2a1c4c376875b0eb2003480f8e7302ee05f43c8878f0dde1bfc1d690e7150627cc812830d20560f8c50582c720762ddc58a89bca0775144505502b8e2a1c4c3ad86ef0eae1d64006817d0dda407c1b15025884a40761b183e29ce70eb439f83d5203a39cc1ea8ead0e7e0eb441c8a0a9ce70f541d686ff0e7e0f2c80e929d1ce6440c5104e7387aa3ab439f8e72a03b2a3c9a6901ca03f1cfc37f83ad06ce42ac9978d19253a205c80ec839151d404e37b85230df5403e37b86fd09ee13827fac4ff0ad13f961e9907a9fbf02dc0b085669fab01ec03e83e69f9f28c45198a2b04f628b27e6d06d13c13f1e1b1835d02fa0fa27e0d62d21993ece1d988d49f5f37ec4144f9386be36247c8c15500c5348e058807286230afc1884b319a462cc40394f818b364bf2448c89115013dee9d081969ecb092c1b14f3d88a247b244fc1b3113e539a79dc46f1e53110c25d4f0f933616745294f0583e616349338ea89def19d433981c508a6018a778c99b0b52290a772c26f03913b86367919c9d473a8c52d4ed1951e54f440a4ec39452185c51a473d94f6299c30b8a5a88f70cf476880ab1dc21cf403a80931d8e3b2480b847b1d851cf676880ab00ea024c7638ec9202e117419e82e104de06d439e807309ee10ca770c2e1036a01ca76ec3c506b93b4619e82e28ed71dac0064ecd878a0032764c05f00ba0e5405a92970e793b1e75f8ec7072e0cf4159885b17662ddc0ad928a9d8f0cf41cb82e31d7e024c03a80b516fe1fa47614ec580f23982761cf3d1cf13afe1cb833d1d7e3b0c61282e1015e070c5778bb323dd3b0e1cb833d05c63afc03a922f17793b064cf831f13e53afe3f487eb1d821b3c42d80751d7d3b0642d80750fd61fa4ad28ebf9526452c74a87f929f63ae64f78eb1863e266a74ace9d1d293a9e77e88369d471adc5304e99a9f63a569f187f89cf322cc54a491f933e27cc52b8a47063e016a03ac33d00ee140427b8503123e01d41cb82e1036a01ccb36843324a24b3203ac0770a02140c48f8d77067a01d40ef81b5034a13c439986ef0ac6163473c86d5046612a434f44f18da60acc117407580ea01dc2808d770a0613dc19e80732cda13c42b180b905be16340228e790da640ea03ac33d05c60b8405981b51d2a01ce03980749d2b01dc280833d202a13dcb3685030ac60b8c05982e1036a10cc92885be9cf322cc97e4077867a3ba4904877080eb01dc03a800c9a6f18844a94775a7ee1fd2278c33d05c62c3c85585010ad5086e10d87150e264a7453d8a710fd627cc3ba8d8509e23a5451a477584361c54389929d0fd627cc510831909e31fe43f48fb084371d54369821b09e22a3c3f589f3218a28843f48fb11a7d13c63aa86d304361ebc15787ad218a1fac37a84f100c61fa43ba421b9a6e1c543aa86f510b6288453886d30fd2295c73c90850f623a8c74c805f202245a4879815f04360b8a751cd370e2a1d5436986f51cf242143d882af146a29c40318e7d14f63fdc6c24e798fd23ec43f589f31a6e216c51083190e2a1d5437b86d30eea3a8c1308df91cf13a8e7d881111cf33fdc3fc477594ae27cc510831900ba3a8c3ba882f1be239e23bac05f073e476458d87749d47295c5108a711d263a6623489d89d27017c8088d949a6f1fac4f98a8f1b4a217c69b87130fd23ec474987f91d2b0c7c9e88093133d3a4e53d8a711b0a28d269bc2b30eaa1b4c3d887eb13e61fa437a8a570a2e3ecc05e899f063e34da745c7550e2e1ec427886f49cf7295c73cc05b148d39c609885da9cc701e412691dd078a10823f0c5510fc2235a72fc7610ebe00322fcca3d0d6e290a1a3c5f9068d391612f82b69c7738f450a4e218d7a1fda70eca190d66269a708c6d722c1380e3928be69bdf067c0f64ddd941e168450a4dd791aa0bbc4734dd1a35a4f9a6e7c6bd0ff5372619994631be22f126dcc80b1022366e51080231425361635e8e5a99cb46b46724d758dfe1f626b8c02d005e44dc4824d67906e09f441d4cdf8b2e1922609c6db176d2eee38d8ba1904e19cc27f8bfa87bf0f7c0064b4dab0e290a586d5971499258e03e83e892070e341b18cd300ba) (ReplayFast.packedGroup 6 0x206466f80a1059a0d9c0c489d5190e0ba420f809321f30a0c91450eb863a0c4c4dc809313a9437e2cb856f146216ec86f89b90d92379c87550f7817244fc19f91f3231637c2875ca3113721b242cb89ef0fea1f3c3ea8a8b13aa439e05c957ea1bf15bc2dd8c3321be43ac5468bfd21cd43d63678ec72001439e6198597140e37a44ea87d521cd43ae3f18c32a1cf1fd43fc88b30626275403a8972a1bf1fac4f74c3394624bac53f86b10b2e30cc88d8a8a986729fc2b78c3310ae4bbc358859721bb315c3de87f49867165c6198c8d14ed30ce6198d6314c118c63188120a1b702dc2ff8566960f2a2c4018b0721b3008c53050b181720c12854c5e31b6121b6436901496433ddc1c78b211be2209a7bbc82b0c0e3dda852c39f05c542761e3841ea11f46b42b18567251e11343b95083817240ba7b7ca691ede29c25efcbdf05f236ca840cfd11b82145c0209564a0f7397c34f507793860ecc4ec4ccd93ce33344f15075a0ea17749e59258a0eb005403d9666a067109420e817720650e860ae826d05be0e82835c61b0c9941a650d880714413e4e4e9880713b13aee75d8f93150d41968ea8df10e6242a2824c79315122034532503b8cfa270c4ec8fa117e94076a698a1e9f5f584c4cf4fab804e51827c9c80d14c51dbe3b6876f00193e465d384249f0b29245d68a589e1b26bc2a489aa9ac3018402e860b1e29346e4f1854b13c931a64e589bf138641b44e64bc3949a27a44ca8d1b14b52d3630b8952962b01ec03c877c961726c45d689ac813f027c0394add939227347868b0b130522961e8842081bb282c16089d8806b037401a464fa3ee28144088a5e85030a3c14087ae8a270e3402c8363013605441be41fb8dae570a069c50304de39b439a873a80d726843ea8f0100d626943f3886e80d7034c4d789b113420c9c18983231e063c044a088fd069e0f043f689ad0b2e18540fd905f1376178c324806b0c9d07ee78087eb061a3c0478183c113621fb44d6859701a626bc4528513034607ea289cf031e020f04069830d0a25229614381fa8a2726c44d787ed135a165c0f781fb86161f9c06188e71379034e4d0832713021f547818f01061a008c43789a5078207ec00980d317860c2c1438adc83f726c401189bd1e023c0c4d087d510de26941e087ed135a186c2cb8b1503f6144c9248137114a2d344db87eb004626f461b89b4914b1cd44d987eb111732344da451383f626c401189bd1e023c0c4d087d510de26943f68b1506ce47741c389bb18d2144c728463f8f62104c3d645138dfe144c26b84f3136e1c144d9897b01ca19ca289c6ff0046174c2ed887b0c7e146c29483590a0a1be422983bf936e1c144d9406b8ffe186c6d98bad1ace05a41df88a51116144c0354c698ffe461c4d541fb804626f47808f0313421f5443789a5162a177c0fd89bb0ffe31a478189a10faa008c43789a51e020f045dc89b106ba248c6b084ff0bf626ac68086a10cf63cc63f591ba9ac33c0c78089a10faa008c43789a50782492409b8b150bbe26c44de830d0fda26b430d859700c60ac47c2841a9773140c8558f9283f7216c0fd4b4d95b6340c9694b159e021fb44d889ad13421f544dc859715ca3cc215bc41b291e52fc15b4add8fd607ba327c7e71379009e3e9802687531c6c38683a90c9d2a4e327867892cf0d049e4482180462184a2f46b9a7ba351c2918f9c8c6718cc41546a9873e3eba2a6c9c91e1a186c01189d8880702d47d5429b9f1a369a0ffc1c312e62dfc41093c8804f28ec0ff8a470d72009c0728a390c2e28fc3dc958f004e2a4c36b889314461b644d593e9284234bc6118a0e83ff009c54993e92842100c47a8855080628ec35c80270d422a4c9f494210a9a07fc0e18eb50db62ab480e41ffa8424fa454986b9004e28ec201854d141e290c0728a3f0f7626ac3f389e10d520a6c4b3882f03fe182c27a86a116661cfc37a8b4c83ff0c7401386a1284207fc87949678e5e2dfc3368bb891eb20a44158b7f0cda43ca2a6c857000e20a4397866d0a99100e47a889327d250841cb8a0f004e1a843f3840291eb4fa4a108397141e2a4c1c689f9004e1a8435c8a3f0db626ac86f832b0fda2a643fe478d816a2b72013c78d141e2a4c9f488f50e4a290c38d8a410dfe1ae451f8967004e26aa4b3c78d15264fa447a94210e5e404435c8d61038647fc8598aad0682419247ac78d15264fa4a10902b0ce6259c81d8a47147623d44fc8bc5163213fc51c806302aa2e341d68b7891eb4fa45079421152640ac81d8a470cea06f4339834f07622c54ab6956f29ca570c22284e10a4601f447a4b158d7250e24b3ca930ce61e344b393e923ae50824b3c78d141e5084549900113560cac35c8a3f0f7e259c3f38b1513c1259e9f49421152640ac80089ab0f1a1f9c1d686b9147e1acc54993e928421eec4f08967166627e439f8b4d071a2f141af8e7d1f2140ee64e8c9b10aa404427f84fb0cf6070caf74add866a0b8a327c64f105d1e36549942127d21ae451f878d1a5e290c1cb882910ae291c3a2882f14761ee48158b191a0e28e23c6d42127d22a4c398872f279a263438d86b90e4a358451d81f30a9a070c64289aa8a9b290c520839726560b844f0833d0a991ae654993e928422b7452186b9141e1e34763872f0e6226ac36289ab279a)) (q (ReplayFast.packedGroup 6 0x29bc30a8a54831b063444788aa9123324c44844c18a96130244ccc7713992106b148a8e8b3f41dc4df44398b3e10e451d463b94de287c0c5899c86373a844c489a7063627722c3c1bd034914ae30b8a5c88f72a2c5478a5515022dc453140b1884a43e420f40af815e1fac05880af0fda11ec38d8023202e1c4c2958a8b151e2a045728bdd0c76009a295c0e5016202bc3f6847b0e26161a057c0b100461c6c38986ef1ca21c7c80b871d0dfe14ac05780e50f9e210440a858d0bbe22640f991c118a64d4cb3993cd275e2b32420c713016214ac05780e50b0f1c7c38e85868c77114491545878f9e2e4c3fa830d0b0e1b148ce86ab136917666af8a70815f14ac05887e9015e11ee54c8aa908a21762057c7cf00461c6c3778e510dfe02bc4f98d3f1442205409ac02314e202c480b871b0bbe357c91580bb0ce22d242b340af81621c6c389871f0e3a2e4c186863b063e0c7418c80af1372424c2c340af8f9e02c43fa8d590d42555405880230e361c4c3778e510e3e405c37f8817102a0d9c2ef847b1a8202bc03996171c1a288a057c135015e4e840b1447b942a264c23d89b08c771f3c4f787f50d421b148ce89a28a57008c38d87130dde2a3c5378a0913e214ac0138a450b42549c54089530fd24bca295c71b0e262a2c058871f202e46b491580bb0ce211442b38a330a562d24361825184a2287a058c63b11861bbc3f580230e36405c9b9884113ce27fc4e6886f062602c45cb858d21b5210638d93730c76230c38f87eb235a1c4c80b8fab016e436c630858d0b6a1fe459588bb1542356442050359ab227da7d5c0230c761bbc3f5871b26e61c4c05892a127aa53c47738e3f97e62692058c71f118646b431d86ef0e3a1c6c84980b1036e077c3f48677034a114437885bf2a5d02c638f86ef118638348d6863b202e01cc058856b0ace11445d1c7e90b7d230e011871b0dfe230c4ec89d7139a35044e348c38e36009c31d88c314de29142d087eb2081230e011871b004e1bbc72886ff285518ee011871b0e261bbc38f90170e3a1bfc31d913b26e6230c0f98ae5132e2744193918e91871bfc4618a3f1502515c54148c38d564ea471f86ab26e6217472886ff11862e8c1d6903506864f549cf8faa9187230c40b50358dfe046414a90349c7f1aac9c0463ba6e6008c8d6913b0c762a3c5378a811c7e02dc86d8c610b6a2f7271fca8126e626742d78ae48c7718ec50189c113fe38fc73a89869c7f008c86d85b51c7d18ee31d89d115ca163486d8f68a29729a473a8996a2774f1c5454bdd8e8a4bcc52a8a332b262f7271fca0b13fe38fc4fd4587861a161c195832f143a4f344cd5119826a01ca78dd555207a0b8a728d5a71d5a2822706c4df0896339246ec0271815207636289bc8ddf446478d80230e361bbc9b98e0d202e1c7437f8e51103a4dcc011861311ba44ec88593d0a277184c09b80231bd6442ca7a48dd826e23740c28367214e00345c18ac09ca3405c09b83ad11ba1bbc38d802326e63c6c88c86ff103b205c728881d1abe075a894c15b08414496360923f167144667069017026e1c7c88c4f1b8dde1c6c9b98e0d202e04dc38f871d14de3c6c5229119a35a176c81186f106ca0d8c9598185170e15fc06d4f1b9e36275a820cc6d13e13c6e09b904113e237ac78d8a1f17060c8c9f050418b4231b278dc1371fca003429783d502c20d943788e709c1b405c09b8e0d1eca05842eb4e0da02e04dc5b9871f0e362cc488c80732156057cadd46efa02e04dc38f90410de2177438f90410dde405c09b871d216e429c011852f001a2e0c70695cf0a4a382c78d90f31bde19b488fc69f0fdd410682092029c1b008c0b5871d202e42dc2b88e0d02be0b8c17d8660a2332cc426e85dd02aa04fc0318b5f00e5444e2b092e123593fa62dc91609d7f1114b2544a194da444c52185a11fd212844ea839705c21efc68087f90d423afc0e281c313720cbc364831d133628c44f7878d02213afe1cb8a7711662a7435f89b901263afc417511394da12844ea839705c21efc89c899b0b5e1fd43fc831f065e27bc4dc81c322231fac54e4fe9894227541cb87bf14da3fa46f8913929b2266c4dc85af20313fa652184a113aa30942ef80a10f9629b21bec15f1be217f4059826106f91f2e3e587bf0b42155a250c2c1057e281c4f783870782231482f81272222215c5368a8d0942177c7f4825f083606243f68a5325de337a7f4c5df0f8a2c646f88a611486185c7f444a18582281c15f89ef2222215c5468a6d070e1efc41786ff22261c6c53b87eb14fe2a7425086111485444e15f89ef150a1fac53f9545126544461e09105870e014c8828828a2130b841cb8bbd1052057ca39826f15de140c8cf860aa20b140c20f841d02b609ac03150d98ade185486c92ee96cb1afc5b25101872e3b1c41450eba27e140c41450df816a55fa420d10121be16e452180270b2e34043fc86a1061a43ac4f7884101260e5c4dc878d05c21afc53b81c5022121062b7859721be16e4880884125de2a3401387f921d627bc1868a431a021a844ea8d2d13721fac53f8a9d29c604441cd81951f1e390c0af888d186e2a12420c02710821fe2880d0df0b2e2a2c8808b93108343ac4205101a1be16e49a98b07151615bc9938a43004e165c977885d17260c3487589ef0aae) (q (ReplayFast.packedGroup 6 0x1b9e8a48041017246ac81745f5968e204c24383bd0dce4d1a04ec3352029013e2838813168e013c8e88eeb268d013e2fa83bd0a0e281435292ff1d3e46ec15986a1122647849538813154a2d1c3e78def15f63a5438484750b6e331c027804106862f5403e8079122e08d48eb806d195a211c8d18839076e1c141b08f4b013a3e0605681209e9711b422181ba9bdf244c553c7ed23c1281648991e110262d1c3e7890b0fea34042d791d72372520c8de83130fda2bea489c813168e165c97e88130bea2a9455385070e231a947dc47099d2a013ca0745f5968e1f3c1de8e9f0dfe204c01188591226178c3f291e10b2e18543fa8f4b212d141e8e083bd968e0ef411388130fd62bec2838d3e881734fc11343bd968e141c4098e9f077a01ec50287eb15f62e4c20583bf063e474405e91b888172d1c4098e9f08161d7455287cf1b0a1fd438491be88172d1c5028e9f0dfe204c283840b154a216486283bf1725102e409840b1226141c5c983bd00f6281440987eb15f63a7c37f83bf063e0acc8dc87b1017a421429f84fb10f5102e2838a0510263a7c37f8b93077e0acc2fa43bd940a1fac74f86ff1026397c5a383bd1226178c3f18aa508161c148f8800d0fd247843888f81237a474429d91b5236e1ec48f684171bde2f428f8ce9f1cbe1bfc5028b470a0e204c3f18aa5077a244c15585f58f6214b487245078b2e46fa205c8130fd62bec5a383bd169a244a1dec7eb00460ef438291bf10262a945a38bfd15f50ef601186ff1d3e281472f88130fd62bec2fa83c3001a141c3f491e1077a474429d840b236917d63f585f5237a1c448dfc7e923c11c464098afb062647c22fac0230dfe3a7c5028e5f10261fac57d838115d20d7409b87e923c21c4403e8507077a47448db853b237e434a1dec813154a2a9c9538b471f0217d41de4711801a036c155823b2c0e1ec427d80628e1f04f457443bd8e1e0ef43884a059d3e204c36983bf0d42242a382ca050e0a2802387c70f0e0e29d28fbc5b10ff51c466b38710a3e3349c5a351ef9cbe01b434f440b88161ec2373ceeb0dcd47b674f82b30dfe204c3d886a10dba2d1c9a391d0a3cf01dc9aa8b0ea3bf18bc315800c8efb1ebc707877ca38329cc3828a7ca12f1a8484b91baa21f06d4278507189f614fa6fbce5f0f611c262438eeb14e629d4383870912d223944928b470ffe204c5538f810bea20dc43990711bee1fac57d4f819026443c1df859b154e2d1c3ff8e9f0dfe20ec41b873f0c8e337c29683f11f0236143508a17237f0acc3d8510f8b362e4a5a3cb4714cd1c468878a750e2223b2887c7090e0a57da553c56f0c36443a1dfd1c1077e0c7457d87eb154d443e96b8b478e0a29aa553c30d237e2d1c8e091df077e0c7457d91bb0fda478488790150172482497e858d154e47962268568a21f478467e91d68c4f189c88751e194a21c1452651dfa3820efc19291bca3af29043828a3ca3a328bc3828a2aa38326ec8e0831d15f54706861929d0fda47021e4c3c9079600328e0d4290fe92d1e5a389bb0656287a5a3c3bf168e0cac50b4b47877e1c145a351bfa67246e419783bea37b57a44e751b993321c144ca51b58da214ec3d651b3948e46c65ea8a70a3431ca494d519b89fe115a8b9c6d501c9428e36780e4a06b51dc4e04f778da60acc66ed0850f6131e63fb831913ea0bac189831f1fe62704049898685a3069c1684bed833e071a1ffcf7707fe428a2ccc59917d931863ea8bf2901f16a4562464f8d861fda304d1730c9d0fce5048e5100463a5a1bdc80b13fe3bf49a685fd1016281c419880f0f720dec1f9860920ce530426b88a9015e3a1450048a98bfa53ba304c5fd140e203c3e087b9086a22a430489c119ba2e5a454c6ff015e31e450043f39dfa4d342fe8a071066203c3dc83f318c240d21f9c5fd016e530457784d729dd0dee2fe858d0b5e54bc7dd898709ae02dc57794ee859b05341f982cd06f514d601088a90a690f361e683370839463e5a2839512cd462e06f8a06a2f7323450051738046203a8b6cc8d140545ae35b8d00a2c727a435b89eea2b3405c77b513b80ea400281bc035025a027a818c7db2061370e01190368c231f44308474f8fb61d3a5eecbdd151d1f7e3ef8dc28f0f15443c350f9a62a579a337d3730cdd0b463ed82d099a3008c6684d31804634c246bc02711ad35e66bc8e50801f1f6c0075093827258aa83bd3fb109541063aa8ed49b0b1f446c24fab80464a6209fc7d5000102ce3b386f480e702cc0394133826601ca096c12d00e504e609c807281c3038403940a9815201ca056c0ad00e502ae0558072818304fc039409b813601ca048c09100e5005600a80c0828f00540a34143802a050a073c01501cd004e00981469d93004c0a140eb802603aa750c32f0fed38364ce8d5f937648ec5194b49804e1fe2567cacd0fee1acc4dc4891a2fa2672128c251015e1c6c38987e5112229ba128c71b14aa09444ce871315162a043558acf2352287a567c71b0e262954128899d0b3a2a2c54090170e3a1aac9c08ae526ae4dcc05d93ce84a31c6c3898a8b15021aac80b94291692094457287fd26e60c74567425196921c6ca14871315162a04355825096931c6c4f887130e3602bc53787e711212b3e76489ba9187010456748ab948a200c51c488f94c6) (ReplayFast.packedGroup 6 0x48e691c82e8a49f057c011924f038a2c64031850309fe20848eb8672a49f0c341709239a15656d291ad233216e42ac904918d2b6948ce18682e28fc3596c01182c9064a4f444de87e1148e48a68d685ff03822d1441047e1886a008c54787ed0fc1486eb2d8f639632008c2fe8a47004e29c4aea902b137a3d8c4ec51d78d960392597c13d165d339636980e49913204c1cb93292a52147a410c6c7151a04d435b86591b4a29c497e8d851a0216bc7d88a35148e267ca4184fd8fda504209acda50d8e2a345388a7b026a1bfc41084fd15fe304c54189bd15ca2b342d78fb1064a267ca4189d8986716cc0958fc30ad22e54021807300c611b48eb44fd94f62a3c5468da509fa291a3cec099013d13f6538879d09f92a7e1e18d4511af135c7c34821951a369439cc86d14e113f66808bd519ea1b1454189bd1aee1fac9e8413594f604d446b8da5151a29c44368a8f1b4a48a209aca7b11ae36943638a8d0bbe32242ec8a9f146a367c410813509fa1ce2410c5630b1a208227ec0610bb229ec46b85df1912158c54f8a350b723f0c6cf856b0d8e13dc27e916719ca174c6118f730a4a382c9884c2390f6036c2e94a9f94f6176446b85df0ac616346d28d5915191ce633995fb0e71235e5478da5151a1e7621a8a710f3a1144436c94f14691e765388a4711ae33d43f48a828d8f2a345388a210d8e36943ce8a35153e21b46198a7b243611442ec8a47151e38f47688a65254e2ca40578c22a4372a3c6d28b9315ca0c8c195921aa45338f440a8a65254e367c057867298672a34363879d146a21b46198a2090db29c42c685af0b423ec44cf8a47245229ec91a844d24664f9c565830d10da469291ac12b246753d4565522988a2499c0958a8313b253d47044a9f8f3a28d43638a8f151a29c437f870b14f62a7c2d785a11f62267c5238451176e04ac35094f512152a7e547870b14f61bfc51a8da514e22a7c5238c230fe9367e36680e498471a8436289bd200248a254fca8f0e1629ec37f8da510432bfc54f479d8d8e3694546894f14e11b1e4308a8d14e248cc3ce8a351b0a288453d80071042308ca0f8d87148e1c142b580bb0d8e2dfc6cf89bc984716ac1648c232435427e3828efe9043361c523870508a63ce240ec0bb16fd1e7691982c9144221845468a71104248d453d8b8b004e291c2d0923920223ce4305815f19ea2a0c3ce909f165225cc40e479d8f3a486a91cca7b0e5e113c6288cf515052e2e22887050ad602ec5bf8b8b106148d69198861246a291c1ff8a470cb229c49ca8435246e16bc7d8812b133d48dea7d8a8ca46b2a3435b93a6904348cc4308a8d14e220848b78a7b22d6291a919ca8d14e22764a7a9585148e1f543fc87f7159616342d586a114f648be8b08a34a45353d4ac250bfa17e209a738c16102ba39c426f809ea44302b42b4521d802e46d290bc5fd105d480e136815d00c51d6e3ad86f7047a4aaa354c6a90c6547fe530861714d947de22784c4a3e3250c03e8f9c893f127c08e51edaafa1c6ca7286731f3a113c222807d128646d28f0c0b9202a15a422690b6a3af13ec25e51d199a24f748d651c181722a9a1b8c81306e227ca8dfce4d0ef546f60568566a3732c5c7b2437194422a3c4de8a7b035e0dc28dac6f70df6148c27051ab9db21dea8a4c35d07aa0f4c00650a1941a41b44ef50978fda27ca363c6c71441420e46c89e8a07702ac04f4fb98a4a1a7a7b6c6150c993ca66f890ab04d640ca74fca8115161d045434def86620b8ca6084df09ae4cfc0394d9ba8922a0214dc9e7053629c26c5c7550ded31a681e809e9887196476f86a504362a0a619ca8f191a34fc5c3ca830fd627ca59bcb37214e175c2ed852100192cde09e8b36926724cc53687eb18652d1e36a8c4281630e5c05882e095f73dcc22c4add865e47da553c2e5038a2e1c1714aa58f9e1f443ea8a1f142e227c4e14a938c2a186c6cd476b8d823bccb10813d0ed5227e44f87059be20e74382489f913e28165bf891381760e7c850489f913e211c9df489f8ad6211e22991688e0b37c40e2870505cd1f5e22586788e0b37c40e2860716fe158433c459fa0ca167c6f885fd103e0714549459f978a350c5bf43158b3e268406489d10d6626fc4e183151ed21fea2cfc59f137e1ef438289d91ed21f9456e470598d2167e38289d7019227444d0802301ca27642cf8fa122461cfc38a87d7283a4af4abe47d78d664d82382c9a1019227443599374819303244c189bf0fd2273446c89c88dcf1b147db872513a903264df89c3062a272c37389bf1306032401189d91386362c38246e78fd227222cfc8330b3e1b9c41c47059ed25992373c7b90ffe20244eb89cb1306270c4df912f15ae336cb3289cf0d92271c2c68f6d1389102e419840a8beb077c44f4553838208c2205c9d1207626fa113c29128b1022e3eb808a809f204c1138aa5168e013c2cb87e523c1013e0278813044e2a9420587e715f5141e1a09082877b154c0854227877a475c11385a1168d089e0278227077a475c4098d3f15f62d1c1f78aa6877b013c11385f523a20ef438291bb0a0e2e4c186832d064646e48de85b90dcd141e38285070d4a29d454d87ed009e089c283881318e62bea384c46d1e511c1602782270f9e17d48e8881312161fd418683bf065a0c8c2c691b9237a))))) (q (q (q (ReplayFast.packedGroup 6 0x178c3ad84ea91db0ea44bc87cf00ca019c0258069009201346f788e906562b321d4c97d00ca019c0258069009201346f788e912ca0ea44a888ed128a0c9470448eda27e1d6c2ef84ea87533c444a2832b00ca019c0258069009201346f788e90d663e240d383fb225e25a40328067009601a4024804d1bde23a404383a911da1d047ff4f1180ca019c0258069009201346f78b1111d13b4630b91c28f131d143c44ead810a020c1d783f89c73110c2b14e05804e1f3c3ea897b12f22514392870522d137be3f187e912fa25744b28083010e165c8354d39921625e2668c7d51f79163e2d285b10b1d31f64a8875b12c90fee1b3839707f62542621c04f10291d6e2d085ab0b5e165c4ac89550eb624f256fc9590bde13aa54fca9f12892b763898d8a953f1f6c7de491f8fd22572106d57d041a40ac38d867329ca47b427993f31be245a2106cf57041922e65b788b48eb7520c4ae44fd89fa25522c7c959017224f227ec5ab12c91256040808709290bc62c788b90f9e247c17884fd14f60d6ca6487f489fb06dcada42f1923e1f3c3ad8a5705e229ec1ad84fc85e322e417895b48eb70bc445c87cf0eb60d6cada8a7a8eb715bca36435b98861adc54642f19026208445c82f129ca135c1ad88cf123e27642c787cf05662a7c02e81c104da1d6c53d800d188645446cc93430fed2a7e2c7821b150633944ec88b906b6340c3e781cd00c6446454f8add133e2b7c94c87f927a230ae314809e95bf46842b38a350b1a303a56ecfe317b24354523858d245d2a7e69180a92ab1247e2c788b906b6340c1788813153e247c0df94e509ae482403b8063207a44642eb81630c263eac0c48a710bb2192248fc8131042163c19e891f07260b8248fc8b90b1e2f9c53d821b15061a9454f82f1123e459254fc58f067a22e440981b510423394159821b17ce08bc5418a7b03461a9437d891f89ae01dc54f458f902620844de88b90b1e1d5437b891f13b2248c69c86a10cea3b7a48fc58f11721d5437a84d70dee31f41ad8d0305e2204c9048add00ba0ac4548823d001a415c8a894c3030605e48ef809f15be106c0558331123d2b762c788b90eaa1bd426b86f706b6340c9558add18562a7c81e86a11dbe068433a4c2b8eaa4aac37a84d71a0631f461594272232175c04f87e9020d2b769049139245602ec17385670fd23f2c435458f937a0d6c45c82f10f9e2a0c3598d3913b2163c6f78add09ae334256ec9bd0d66018c90493cd245602ec173899f1856509c56e8f2b039137be4de8a830d662a7a668c87b284e4592615c063241204c40c88162953f1f3c54f458f85e226f454186b31a7227641ad87cf0b1e2a7e94c87f48b1f01844de86b3241237bc89c947886b722e41788a0b102607c453d835b153e17fc8d685fb15be2a0c072858f185615844de93d51c0a482486389f295bf282c10d875527aa1bdc3ad8a91280e48244a18ade8b1f2a7c8d685fb03e229ec1ad88b905e2282c4098a8301ca30ac4de93d51c0a27cc198932b284606e42c7807298570ac46218c2b24120cf40df9329281654747884c2b8f9e242ca3893d0953f07c453d835b1886204c94c92fc91733ab43e786ff18561bfc1788a0b28a20d6c45c80af14f6310c40991b0917302bc53d8c431cda204c05d88b90acd0d6e409882085e32a7c37f8ead0f9e0bc412483c31c720d72178ca9f10260bc47c3871710410bc654f86ff1d5a204c1e2924109ba0bc449386fd06aa0d6c59b85df235a3b42178ca9f10260bc44104a9f953e291c4098a7119a220828d8cfab25f93ab68d88a47102634649538ead14e220848e88cd199a229ec6218d0099a307c4aba960919a2490426b83c51f0d47462d080af14f6310c59451b1902634649538ead153e208473685ff026e0e1459b4b2f867a2f4254fca9f2362135c26e91dd165e00328d8d0bb23a146860578d9f176d3d8e09b8b3699a342ec6684b458a2e3e7247fc6d921891f862908f9d0cf1119603e807908c91ca636990c48d6b008c48e41f191fe07c401186b50fc229c44108729004648e45474b1983860d9c75a48ff83e2008c6d28a8f0fc226f453888ff17261fdc5ea85ab0d66291c51a8aff150523fe0f880231b4a2a3c2ef91b08d6b008c0f887e101ca1b2c3678da5151a0b465f989bc83e307c47b187eb01c907c601189f303e22a0c07282d1151e17f458c86032466009c0e0940313790b46168802303e22a0c0118a8d10261f846d28acc85a3008c3f082d113b256fc8d691b285a3008c3f08c29004607c454189f3235a46843948a35137a1ad460c41f1804627cc3f081f1144229c436386cb1ec62a3c91a89d92b0a0afc1ba8a470bfe0b445a24729a35a17fc47f41f18e5248d490d81f0a46b008c53887e1151e208436595bf235a48e28d8c02324691ca601189d923621f544de8729151a1b14a084729a362008c61a8a8f23ae1f84538931f0e5248e65ea8a46a46b1bfc057934110291ca68d685ff2bf61ca41c18b4508964e8c914c26101820d8a8d8c0230d9e46c42fe9228a363008c36795d5151e291c3f091b0a467486c5bf867a8fc31f84011923313b248d485180af0dfe57549a08a8f0faa30aa3f0c0232466276491a95b503822c6485187e10ce548d619289bca4670c34011924f2472071458c882123ae48cc91a90ab2aa5) (ReplayFast.packedGroup 6 0x87e0328067009601a4024804d11d2080c4a086b1043e25743f2897d010a25d423189451bde34e44a88ccf0f9e1f444bc8e0312d134e604289750d6200e45be8d389bdf080c4a0802712b2333c2d289511bde25a44b0c6d92b49118e35883fb8072301a10fc06500ce012c0348049009a23a42cd846281031fa44ae821f12aa166c040421f892a252407c894d0fc625f41db80391e56080c4a086d50fd22574788859d1c0a24f44ba91b7017903e607c83ad07f625844a883c712fa087c4ba808512da3c463f48f10843f03e41fd83ad12c2254410f897916fa009c7ab4f11810225724b0c03926750fee90389610fd20fea4b0c58d04062504034806700ca0134024804b11d225844a889650b5625543c48adf199e1a94afb4ccf892a2b5c4a4496180ca019c02580690092013447480f9078e25f4042897512ca080c4a082b30b5616bc4aa88ed927a13ae1a18cb281f301a40338065009a012402580f911da23a42758f110b1a1e241018941199e02144ba86dd00721fdc352896922c2481a3c4c2031282009c3e88adf12d1021604280870d561e22275c06500ce012c0348049009a23a401c8f2b007213acac1893d12c225a2476c0f91e221fa44ae88ed12ea3814040c08109d624f2702c03904062504034806700ca0134024804b0b1a164c4ac8adf159657da476c7e912ba38144768f569c0b1f4470289689e2300e47888f2ba6762542788c96512aa16ac10f8979007213f442d8bcd12e913f61c38053177220a210fc7cf1ead03e607c8f11043e13f2788d20701f1087e24a894901f2333c1d989510b1a00e4101894100d2019c032804d0092012c56f95f7043e25e45be8acb12e9087e025804d00ca019c03480490406250407c858d15be57dc24a8949199e0ecc4a889650b5e165c49e895d06861fa4474827b043e25d2667c97d0fca0fea56fc6db22c1258610189411c162f644a244eb807201a40338065009a012402587f909d61f44afb47b78266018a275c039040625043fc87fd0faa1a84b39894481f313ac4be8ccf0fca25743db896481072d048ec4081892a252401c8081010603e2275c495129201a40338065009a020c024808700960ecc4a889650c9a13ac3098f110c2e177c4ae89610fd203942eb81370ba623a456f8d892bfd2b7e2e985d7026e080c4a08adf12d256d4b0081c12abd2b7e01c9582892b3cac4a287d515be3d5a231c6b108c612527abc0390ff13cae56f80390ffa1a84101894106662b7c01c87f90fa246744b44f118c2a186c6674def8072373a6efc3332b452b7e3f683fb91da257201cc9650072254418c894915be00e44a8831912920fec6ef47b78106021c7b643fb92ca020c04383fb20d625723adc80710750fee01c895106320fea0ffc7b9107100e61868203128201a40338065009a0124025803912ea37bc4bc87b710ae25f43ad8f1112920c4c18f8945127a3cac3a2896d03fe53ecafb4f118406250478887f50faa1f444a289691e47070c54f475b92ca165c3ad895d128a0c4c1fd4def807225d44b28def128a0c4c4a48f1115be446a6f7c203128200e44ba89650eb6318c4b481c3061a446c35090b48f6f00e418687b7128a0e5c8848c248f6f1edc4b24ddf8fce25f201cc965007225143dbc3131292377c3f387b712f9377e7918adf8b2e377a3dbc61b1bbd00e64b2820312821d6c01c87b712920c7c49e809312aa214c4bc911b1f121af405a8395252e25a2429c859072e2e9c42947b78fce00e601c893d063e25246f7820312820c3401c893d063e25243db897912ca1d6c034806700ca0134024804b15be178c4b08ce5233a44f4afb4adf89d625923dbc2b32afe0e5c42d8bf9084a0f2c922403992ca1d6c101894105660c3401c894915be25e454f957f072e437c42d8bf9037e02e45d983c9279a009c29c87b695bf080c4a0809312aa1d6c56f805f1f12446a56fc20312821d6c03b8ade807325f44b28f570406250404989550eb60c341758fbd241200e44bc911b0d7a3e244b481c312cd00e6159885b17f21094a1b8195032614fc01c8bb3248d3ef64be89651eae0bac1018941012625543ad82b3061a017c7c4911b12f20e5c42d872b083a10949459437032613ec92380389f13080c4a086a10d7a25a439a90009eaf080c4a0809312aa01a40338065009a01240258e0b1b0a57da3dbcc0b0f6d3cae1018941012625543618fd89e231aac6f7c7eb12d931f615694ea87530ab40ee94ea8407080c4ae83a911db165c4b243a9840625741d48083010e41ac4b2420384060c741fdc7ed1291080e0328067009601a4024804d1bde23a43598d3912ca23b44a283fb00ca019c0258069009201346f788e9010a0204359820303a625247c481a705c20cd4821893c953f0e5c99448ed8faa23b21d4c3a9128a1f5454f8951065623b60328067009601a4024804d1bde2efc47443a9953e2544195897d075225d4476897910aa0194033804b00d201240268def11d21acc8fa8bbd804e1fda54fc97d075225d4476897910aa2a7c1868325065e251449e8bbd072e483c4144a9f91da25e41d4897516fa25644b285a1004e0194033804b00d201240268def0cca23a2476c7cf00ca019c0258069009201346f788e90d661fdc3fa8325065631f44a243a9875225e454f83a912f2333c476895112ca)) (q (ReplayFast.packedGroup 6 0x24d41c690c100b2167c43544638d1a241418c8921005e00b414c83b31272349c23143fb8d1a241418c88fd0f1223e41fd868d120a0c64017802d0f7e0bd23c4c68d120a0c643c48935124215e614089291a4e15e23c4c8d31272008c48e87891202125401892771242358c48c48d38d1a2414017802d11a520760138e8490230c7c35a480f850224a436987eb120a0c4c48087bb8386463a35ac7eb120919a63f58d708b6307ecadf93cc892b0a0449484950af31fa448c449790ae440224ac49512290bde01680310af2354c30d86b512710a0614082f70f76009c3e787d50fa224d44808925171624443588cba88c71f9448c43fb9d12248217bc49712320bdc3f2893885ef0fec346890508c623e418f82f688c71a34482802f00620bdc1898319063a240448688fd012625844928eeb0cd10bde2d8802f1bca24943468905005a0bdc89b83b308c624022bdc5ab1241118e4b0890c850324844078463124a0a042bd88111202125c48c8cf5122a16cc2a794830e0a23e449a85af1ea1203e140881d122216ac7924281903a00bc01882810af624c442d89350f9e20744088901123e23a4488880f038a24f44768445089e114403193cd1e3607cc5ed48ed9022240440781bd038a23a4488857b12c2248440e849711da246249ec8111202203c0de81c511d224442bd89611242207424b89192412113c476cc331a022452407c8e9122215ec4088901101e23b248fc57b1262216c49a87cf1242207436b8e5b122123b640889010af6216c49a87cf103a471c17048e98af6216c49a87cf1242396c40ec57b1022240435086ab0d621acc3528931122223f449281c3067a2d9c407d2090d171c9c73f457b90222404486857b126a1a3448283191bca249434586ab0d6624c470188fc8d1724343468905063200bc01887f70f761a2a1fdc3fb1261118e017803108c515ee4868497123215ec407881d1229234e1d98298903b5614490480f8f9e125c48c881d1bca203c492481d921a15ee18c857a901f1fdc3fc86a10d6216344074811892e246440883130af520463c4890d0faa2b34498885b124224d46f289250faa1fe43fb8bd50b1a16ac3508915101f45844884789864635c4346c4971cd116c65df88fc8b1f2c5c1258d0a8af71fb448244958ade1252275c1a9038237c224bc497123a152c01680310af618544904497805a00c401189391242165c6cb44958b26234a231c6a50cd10fee01780310d561a32140c6691249085e1928200840727842c989e281f3446404f40879d2e204453140818a9a2732034c6a10ce62a72033c24b048604e409784d500c5019603c807b22923f1a028cb410de9013636e90c48097064c82586e08093104c11a823703be468a01fc43f1a41006e01c801b00a200fa01cc04b009a01940338069009200e4afb80810d4a25b44b287d111da247a040c04b009a01940338069009200e4afb87d108c500e601c8203128201a40338065009a0124025828112ea021c07c88e901021b6c5db802715990206101894112aa0fec4a281c3050225d40328067009601a4024804d01f223a435580870102400433c8217086a125424b43fb850225d40328067009601a4024804d01f223a401c8e0881f3021c14089750072080c4a08973128a1f5407c864f12a903e61018941010e25cc4a287d50fd21e22043c039010e25143ea87f9050225d41fd86c312aa03e44b6858d0fd225742c984ea87f7021c1fd894488c700e43fb40f9810e25143ea828101f225d2043c28112ea080c4a0806900ce019402680490096021c4a8833d08c63d5c24a895501263c1407c88e8892b080c4a081c30b1e0b92231c2031282021c4a8833d0386009c3e782e5103a25e2043c08103a212544a48039010e37644a64087840625040e18039010e25c438e9017216e118c4b38959101e24f2043c20312821bfc1408975010e16c44ac896912da1b3cb398cdb127925a6355906e8b631bfc140897504062504034806700ca013402480870096118c2808d7711d23a3c8374463840625040e19027127a0a044ba80811d6e42e405d821716fe19dc4bc84510f9e25542d88d58850300e44b282812b0a2562140c28112a2118c4be89690f9e1f544bc89450e4a1c1464d496992ca0a044a8846312fa23b43f2895c8503259410189410db20a0442d89790f9e3c44476895912ba25a493089548503259401c8e0512f21f3c476895d05021cd4788895918923ab2795c1370bad31262d98c489e2300e45ea42818406250436c8081092a431414086990cea06dc0fa4ead9a0a2552702c20312821b643929099188237be5b788289a73009cb324ccf8e0a15ac229901105cd25a62d58f5691db165c7ab478992ba00e43fc805b0b1a13ae933895888c712544a4803907664cea10fc2b309d503e601c8acc810b1b6c55d408180d2019c032804d0092012c07c894d010223a410f8955010a25f423189510f12009c3e787d50fa225e44a2896910ae2e2a3c4c0390fee1f944ae80390d421a944b487f900b616348b0895888c712544a480391d59021607c894d092a252401c83b71e560194033804b00d20124026808111d2087c4aa849510661fbc2318959004e02144ba80390406250415987f90b5223b2231c203128200e4034806700ca0134024804b0b662b7c3c48cef2bed) (q (ReplayFast.packedGroup 6 0x4f4b15468f827a06147fd868f123a57ec0728185027a3fec347891d2bf6428c2b483d5078a175c48a818102ee1fa44608c7b1231247609e81851ff60604b2d936b08961bbc9d1809e9233156c46085be8d1f04f41ea83c5030a175c7fd89150aba1584afd80e50d9a1a3c8518047068a317a347c13d1ff6175c2b095fb0aba17fc6c690750d1e24ba48ac5fb2c8a071485c8cd90ac2428c33b49118ba621ec282800d0a6e3b2a486c0c10bb52426011802726e617f49714587a1c6027a144c00d00da0a242c347db837a3fe2342c7db0d09166650b859914cd24168688de901723fd48d2490185be0b6c11b48fda2e2271247cc6051be22dbc3988828853f13fc684425984b20a7a451ca5502162722166c1b92a0500e601c82cc805700ac01c88a2800700ac01c800284bb00e412e4297805600e414b40cb807200ac065429f80560a7a094c02b007204a21bfc03906fd007e0158039003d23b601c802b1e5d21de0158876800b00ac0024881805600e4440487d807200ac43e4869807221a2439c03910e51d3e01c802b0e9d23a67e88c2310f6174c28d8ea71c2e1eb4135947491a71e3c76a488b8bf62e7a408c9b5136609ec4dc480f942a2a4c50848058b1a2a648688e908d53593c7a989b28cd34a746218a1f13e246ec56b45b1871a402431944bb8bbe34421f9c6dd09750bde91b8a7a8063008c1cb88570d5100b617b9483005a2ef43349209012600b417b94830b6207ec0184087810e0fca018c2f7290619a43f480310d8a1e4e3598a7e8d6b254c5474669867e0b84334806105ee520c013802d01260cfc35a81c90fd2113c2aa846d086607ec27b85788f13064c06c811e8d6b06f417b9483005a024c2d8466985ee520c013802d01260cfc3f482e10cd24f32346c099023d19a60e282528b63009c2d8465d80fa50dc6a745b18fd2094a2bdc9b120c629b22bcc0690fed125e42c8023067e0e045bd83c7092e34a40c981431d92155605582e28a6709fc72244e99d2e206224bc381213912568c18a5289271fec47589b916ca29da20bc7f917ee2a6a1fdc4e90a650e4e403905925de20ea17bc02d042e0a0214ccac90f250a0654c8b48842f16e40e3c0b92272479490440d3804e034c096c9ad17e6294a069c02700b61fdc4d586c5148500be3ff8cb4805b034c89c802d063a279c4f085a1004e00ba069c02d063a279c1b38381072e0e4c4f887cf01a6374416b89e481a700b418e839713e21f3c04983811fe620141b38c53103100be6808c810d421b144f485b113dd00b6049802d13564de4049802d1356034c01789bb16520cfc0498c25014226cc01686b7137230d4096402f8126034c4d1802d038e2a540178217135d00be04989ab22fe00ba10bc0930fd226b43f18dd7137900be0498027004626f46d889b31356009c32e802f1fc215520e3c093111626ca096c9b11356009c4d78f0d1945034e04980d3005a0cfc17082e3037a071405593cd03f626e44d5802716522b9435089b518820a9c08a8ebe81a700b4018c093072e26ec1c089a5100a0d9c4d5802722fe2062017c7e9237500b6049833f0b7202e46f49139184a26941b392091376201422687cf207215b2015c02d121a00ac01780310d1a241418e831f11fa024c47c4031805e0a0435a8928805f248414c8579126900ae14c89350f9e00b44868495050224a4488802b025a240403a88fd0d9200c44888281125200ac016890d092a04b4480807511fa1b240178931053224d43e7830d065e0c7447c890521623ba40699279183a2462096c281125219a41408497125100c62bd87fa805f0a6449a87cf005e2442015c299126a1f3c488802b005f253c490402b926200ac48889211b0a2492015c911050224a401580310d9637e43398435124216ac0178e5f042e04b42968492825b24842d58495050224a43658673089637e44bd802d121a1e243d687b105ee0acc20b80631e36071a017c911124216ac1fd8495050224a43658673089637e44bd802d121a01ec7a48789042e00bc480812d1ded00be0d3802d121a125410b802f11fa0704031812d832204b23c4c28112521b2c24a897b053224d4016890d2412477431f890112121d749ea8b9317b21e2210bc1a7036e06f447e802f120104b6691812d02c500be017802b0d92085a1fdc495050224a436586730ac2156c407891107f62482407c02d121a12541868aa712020c9419388fd0f13203c47c43fb8b560a645c9893485ef24842d5828112521b2cadf81c1120223f41928bfe853300b44868495050224a414c82f715fe0fec498846390b625ec3658b6f2ac620c41588df087f7248414089290532125417b8aff122216ac3618f2485ef248414c802d121a125414089290dfe1c9438d8931125a0fec42b89390e861e2493384630b1a0bda3c4c9110d8631da231c49512320a0449486cd24c10fee14c802d121a1cbc5b784950e6237c44154299805a243424a829907f623f41978325063a23e448090e712090fee140892907f623e423186b59202125e18986b488c71254016890d050224a41cb8075092e49dc6f487eb242e24e448c8909120a34dc48e43fb850220444944299924a00b4486849516fa2b2c498402d892a00bc016868d120a0c641fd81f7124235c414c82f5191e24041d687bf12123a2447c80b908c6) (ReplayFast.packedGroup 6 0x354087928f018207640f680710422085417182e106161fac2af81bd037206d491f83d30c1a039415a8467211e146c145c7b107250a265ef8e80842b0f041988e410615084607180d5021e4a3c0608023026e184c9a082690422085414382892a960b9c170807d0a5214942af828b0d3e434c1d68405080e385c41d882085170bfc349950308cd0a260cf81b90342018c1ae8501247e0f0c0818fb900190a1e0da8b2e842b076401187ee8423038c06a810f251e03040ec8023026e0854122835d16ae0842141c9950b3a2932108c07d04d201b401187ef26d206e4031844d0a0211f4108421584d2008c00683e91f8e14a42928e41047e018c28087ef0423040c34f41ed804637a405c809d05ce3acc0d08fc683b3038c087927923be038c06a810f251e0304122835d078618ac1349149026e15fc3f49369051203940dc81b5253a018c847831b05163aa4249410fa35a17ec2e68389042103560718269021e035431585290a3614840ec81ed235a17ec2e68211ac8a546c03941ed80fa038c01190230ad64b3448680b903da084407286d10d261ccc48882cd0ee5084625f8043036a0b8475a8215223d07b60de81ec83b3008c06a85210a3618ac13480e3021e0e2485b8381235a459c282885f0ad64b34486835905be06940ec873303db367c33b41d98a3614a403e82931c2e12fc108923c81ab09a400680d5219e15fc8538563071246b206ac26901a9043e01185250b063acc00640e3804609a4071810f08963b3c0068eb30afe160c6da410f81c6005c08781d9017207b42fd84470ad507b605c8de904d2008cade9645171217341f492791d65076608780e304d207640f686ad0203163456181011b6907b60f681d9021e4a7400b8443088e0114ade90b704760d74146828326c21a8465e86a883db008c0ec810f01c6184c00b934104d2003476785290a36217c22395bd216e3f1c72e825f0f66466441041d9821e4a740718017004609a40ec800d23be3b3c29485251d221fbc22395bd00ee07b434f82ff04de319485941d98702008c1e190a706ba04dc11d8063088e433c759410f84d21fb408783c1070237a4198932906ba455c143830a821f038c13487eb01ca1fb401181d9001a3b3c42f810f088623a41c9ca9d104252447e78d8509010a1e1438e60868f323474a428b8046217c1a38e5705162d5a1a3c2a9188907660118eb281c709a41a380e303b246b42e78393021d0766711961f07120034b039148821f008c2ef91ad07120274087833328c5043e94e8479218626ec750899c81c7005c1348023021e174c2ef91ad07120e4c0ec85610ab610b45c482e71ebe0eb40d381bf020649b4071869f0e7e397c41084a525bd038e9a087ef0cd2162c6f480e283b3043c0ec843288f34a749a08c4286531a5454041d9821e174c8d683930712008c2fd85df04d20ca423c87ef03b211b423b835d0a7e00341d6828307860a4442f87b50d8e0be4252851e88f30ca41c9929d0712008c9a082692cda595c23c853f04760d7414183c310be30ec3999401037e310c65f4393889657ec79683298d220392087c34704d23df426c85cf09a610c46e09607216e0d741e1802305220a0c1d6856b0ac64d0408787e91f86217c072853f0f6a0ff4363410f8172008c3f78291051a1a7c01183ad2682008c2df810f05261b1c41d883907262c2c40792ef1f1a0ca44cc434784d23fec2ee8389214e3df2134c02300f204f43478117002e0d1c38782691f4e06140c083d50bae3fec2f985df0bfa17ec9a096450aba02e42c5929d1886312a134c70f022e005c09e82690bfa46242eb466fa3b21cb4417426980461c3c9a083470d1e471408b8017027a01e442f866f23be175c7fd85f30bbe17ecb0687e9162a0394134818106c6162c72e825f123d09a6387866f0d1e0d1c011813d00f2477c2f985d70bbe1fa40728b151ff6217c9a091c504c609a413892a90b16247e3d7858d0b6a4d7c40a93f08e1f045cad584df10f646b412193dd04e240fa337c117002e04f403c866f07aa3e9a337c02326820d1c34791c5022e005c09e80791f4e06142eb85df18864bcc4209376868f045c00b813d00f20f141a38fa68a5f274c18989ec868f0f1408b813d09be21ec8b391ad0486199a13ac13d00f240141af8fa71ce20eaa08bc13d04ea175c2fe868f1ff6008c80283c5022e090c032826d21560eb437b873f068e06940e8869906e21294540929f14f10dc653d929f15050d1e08b813d04ea3fec12185d7004640141e2806521561bdc39f83d50bfa1a3c1c4826904da06041d68079013e1574056852f0fd2370c0fa9447068e0c5433784a506e114be01187ef1896362c25286c684eb045c0c281831136246443d411780f609d40c2889b10f6138c02f813d06ca424c0d081a30a5e008c09e928f0ac616342b5862f0306061408b870f171a02e416d830b189624568fe8b92822f008c09e928f0ac615ac3178183030a1a3c6c681170b72045418587ef123e2454119491f9e021aa4a0e87f6922b008c1b3868f122a1b4c25992a70f9e4e1248ac13d251e3c0448a491d9802158a48ac5630b1a35b2347c13d00f61a3c48a900506ca46b47fd887b03062464271909309ee0684ada4919827a0d7c80284d70d8239c40314915922a1bbc5808d03048646b248ac0170d1e)))) (q (q (ReplayFast.packedGroup 6 0x299c30285df283a03542e1821114ee0a2413c828d29063444515428d8fa229dca0e8027132a3a74145c077136623ac64242898fa2084406a85c304b609e63f2873c84b709143f28ff6848b1f4453b941d004e20cc65b886107fe29d2108c7d1004e062ca0e86052022177c06a85c324d229ec39e81a50421079e0f38a6684231f4453380d50f7a228410841e7932a3a7467941a596fa009a0c5c0d50b86009c0d281e703162df43e8941d227e009c93c873d1d3a1f44a0e913f14f629dc013825b13d255fc05d824484b71f44a0e913f14f61ee441d87d1283a009c93c8995063e44fc53d83ad076e28045c68d8908ce16cc0ffc8b30ff9062e3e8941d004e079c93c8995142e062c74e832d117e1ff20c5c7d104f227a4a0e802703ce49e44ca8a17065a069447280d50faa1f3c5d9871524d2052453a8a6714f613240c581ff07660d3c1fb83f904b60dfa13cc7ed03cd091657795de842b3a743fe41e781aa170c3e88f210fa229340d2941d01aa170c01381e7071a085489c8a67132a420c1c690c92afe49241e0932915de424476290c0842b079ca0e87d1149a069406a82451fee299c10a899511b21f9c4f44215871a0852122c245283a0e34415883310c10916a0e838d10561f4452680270e562ecc42a8baf017629ec75b8245132a16644f4833310d60bec8604245842a50720f3d41d048a3fdc89f81a501aa009c13c91f51e72140477f87d10506079a13cc7d1283a09147fb913f01aa215454d81e78fa2285c526941d0b86009c3de827927ce26545e1832d03cd09e651588b318ae1ff453983190fd627a2122c7d1034a50741228a010f7220ec4a9949b2afe27a2122c7d1283a009c05d8aef17663dfa10ac02701724f9c2b582e726ba42241378017039108463e89317140107fe06a87d1140200cc50b41a5a83a03542e187d1004e20bc8b48397142e06942e28f2124f23fc44ca8a2b14ce1cf464d85ad14ed06963e8941d105e0e5c5e281a50922526c3f38ff683cf44443fe41a58fa250744178397142e2f1450093c1034a1f44a0e882f072e285c1b391691936299c3e8941d004e079c223844d145622cc2d59135132a02e43fe830d06560c6417289b313d206d461541e7a83a1f44013856b017236a44ca41a58fa25074417839706ce2f1450087bf0f72049c0d28ff70fce12441a941a594021efc3dc821081ab1f543e884c7004e1efc3dc80d5034a079c01185fd242e176c1b3812703fe507453d8bc5072e2804108d49b06a507fe01385fd0bb6174c309887b03da07fc229850520ce307c28d8f730b6a036a0ffc02313b2009c2fe9217265a47644b541ed804e45a422981ec83cf069406a87d50fa2131c4e58a5b03ce07b601387050ad602ec77b8679038a06f416f806300e620c42828f2d0f4e128c28c854283cf03543ea89cb034a009c3e88a5b0e0a211a0d2c0d50faa1f4401381a51396296c3828a04834b1f543e784c7004e17f42e985db03ce2dfc057872502a212cc2b584510ce21fac0d287ed266d079e01384c70bfa176c2e9861300461f4453d81e7186a2ecc50b813719c228020f3c0270fa2008c53d84c70bfa174c3098a7703ce1c84aef41e78fa2009ca0e916f004629ec26385fd0bb6174c309886103ce09bc0318773026e55fc7ee8a0083cf17f464480bb20b503563e78a63098e03540f387cf0fa229e40578a8700464dcc01387bf0f7207b49ed86eb0e6a1c9c05d922b0ce23adc1738a0906ce0d420f6c02303fe36920f3c0270f9e1f4453c937303da174c06a8613004636943dc883a81ab008c6d287cf0fa229e49b98027075a079c10880d52932528c1988ee9042a17ec8d681c52655085601395b51dee0714b2d91d71b3e018c765850481ab0354347889b1a8a233c0064211804e174c0f6d1ad038a56d20f3c1e700461f3c3e88a79015e2a1c9b98da503da1cd49ed8db683db009c02f80bb245619c475b81ec83cf008c6d287cf0fa229e49b980270c26079c02f85ff017648ac795867103db4f0ca4c41e78c260eb40118da5004e1f3c3e88a7926e61cd42e985dd2156444c8d6885d25e604ac13582651c560d74210949883b31aac0f386550e8a1f3c82a81d883cf201c3a2850b106d07663e788070d561d140ec8cb70fea20543c2864507f5076635581d9100e1d14457883710fa05c44af41d9900e1d1413c9334834b02ec667410f8fd60be2081c1c306661a2c85c40e38e4e19ea06ac0e304d2008c08780d5251e03040ec90b707020d64229844d0a0213e408181e703da06943f687eb036a3acc753885f247a0e4a0f6c1a5253a06d416f85670b1a07ae55987f883cf03540ec90b708a64a74071810f03ce0c3416d8f7883cf079c07180d5021e4a3c060819f03b242dc280810308a64a74011838109f2113421a826905ca02e402281eb23be18ac3f48c1110be5524a488faf169e44f435d41eb80464fdc3f781df06362e4c62541e781c60354087928f0182067c0e881d9216e14040818023070213e4226845306ae09a43f681e703ba07acaa396110d4e4afc29487b110420a24a4841d981c60354087928f01820764170819f0519076601180e301aa043c94780c103b207b40388211042a04dc134833305260d743f5823f048a039403182b5001a114c226850109f214a4145429385f60842146c02301c6) (q (ReplayFast.packedGroup 6 0x9c41791d912f64b8a23cc6a308a601da231cd8d0ad510ae3928462824f0e5c09344058f7254521fdc6130baa3be21fccc3714350fde81f863c87eb1654a3d41a590ae009c0d28b7f0c0e30c21eec6db0c0e0f721efc6db1f8a31241eecb7f09d50ee605c8df110460e421d7d13f10ae43dc79443a180c232820c5c0271052062c413407f836a01fa1c9c3971d8e20ba1c8c34124e90dfe023902e86b301cc2b343578ed21bf21a9c81f27322bba1a8d04b013d0c6e86c8a5285ff59b403942fb8c0a1cac226930085cb02e49ae42db976620c46f882b120650a562cc89e884f316e413c424581725432094d5ef2ac622b429f40e388a6038a06ac26b0aa5025601387cf0fa202549b98a79025228cc06a86a10fe21b2436186b113762a2c54081c3052e25ec6fc89f10e6a01d405d8a1f1b463adc173804514120d9c1d783f5052a08c40e88d5c81ab02543e78a6f048a267406a89f1025228cc2d5831f0ff909163e7809501aa27c43e88a7926e6009c05c82db061a0c7412282e485b702543e781291466492c537428d8132047206ac0950f9e04a45198a6f0b561f4453c937301aa009c1468a1f05f602e497a82da85f7287c53785ab11210b6e61089ba859b02e419a85b5154d0a5e36c8ad0851b4dcc3e78a3314de16ac3e88a790b86009c1988ee90526114c14692f5052e25ec3f38c93232a009c3de812b1cb10a5e9b987cf0fa229e401383311dd20a4c14684530ad6177c97a85c31abe2674095888f2cb10a4e31c932a851b1f3c537828d0fce1f3c2e187eb0fda11ea146c7cf26e6009c05c87d114f20cc4774873517ce4652145c3dd07bd0a260ee9536842302ec9e1412982521f3c3e8809514f2009c228937314de084413c86a10cda1b6c8ca80b905ce42ac2b64279a2c2009a108c0950f9e04a43e88a79004e11449b980d50b8616342d985b9111e08447198ddf13764d5c3628a8b0ad602ec39a4245838626ea108c0d50b8602543e780270b66223c52a85b90252177c2ae90ab04221f3c537863b19bd084604a9373218e38ca0f3c0bb2572018a094c7cf012a009c3e88a7915fe2a049b980cb13761acc228812900c2079c0de8c3314aa084405c899d0b3a4d5a108c7cf26e6009c3e88a790196114457f8a8113761acc7a241e78f9e009c3e88a7908a219e2094c7cf0fa2025453c802708a219e43e780270fa229e457f8a8126e6032c4dd86b308a207140318e491729032e0e186db0351025604a80cb004e131c09440cb81961f544e641498b1a009c38290d11d51032e04a87d5098e009c06585970b5605245548ea9138a1c1493c4149804e16343ea84510a9e15a46f8870507723da44e482110159032e04a87d5098e009c06581e71392052422885b31f8a499c2b48df113a20ee410882451c222752122c027015a1aac3fe87ed222d08462368f2c829308443ea80cb098e035404a81e7139227140a482790c2e09144ec42798faa131c04a80cb03ce27140a489c904f2274c37a873f0faa1ee441b828a84f31f5426380950196079c4e482790faa276461b889484f31f5426380950196079c4e2814904222724122c1a510aa2754a958bcc829308443ea80cb098e035404a81e713921bfc5bf871b0e4a05244e989d509961324361828904f2215c1224289919a185c30c89d910ae270c14b878a84231f5406584c7012a079c4e4802704222dfc39286071f8a0a244e2428b8fca2762144c7d513aa1b0c0138607139220ac0ae839b0ace270c2da917d130509e64ea89d3196e2762108c8290faa032c263809503ce27241088027012a114c5b78bfb0d4209163f694f88423009c4138cfb1be107b61d08678824f009c382812683cf04a401340cb812a131c01380cb02531c140f680b3804e1c140594127816620c2065c4c7012a035430a87d5019604a44ec81271b6e1cfc37a8f9e824f009c5be87d5012a035430a80cb0252009c3de81e7105e37c409389d122e2271436b84eb13421b9c96341278faa009c6fc812703823edc4d041e78faa035430a8095098e009c3de821103ce114c282897b0a7a23f44e841e78faa079a108c0270c0a079e8ec8f9882531f5401387bd034a04a44ea8c9d193637c41368df913a245c44e281d58dae06a20d2c02710ae2d84414818b8c0a2dba094c7d5004e04a457f812702db1b0c4e241298faa270c3bf87bd0ae6117c01389d1156e45c496391a902522712065c0950f7a035430a85730856143c3ea8b7f0e5e05b45b78391138627040c587e30195062e3ea8f9882db1f5404a872513aa1c6c4e98b7f0f7a035430a857308be05b46bf89d882db1f5401386070ade20ac42b89c30fc62adc99b92c7235204a622886db0376260a093c7fd0fd62a82065c8cd13a2032c3f389be819f1144609805481672dfc4898026812b08443de87d104f22934013818b153603542e18f210aea15cc215850f283a079c05c80ed14ce069450b8df104ae181480886070bbe131c3dc85c9024e0254b228a010bca033c2648a7515de02cc9ae809d2301033e0b688e5025257dc4398879019e0c640ea8dd884231f4413c80d50b863c8410881a5048a29ea0f3c7d10316069450b827901aa170c79085df03cd0696013818b0fa209e454d941d0c0a069453b828905162652144c027031650743029011227109e63e880270316) (ReplayFast.packedGroup 6 0xa8450a83230b1a2aa454c81c70a9e299c7488263067629aa131c05d00c254a4577836704c6476490e92711162159c22180ac867706646748323025a165c52c88650a961f5432980610f9a2b2c938866f14d90a86096859714b2071c02e8f15073229b4a948a6b1056215c6bf8fb0838f04b42cb8a991d22071c1a1833b13ce0a841d085fd14b221942a58aa907ba299c0cc8ce9142a0c3415f87d50f9a2b5c56586510ca6196c5368a6914d631c43aa962513fd0e860968597142a177c0cc8ce9099650a2150c19919d204b42cb8e91038e0d0c50a85df153246b46f88a592852219469041c78bbe3a445548041033233a43ea812d0b2e2a642c681c7054246b46f8806314b250a422684fb10ca131436d86dd14ce34cc53642a1854216345548a991d22071c0cc8ce9025a165c15685070a1629a428f86db22e6299c52c83a10a9621941e6853713cd0f361cc812d0b2e296453682ad079a2dc47d843cd90ae0f3229bca690ca21f54676451f80823f0403e84eb08e9142e156806100821b545a3850b15b2279c0e88561057e0c4c318450785423a4455480410b1a1b7428385830179141e096859705422aa474886dd29c6299c0208507034e087c0e88a99033233a43ea8a690ca21a947168a6914ce32440dd42a18b1a2aa454c8e91038e01040cc8ce90faa04b42cb8a15064640bc2b082a10a3e1b7428381bb038206cc533922108de0ea4534451f80c2301456c45078dba0abc11b44cb8a223482150c19919d204b42cb8a1506462a64554858d1be2018ca1484fb12161a8426241c7816e056c70c4199825a165c7488a99155216340cc89b100820d0404981c727cd066654c8e91155207dc1508e91153202e42c68569025a165c7488aa9005a07dc5598a9908a2299c3e88416825b3a4454c8aa90b1a06640968ce921a200b405c856908a229349a8830580820d040e3c4030a0d04b64f18313025a071c4d687d5082d071e0e384cb01420c12265c9e3062604b452687d5099633bc52744cb8ace177c22684cb00c637c48d6815b14aa147c52444cb8daa01044f18313025a2934265850b0686284429b8a53055e08c413782611b1629442a9873f0eba576452b45538f62126434f45379c52278a265c443062604b452684cb03c6077c36a80410b060034825811d02e6027a182c9e3062604b4526830509972b2c529430593c6132c52783050082110c226853700c6154c2b385f50159154e22689e3057e0c4c29b80630996293c525812d060a110c52685530e5a5234524857f142244ac1b38c9d11e5160e239853b098515fe05e853b2131154e2ef82af059229541d080231af2228c68f8a1106ce0dbc10f8cc713f6077c9144537a1b602dc52485670bbe181c0ad8a550a3f38644018d1f06ea0d0c50844cb862604b452683a98d4a301a182c3130faa1b7436a8a53159a293a0e3c9e3057e0c4c0968a4d0ad2028418280410ac62e540e381bb098a13ec0318c190d4a293c23785f524410c163ea8ccb1359071e3508c1913c504b63ea91610db61b5c096419995323a44554858d03320a8467481c71c2226b45718a4c838f294c0cc89ad038e28441958aa915323a441508c6119d10a862c690d11ffa470405c9015060a24dc2b481610372113403141c795323a44554858d0542071c67442a1854229340cc8ae313590a86748833914a606644d68a990b1a47046688ce883332aa47488a990b1a0cec020851f0daa1b6c5278a4d0332035c0918121032602e4150419989962a642c6856909962aa428f86db149a292c36e8a530daa293c350819914922a64748858d017233a42bf83a901be29521d4c0410676158c3028df10a6e0ea4910453794a6154c29b8a510e82345c3c2845f0a5a3a922bfca531622284229bc7230a6d154e52986ff0e02294429bd079097a11ac8ae8d450019132e554851f0dba294c36d8a4d09963a44020833b15321634226844300c6149405c80ad19d2077463e8b031421149619d8121205e0ea4314451f89962a647488aa90b1a147c0f044cb9d222aa454c858d016e58ec26541e180820cec275800d03c2142c031844d098a13ec2b1451f9d222aa4020833b1532163406b87eb024604845279161032602e452682a194224c7467441999d222aa4020833b1532163486d9173054213ac0cc800d0a1f035c46144eb80820cec27580630aee110c28581dd0c523e02285c23304ce08d2275c44d0a6e1312150c1e1046a0a84445806283332aa48b9858d15323a4486d8041067613ac0068ce7033113ae2c68aa91d220cec020917302f2008c54c90db04d2035c0c981211422141c27580a119d24c3c52a8323206105e677a810701b605e409144eb80820cec2fe91751f76307c6a88861089a110c5d98063015a0a2441744cb86763862263c431098d132621f8818898f11dca9a44b380fa01e406d447b82be4292046cc3f0e3602343829169111a25ec2d3408d88f61fac046447ba6e61c6c57f8c3f10c21b2c32b875515ba1bd44918261210a37c490c847b128502363ea9373137e10ac04644a396de2232046c7d526e627344ec871b0f7202344e092e3121237c44e58d470c2e300a046c9cd076e369c5bc873f139617f4046932c89031f547cf89d90f9e114457f88c10902467c4e584b31f9112063f48e31139110ae31a842a88f7))) (q (ReplayFast.packedGroup 6 0x115c00b80771dc903f6014808d072e0434a858b7d242e20bc0258df10e0a044c1308a9f032e09ac73b80fd034509ae75482f6832f0cfca18411380520e5c41786051be2181ca85808d242e012c0868b7d227201dc08981972afe068c1358e7701fb3d7407e91fe84d728d44cf923b1379068e75487050fea1f4462e41978dee1beca238523032e0034a8e828505ba106a089d50b16fa1bdc37d93452a4502361cb950b1e322df4089808d25c637c41218e650a26101c1be8c24811b3c6438d8aef0e423ba405d8077080e016443590c0805300a4046826b021a1fd2089c5fd1ec654a2046c38716fa5074046871b111a24246f886b9096d00a60d1826b021a2df401481130fe900a6135810d0bfa00a4446936680533c64411802916de2df426b8d308347542c5be8a8d13b21f540d1426b96fa3aa401e8aa884af445c16741a3aa161ce2089c7d5139a272c7d087c6821b2df43508049116503f63a2852a80973c5c77e8a0a807b3c64a8585b506a600f40898df10c0a17f441180fd0096023498f94f10bbe21bc4fb89ff0d5e344207ec24327ba351c8da84db0fd246fa01ecf190b6a0d4ca85803d25c60e1c6f886050bfa098c12180fd015a02641ae840d080e047a07ec5b5088611b4096907d20f20fdc07e84bc807b16d4086803d13821f543f68c7913b50236a85941d011a1b9402441139e320d4ca85882f0ac64b8c5b7803d00961fb42299035283a21ba025c3431e32012c41785630ace104c5b7844708a613cc05686fb29ca068c11787e90dbd012e1a1804b2a163c643038df10c0a098c41182ad02261584056812d04ae003431e93451a8a103c8ae80fb0b15095e06c8d99030a162c102c7e9098d04b623b8e1e82270ab41a1907d0f1205143ce844b085e1fb437d94e50fd21b7c179822e821b0d3c025810d068601040538aef022604b20ccc0ad01320482096d5291fe22dba089c60504c641e4089907d0242110c04c4113815a11b4843410daa163c64437941d1f8a1c6c067845124ce181c6f88263104619e468785692442131c133892309b612f48c28113021a1dec9a2841a814f02dc0d9404b8bfa436ca97952909ae2dba01ec6a100922a8c4598343012616e401e4049aa161c6cabe867308a6112c5b788a9236a22341308df0807b01043508f19153a325c024803d098a3cec261844d08e60034025819303be31f49028e18807b00f424c847315b254445f4403d9a1e578428e835724021a7a00ccc050ce500160968597000a042c0fb9263033250ec674400582160664674812d0b2e2aa454c80192536299c0d786bf007a109c3ea88e1090e2a5c05387c9000a198c277936c814f2aa40968597033233a4085803d0b1a2a6400c929b14ce110c2b480a1035e0c945ba40058f920b0c162936d000a10f200cca99007a2aa4221858d172a042c0cc8ce9025a165c39a8e6d1766299c5358019285100f6085819919d204b42cb8e9115522a5c54c858d04ae029c0a69429040a00f439a8e6d14ce0064535403d8a22053428190ab0dfe177c3ea805d016e055401e8d3b13fd00f67aa8a670e763d9401e42059532095c053814d28521bfc2ef819919d21f543e28814829b181c5d940a7833233a408583250faa2a64554929b082d02463028df10bfa47648e5951a807b02443bf80ed090e06bc35f83250faa0b54573814d06ee0dd40538889110a21c401e820484c718146f885fd0482487212bc2571d222a6405b810b033233a4096859715522b8c4638a6684af0664674810b064a1f5454c8aa90b1a15b42288416838f33bc53441bb8dba14f426241b386860c820a7cacb14d9042e09685970b1a2a644d881c70216158a08bc14f013d042e7488a9902162aa42268063016e04b42cb858d054226c2085c12d0b2e26c4131942900c2095c2c68aa91532071c2a78a671d2201040cc8ce90faa042c52c811714d6013c32981b3037609ac5368ad90d6e36ba135c0410b0602f450a837518fd06ee2a7804f14d60184533804103760abc2a78a6714d21a943ea87f7061a0c4c65989e703a21a243f38f6e837729a435286530faa36bc56c41b394d614444d887d511c21a8436e86d514da29a45a18ddb266a2c4413b829d102a22742f485eb10d1045e096859704c616345548a99038e153c0cc8ce90faa045c35086dd0daa52443fb83130fce279a08bc10b00c23a4455480411532163408b915d03762d1426141178b1a2aa454c81c71c7216345548e9100822a640968597038e098c08b81b3015a0cea0d9c05d00c206cca6389271cda09ac56c95e120161a6c118433b8b1a2a64150c1c70acd045e2a780410aee110c8de805d0482531c49383571cda1db4a48410b80c2071c7488aa900822a642c691730542042c77a8e86821716345548a991d22071c03091730542098c01194290a9e0664674812d0b2e308c26f810b29220abc38c833b015a06cca059427198e045c1d1433b8a9e299c53486a500ba01043ea85251c26279a085d1730b2e01042c68567014202b40d981df0fd608c44f382ad02162852150c54f0542308c2718dc1086206ea150c0410aee3bd484085d284c716345548a99038e153c748804104c645cc60f8fbb088602b4150908118463bd42e942a1804601740308aef04822a4441388a92a0a362c3cc90cc84c70664674812d0b2e) (q (ReplayFast.packedGroup 6 0x1a848c78a60804b09ec2d68a5b14b2169c51c85a1102610fc2e28a13065a264401296728b8b070c75a83670f9e382c27445ad84f616b435e86a5144e297447d85b186320c7c5098093132116b652c85a71a0228e22d3ca5904f6169c51385b113ca0c7c4c882450b5916c62d38a2714b21f3c2d8894f14c116c613d8a590b4e289c14b85ad9b0a296a2d3c27b14b2143c4c885af063e27946ef8a5b0fd629742bfc6a52235143e04983a18b720c149f3427b93960c8c1928313064e26bc4c8857f13ca284c2d385b9014e143c1d08a6103c21b5436d8a5d14b609ec3f38a6483c316e4053850f03c10e862dc86dd0741143e0c9850e8b4f279412b8a59144e16ac95145998b56303a2cac6c3183915fe18989e50fda0c4c4f2825711de292451c87cf102610fc2ca8a5f1d7619542bf459594b229242c987cf1f4a32343fa8ae5086a296c350850d14c115fe3e682cb12b5154e8e0858d0b721fd43648a268a6f015c52e452b800a2e4a292c0050ff512061a086db121d11ce2d085af08c728e489c8990887b1fb400243699472561452c42fd869e0bf452c434980b628e217ec2fd13fa0da419187d50ff21fdcac2858d0b5628e451382c10faa0b4c0508f5514b61a947d642ff99fe264217ec4691491095e3f58a5c8443289c016899082af2a0c0118a5c826b296c0118a7a81930d0c054811a80af055c3f586cd176e032409a90170e3611446bb91610b72163437f87e300ad055e3668bb7026a1c4c228966d0dda088202bd1a11a323cf469182ff00ad04d60648f3d08a235dc36691610b7219dc0d388c1176e1bfc231919f00ae02847b9815705fa348c3f1811126824dcc09a87eb06be0d9c40b825713ad04d6366916108a203246bb88c1176e118c8cf80571e7a0bf469181112c0219643f1813524c216e47b983fb26822f1a17ec1570d9a45842dc8451019235dc5db88c108c6467c02b8f731e7a59b4899822105fa37cc29183610fc61de20abc157019211446bb8f3d0d9a2edc4608463233e015c8b085b91ee6498437f87e30fd642b41108d2300c65804088916707f64dcc292891b0691088606486cd08a219dc237852b04161a7a0abc6cd22c216e422880c91aee230493087e30fd6055c08893730879055e06486cd176e11444608463233e015c79e86772b820bf46918157105614ac4308221043a106a231c0c908a235dc36691610b7249845db872526e61fac21ed1170a3d0d2635a89f085ff4dcc2ef881508ed0bf60ae90ab00ad032636691610b72114433b8bb701921c944bd873505fa06f40d087e305fe0d242b590ab20110d267b9920306c50bfe9ea852485fb1fac3668bb701921cd44bd872522c216e42c6926108a23d3491587e31df210f2064c7e30fd61b349309161176e0bf45bf8451118237c42b580bb1e021c6c39785b9008614ac33b81a705fe032443091d51b96120459e42ff81760d24491815724063dcc6f883630cba4c7c27183fb15790bf636691610b72010c295926108a2230433b8bb708c606f417f87e322b21c7442e80bb0ad642ac0ad815505c6027c17e84730fd614cc1a58e6301d10bf617e926d242a10841a5452b88a21b345db82a72cda145ca8842ff8d9a114433b81bd11822edc8cf95c10ad6580417f44638d9a45842dc804308a2230433b8bb717da3d34491801708e6467cae0846288e71b342288bb7234214ac34f8473201d14ae3b495110d2e12fa240c4810faa069418a45259382261c73a89fe8a3f00143fc451d836e1b3c7f645138ac6159c2268d2300c5144637f87351b6238f457b80b7032a177c85789e4899744ec12291fc8197163401189e5099627b440684eb0b7216cc4c289e713c62f644df851113e21f3c2f18e3d12ee310c37f80cb134514464c28bd9137e49a44f7851115ca59943fc89eb10ae4404773451197b226fc3e889e908a2144484d91fb0ff913ae6b5858d09d514463e781a513e113be3f189ea8997163426585b909d716d427744cb8b1a26143f189eb099613ac4ef450b8bc63442275c6b109d6542c88d89f089d747ec6c044cb8fc627ac26589a30b1a13ac36d8507991a27a2275c98517b232344df8abb13d1132e3f289e3099627a427587130fc627ac94d89df00462794ac089e689d727bc27589df03ee163427785b51dce2ffa277cccd0046346c3f191c889d71b140fb858d0b724c32265c6bf0fa22bc2263c5670ac602dc22995dc893327ac572834712c227ba23bc9f1116e267221ece330ff2599403b8ee6885f114c84f4083993a020c8164427871a18cc2d890f302aa06844814417a3d2008c0d5838d193a18cc90785b121e60d044354413861a4674112c22510e910364d889e7139a2b4c53343d187a208a21fbc32f1ee90f363f694bc87472dfc05b8568874313ac422800c86ef0d0c72743578fa616a480c435388361e8c20f432195f6159c1908568867707040d4432189fe183c0aa8b3a85870b0c37c431b802a0262179c6171da50b765b38d77089e482216ac15703390b3e6ff8a80858b04e41af42c389ba0032150cbdd15150a7622f8bb083df067c0f7427787ae3bca069cab301a509ae27f92c4842310bc33941a38e4e554a0cbc31b14d9044e84286f88117022c533410d87a2174207eca1d063227ba014cf19005203f440f871b15de1c8405d82110ad6) (ReplayFast.packedGroup 6 0xd9c1c684c914c5095e0938a1305fa272c13d831906560cb44f289af132219ec8138027087a1fd43509673087a095a33dc12714260bf44e5865b887a070c12bca5b191a095a1a4d0110f1a1dc213dc27b14c6049c5098a5905fa272c1a485a10b5616bc51c8a271322143c9f389af0e0a190e8978a5a8bd30cd4808878d19ad0d263fc827b14c6049c50982fd13961ff4059c7d114b602cc01386a10b9240044d743058762190c670427b824e284c0a483b114b200941b59095107505260a48a630692272c13d8a5b14ca1f8c1828a5c88e716cc7aa439f8b723d52182c02514b2049cac285a70bd228e42c685ab0b5e11cc3598a2713220c144d741498692272c13d8a5b0cb627f40a490110e5e0e7c52c8127142619ec4c885af065a2964ac287fd14721a8477b467b94ca0d244e5827b14b6196c4fe8149202229640938a13085e28e4337c7e70be905265328d6914c229640938a130292264425789af06561b14ac287fd14721c1423941499ad229840938a13065a19bc4d781c31d6a27948108a4914b256140a483df147119be0938a13065a417452c465b8692272c13d8a5b14ca29641c681ab0b3e21540138a3914c216843f18ae514b917d628489e4882f215420b427b94b217d451c85a114ca1f8c13d45f58bea298c01286390bea298c1a48a591b0a00944e58a59144e143c5b689908beb19645328349139649a475187d1024e284c3f385f4869329941a487e314b90d2601f8a6314ca049c50982fd13fa0c8c3ea865b0fca29241a4885523a518c61ae82431be1020e3ab88550e2a020a231c7d51a0900fe0938a1314b20c8c9b2803f144e29640938a1308d2169c2f48a490b1a1a843f491610bc900fe4098127007e284a093c12708c6095a093c46314ba05c409389cb0faa19ea231c12713961f5452c86310cde28e42d08463078219ee63689e488c729643378a390cf6118c531885b08c6298c52c866f14721684318812713961f543fc830d220919ee67a8a608cdf118c5318b7d14c2049c4e587d50c7a19bc09389cb0faa118c5318b7d1a922982331c7d5129d18f60028ae48c6318c452d86a50c7a049c4e587d50cc61fdc189866e8cc7118c531812713961f540028b7d0a6d18f63188a5b0d4a049c4e587d514b2454c51c46318c62198c31e8a268cc7198c3188a59147234042318a6310ae1a8435586b314c226bc39282b3193a2ed45b746638c6228e42318a63024e272c4fe867d0faa29644378663144e1b6c8f68d010d56298442d872505663584026877d176a0a445b78063225220c2331c6310c7b28e452c86b11a0118c609386310c7a289a322c85711f218ea31ec9cb0faa166452c463193fa118c531812713961f54318847315ca2df4530463b90ae497a318cdf107ba0e64398904f10dd16b666e86f488e729642d580051f8a289a231c4630cc628e2231c02517aa2962093c1270b5908861c082e705c60cf40e44127824e1fb411042dd84f6296a110c1270c62118a093c12714be19b45308a59072e11cc11082dd1d8e25cca7d8a5a85bb049c52f866d14c2088416e89e514b20e5c23986448443049c52f867b14b20e5c239822114b622343828427804e1fd2110c12714be19b45308a59072e11cca7d4127884e19ec16e8a61044200142d6885b024e18c44f2868b116e2642318c7eb0cf516b611080050c61109e1108005084e33dc52d4427844200143188221084e2794231ca49072e33f431e8462884f08845248a590bd2298c21389fd17fa001453281a50fe9109e2f48a63044229243748a590356109c42b8a611b562992110c5ad0c7619bc344885b024e16b417582210fe916b634487e90b591a2e350802d144e1b2435e89af0f76296a110ca590b5616bc110442790b6014c5be84268d13298434482dd0cf51a2652c8a610cde18ec1cb84730d11049e3e8812714b51a2659487fd29f628e418f8a5b0e0a49e44c8467b94ba16b43558a608cdf1fb44f245ad94ba1a9435985ad14b519b61cb88b48c7b29642d785a70fea1ff473a8a630fa20cbc4e5863d153d19a600285368123181c048453794b229844a787f515ca289c29b8ea28cc7009452c8b93121616342d586a10d4a289c8b08a5a8cbb0014646465b959a2982322cde7135d05c63f4800482df05bc0b88cc28293289c3618acb0ffa1fdc52d87cf0292298a1ddd0b708a60eea31eca5b038626ba289ce390a250cee36d833a8c7717a4531463997ee26ba31ac0250c671f3c2e487f68c63169c5314619a25e26ba2facad713c9134614881850a520032033c2490486019c00684d122b61eda2f9c6c3180d17ae1e18ecc8bd31f3c01287f68bcb296c3528a5c8b931b2435986bf144e297402b8a5a8b8b0acc19e841c85bb1dfc16e8ea28b6302fc92442dd8d8a1b0c4d78a27067a0b722d6c961135d169e0128b9282eb0cc41e4841b1ef605d403c830b0fd607ba2a9cb8106b109ee6468a5c804b00944d7831d13ca09ec4d78a5b0d7e1f3c274c7ed087f00143fa427b804a26bc1958a13065e264452c827b061a1f3c21f8367070213a42a98a3889d31f3c2f784e8887f09ec01289af063a27941958a13065e264452c830d0f9e204c23982e3013a028451c87ed0f0d009652c827b0f9e169c51c85ad14b600944f28319063e16c45098991144e070c2d08b29129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c72880f901820f1409e878f2cbe29e42e781370f821ee4293892b086a13fc0318cf927b903e62e780231ca204f409b8a8f04962ce437d878f0a0642ac0578a8b00c6449c53c826f2a0607440369621059d03a60b580231ca203a406085cf167103a60118e5102d61ee4151805f02c2057c2ff90a7224e3d9453780f901d200343308a1f0c5233fc4ce42a380463944151824b23710a8e0b585df0f861ee408a8a1f054613745c185dd14aa184c5378cff133a0da47ca809e86d302b431a42a3822a287c0118e510f7200347f282a282d7008c72884df02d604dc09e88d3004639440b583c5100105ae1b48a5509be008c72887c316e6184c0b5818506be343457a416b96e6005c7538b2702d6036a1b4c4df002e008c72883d3022a2dcc31791df04923f946a286fd21560da41b043d389be008c7288137027a0f144698800878b04f409b84df0dde580c6a2806316be003217fc0231ca2030409b8d031cda02bcb2f92fd004639440608b31035a2914a14858514de24ac2d58443146506b60118a8f0b42122208ac0231ca20f4c08a82ff01d10456ae785db0bd6235a074ca45004639442ef8557035a17ac1e083c509ba2e0c08a89f101d2177452a8a8b0c26016c53783131a22275c0168a32835b008c7288ae906ca3e1c4eb824909ea3f8c2ee899d23be18a40d68a548aaf008c72884df16e605ac0c185eb0c7200421e9c0231ca218cc17f83d30142177c3e187b90aae29121e9c3d3013d18e61248d450a06199a1e9c0231ca218cc0b585eb16e60f4c1b2824923bd06b60d689f087a718cc52a80231ca21f0c04f8b7302d617ac1af8d0d07a505ae5b98023022a05ac057943e8c6b291452a80a112b518ce0118e510f72176c26b8b3723ba42dc50f8c1513ad0f4e309857308be24ac04f41159a323944547931500fa1d64aba83d3022a430c22ec00525f9045654793151a32394403e83d309ba17745378a552b9e1eac5938a451f1e04520cdcc8d150104565228d19151e4c54ae7950502b6057c0b09359022a27c4672807d09ba177472883d314aa55d4893809f17323b3c159845d1c2e016c203831f1c86267208ace511a3204543c7819b001a0f4c3f58a812aea197453c43d3a3be451a08ac7eb150201e41ea8269027a57e4522835f0d824014309818323be001448c8e7114aa21ec03184ff09f63cfc672845f274a24ac1f984bf013e04542de419b84920f4c0cd46198eca00322fad373052e4a722f2c12b09fe0b948139277216e46321f3ca211f06129450f43d7954a009a044c6a10d66269c42283ad0b6e02241f389f507ae28545088a2111aa2eb4012957520d10f9e3508845069e1f9c1f343f98fce14341fc8a20860701043f587ed108a0c0c2fa81dd0bca371c091807b031e433429e87968bcb035c2f245f5808208cc1858791036e17960448e150c510c0e422804118be02246e3853b0aee0c0c261842d046617260db862884571a9435889cf073e271200cd097151e00645468b7d14420c6411585a794f63fdc093c7f70d4a049c541422b8456167e1c6859e845729c4392929b146a16ac5be8a2106322e5c4ec411d8e4a4a6c5be85b51f7e41f430286070896024404c809f027258f408f811d18f608ac3cb4019933e2a3c3bf87ed0b4e27643ea93d1159629ec53886c7070e0064239886c80331f5405b8b7f105e158400c45a79bd21b1a29bc3970a471c144154513a06620c217ac3dd0a9d0b1e0118024818f0b1c06382f48343068447144c9a642341c4e644698a06229a1d5c5631d36140c27a86f486d31dbc83942ff8bf646b48ee82dd84860d8a14cc161075505c685b8bae8293290461b8a3e824f1f4402cc1710ff1012e6f88512807f393437d86f71f8e148c8a44025804a298c0a481271426296402c8a39007e26bc1959584807f00fc14c8a5900b228e42d0804b0fc64bd416e404b94b2016451c81270bea284a01fc29914b2016451c802514c600fc025838d05c60c34ac2429994b2016451c85a1004a298c01f87c30f72049c05082ff14ca012c824829910c21c546528bc485ff296402c8a39024e19bc50942fd871a4044390860880b300fc3dc8a59024e284c02c80b905fd01660128a6305fa37c430290110e0a296c01f83690096016417181bf061a18e21b4c02514c649a401f87b90fca19a217ec03f0f7229640938a1305fa292493c82fe85fb29642cb802514c600fc3dc82fd178a012c934853685fb00fc3dc8537004a298c01f92690e2a412212bc56b199e114c3389168804b00fc3dc8813004a34643f2851e81673bcc700871307761bd4033835e807f02cc4e58257007e298a13dc7130dee4a6c37a9085250d095e05981499396049c50983230faa2964ac284690ff21fdc51c8a490b56172451389af0fd20f7c2f240b394b2049c5098149132216bc19685a70ff21ff40598a628293095c4fe8127142609ec4f28149071a0bf42cf82e50c32296a17ec12714260bf452c4149824e284c13d89e514b2052417ec50914710526093814904f623dc5318f8504ae27f493c812b09fe42dc1728635135d09ee0938a1304f626bc19582fd14c618cc0938a1304f626bc195836885fb0cd412b89fd05fa56dc0938a1304f626bc1958a59085e561451c42fd84f626bc0938643142509ee32d8335204e0b84013825713fa) (ReplayFast.packedGroup 6 0x4475d8023268100460088d190fce03a40088025100634640178767010e1dbc1ed80e514f209443ab8b070f7227c407c80e106be0d74097824300c6112433c81c320c626ea070c011004a200c4f88d190fca0044012880313ae00440128803062600bc68c876715021d5c58386ab01c103e60088025100627c468c802f0ece2a043ab8b070d5604540748011004a200c043802f1a32039453c876715021d5c58386ab0e7e1f0485b844909aa2bcc34340e98022021c68c802f0ede0f6c07486c106be0094401876715021d5c58386ab0f721f943f38a5513e203e4080904b1c6a2672080c011010e00944018d19005e1dbc1ed80e906be1f9c4f880f90fca1b043b38a810eae2c1c355809f180e275c03988ab29da2ca2074c011010e00944018d19005e1d9c3b783db01ca29e4128876d02722b6c85d8f9d0fca1f9c33c89f1037a03e4a148b9713ad039600880871a3200bc3b783db01d22b6c16280e9002234640178101010e1dbc1ed835d04861bcc07241159832275a074c0e900223464017875715962c1a074c0111a32021c012880301f203a2080c659002200944018d19005e1d9c5408757160e1aac39f829c81f30c641898a1f0702275a074c7e713e103960088d19005e021c3b783db06be04bc3f28063002200944018d19005e1d9c54080e5274a110421940e58022009440186591a3200bc3b38a810eae2c1c355873f176100d637b80670de900be00880251006346404387e713e200bc01a86f70dea019c07283190626287c5bd89d681cb004468c87e5004a200c3dc94290ff102be054809e805f004401288031a3200bc05740e18f721492057c0111a321f940578011004a200cb2f845c815f004468c87e7002234643f18011004a200c53c8011004a200c54086a513e239b40438d190f72500c4dd80af10b20f1c1c282b329760d7a057cad7143d00d600880251006021c68c87b904ee3bcc4f883c7143e00d453c87e3065100d600880871a3200944018c55005f1f8c128401180463944017813d0022030412580350dfa380462a8b1d09ba17ac30683e8806b008c728802f027a1e3c057802f0046394400880c1027a04dc07c80e10dde00d2070c02f01f2008c728813d0f1e2c1c00880c1026e170c3e080e5006a1bfc37685d3247e14a43b591ab034e2bf201ad3b9119e018c00695d11db100460118e51005e170c1e280e500220d6c01a80e125f900d601180111ca200bc09b85cd1a0639b441040118ffe008c728802f078a04dc07c8d031cda597c00b8b3105fe137c09e87b90fea1fdc01a830d00c2090ca03852909a2004465685712c620c2c80d831329ad039653c87ff026903860118e51005e04f401a94070f1e137c2e980f9015f1ffc410403589be008c728802f027a04dc03180350ba60d3413585030f562a64219878f040900d60118e51005e04dc031858d078a137c00b813d0b9a340c2808ecf00220924b1886fd01ca13446568285006a1ffc0d68a45020215b41ae95d3039a4b947b98343045d00d626f80631a061404767801104921bf42688023151e3eac1788101042500be01a8023005e05ac3ff84df0bb62dcc3098e510f860d941af889b049234347d591df08662d6c52b4035804600bc0b587ff09be176c0f88a7b06b62dcc2688b271f562c7a017c0231ca2089c01790a706be0d8c7b28243166e46b4057800d17062a6401a80e8815f06140c085dd2762027a01ac0231ca200bc1b18243166e075c8d687ff03e2291c53d85a106b64bf2017c2270046394401a87ff04aa03840118e51044e00d43ff89d9022a315413480af005e29ec1ad8c18822b008c7288227006a1ffc12a8bc1022a2cc4ae782991fca00340c2818304e90a66ae78b3100461ffc4ec8a21005e0a64031815d013e030c0c1800d04920d941d68c748533090c13886f6822b00d43ff811507a5095601182f0822b008c01a87ff022a0bc4a7a41158046089c728838101c342dc1c584d70b1e1eac4864035844e008c7288115143e03841968323063226744eb89f104d200d481d40e1804604541138e5101c20e2485b838b09ae459c2c7890d148a0b3c5624115844e008c728838323ba135c59c890d059e0452070c2270046394412a8fe504d200d404f815d08b2574c1aa83d5058500d60118e51044e09a47f28629006a03844ce800d14aa573c2ce80e884d32ce436084dd0c19095650f89d706ce089c0118e510f7221044f8825504d2163c0b094ff004639443609369166909a6799809e84ab057422c95d306aa1bda113c0231ca21f143dc873f0546135c26e86f30dda0d941b193450bd6089c2688367216e003413483d51542175c0b0829904aa0dc404f80a107a61ffc16989d687a7008c0f889d914f60d6c603437180463944a8181d109121ffc1e981f10fd20dc2244c1d115421f145478a1f17de27c21e9c7ff005e291c52b884d14410a8e2ee80231ca20a8c2949125121a177c8d684d106ca0d7c12491df000a041c04f86350ffe0bc45238e0714422b140558369865a267a151c24306c609c437d416b8046394426f8b730bb605ac16782a3280d0b3e8d68a6f0b422912151c52904864f741388361207e0a4400840f98046394409b85cf01f203041e282a31daa1512151c0231ca203e406085cf027a0a8c00882911a8a140c85591268547)) (q (ReplayFast.packedGroup 6 0xe0e26f802486e3135c01240e9902603a21acc813002234821aac6a50c21002654d8008869b16e48f042b786720ada01bc6d5006d0d261418b0c868f2a6cb0c4329902643e2191c60917210c8656884ca86131b643cb42578e0a095a181c4e70a690bfe36483f685af0cfc48241038dae040a032c7cf05ad00e676e8064803b007401c40d18db6034205ec6d501790bf6030964485eb0cd41a440a78b72029a178c6d10b050b662d9870885a70ccc20a42cf872e43aa161c85721ed0a9e36d94e285331b34153428b8dba211213bc6a120ed086e3028ff083e31c7cab341e580a2086a0bcc2fd0021045e216902481132a8401183231192008c1918089141a1ac450a85ab1b0502ce2ea80248113008c3ea8aa10fda00146058aa101120c24011832315421fb400287d52af6008c7818aa101120774191832713120c343f6880f000a323450b83f9088a113c3cb81f10152045a044c02306463c0c550832713121fb44078a110faa0c340f2884501660c2c1d6808905160034a7a8179002220ea044c30d15423c0c01183230faa0c9c4c480b30616079402087ed000a01ec6e3827701121fd213bc02306462a843f680052aed02ce0f288450fda001433e80c301ae34d429d880f1422330405985b9141d07963f680052af5008e7818aa113860cb44c1952b000a07944e281b70fd643bc011957883cb54ac4e481e5010200144e682770f72009ca0e9373053227643f1947b21dd0a664e1832d13063c0c550830d106e1fac7d09123175a1b641d6850d2afa0c2c22585c884ef273455085991e3907962b78081000a3c0c55081e521de09dc4e286b121b909de7818aa103ca43bc4e1832d130615bc002802313aa2b940dbc027283a4dcc2dc82f4831f1774012417995420c8c4648aa10fce2a841918327131215bc3ea80051e060c34a7a8e27141a05e42dc8a0f2aee154436c8a150ade551450d957d0a1a06dc0c781a31cfa112422784f30e7e55bc4868e310049063e36c957d036e143439280d70f2e063c0f8956f0b763bec8ec815f105d07c622280a91c8505e636e87ed000a0c0cabb40b380821b7405984c300f6117c68e8dc68047270c1868aa11e06008c87787e729ea27343f68ce90a9a0b0c0bc81cfa83a073a0bcc179186e274a0bcc71500821b74abe850d03f606dc22291d90f2e18a441780a902b6046a011c9c304ee0a6402894f5004616dc2dc89cd03e22722011c29900a253d44e181791382008c0128033139907c61f789c682f30a6402894f5138609dc0088f0300821b740fb8aa1061a27343f6810b139205e42a683ef1b662eb44e3873f07e219240f88f130049008e0118aa105873e643f6808085330a64012801115421f9c26494f48557389c4e242a3938e0a7694d89c48533274c8778aa1004653d43f689c92a8a2732142c599138909ee94d84510b722e5439a427793ae0c8c50f4275912639e2135c7b10f5a0aac42f4269802227c48c98814815f026405742298452599212ac7f70ff21a948a58f6884530d1c3fc8499063e265a113c063207a4f0c58781c88427280c6f28a00840b323453441f193ae178c4e641cf8ff2323419189ce839b01cc1ac919b0ad106b60e38a66830729a454085e327e905ae6c289de82c32acc12941398d4a4502072c5670ad616cc844408394d233fc4cb4067a20638f44ff40518fca0014028808300ce1f8c3f384831a7e27a464689ea81070394028c75710aa1c5464e808300a22dba041c855223a04e4041875702c23d6209cc71510aa1d5c4148051202104be2f29278822b001488d40eb991629a2072c067253a1f9400287e301ca29a46458a6681cb03943f187e5000a019c94e8023004a120c0758f210c2a322c52740eb8fc61f94002875710b2019c01180250bc64bf435091bb0566432a072c06701ca1f8c50c40e581ca03aa07ccd85141903ae3f389dc81cb285c3528a15253a0bac3fa85a10b564d843fb8a0f141a0bac550850f275d02ce36e90e080cf03ac08a80e504921d5c38986f500ce0f6c006851710864a1a033c0eb022a03e407287570e26315437a80670fca04bc28686790dae1b6402381cf06be0b6485b838b05be13d481780b30b7504be0758115010603943ab871318aa1bd403387e5000a13cc8459432822b03943ab871318aa1bd40338023078e216447f8b7b0452073c3f040f98fca00143f38d3901ca1d5c38980eb18aa1bd403380830fca008c94d827b0b7e210c1d5835f064213cc85b40eb81d603e43f280050eae1c4c37a80e50046045435086d70db2421409789430cf213cc9f98139045221643f38fe72626191477380631dd24dcc3fd41398eae1c4c37a802301ca04bc4a186791f3a045436c86a101d603e43f2800507c24d5a097c7570e261bd401180e5022a1b5c84280eb0fca1a8400287e720c249ea08ac713022903ae3ab87130dea039401180eb0dae045633a91f10a1903ae3ab87130dea039484284b50eae1c4c37a908501f21f9407286d9008e045411488590fce41841e88fe726261ecc4a1824d081219e4075812327e6157c08d41158db21a843ab87130dea1f943f1908501ca4a1c42a843f0f9e5022080c0271d7903e63f287570e261bd407280230a4212cc7ce950881d3004440c40e58e262142070ce9d0d4a0f32043d29d04a500be0f98b928023) (q (ReplayFast.packedGroup 6 0x2a843708119019600dc31594d7281e27ac2b78441002a00f42b095db06a9005600a845a888311342209131013118ae01b856f222e3c040208aa1061a1b6c0688581016616dc370857724e502ce08c8b2513d626fc3ea863c806f15bc08c80cb222e279c780804115420c3436a87e91656184415380d10a3a015c0318b8f022202cc42e8037083d18463f4860f800a04643058b248adf0464592911713ce3c0455080a70f0216842b7860ba9f6503a2b7d11713ce2a8478080a70f02168408c8b25008226fc3ea830d15ca27ac28e911713ce2a8478080a70f02168408c80410fd22cac6668fdb01660a647ca80c88233445c780811904f626fc3ea830d154215bc39286ff04d115be13d82a7051e1b7410f8041056608dc0cf88ff0f62216c29d853d13e2314c05e8063289e065420d838518ce276a08ccaa11e02445c147830d0dba087c02082b3046e067c305940f2242468cb078118851f087c36e82b3051e11d43af80bc8233046402086dd120e14ec05e856f13d5182e4f380410b1a00142d089e11e9606622b7c6a525f9109636e82b300fa14ec6fb84748233087c02082b30dba08dc0cf877f07da3ed45fc8425009a513c06fc1931cbd032e88b8f0100822a8418680cb05661b7410f8859021a309c11b8cad1cae01b40cf90c502321c94b0740cb858e279c7808b250ade27c406f85a10196278206fd1170ade27c455080df032a064c5928f01008226fc1868c63281e0a9c36d80d100c6360c35589eb09bf325c26f456f9542445c06f8f01137e13b48b18d830a871f9400244ed832a0a9c36d811081bf279c16389bf0faa13b405080df0f02152490f40df858e3c0455085b90dc2030c3f28005165633346b240cb8196037ca0744ed93ce3c041868e191c8616dc0618cc51655063642d82b321321cac5d98b6f06ed062609b80248167009c59280b30b2a22ea059c4ed0a361e042968d0f031a3c0488b859700821e041868dad058e4f4430d80f50c9a177c0c494a1016513b6592859709da2074a0744ed8a86150427c95111e021b6c339418d8b2e15bc061818d06263334660418d8ade030c2a68cc082cf010422280c901a1008602080ed07da10d432c84870852330479f845f097e14b427686470c9a00842f8816703191036551916306260c7ca99850f132a53ec4cd43dd80ae0c3419789970b724702192c08507ba0b26164832500d50f767488b96810b021422886db1572015c30086031d22594a042c0570c02180c04283dd0db6114455c8c130e5e07dc32c911701120bac31d860b13a2274c4ec89c92a8a1032305ce910faa182a306cab70ff9021636d9161010a4dcc02b86030b1a1fe43fa8ab70c17452c1938ae51335180e36d8fe881971b6c06591608c0316cc56f433581821172152c3352b6d097e12f82a51f8d10c621888968bff07ecadf92128bfb383c7a445fb8256112c2da812b21a213fc26790f302aa06f4057451785c60b9c0e1834a89c710d463742bd8fd22a620d1c38d178a170c0d1815509950aa63658ba08447111408880c9832a032208bc6cf0ec2078c154869f0f62045c33942118db237520fcc8330bf621840fc86d91baa088c09b80c1042219cc18484ff0905088e36c845d031e0fdc1e8821109c60af40318517055e088a2fdd1d510520f448ec45e5889619ca2eece7307b5176e3678e668b930fdc2e445d78b6611447e18de1172a1c146198061099d12ae55084810955175629e91f68ba70cc4774829308a6158c94d85ca8a9f16340f9854f1d51173e7b9856b0ace173622885cb8fda16fa2e4c3d100c513260a184c90155170e1b190a7034116761e683ab0019163e414882707a22dba2c2c17f0289160e24194b3004915c67128dc129be11722b6ce2509e63f449eb845d22d23bb40a98dcc8abf16e45cf4557871a02722a2d11b0a6b2ac44dc86c91461139655187f483ab1f8c011c9d103aa273c352941d0fee136401141d593a2139426c80890a6a009c9b987251ad236ec1518df104da075467589c48a6b136404485350e4a0a8c3fc453589b2273404489d712161ac43fc9585138a3da413d89c68a4f56144e644e78ce619e436d892289cb13640448ab70fca138600287fc89b313643f28ce889bb2a8c7ad44d989ba06944ea8ae509b1137e5c7800c89bb069426f89cf09ba1fe43fb8ce90d4a225226ec4df09ba21643f3830d222e3c0415980410dba309c663912121f609b420e44df89ba1b5c3f381a50fc613843fc91171e02137c159876508e913864e68ce90b4249844e344df8dae21643f3830d1e020acc47f8c271cae1c9487d811889bb27340d289c50b3213663f189d0854727342d085ab054506969b981a52839135e6468a18801347f400442b787820ada269c6091d550c863678320806b315401a41d98e060762167c857059d134602e9602899f170c30744cb8b86182a0a3c5c3028d004e2e180128993170c76441438b86050a25ac5c309c912662e184e0828b170c0a244898b8618da012c5db0049120e2e9802488bb175c01240c18182009222cd119004910b62e58024882b136401244098bf600921fcc5ff00490fde301802487c3173c01241318262009209bc137004904f609e802487b717f401243d389a600921e8c60100490f363178024878b137401243ab8c5600921c4c4cf0049) (ReplayFast.packedGroup 6 0x11140b380a901864a9447383f702c50d4e59280150626445c7808aa10d8654cc45d82a702210bb63c080271e020054189803715420c344e682990022461c4eb4299856627340ea89d910b62fc42c78b4d138108de3c08015062627340ea89d9004e1ffc8c3406d906e2ad43234037802a0c4c4e68f011542445c052806d281e0c341598109006d047e1598bb310b60dda084c0410dba44841378236814b01b4a07801506262c940ea80a520361fa400294fa814b2c94052852f002a0c4c0ea89d900da503c82c8cb705da02043f48dff13a103ee7b389c0814b02947808015062601b4a998aa115de029c8868780814b00541898b2500da5074288406d802a3c045509117062601b438990170e362c942988f01002a0c4c0ea89d901f601b43898fa1164a2a8488b9017014a0c343c084350d9e010464b851d2a22003414c904b019101b607d8f01002a0c4c0ea89d9222e029437f8aa1061a3e7c7c991230e4a1cd44eb806d0f02042408f851b13820edc88581858fd2020208fc195017a1b640ea89d9075a17ac0c291ef0fd22c4c23e89c911aa32a408f815f0b0506160c0817d030a047c0af87d908b9042688b8f01014a2a8400a831303aa03ec7cf89d9224602f41868f9300da1fa42dd406d8e6a065439382b303aa27644e6806d0b6a0632036c735016e065408f8fdf172a0d4c338818100da13c207dd1171e020d543c0853f01f622ec13d808481f70d543c080150626445c7808aa1061a15044e681d513b21c944eb8735016e4dcc36c82b30dfe03ec85483f90ad6159c338844b09e208dc0ef810908b2027a2a0c01506261bfc59286c3113114fe1aa8781002a0c4c88b8f0115421c4c80b871b164a14c60538519a6e6144645d841f929e27321aac015062607544ec911715420c341aa87130e3a405c38d8195002214441d683b71382477442e841e8a23075441c89d886ab1444780851911761b6c1aa4519802a0c4c0ea89d9061a2a8488b83ad076e270428c851b8e6a06541c283528a33361c5924355802a0c4c78081d513b20edc4e08551222e0294550830d0a362c9428c8b2b06361fa40ca89d106aa273228dc04105661cd405e8475032a0e142c04519802a0c4c0ea89d90a5e2c946d589cc8a23005418981d50a5e2764288905916490c6e2db804108e20364092800d063605742c0451183aa2764392911489bf17ac20e40d981b211c62db86e084d3010436d8c6a814b005405282691a2a1bfc00a8313164a11c445d86c30a62137c38d8f9f0f09137e9b9894e88e311c400a8313222e34549e886ff15423c04053878109be1c6c6a089d689bf345488b8aa108e23c0405387810b4206dc1348b25002a0c4c9e8852f15ca27443f484bd9b562722238c269164a005418991171a2a4f447808aa116fe405c9b989d70a5e07644e886cf129e22ec02082a701a22e3c03144359b0e22ea1bbc39b06ed09a600a87250e6a1c9c0528d1526e6004478086d915420acc03e8015222e0c4c13487e908ea03ec45d4269954206549e88015061a06364e48bad17fa0eb44e091dd083503ee2cc89d0814b0c4c0ea401595423c044df9117014a03ec4f782b30db200544f982c710b204340b286ff0e4a279c4f887d51c79059642c82b3218a383c30c40159e02029407d89ef0db22a84159801511a226fc419818d13e2279c13484bd0e7e1ec423889eb086a045c29f81651d161d3c297443584d23c0405280fb13de1b6455082b3097a1cfc3d885190a3614e403d89e7002a421429688bb0b5606344f89117061a1fa434f8b2b1aaa37e41848435041606547d290d713c2156c8728482822f003436c8e5f022e09ac4bd853e897b279c0c689f108e227ac3f48db3165511c600a88bb13ce26fc3ea859888830f1437a426993ce063405280fb13de445c55086ff13e226fc3ea851104d1063678080a501f627bc36c8aa10566005488b83ed1f6a1c942fe818c82330dc424140fb802a22ec4df866313cd0296a0780a513cd032e4a78b24814b005401bcd851175005601b89eb0c22445c780803713d61fa46668b2b000a1b5400a8119164a279c06593d1137e0c9c55083ed054e015c3c080b3002227c46298ed30c9202943a4874702d221da059c39b022100de00a8119164a445c4f380cb1e022a8401b940f0db63fa405940378cfa279c4df87d50cb2535c5b78cf513c2086c31e401582322c944f380370fd227ac355840f088210d407d91171e0200dc3f489eb13ce04645928aa1002a0654065835529ae1aac2db8041007a086c29785411992345a220c1190196445c01b87e913ce2c945508015032a27ac1aa844129ad03ee08c91171e0200dc3f489e7164a00544f586ab0b6e010423884df097a146c2c580fb20fa103a26fc1190196445c01b87e913ce2c945508015032a27ac1aa94d7086a1106220803d288511064f380370fd227ac08c80b31649103e680878086ab445c2db8f0100822a8415386db01a2018c26284fb1f8a02ce67a8780806f2a8488b8015032a064c7808041061a183c15386db01a2018c26f80b2802b046459289bf0faa00dc4f5863d0232032c01b862b29ae15bc88b8f0100822a8418685b70dc2049400a831b1f8637c420783ad06a90c6e898831a86ab046459280cb27a2445c550803d20b214ba00ac30d222e3c0402085b7024a)))) (q (q (ReplayFast.packedGroup 6 0x10fa07fc3db105e03fc0a8905e82fb110cb36415190761ee41328af108cd03fe012886706c103961ed882f2a521c8409b81890a4217ac3ee40a580a620ec1bd817916f20f6c41780a501ca54a439081370fb9039641d87b90eb620f4b11894f1509014e5bc83db105e184c30d848308ba039407f817d00a62dfc09b815080a70f6c22e848302e237ec7e888670ac615ac2da80531ee643040a8c37b0fd20ff207fc3db2a522234a2d40e587b620bc22e848301fe54a44468723078a0e0c3768131026e054422c8467001a0dec2b580e5093612c49a581e90d3d03fe27b843101fe0ff4138c7e902fb065c82c8a5081ff1ee4403837b14a216cc7e287e90b16159c54e87ed127e03fc1a680150fed05e65bc83db105e1174419883b107a1d6c3dc837b026e2dfca948f2705f22a1435b8354814b0eb45bc817100a60f6c419861310761ee41bd92e3078217ac6f480a507564bea0b8c3db10662184415882706ce05c4309883b0f8a05e41bd8089201a42fc4588f9282e3209c4158271090611745a08d9280a70f6c1d6883300a60dec41d8613090611740be938b0ad613cc7e88b6f111a0ff4a348dc080a70f6c97185eb0786014c203831b0b7e159c23481711ee61174290802486370f6c2ce848308ba0e2420a813702e20cd45bf8d8d01c90c4e1e28482855b1b641ec40d5817625cc3678d7708a6112c031807303be0352117c22d045e1b740224299a3d601ca139d4e50b060ba211bc3710df500d601a8ae8830b111c15986d30f621fa429e84fb2599058e09b810b1dae030208bcf770de9042e1c186f480431b6401040fb90b61004a1b83eb106241c492340d98dba0a9c13d8063032a0c6a065c19301b102060af85b7008234ac238407984864f742f583e10ccd00de6898c550dea0f141c183710bd600348ee82c4804317946ea80ad0d19005600a831301f64dcc01088bb139a032c01080150626058c4e080fb00f2042c1b38f0103aa00dc88b8aa1061a0acc04085eb1b32397c006811703c6413448b84f081033c0403c86d315420acc00a8313030a020401088bb139a16ac0858367006e0c343af87b10a5a08dc72a841a846f00541898185139227340ea89d901f600445e4418d8ed211020c2c7e900f102f60c686f48043005418989cd15423c0488b803700f201ec592801506261fa44e4859700421e0402b860a8043005418991171e0201e43f489c90b2e1534550803700f62c9436a80fb13ae4dcc2f78c63281e008465c407b817a01ec2124163802a0c4c0ea89d9076e01e400a831303aa276407d8011030a20ea07dcaa11e0200dc00a8313061a03ec14c89d481f7042c1b38037105e1dfc0b18aa11e02445c01b8079002a0c4c0ea8df106a6176c07d941d1f3e1fd401e800482c71dfc00a8313139a009c3c0894f1a02058c45d4079802a0c4c4e88079164a0ab400a831303aa01e411b901b13b23e8455b80fa846f005418981d513b201e45928fa1156e274411b852f03b2275c07d82ac846f08dc00a831300f22adc085836704e622344e68df1081d09ce9b98015062601e459289d104e60ab63c08cf5139909ce00a831313a201e45928f0115ca163456f88bb0b32273211bcf01002a0c4c0ea89d900f23e840858367006e445c55082ad054e070445d8273046e14bc121907e846f005418981d513b201e45928fa1156e27440ec89d71b0e03ec3c04079802a0c4c4e8810b06ce00dc88b8f0115420c3415980790d421ac435288bb281e010414782a708ea16043d881950a7a018a03ccf01002a0c4c1868aa1006e01e4a0782a305324eea03cc0150626273420787d100f108ae37a9625031b0dc4031410b802a0c4c0ea89d9046e042c0c6822b283a0ddc03c8fa086ef08ac0c6941d06ab1fa421f422b82163c0400a831303aa276411586d90d9e3e82115c2370216005418981d513b22a841158b251f3e3e8402480570a3108ae11b80371e020634085873f15420acc3d7885b06a90636085873f046e3c0400a831303aa276401b911715420c3435083770bca3754056822b13a2015c2ed88bb0ce61b0c4e6845313aa018c159842b032a00443f4818c86ef1a8400a8313006e445c7808aa1281e54cc35e86a505661ec445d89d10a7602f2085c10b046e0ddc0088015062627343508f0103aa276401b91171b4e20dc4e080810c2e107c2f28dd501320304056809e883f1fcc00a8313281e323444a4377821608dc1a9c6a115422df41bb860706a50dde350803715422df4417839b06a5042e11b8f01002a0c4c0ea81f701f64dcc3fa8377139a042c2d588bb0fd2180480d4377846e03ec1aad37300f31fd47808aa105660054189911703ee273408585ab11761b7410f80a70fd23d2c6638475033e01e4176c099015a52d207dcaa116fa03ea0dbc28f009903ee00a8313006e445c7808aa1164a06dc45d82ed007a14bc20f81d513b250744e6835513a217744ec92e301f50d562da85db0d9e37c426342ed836e22ec00a831303aa276459289c90b2a1ee40408836836f3c0488b81f7036e1fd40859117002a0c4c0ea89d9006e2a843f4803d04362744297932d07b639cc4e64237802a0c4c3c082ed164a08dc4eb8d87117644340b1d1171e02010400a831303aa276401b8aa1061a1a843f98ab72a660d4c3f482a70a3a02cc0ca89c918a2) (ReplayFast.packedGroup 6 0x95c172801724d2051a00bc009002e0b9404a80b904ae0b9c43585b9013a0ffc009813b07b637c43038605103e21840dc8569033a110c6c591bb09c2026404f8585028a162c0b9849e8013004c0b5870500121fac6f88dbf084900260b587051be207fc0b587050142020c3f28008810702540b583ff103e098c039870507b6004c43080db0fd20d5458d82090fa2020c3fb420994ce2de453d40838fa21a940418a1882d704ec04a882f0e2a223400987e5100a1f8c692413b882a025600b8013012a49a4116813b0a1e051e3f28aa309c104ee04a822d24d2051c09d82e306662a8c00987e5244d051e09d8095045a49a400b8147105e15ac22681ff0e6d04ee04a87e5012a1f9c050822d00133a44b3287d100110256409809501da0274172914d02d621ac09d83db0412096c3f491bb029a2de400c8f1e84b7001419a842a84130eb48608b1a827702549f38016812b096c0b5813b1be202543f681fe812b04ec1ed85df02d6004c74884350ff220243de80950fa24b5c2e3413b84b6005c09d8208885729ec76f8cf687b338c441b861714950df67488295852a1fe21a5c6a514f5082600b825b2a5a05ac0098b6b273a082417183330fd61092104c5670ad6126c17382e30696082488f42f7804a389422e425b802e004c05d82f70436018c0b5825b1b7e1fa4212425b802e05ac17b842b07b6096c009837d0b4e1fa41ec437d8ac20f6c10d809106fa473c03986dd08da0b6429d84b50865096e0b580130d8e1fa454e814d0fee185c12d442b81760d32212d1bb0ffa094c3e88e9c87b3101ca4b8a6a869b20ac1a6882e85ef004c748816b0862177c1ed843505ee1fe43e8842b07ad0bde00b816b08620f6c2128df11b7e3a44302855d05ee004c04880730ffa1a841ec91ba886b29c4510899f083e2eaa17bc01305ed10c605d82b91d22004c3fc87d107ae10be7fb842b94ce29346238a00884b3a4405d80130ffa5994350829516fe3bda207c0530d8d0a563e88ff7132a0a5452643eb883e191a1eccf3b02fa14ec25a42b985722f1217ec5830ae2158a17bcaa30ff9097e459922c833b399412182fd007219840a1849905f5051e0ff8df081cf1fac1dc40db87b612246f8860707fe218406d819d0e0a0d5407383e3028e061a06dc78f1daa461426d823d0019005e00b87e501b61c1400b9269081d005e06d87051be2004c00b80b9013a0bdc354825f01f21fdc65787d11455097e50a8a67225e26c200bc0db1be21c140098ea9002e36fc1f541ff85ce06e40ff40178026036c3828ea907b2005a0a6ca1514ce279c3e88ad6802f036c38286051be205342b08457002e07fe17381bf25b9053600980db0e0a0fd475481ff0b7e01142b4814d04bd107e30a861714ad097e754917684631af451a414d829a37c4048825f06fa01cc8e786d304621a7434c8cdd08651056417871510c20ffa06dc0db24d208b44598013082a49e4916441581b649a4116840f9166004c8f144078c2e0c8a200c9ff1f1a35ca1fecce106da20da1fdd0ff13f50fae35487fc866b2de446a8a4a81b70fac0b5882f105621845d980bb01b61cb419a43f59d520ee21f5d27902d63aa400983d98fd20ee63fc87fd0fa23bac53943ab94f6323454143918c2e20242d1416b8a4605ac430438981720e420f6d011071a1cbc22981ed0ad50dde1b8858286ab1c5413183ff104637c47a791cf06fa4b7219ac0b921a215ac84480171d260724aa7422d8e0a095c2cf80bb16fe45a4417845303d905ae392870522d2095c417805f00c20b7c76d401382d61f9c009833504590bee3c791ae8027004c11283770c0a017c0b5838d1b920ae61a6882a845b0c340b58013044a0ddc3028355045a11342b1805f033a01841dc83ad07120c2c92b81dd00e60eac17d843310c20ae425384a9120220aa1d5c05f07a613340a38489030e00321c4c05f018634f41d585830712041c22e43b987720cb440789f5144236e441d43b99326261c4cf8f97131d0eae74883ab065a261c4c78be5133d0eae40782d39aca2842116c605008a16fc966855308d2114c0ee81b505a608b43f586df0f5247ca1aac35501b716fc2b3401386ee181402f816b061a42c405c8557013a49e400981b50ad613cc2238629013e21fc08d820b06161f9ca228fd5028a036c241401386ee181405c839124f205ac2178557002649a41ce80f9065626c44d68c4713490e76510832b13790e46226856480270ddc2178aa302d602e418689370c0a49e4002855700be1fac2b587e709e605e400983fb19ee29cc5158a67149a29dc1fa8ae486ef05ac1869011013a0b8c17080bb00c606fc112435585c615ac226901086a70f4c039434d9766218219ac7ed02d50c6e1ce8dbe82d747f40b58ab285ef0e741c8416b8a1e227c07c91fd1566143c44f816a84e320cc58d826502d630344fa4265901e0c6466641e98a1e02e43aa83ff205a0ee4a1e416b863227a40b589e681f3285c07c8a1482f30f6c9f38861259a47cc2808f3882e3001417b41519ade176c2298df1265903fe0318df10ace057441740e5872e44e2052c7770fed014e5bc83db02e2014c5b7838706f620ec41c8bad0c26120c1b8827105f1014e5bc817107b620cc4178053107620f43ad81790f720dec05280e52b922a1402b8dfb1e4e1adc07f85eb0756)) (q (ReplayFast.packedGroup 6 0x1424ac289eb136a377c0444131801206ac1d18131084d0ea60048027074633fc5218a7f2a42266cac285c1109612ac0448ddf13710e8e0138a1514da29a449d8ad724b62b921c7c8091da10e260d5837d80122a742138ddd153a109c1b681319a023e2c098436d9f1605320d5c1ab0fd20db20d5c7e903560df21bfca1d22d6285a1bec6c70802134c1be8dab07f50df6304819707fa281a137c9d31ca627320d5c7e910c20024013800504de06ac0ce426f800a2184004802704de067415cc38d105109be15c8dfb0a060df40028009004e0674031826f21660c3456242b9800a002401382b9178a067215cc0050012009c6fd82b903390db6363836d20d2203c41b42b9871a0ae21bec6c70012290451d8a431b5628da1bbc6a513290d566778a3e869b29343528a4e869346ec3fd43458ff2073c877431585ca2ca217ecbf713550bee2d28dce85cb450c4e7429d863227ca14ac31913be1af44f4428d80820a32131cab30fed097e671899e84b72b3412bcbf3136907fe0ff8a1d13ba418c4d341ff83fe2b344f589b50d8a2b5a0ffd38913dd03ce505820d2afa03cc4ec41e995062b345464131804e27845578ad6823b2bac52140bd95de02f204dc02715ad02463f2800516a500e650c8acd1439004e5678a7e8013004c00481d501121f94098401988a216e41d140138012022400c801307ae270c510803913ea00040488a0d07be04c2048c0130012270c50a808908c500e6009801920ca218439280392536283201cc013003241944308039143228541eb85988027006404d872525360244009811d0135054e5388a350b322a0a08ec7d500321c9400480890ff21fdca5286a118e2069c33a40918032026c392929b00261f5404d80090112006409887250ff21fdc2c68ea90d42051c2f280910fda02b408e4131800a2e5a07fca83278a306a073c6e30fed004e00c809b00121c94151801313a20224675829c8137004c004808900321b1c430809b187e419404280e70faa000457694f081cf182404489d513a2102c21e8bd28027002400c80570136195c0d38013007231c404494a5172d00e600c86cb0e4a179432b897b00ae00243f591d9105e37c404885db04ce09843f488f1007237d433091ee8027006402b809b0e4a35544bd800913b2273407389c107622de436587250bca195c4bd805707b620bcaee826d0026054c07f8d8b0eaa11742be89470d3d039e00c805700121fac8ec882f1be2181c2ad85610bb60c541a2837e8137002404480190d8e218461f906501360ec420784008137270450385f313ed006612d87e50031012e04487f680330024a0e81e90012012c12d801901ce202404d40e78112507430b87e90359006612d80090112012c00c880b0fd2270450083a91405006600c825b0096184c04dc7ed1bf9006600c825b07b63f0c22185b30ace012c041821b001202243f4845d2716026c3b981310fda09048c2873f12fe084a025c009283a07a4073825f0c2e006412d821b23b216cc404800916f20eb40ff863104ae012a12fca6704b60024044941d045b1fa40e340e7803200241ed822d04ae096c2d98fc301ce159a12dc0090112507428f42578b72157c2b391d9016e0d32116c3db1642218438a882f03da476200cc009283a00640f4d4f503af049c53d401981f2002400c81d7283a022412b81e9006627da0f4c009283a0224682825683af07a400c822d07b63efc7a1815d9fa2160a00cc1e90012204c0ae801882ff299c35e8a2882bb07a43f6815d1012075c004941d0112095c9fc8d8502fd095e5338e21145108b60048089283a082675487f883af0024044815d283a185c7618e2114cd05760f480091026057400cc9d9003239d4538415d83d200241ed815d079a16740eb83db1642092443082fb0e2a0dc48ed41d78412075c4038a2f1b0a29d2104c00903d20f6c0ae861303ff1fa43f685a282bb057422e84830b6a3dcca1e41ed86e200940b1c163027a1e3a0f4caa9001250740cec0890ff105fe8508a2882f304dc17b888682db2a743fb415d9fa6120a0a3c563098e114c33591da8097159c7b9814702ba0e3c6c6804a828f54a47b2805d009504eeb32936105061adc78740e79ee60bda06dc0150ff102568098498802f2e5c3fe816d13a9004e0ae815305ee15aa004c0130012404430281ed002e0e2493c809524d222cc8f1409580124044302801724f20e240f680131552039c00490110c0a005c1c49279155207b4009809507fe21841dc87fd03d21aa204ac009071a2c6c8088605002e0e2493c8aa903da025419a8a7b1fee32c451a4095801240443028017071249e455480b903da0e34009817901b615ac395856d05ee111c27c848302fe15f475383b90ffa1a8435487b120f6081c6d14017802e1f9c00490110276086c748860503da0e3400980951d22051c3fc416b8762543c19141478fa210ba0a2d481064504ee75480170012404430281ed0026039a06dc60501060ddc2b3409587ae1fe200bc01724d20024808860503da0e34009825f0436036c2488acb0129036e16384b91d22036cb328acb0f7a293430a834881b7281c4cd89ef165a294a04acd7b140d005e00490110c0a07b4009801700260024808860503da02543f483f4812b3aa414a408385fa159a00bc21b06f9002600980090172) (q (ReplayFast.packedGroup 6 0xc6411640078012009c00080f9026203cc12080070112061e3f6851e81e7002400080f90262061c0038715004e067443786d91baa55bcabe867303f60704222830908b208f430980f31e122882079c009000203e438a8131030e001c013819d10de1b64abe8dd5038255bc339844503f60c2422c823d0c262afc07989f2833b00244ed89f513f214244ff40078e2a001c10686d71d5e0dc49f991691aae07f20c3c00101f21c5416980f900021c540b18187033a4d145cc419da3b20d8412181fd105d061e38a816323b20b7411e41318012061c0988a171bba1fac26b413181f200240988a4714e229ec1ad8d008263000407c818704820024098949b04820ec41f287eb22d904c61b683890b4206740e7819d06da0e242d0800101f2061c00480271a960cac19682f5101632344d9813113290bd6120917a833b0db41c485a10012009c0ce836d0712168400080f9030e090400480270fd6280c40587f906560cb44da899702630bd45cd83d10e2a04c21c4c1870012299c7c582058fd60812098c13122d10db60c3800905ab28f43f58a3f1f163232120c71502c60904169c3d103d909067f291d906be0d8c1ea8243001a018c1e283f7031108f6098845d03fb0fdc03141878012009c0c381f995321fa4431418d93c216844f341878012009c0ce8187031a068e26b8a16831b061c00481fd15f2063464683a8831b0f345394187800203e438a8755031a40b408586f706e240448b483f7085a0f8405e822b0482098411e83e305ce003405594c505aa061a047c5ed011d03e600481f91f1603e20a2c9ab177e28fa07cc1f901f200240138145084e1fe4350808915a20e720a2c1a303f2051416987eb080d0b4e00480f903f2009c50a84270ff21a84044832b15a226c20d1c1f901f2002401381a30ff2022446f839c83470514004802705a6068c1c4836d14360f5e2f0861716f219241f887f886db009c30b8e7314320db43fc4389834607e407c8a690012009c0ce8a150012009c46f85c113610b4e0a28809001228ec30b81a3161220da0d1c145000203e43928009004e195c36581a3033907e60a2800903f22a6494c87e9064620242d08a1513ce3dbc5fa41f9828a00240fc82d306fb28841eb8a4685a72c6c0138b7905a507e60fc80f8864728ec7e68a0e83f300043928009004e1fe4b32830d01122acc90895b709fe0ab20a2c009028a2a643f68009028a4a641918a990fd207e4a9285a107110c8e52085a114d507e600080f90e4a00240a28a990fd2009c19185a1142a279c5348ad703f21acc4d84323800203e43928009028a2a643f48027141e28fc4f08ad703f205ae35989aa828b0514544832302d61fb4269416b82d60c8e0a28a6b00120fd4520416b8012009c1be819c829b270c4e6854d1fdd05160048027033a051407c80010012009c701839d0ff105160a687ed0012009c0ce814d0fd60df40a2880f064505160a687eb06fa05ac0a2437d800203e43928009004e237c5e283d1054a08943fc414d829a0df451083d794e214244f9437d8012009c0ce837d100e0f5c50c874b0f3e03e40048027071a2ab43fc43d78012009c1be8389029a03e41dcd5850a12599425589eb0b32277a1c4ca1513ce31cc534437d81f20024013819d00021c944b983458012009c0f542ef8012009c169ca1519aa279a0a6c1490012291c3f58b09100e20dc7d18a3a82930024507802719aa278207cc00901f228845238a7114f616842848c8d170d03e60048027029a03e40a48a0f142a285c8aa85a114322de43fc87eb13ba0bbc3f482d2829300240a680f9101205241a285a12b0a0db62f0880910760fc432443458012053407c880906da1facaf541498712052207cc14d01f20d1450d8c3714310d1607c814d0012009c0a4837d19b60db42d08d01068a46ec3888001132e0bd439583d1178a0c8a1bec14906da0f341d440f98fd60df450b8a150012283c2d0814d0002009c4ee80f9190659943fc86d1134e0c340448041189a4a0c1eb895313e90df60a6837d14ea201c3f593f886fb0ee41be814d0fd616840008009004e361489795851a021424b3289df13460c3404492d50d4201044038c4d250637f41ebd211071a334c1e8877305c50ee60a6800914820024403838997d63d1a1bec14d0fd630221b6ca6714d21a941b68c8c829b00240a6838906fa283c50b915514310df60a6838900120df41dc83d70fda16841fd83b30a0e4f121fdc3cd1b3a29d21e6c5a1191a0f321ebc7ed07ae0fd696a958487af1d2c1e6c50913d50ee60138a3d147e1a9456b93ee875314244f443898fd20df60a6861b000a29341be8c8d25e10df6004861b146e0e24ac2414d94ce0df41d48a690d4a1fb40a643a98fd20df6533800506fa08121c4c7eb04c90dfe8f48be10b910df600487eb04ca2b1a098c3d10231012e3f5801480032184098800117761a840048027000e012a000c37d0262218400480270002001c5dd808918090006000800907120dfc50743898fd600041c48d010a12458a1c4c0090bf21fa40d5c005084d000609888610d8e002401381ab0e36001c5ae8bbb104e2734367800113fe258c8ec41ab801229b453386b7142a009c56b87eb13cd04c600481ab074604c45078a1d19ea2862098c00903560e8c1c483a90262041455786ab0d8a) (ReplayFast.packedGroup 6 0x2340aa8015042a00145a48233042a001400a808d010a005a119c215000a00540468151169102ce059888c82a31c6c0008c1302a200a210ac01503f2023400a83df03733aa400b408d800202340dc8a7714da1f441198215072e027452185a116b228c404984e4842b06e453b89d52c9a00040dc808d04660ce42508a770fa208543f6800521da294c5428653100e1f441208ca71485090649986d503c108560dc808d046629dc3e88a6d0482001410a429b91661fd2120c001007a1fa45218a9d1a0108ce04681b903a229dc3e88214845b266c5368e7513a907263f681aa837306e4046822d048229d20dcc233037208b474e899503922a8c64289b2839308cc0dc822d1d3a0234000957f072e36fc3f58a7315ca009c05d8df12a5106e60468001153e55fc1cb878d013a2bbca94829b10d607240dc86fb09ea4f320e4c86b0156072403086fb09960e0a14dc001072e023404e809304e908b635b87d104590a3600083c120bd08ce046941d04661fac53982818fda18f2120c7ed104908ce35b941d045b13a404642158fd643b2102c327133106764c68327138d0236000819d011a29dc5368205005a36145184205842a02361028a67033a0004046802d145603942d58e78811b08144f4808d1402507400a8acd14e61fa496b8952840b00040ce8205005a09d4072c0e50001014e02983db0b6a020a046c19d0002023453b822d005a37a4316422d811a085600a8a770fa2453c02c8a9c81e7352c521408d8002067410a808d045a507400a84dd14ea201c5338f27000208cc11e800114ea0e1c1ed80f3105d08ce3fb88bf07b108b60ce8001040a08560168de904e9081600a8aca811b0674046822d040a023610a819d011a0054119408d833a0234000423394ce0004a0e8233047b352c20c4233a83a000401e851e845b00045828ff915de21ac82990130bd50856000819d15960054046c02d011a09d20ebc59d03ad06760ce821514ee26e40e88c82842b06747738aa3042a06747738aca840b2a8c77741fd804e109c74c81fd0ff106760ce81f3004e08144f788b7133508160ce81f3004e3a620feceb122c507e60f98b4883af0c4c22e813d001906260008387105e54a40c483c50de217ac82f419d833a001474e8ea903f2005456581d1933616bc5364053957a074466680532a1d06760eb83db033a08140f841d783ae06740fe81f0841b10343fa4205800207e41c987ee83fb00040fc837b07b20cd441a8e770726181403b41f98002086c03b41d7800207c40468cf1165e37c40d3839325c62a746e286ff1ab6075a0f8d41d01b5014e1db805282bb05742b3419d91660674a7d81d7a7c61ff20e8c29b13fd067653b8a311b0a29b2058c0b100010566911806a81630cfc05841558002053e1cb908c829343d40004121802a1fea088c9c70a8e272207cc5491cdd03ce65b90590c260eb42418d892ad1026e00a941d0ff501be00a8016800f14dc000c001000d00fe0138009967e29b2003c03f000d00060048e6b000100fe01f87ed01e500fe01f800901e6026c0f98893031a05ec3f480f9022216840374111804e28fca0189aa81f300fc004889303e605ec01380f901fe16842bd40ff804e26ac8318a42813703cc01f858d000200240f988931bba063418c87e901fe0f9404d85a1191e376453380c303a2465c0a786dd0682010442a82330242048c16f8ba6813700fc00488931bba07cc2c68001004e28fc04d940310aa26ac8f48be106820104201806309fe06ea07fc0f3007e00240c687e91bba07cc01380f9153a2b5a04dca9d013503e60008009082d03ce01f8009153100fe00087e7007d02a61998ee0807f002401f80a901e6237410640a98152000416381490a92002401380f30c1203e450d89dd13ea378c50c40f985de02a40a4803f0012009c1dc40f385de052401f838d155a5612054c7e3000100fe00087e7001200fc50b8a67075228f201fc0010012009c01f87f50fc61a9450c403f8002002401387f9191a0c642774033a3d20e3415c8bb321e605542e14001806600247c58001000f02240794001806603e40008009000e4a6401f839d17ae1fac1d540078066000407c87150012009c0038a0f142a377468087f90d4202a450b820d0ce6104c5e284ff054902a68aa88c8800f00cc0048f8b007e0cac019800701f20004004802701520f5c4d88bd70066081453340a993562f5c3f5879a807f00cc0048f8b01e500ce01f8015001230a401f80f90066001c00087150012009c057858d03e6224c54c818d0fd21b5c0fd8673088a0c8c2d08a69280626c46ea830901520a340ac815b111902be00a8b48807f00fc00080f900662f5c5598009004e0d3c602820c807f03e401980010e2a002407f81f311262a641f286d722f22f1401f81f10ce60444125844502aa02ba07fc00101f200cc5eb834481e700245a44033800e002407980ff1fd600cc1be4131831a0c646ee4033826200cc5bc8a1480670c6401989e68263009c0fc8b4881e7005401381d7002a20240798b49031a2fac6ee40ff800e03fc58d8a0b16f227fa07fc00906fa04c400080f90e2a2f140038009033a0c3423d84cb09ea410407f419d8262001c00482810fd203fe404832327f257ac8aa80fe826300241be8007001203ce01386170c42285453389e71496))))) (q (q (q (ReplayFast.packedGroup 6 0xa600c801714e22a3453d86b700523c2c0008a9f034e55fc1cb809d017632645448aef2a5237c418d826104ce404c0ba4029802e2a3453d86b714e23c2c00b8a7b14e22a3401480e5003100a64cf8ec11955006600c8017151a276416487d505a1006600b8a8d14e2006401487eb150600f451a803f19ea291a01fc151010900f600b8a8d14e2198c4ec4029802e276400a87d5151a30a416880170052276400c87d514e22a34042886c8053005400b89d90faa2a341688019002e276400a87d502a24a643fc40198032005c3f6817080334e3400bc001011a005c00c889f005255fc54f85e9037a1cbc05584490ce61fb435081aa8053023400b8019113e0004016806f002e000400c802d011a0524122806a8033005c0468019007a00a401f8053150a043c40388370fda065a02ac1050fe9014e38d8053189e01a403c403f805200f40138019011a020c11d848d011a00a400c8083047600fc01e801700020a9c3f585c900aa043c30488370c361fb451b8cf525e1025629a8426810700f401487eb00d501e638d80530fd6074402ac0010e361fac44687ed16de0e641cd8371017a54d4a238ea7062500fe014803d004e1fac5348f8b15c900a601e8027002a015403c803d005202bc0c685a101fd00a601f803d0032005c046800100f200a415385c901062af4309861b012a16dc22e84831c8e343c0d980d104d102564f18a511ece27ea041c00100f2005401e8027047900a600a803d005101e600a803d004e2b347b58ac6807f005401e8027007e01560798a6c807f023400c8053002a00f40138017007e21bc71f40538e3600040c485c907a201e201fc00100520a9c36d80b2807b006400b808d00020f6c1b980531266005c046801907b60dcc02987ed007a00fc02a853501064fac3ea84bd13a5020e4e6813f13fd01560468019007a0f6c00b8085007e020c2c685b500a608b43f58d83266d014e00c808d007a005c029803f87b64b8c0a38b7f0b6a05e201ec3db000205444468b6f08a60dc402a401990120064013803d14da290c30b803f042a168406d403f807a29b400c8a430b4227540138017011a1c6ca908d2d0ff226e400a8069043500f600c8027002e023401e886f007e01bc04a83e5046502560008387056e0a340ca892316fe4b8c33c844f099500fe00c8027007a005401f8b490b422fcc4d5406f804e224c29a87f4807f005400c802703f200f600c8809007a00fc0878d0714761fac49d8f8b165100fe01e8019002a00fc1c7802700b100fe00a803d003220247c683d90fd200fa01ec019002e023438d803d0fd601a4035c893037101a600082a70db601046ea867304461114314403d811a1c6c00080170032009c00a803d054e1b6c0208dd50ce6088c22280990a3d00f600a80190053009c44987f88033202404680010052275401e82c902aa006449987ed00ae0be41ec4019811a0b240aa801700d6015c00c845100d230ba035ca6d13724934518403d800200a4536808d02a2021451889330b5601ba014c0290396025401e823f00d610f479b4029811a00f404a871b0052248c37b873f029500f604a8015007a072c11fc017011a012402b801908a215e2024c5350fed00f604a8017011a000401e8049000a4a2204ac08d02a20254087814a845b0544042821b8fd604120a5c8090fda0f6204ac08d02a202540a581cb8faa09ba0a5c617011a05440428809106e253cb114107829621da04ac015011a054404289cd0be628a200bc017133602340008095020e3c8c4dc832f14da561444f8a42820f08b400bc095011a000400b821b1e4655fc54f8331017e06f40e2823f0b921fac3f6802508ba148408384b30792072a11fc0950002005c10d957f017e23140468a9f038a06f41988f23101208fc1208617106e1d0cb0e8fd7136d09064c98a3b06ae26c211fc001072e1c6c446916508f613d4265423b800223141468137027a2dfc97185c907c208ec11f800d018211ac74142339e6e269210dc01703e602543f5821b04662adc2134233a90a3f8c67a8996843707cc0138c388167172405941d18b920fdc1e884b727e6115437a9535288e14a464f818e837304142134017811a227c0e88095011a06e41ed823306f6020c00b82f917520f6c22e8f730b9a15aa00bc21b02b202340dc83db0a9e015c00b421b811a02540dc821b04670f6c00085cf1189086e0dc81d1011a021404a83db0b96020a0dcc1b90c2e20240e88095042b043c41b41b983a202344c989cd0faa0c9c0dc81f997e626c20dcc993139a0c9c04281b883a3025404680010e36054444f80291246074411b83db09450746046871b02a2227c04a802912461bdc39f88091a0e0742014c0010e1a11443f5802883a3023444f815102b2085204ac09513de266c0e8831f1692023444f8095045905560008049113e1a8460389d4812b0554773809503f101e603c83c509a10256046889f02aa3b9c04680950436001400b800500ae0c94306421b82aa3b9c046821b07b6153c7e280168437086c04a815504de0e3c3ea89e720c626c210dc1551dce023402b81b8812b0554046800100921a8404a800524f9033e40483d8812b023438d8001046600a47e2845108e6086c06783db0c0e139c899809484670554773808d0002012436681b8842b273463089b082ab) (ReplayFast.packedGroup 6 0x28e025808300d6026e5658bd514d9020e000806b2cbe4e0203dc7ed0029014e3f5805300f501ae0358083147628f46c28a228107020c00a806b0fd61ddc4498b28810700040358893047101ae035801505aa000403580150112020c53c8a67139e024416483270dba0acc3f5899514e61fb4029809b14f621640868164813700040038a4d14ce4a7496b8d01106e19fc653408380d600547c587e7000201ac00a87eb253a02340418c8b1505020e03580150fda020a04cc2bb132d020e000929d00d6020c044801505920c9c3f580eb191a001c2f782b30dba265c978805300d902462f782cb0f950236000819a810727342d0804b062901ae000929d00d628f403482bd06a901ae000806b00f329e45ea8a6680d7000494e806b00d201be2d081c680d70af4034c001047100de3aa803680a70acc1a18108807f001c1bc403d80024a743fd40338d4a242a00dc1371cda058a00cc3bd0d09005e0038ca680231af4511400780220006029801b007a00640038001002e1f941cb8d6916aa2ecc5828ee7000a009c03740178002001c00c8d2f000200f400c804d000e00cc00b801b007e26c44de89a3169a269201fc03f063a2d94018404d83e600b44494033800219b442d8032807f279c4f48f0713c10066000801916fa000400c885b007e1c94026801b00d62a6415187e50fd201a2035c02700d500fe00c800116fa00fa018c03114f501be3f18348807f00fc002806e807f00f400a801b007e01bc2d082fd147901bea0e806b807a036a01fcf6b1476273401e89e7057e299c00d89b1035e1afc3f288e1002a00041f688130ca21f7c01f834f16c610ec12e403d8002001c01e833100d6000442d837f21fa43c423d8503099501ae000839710b644e477482da807b001c01e800110b61c94026801b00d607544e0818b10dd01ae003800116fa001c01e800110b61c94154800110b61c94026801b0fce01a616487d500d226f454192990cc901a63ea813f134a0f9450186b30fe901367258000807b1fb401e403f859200fc53d89bd25322d9201fc13f140226941f28c82807b0004003885b007a0f0427e403d800a006c01e81d50fc60b248dd8b52807b0014a0e801b10de28044e089a505922d9200dc001000e006c39286d92132216c159806f176a37ba00dc0790002001c42d803d007e013400d8a57149629344f189c9058e2df451b8f410822263c0358a24809b0004429808c803700fc01e8015000a01a40ea801b0fc61ddc5a9401b800e00fc026800100d207545be803d000a0054a0e854b03ee121c04180910fc6006a048ca67147a27a4187899480371fecac1801b147d020e000885b00d7047c0db4069807a001401f8015283a001c03c804d0a96000442d8a7b14e2107cac687fb023e06dc118404d807e01e4000800710b600f4163837f026a3ec47fb8b7d002a27645238be313e60afc00380010cbe028cac182fb133e2a0c51a811f00f500fe03c803d0fce295c03c803d000e000415983370fce29ec0358a830d4a02447fb8fb110b6152c0268dc500d20e5c643803f0b8a411452383c91766020c70786dd146901a600380690c12152c06e87cc809b0004159885b16fa19b4028804d148e276453d878f06b60f2c2e8825e80f301e44198007007a001404681f08123005c003408d80020acc42d8397067a2ddc2e2904517e205dc5d980fb00020acc42d86dd176a06dc5b78512810700041cb830680d7000419b82b30da601aa040c7770fe901e601e800500a6009c605800700020cdc159806b8002216c0358b6f0e5652c4413406b8002216c7c8404d8e2a0004159885b0f660134842902c80d3000419b838707822fe2029c03f000d00f6000800710b60acc3f28069007a1c9436c8bbb213201bc02987e900d501be000885b0e4a17f2034c00110b60e5c5d38b76807f2df4000403d8002001c5be8001000e216c01e811f00a61fa401f40538fda06da01fc893007d00f600387e50fd200f4029806b0e5a000415986dd10b62ed45b780690b9220aa035c00105661b7442d8bb516de01343be8831162a0a440a04069807a121c0f987e9283a01a451e8c8b147d01a63f487ed0a9250740fb801501360b9400d8a671e82265200dc6a514d227ac00d899680a7000415986dd10b62ed445c403fa83a1ddc3f68120807b1fa43bb81f326cd007e10289d28037028c4b785ed0be2156418881b1003e006c06280f68063299c4f48b4d1401005e000885b0b1e1cb45d985c91861001e0008017000e006401f803100a6215c89f82cf058e132c0ad80b1007a16f40f98043072e01745a5830d004e2d5447a90f30ce22b6429a87fa807f00640298001002e215c89f82cf058e001c265815b016207cc1cb805d16960c340138b550e36124a003c0530002005c00c8857000e0b0c01f830d0fc61092029c001002e0064167913f058e0cf401f84cb0002005c00c913f067a316201fc001075e2d5200cc01703aa00040d28019059200f428f4019802e00043f38019000a00fa00cc0170032014c000863b0c8a16340f98893068613b40408e1880a7000400b87e7007f00540d287f8807b1f9400b4019802e1f9c00a801703aa006454e809080331f8c00bc017151a00f4013929900323cdc4de4029867e065405a8124803300a4000814f003100f6014889f0031)) (q (ReplayFast.packedGroup 6 0x1ae00c82c9064e01ec0028089002a066403582ef05ae0262177c00501010b6e08481211c4e043216bc6dd03c10abe389878f0f6101ee03d801882bf1b5c2d9847308a23f140af84c50a7a0b5a0b5c0f102d50aa66ee80ca851f170406e426b8fc6048200cc1990032147a104c005019505ae0b5890a80331f9400c41e3835228fa0ddc6b3130106a62f38358832b374c0a5417194061ac44fb416983c65792072c5f70e0e03920adc44f088a47746f582e5026e38dc060405b80b604220a2c65502e104ce38994fd0a19042e35986b113510166ac2813e803300640cc8058815f0aa41f682eb015e185c0a8802184aa00ac0b486488033066400c802114d22efc4d84021804200640cc8d4b0332051203ec5ef00d900660108c290042066403e810b14d227343fc8a15023e28ec7c5801913cd042e010807d01b306643fc85a11bba3e2c4e3813f147e27841d98d8f094a1a0c48540cb83321fe203ec021033201f456040af8e260f0400d80af06ca1cfc37980cb02b501f60998021083206540858f6f023e020c0cc84a5075a1fe415986d9112607cc3f6834308ea0a3c28d807d04d614f406c410b81061b640cc871303521fe2057c01b0d821bdc37a822b021609241e28385015d06a6159889303e61fb423a828f208d06560cc8d4a82670084099819914d227fc3fb87f905b6496a099c021033204cc0ca8d4b027d06565ea8a3f0fee1fe416d8f8b13c104ce4fc8bd5014d039e2e089bc80430664010851e816f0fe403140218042020c0cc80b701ce066404180b70fee1fe42d58ee30d6628b205bc6d724c100860cc80210a3d02ce09081ed186e0552010c083004205340ca819902a606640418021029a06543f682ed035206ec073819508a6112c0598133016e1cd2099c19508a6112c05986d92ac60abc03180b7872202da059c6d90e2602cc1848dd50f1e04cc691858683771b6417d8ea92cc906a60cc94a50ff1065636c84510b663f146248735067606a403181bb043a52c2010c1990a3e0084090811f010606641778599021900860cc851f05ea066404182fd08a6008410440b7826e0fe417b4021868616d418480b7032a3efc01085df0dfe0aea17ec08303320bd436c820905f716d45ca95e285eb0664041851f05df1b6493042ed8fee1fe437185ab146a28b416d89de813f0f0419b86d90a3637542f28629015a027c339813308a60c22172c3c106b90b7602882c285b7369c3418c16800f001c9fc406d800e01b2000c0010bf50b5e00084ce85ab0004a98426b800209aa0c1c00103050b4e000948a85a300042fa42cf80020f9a150c00105410b2e0008476858b000416b42c3800e310a15fc00123290aee0038d4c8573000441042b78002479a15ac001077d0aa600387508547001c313429180024632146c0011b3509fe0008e9e84df00042ec426980023eba133c0011c190986000884084bf000480e425d80023f3a12ac0071acd0906000942e847f000421b423d800e1e7a11dc001285108e600094a68467000495f42318002490a116c0012cbd088e00094d68437000498442198002524210ac00716450816000947c83f300049bf41f780020c020f8c00126ad07b600092f283b700049a941d180024eda0e7c0012701072e000929c838f000472c41bd80023cd20dbc00128b906ce000944083630004a5141af800211fa0d2c0072695067e00092fc83370004a4c419980024dca0cbc0012185062e003861c8313001c84a4169800e05a20bcc0070c4905de0038dfc82e3001c3e64165800e2eb20b1c00717d5056e003883682ab00045434151800e20ea0a7c00110b90536000885e829700044f841498002287a0a3c00113ad0506000899c827f0004522413580022a2a090c0011501047e0008a6e821f0004547410d800228ca084c00114a903fe00083a681f7000453c40f7800e2052079c007102d0396003881a81bb00044dd40a780022822041c001253a020c0538a7301ba2b3453b40dd8002001c05389cf14f20394028804f01ba2b8450b40eb800229e494e8e3d14cd039600080a714f203749ad8a17010629cc0728005039d039653d8001000e285c5338a790fda27a49fc83b321290376000929d0a3e0004053808314e601ac94e80790d4246ec77580d11d3a1fe2068c5b3056601041a1821f03c23d2c06e40a78002001c041929d014e0b1c0688a8114d2178c5658a7f00a2310a053c00101064a740b68001000e020c94e80a701a22a0453489d11506286428f83750fda27ac9e2909517d5034600080d081b7102438b81ec8197184c0c740a78002036c041806b253a147c12a890b04a60d0c3508777056632cc7a580cb014e331c0cf82ec81bb11d40ed819881b700040418a8101a31a948d340878002021a062c75d10b21ca205ec00117ee26ea059c7ad210a1bd2058c6f716d21ebc13f82b4806f1bfc01b804e815f0b14006409b80024a7428f408380024a7402c4053939e2b2c04187eb13b2014c00387e90299014e00089d5139e01e435e89c500a64a747b487f88107273c5fb89a080f300048d3406b800201ac03c8a3d14860864565807b153101e60358079153a48340358079153a020c04d81c90029028e0008a9d084501e6000806b00f217e405180150fda457a051c079147a01ac5658a4280f3028c025800100f1) (q (ReplayFast.packedGroup 6 0x72c00a8019824233bc07d40178812167408c40158396094c0e580a50012143c03c80e11725003e50c8a17142a44f44c440098012022400a81d5001e275400b805300561b0c4e280570a4e271a00ac0090112006400a813f0046016a00ac00f003204d400480890106005c0cc8057002900660048089002e01b401180190fc639ea00cc02300da006401c80090112066402a804b0ff2080c1d984a50f06232a036c02300120224041801700ae066497d406b8e7e033a02ac0090112003c08e4039801e00240448083002e287402586c3141a015c15440238fd2005e02a8023001e00e403580170072015401182c703c6003c02a82c700462c440d48a4280730024044800f033200e2035c121162204d202ac00f0012005c1d1800f0572002404480d9002f01ac02a801680d7003c0048089003206640ff40558012022404186010012003c0448199003d012e0048089005706643fb40198fda005e004808904110056327810c802738f407b85e71475002600980150fd60022009c2090fd2002600781990012004c09082d300a9004e00b80130012005c88b8018802f1f9c00b4019802e1364004914b174a020c007819900d629b200bc009001e066400b89d11ed255e200bc0170012452c0ac8018802f003c15c8009002e0c9c4cd95fd132e3d442c681f315be3aa200bc0170012452c0cc8acc802f0024007949314d90026004801700273c040cc801304ae3c0400cc00f03322b3a009cf01001e066400940178012003c0cc80170592006200bc199030d00260078199002e00540158017002a003c0cc80090096005c00a81990ff20054041800f033216342d0841915be007a035c7f9000a16842d5807a809701ac26c82c7002e005400781990096002400a81990ff2020c00781990b1a16842d5807b00da2b7c746407b94621804521406b802e005400781990056005c00780150332002400b806b002a06643fc8083001e16342d0841915be01b6082890a80d7003c15c806b1eba55344ff406b802a032c00782b9002a020c0cc858d0b4216ac0358adf05da27da035c18d07ca3ea46d340178fce005a025c005001e066402582d480ab2b9409a404b800a003c0cc804b00da03342f1800f0c06109c5578c67109d012e54e819e804328048c589fe802f003c0cc80170033274414089d4802f003c0cc87ed000a033403d806b0fda00140258019001e0ae4175819900aa00141a7800f07da180c20c85ef0122109c00b8a7f25e206940c58020802f0014007819915ca294c6d9867f002d01ee00781990fda001416a406b8096003c3f6800500da180c035893b084d01b6002800f03320152035c005084e2abc7b0884e8097003c54e803f887a067a00cc019010500ae0908acd0269006600781990032007e08287f680331b6c0f087ed1581003e00c804b003200543f38199001e27344e88285003201ec00789d10056276432e89cf02b21b644e489cd007e1144286801e807f27244e6854d028e00140cc81110fea36cc3408572805727240cc82ab13b219744e789cd000a1b5c7f48487139215340a38019061a1dfc0cc8111138e05e42f787f50d6626847d2895b0aea10a418180a10186236c325400f80f6001400c808903320c9c035800f131e264c4cf89970056389c4c5402b803200ac00fd545003d00ae30d8019064e050416486d905661c4c94d807d0339003e035801905920c9c03d8005011200540cc8099001e00ac01f8a83181e28d201fc2c9064e0fb41758097083201b401f81ed02120484086824121d101b600286e3165100fe002803f149e28b46808fa509163e6a01fc0ad084d00ae00c830d002a0224164806b001e01ec0cc8327013216ec01587130db20acc1e085ad0f1e035c0c987910246082c33a402b80d6003c0cc8019002a01ec04483270592026436c8132801f066400c801500f6022419382c900d60264015800f021e2a0c5388a4717c62a240488144801f066400c801500f60224035802b0166006416480150516022410f81dd00d60a9c0cc807b0056093c020832701321b641598005061a003c1e0851b007e03d47b780ce807f0d747d391dd027a1624060400f80f6003c51f8a03035e319a007c19900da238452589ff14d628ec0bc836f12be00fc00780e511d901b6aa8806d2a8a401c633406d9ec228da015c2c9043e077436c8041064e0264002802b14e2291c1378a5700da041c20f8cc11e7e0fac061845f0a5a059c25f406d821e3d84505402b8e260b2436c82b3198e010410f82a7064e0264002802b03da047c090813f00da0d3c08385e1015d01b609f81dd0566251c06485e100d900ae38983270592026436c82b3000a00ac5348a3f25e201f2015c2c90db20fb400282eb013e0d3c20c81070bce02bc31180cf066a292c3a9816f0055041e0ad850c813f1c4c164821f03ba1b641598cc700820a9c0028947084e027c16080c9019e03d433f8a4b002e28ea07ac41f0bc601b2064c23729ca018c1c186290191027e38982c90db200144ff950f036e01b204cc3ed05d6027c13d809902a6025e16d80050fea1b8c0b8861f015a293c51692f114fa36cc12a874d1102220c04b848f01ea041c32640ad8d622894aa28a2e813309ec04f86d905661c4c28685e50cea08442298629015a0704184894b049a40dc3c78113055d) (ReplayFast.packedGroup 6 0x2436595a4821700244bd92090d96022c03180bb07f20b8c2b3833f1745031600480750189041e50686bd142d03d64498b9281e74b6435e88bc81d71d5408b40e780121d5403a811681cb1f3c5c987f7092a17e456585931499031e787870b0505027e004833d24120b8404f81b5015b06fc113408bab7e0022033c36701e50196027803180ce38ea00fc01500331fa42954015802a006400f8121026a0b4c5e9402180420b1a00fc7cf002a007c00c802f00621f3c02ac7f70ff21a84930800480631f3c00a816c8033005400c8121026a047c355803100aa492c0864055807a073a018c015003204d409081cb1599006600a803100321f3c56780e4807b002405c839e80631f3c00a8031003d00ee00495550f9e38f403286ff06ce17942aa4031801200b43f6852a80331f3c00a8019003d008610a80210bc629b40458a14803300243e7801502f605b200ac0310242047c01d80dd0d660afc018803b01ba047c00a924d0219005600c803b00621b5c00a81b304f2009a00ac7e7002900ee018811f0076048400a803d02820b4c02a80ad021a1ac46c040ad8db205040a482c701c2052c056926109820422056c02719fd0156018803d05a601a201ec0090062047c00a82c7003205ec0e186d9048a19dc013813f1126138a00cc031003100ee00483ed0062048400a80a70efe047c02a810d0d6216ac01e896101ba02b40a0803b0fce052c0e980c7173a0ed4230820104b20bfa056c10d0b560b1c07380331b7a042201ec11f0b561ac401e40558012047c09082c700aa050416980ad12c2037402187e70296039c0af88d90211039e01386648133026403e40ad82420154169958301f5015602a8008806302b40188ea9172500c6056852b12161a840189261005d03865688008815b242c05680310a56002400a82c700021fb407286b101c205ec4498a0d1a7e277a072c7cf002a060c16340e18d6626944d3836b02d503662b5844b0c51035e93f8008815b00240188961015a020c06580d70d66265c5b68a6881af00240188961015a020c06589b116da2602065c009012200b2056c0ad0f9e035c065852481af1f3c0568ea90ff5032e004803112c2010c3e78015058e057c0f987fa815b002419f80310f9e00543f3802d015a41448e040ad8f9e224c3fd40558fce00b2018c01500a200c402782c714d2178c15d4031802a014402782c712161a94075401580aa00c4090810f040a00c408780550336048400a80ad01b2043406b82310012005402a8031024202b4087819b01b2043406580d780120a5c06b80dc81b3009c36b84510a1a07446ce815481af1acc05240ad801200c408780550292005405681b301972f5c0e8823c815b00240908297051d00c63e780ad03d2002405687cf00aa00540188b1b059e032c4f58a7f047246442c6825b020a2b7c24080d1947e16a44cb40cb801202b402a803116360b3c3e78015159a242c0828e8f0d662abc4dc84810ec500c602a8031015a005448580c380121a8435986ab15a226e2056c0ad2366015405687cf0062032c58d890b0d66030c06b89ab134e03444d240d780120054240802e8197015401880ad0f9e005448586b10d66032c06b80cd27da030a06bc9ab134e034681489b0819b377c00440cb80121f3c0db89a5163203a2056c0090f9e015400a80ad1506282c5108a71019627cc18b9403133e09144de40cb801228843e7829701cd02b602a8015006202b458d890b0d42030c930852a8187002402a80310d6209dc98584a480631f3c5018031143102b60048015052e14ac00a890b0d424984085405580aa043c05680c3051a03266be811e8187002402a801512c2037408780a7024206540048055024200544b080dd0d661fb4059c23b0ff902b602a8121015a04d43558bbd00aa02b409a8121002a2f4c11d803305a502be004814f024204d4355805d0526114c204891c815b005402a80a7015a0024090896101ba1acc0e740ad801204844b080dd021e00e40ca40a5a496047a01cc03900b5027e004838304e5026e0048ef70cf2070c372405580aa14aa04cc00906623ba446340978a0a0d4c2b5407d8dae02442de80430baa002404880430dae0cc4904829326563c6c22284c50aee01f4339409180120cc436b85fe80b700241988ee90e6a0a4c229840925364b3202ac00912161a843e7801500aa041493087ed005a1fe402d86ab1de102263c989b880ab002448586a10f9e00544b080830fda498402a4083821628b436489b480bb0024198805d072a4e84aab8b4a80fb1e940ba407b80123f1428185d680db11e40044039801200cc1988ee90e6a0a4c20485d28067002419f85b52381005604d8039003201b458d801514f6285c500836b14ce285c0c48006802b00540e58033147e352c534403380660062036c039002a01b451e800903961fe43fb85a90eee00b44ca406d807200540e580330ff2016e0048a3f225a16a4016899680ab01343fc405383964eca025ca692a764fd201cc0151f1601a2015c34b150500560e58019002a094a00cc1cb0031005600a802b042601e400481cb0eee143cb1b86a5150600c61b58a69060a2e12015c015007200ac03c86a1153a1ddc06880310012072c3528a69132e16bc1144039839628646778a168057002403c877700ee008e2048ff0802b)))) (q (q (ReplayFast.packedGroup 6 0x7c2011c07b004502b601d8015008e007c55181f126620012023c03b003e00540778047006602b40c582a10fd60482056c03b003e03bc0238033000a1512023c01f007603bc29a8047014f00140cf4047801249e4940812a807700ec08c801f0396029c002829b0012029c0028047003e00b40fe8015008e029c002801f03960832053c7e90075011e3f5803b803e0054023803b02f21f3c04b80a7020a4512053c0090db6569204bc223063e09a201dc009008e007c0a78097020a3aa401d955700ba48243f685bf084e026e2298469013500ee02380971d5200ea04bc0091bbe011c00f8a9d043209a42d7819e8077007c01d40478012011c00f8093020a025c122818c812f002400f8093020a0ae410c825d00cf16ac0cf40478012007c04981050fda00140238245084d011e00487ed000a007c049803b820a067a014c295020d007e00a81590052051c00f87e902cd00a6004806702b20054773802d008e062c00f830d02ee056c002803b0b7600a488d86a10d52022caaa873500c6355462084490156155409280df0c7d00ee0028015061a025c365803b0215025e3e7816a80cf007c08881cb002a0c340b7817702b2025c05380671d82054c2df80ad00b617bc1618db10dfe03aa056c00902220734056873f05e601dc204855280ef01dc00440ad801201d40c2807680cf007c04b815902ee019c0568111014e00140e582c301e6109a056c00905661b4c0758e8b1cda48246ca406782b205dc00f8111012e029c0738066814f043c0d880a680cf013c0e5800900ce44e204bc009003e04440bb8159002a0c340168ec102f2054c04b85bd03121d540564189802a05640a9817900b617bc0c440ad80120acc3698e8b24120644056846f0d3e082c17040ad85661b4c745816f0222002490480ad05c1064600482b30da63a2c9048111252605a462682f1128e0034031819116ee066423786f708b61e84262419989861e846c5419598d2002204bc00902de0acc369807500ee002429e844d0f621cfc1798409012d063602684268317037418e814a8313072c16141878ebe14e43d8418386ce0ca20bcc14b063e05020bbc7e9003d05d608f80fb02e33614086416f8012077c887416b8d521fd20acc7eb003d012e06e832f0281007e00f804b02b205aa0b6c20306322f2a0b5c015028e059e132817682bf002400a91fd156609141d0827082b300540b2815102be05620b2c1490632052a0afc0151566057618680d682b3005409881a3063227ac2bf89e882a300548fe80911565051e14e8a20827b47342c98bcb065626aa099c3691441046e4cb832d1431012e00f80150096046c097c1490656037208dc015003e012c1ce87ed239a027c08a80d906561acc50c40d9934e26c41f789aa81631bd437b80b106e20f142c89286813f002400a8225061a02e404e90b104da0a4407f93a1013e00f4912804701b2046a04fc7ed013d012e00f804b021e047c0cd87ed02ca0422025c2d1003e005418687ed000a04bc3fa80d7009504be00487ed000a0b4400f8015052e1fd43bb850f001f003c1968377132d014e3528681068d012e02586a500a5020600483a1010102460978008803f002400f8121002a02440a0832f01ba258407d86a5063e052c168812385a61fd2048c009003e048400a8091021a048c0a5831d01ba25840e58599023d048e00f8091021a047c2d587ed03da0b6c3de81c68123002401680910012024c8dd81cf01df085c004407d932e0c7c4f5406b937a0cbc4cf405b93c20c7c4c6401f803e016c0358009002a0014773802d0106446a035c00900b6007c0028961028e0562030c7772235016e00f80050f9e016c04f80990265016e004801f000a25841d58009003e016c4b08151000a0054035841f0bc601840b3812311ce03bc66f406b800a2be2030c00900ee00541868ee9003e016c4b080050f9e178c3fa86a10eee14f416182b31cda01ac3d8405b80c2007c00287cf027a016c03e8132827b018400f809f800a04f2030c009003e00144b08af90012258400f8005075600244b0801f000a1f3c0408009003e25840a88015061a0574002809f02be0dc403082b30e2e08dca728947045d059e5278a4d227a263a04fc009003e25840a88015061a0574002809f02bf013c3e782c31a82127496c409f801248244b0815d0b7a057c1c183c5074a12141e483f30b8a1e8415b809e82bf0024904815f0b06431a0afc2b70011057600480770812057c2df815d2599057e004807708120acc36e844d0ad6158c0af82df120208bc25481dd00e60f4c219415f801201dc204844d0ad60a641e9858282a3002400287cf0126020200fc0090f9e005400f87ed02a23b9c016813282b726c418e89e682a300243f6801f12c205440acc0090f9e08a20a9c9e7063e264a0a8c00912c21fb400f81478f9e00b404041458dae38ba09ec7cf23761fd2099c0830fe904a600485b500ee434427f812a8247265c4ca91551319007e00480150fda007c773802d2825007e004804d0b1a005400f82c51d51007e00487cf061a00b436e8ec100ee14f422682d91f8615a42ef8c2d0531005600a87e3003d029e0f68150803f007c0538015021e1fac0a589530fd207b208ec14d203e04a208cc0090d9e569208bc0091aae079c05b856a822726f43648a348223) (q (ReplayFast.packedGroup 6 0x452001c00d0396007c00180230012007c1d0802b0086001c01087e9005a010650a8a4b1f66279a016c00503962d241eb8a111bae2772003ca670c2e001a010c1cb0d4a008450c89eb06322d22015c02d00110086098806e80070024006801f0742121c07682eb1f161fac3f6879b16520d3401580f9066a033c31082a30a2a09f40298002801b003407d811f02e2002408f801f074204fc01081652b090086004811f003e0e8409f85a10fd60232008c0111479003600f800d0042017c4498041084d0136004801b0099017e00f8091000a016e88d804180522e4a010c00d002a008402d40338fd61dda010c0090172027403f90b701b610242b582f7088e0302006c1cb003e0034010802394f6051c09340218012003436e83410082313400f83a1029a005401980430042008c0b49283049e060c7e340238396008c16140218012005400d804d002a006c0108363214e0d7c5cc83e9031e060437983830de2065411540438012007c1d08a0f1476010c4f087e9095a058a019c009001a00b600f83a1005a00cc213404d84963d9485b8717046d00ce0e585a1057a04c40d6402d8012007c1d081cb10910036004801f07421b747c587eb05161e6c2138023001a0d2c0ab400d829a072c00682c280474b6435281ae801b005400d802106be0eb41ea800d078a4f640c740218012005485b853d002a006c38b83710f5a063c39f86131da5007e004801507020cfc01095b70fb612bc171805f0156007c163849716f60f1c0a19053032614cc20d401f8012007c00a8381004212bc6f4814f006600b40268094803f00240108015070212bc065801f067e56dc17187db015611243938d551bd2020c2134021802a0084011806500120cfc1c082c716f60f1c829886b0a660ba420d80b503261322032c0090042008c00a8de9029e00cc01682748067002419f83810782107429982e48047002400a8de9012609d4010c009002a00846f480230d520402011c009002a00846f4802d0fda1fac8dd81aa804300240498175001200546f480930832009c08080f30eee008416181e51aea03aa010c009002a024c6f481010eee03cc013803701ed007e00480151bd2224a00ac015003e00cc01087e723f9008600a80330042008c55940319b0e0432010c00900660194010817b048a005401180fd0062109c36189df06322832018c031006600542d293330632277a036c0090152019e082911a80cb00840ae8014806300cc9748014804301940188015006604bc01981cb0042007a018c01500ca007c02882b5006604bc0e5803080cb008c03380150066059403280fd005232543858015006605940e5801f006300c41634067802a00cc011806501be002400a80330a1e04c42134065802a00cc01181650396007c163805100c9016e7c587eb0f29010e51f86a5147900ce00a80430066007c3f38ee68067010c00f801500ce002400a80430066008c077802d020e169400f87e301062ca2019c0090f9e016c021801f058e0054186803d238200cc3f38ff302b6041c275831d135a152c30a850b137201443f189b715aa26d2033c7e70315016e0048043003e1f9c01686a9002a041c033815a8087007c00a8023008601b40bc805b00fa002416383cf211901f600a806d00464f8c00f82c702f2010c02d85e7004e07cc63182dd1d7101b6036807d00121a84ad2407d8012010c049810080db0024049806d008609d2036c0090126010c00f87e312c20176449879480870024011801500860c84122806d12c201f40428e8f002a05e43e791448087008c00f8015008603140408eb927c601743f480428103002400f8043018a024c09488b3014d017600a8179000a318a021c023003e00542a1804300fa05e42bf93e28087002400f80930eee150c0cf40238fce007e00f80150046010c3f58ab2803f005401180431566020402e801f013e030c051813d084d028e00a802300861fb45594081802a008c0218ab3073a007c3f58080813f287419589b8810304bc12f832b1021017600a802300862acc09787eb013d010e0048023003e005402191fd0102017405480a3087206e2051c009002a008c02191fd1bbe0172040c009002a008c02191fd061a01740e192f51bbe555c0fb87d701760114039828901fd017600a8023008647f400f87eb0266097c19682688087002400a830d00ba3b8404080150046010c0b2801f014605b488d80df81fa458c35b882c81471fa402e4081802a008c021814702be008c021815080bb00540118043028e2c6c00f80fd059e0c644f587450479010e3f58009003e010c02e817b020a072202ec043003e011e051821a808700240118091048a00140e5808080771aac91840238012005400f803b01be3b9c02180470046053c0f9805d05261fb42de81f10d4214d42278b5081bf0024011803b003e005406f802d01ce03bc6c3810793520c744ef40ef98b626aa073c9ef063a26e206fc7eb008e008c01d801f0fda0014056c0ad084e030e0619230815b29fc5218a6d01863402023c01f00762a8c011804700f707cc0cf4047803e00ec55180a70046007c13a80090fda00b2011c0ad002a00ec023804b0f9e007c011807b0a6a1dd203dc009002a007c01d8047015a008c002805703e23a3c1ee89b4804700241868ee71dd20a4c01185351d52) (ReplayFast.packedGroup 6 0xc2a019c7e7005500c666d8148805705e43fd40038006072c00081228007000c3f480a6800f005402980010da601dc1598075030e17ac003835e80470004068401f80024952001c0010006072c00f822504a5006e06d801b0126429c1b181d7048602da00fc0010006005400f8ee7010d007e02982e510d60312006c3c3049203aa001c003000201ea001c003014d002e00a803f0196014c00083c1249201c40058207041d000e3f2800300021fb404b80788007000c0e5800129ed000e0068001002a032c0d380031b8a1fb403c8d5b27c5000e03b871700050036000800d0efe007c063819e803f00343858a730efe072c00087ed0fca025c5664013816a03e2006c1cb000200340098f0f033d004e00087ed1d721fda006c04f0dfe01e40538001000653a2003ce2b00dd000e00a80a30002014c01f82b301de01dc07c81110fda4dc422384d5086607d4096846d0bd6011407f8eaf046900060018007026a000411680130d8a003406e40018002001c084802b003e008c0b281f90ffa00f42cd810c8003001c018801f0056008c0b28001177900c600f800700460594163803102421fa40594031800e007c087814b02ca000c09a8149080a2b32015c0070046007c0b280788047001c00f8033004600ec013802b000e00cc011803b027e000c09a80fd006100ee0018007026a007c0a480ed007a037408f8d91021900ce00386ff0046073c0018007026a0054067809d008200f408f81010fce043420f84ba8047001c01187ed03f1008e0e58007003e008c015c12f0fed008e003801f0122035c3f582da8043293c52b81d914a1004e0018a9d020a03f4008c03b0111001e3e78011000e008400940078f9e001c01080f6801b00ac0794007801a008c3f48003003e0b1c363801103b600cc35086c5014a001a019c00d0fd20452010c011001a008c3f480210006007c37f80b901a5008e00687e90022008400f8003000a039406f819e802300843e7801f0006008c5598011007a0122008c021003e008c008402988120fe404a804d00c5008e010800d003e00ac0798091000a00a2010c7eb001b007c0018021001a008c06980330042000c00280fd00cd008e0068021000a000c3f38023015a0084002800301fa01b2011c003003e1b1c00680210436086411f83ef29a5003601080050f9e007c01181eb00420014076800c8047008400280230066000c01e8544806700840028003153a446a011c0bd00420014021800c804300cc3e7801f0fda2acc3fb80210fda000c00f803300461f3c49d802d1c3a16841dc40338046008400180fd1126019a011c021000603b402f803d00023efc37283f90bbe0aec37f80ba804300843f28003008d008600f87cf01221fb40b040038152000c135800301520084002801f004600cc06e87e715661acc3fe40a980061f9c00f802300662acc010852a801302a4004411d97ce002208cc2ad001100d601a80088227555c00441118532002206ac0d50011042e28b800880030004004410784520022081cbd7001104061dd800881ff171400440fd82f6002207cc221001103d6209800881e73b8400440ef850e0022076c245001103ae829800881d3431c00440e7a20e002206cc1030011035e1d08008819f0b3400440cb965e0022062d3290011027604e800881872dec00440c1a2b20022039c073001102f6858800881773bdc004407580ea002205cc973001102d667880088163350c00440aba5ea0022052d6730011028e7a78008813f2e2400440959d6e0022049d0b7001102368648008811742e400440819c16002203fcd77001101f65e8800880df2f3c004406586620022030c0bb0011017e05c800880bb0b9c004405b87160022029c381001101360e280088087070c004403f867a0022015c3410011008e0e580030fce007c0118165005608ec3fc402b8046000c3f3801f02ca03ec0e58cef0fd20482011c1cb00060144163804f002600840028003003e1f9c01180298012007c1d0805a80431f94001400d8012007c1d08060800700840018033003e04bc06e802b0042000c00a801f0052047c0878149001a41b40a54029802a000c019801f004204bc06e80290057043436480a48043000c019801f0f9e00ac0108113073a1fda010c00900060054019802b007e1a8404587cf003e047437f8727008656dc152830d01ea008407b404380121c4c39a838b026e02d48839002807f00fc08a404180120a9404e8409077500fe3e780030066007c3f68262806700241a080d6805b26ac3598a3e8057002400a801f000605ec0068ab30a560024015800302f600f40168e1b135500b6004802b002a007c001817b001a2acc3e7800902f6352c7b8402b8012000c00a801f02f60034559890a805300240a6817b00521c4c026801b028a02c405583510f1d00a600486d703f656fc85b8063026e02d48838cd2801b00240fd82a48007007c001800d01f604bc05e402395662e4a010c009003e177c2f192790081003600f8003001a00465598019003e072c0b0400d9e6200fa003c0d91359000e003810f003e00340e5811f00062de413087eb0fda0b6a003c007000600340e5801f0042008c014817f1a960042011c003001a0404010c0090682072c00f8091202a0d9c08a817f0bc603a2003c0030fd60174019801f0122))) (q (ReplayFast.packedGroup 5 0x2e0028003001600340078105010a0042007c00b0f9e00140018001002a012411280550105003600280030d42000400a80c100b6018408580e100221904041400b8f9e001400186a10002005404080110106498404c8ee700a90016005800f001a2e4c00580050006007c3528022801f000c00580052376072c00081f3008e041a005c00301f61a94090400580160014295800d80060004007400b800a1fb40e580030002599409c8e94800b000c3bb91bb153a072c3508001002a02d4077807701f214f403982d9000a002c0834003801a1f8c000802b0282000c09f85a9004e00cc0064003800200ac0a08003029200343f28016800700ac0908015001a000c1e38081004203ac06e8533005205543f3827f0caa2ccc0a5402b805600343f3800126e900ae0008003002a020400687e71dce242a014c3c70186014c01480350ede20fc0b988a48053014c80b8bb90161008600a800d078e03ac06180530006000402887e510b2008405f80e700ba027c6f9846503410086006885900a200541e380eb0186000c000801b9c56014c2108ded0562068402e80611db5003600080210282003409f85a9004e00ac01080010282003409f8047006100360108001003605e4001800d1e0a1ff200dc7eb001b00040108141001a0524196802100020b4c3fe4017a3520422006c021021e006c14680c90036008400180150102043c01c81bd002a0944006803d03ae005c0148561022d00e600080150102012c057401b8042000c00a808101ba048400d814b03a608cc00a80810002094494d82668037006c0108003002a043c1e0808d0e6a032439f803503a1006e0108003002a020408780390082006c0de40218042242c001803b000207248fe4025800200ec8fe822501560054089805b217a02fc18680430116046c026802523f2013c0ec832d133500961b8829f00490136089805b0e6a040c026403b8002005404080471dcd0086485830d0006000401080f300cd008602f890b061a000c0008015004208948fe8043019a02ac04580611b42026a010c90b00c6017c0018001002a02040358ee70fda00ec01082f91c61018e0018001002a0194040806300cf1fac7734065861a000c0008015044a010c0458453081251ac88d4063802a0c340008053010201f477383c10fda4924172803b00e2482c0d0405f92161f3c0018001002a01247738225011a1cd494d914480430084529404f9432286c0ec8a1c809b036408c8c3d05ed012602186d9023a038c39a80610129011e00a8053000216c4074404180721fba01ec01501021fbc01dc015001a014c00080c500ca0f0492481ef00e2) (q (ReplayFast.packedGroup 4 0x5402980ef007e032c03b801300e6053c237817d250a133410e84de80171f3c00a800b0102001400080091e0a5992005c00f0002001400581f30f9e0032007c015000a1fac0058419000207cc3e7800f0bce0b0c2f385490f9e00140008015069e07945c981530c2e1924047895701e200746d8400f802a001400587cf006e03dc0008005002a1fac20c81f30f9e17bc0a987f8801b1facb32400b800e000400287eb0fd247f42954007800e00160018015000a002c09086ab0d6604d406e8049004204fa005c00f00021f3c00687e70022002c00f96648023003c001801100a20054002800100a6030c1e387e510b203ac00b80bf00ba06842598246802f000400d8014801b003c1638005000600540408017001a2abc0128026801b000c0828005002a020400680848043003c0028015010200043f391fd009207cc562400f800a000c0008015001e050409086ab0d6604d406e80810092052466d813e801f0014001800b001e00840088aaf004a008c013c7cf0002255cb3280a101550096555800280470014010800b00020ae40f9802517250086007800b0002005c1128b93003f000c0168001004616a40dd4017801e002c3e78001002e10e4b3280030d4203840024017800a005406c8001001607cc48a800f800a002c01d8001005d) (ReplayFast.packedGroup 3 0xa800100061a840028009000e04d411686c51e0a0374040800d01ea2d22003c001001205040038149065a047c007800b00b1003e004800105a6001c0a08149065a01a2005c009000a000c00a80570092043436480dc800f00240028003000200540038f050102037402586c9021a015c5a440078012001400080030396065c3f5800703e60b2a004c009000200143f58ee70031002600487e3000900263e78005000200540058f0501020024b32400d802a010c00280b900fe140404a800100ae011406a400b80160034000800503e61fac0fe400d80161f3c006800500021fa43f5813a801b000c45980050d42))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h60 h64 h112 h122 h123 h181
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3110 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z975 u148 148),Z4083,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2363⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1796,Z2600⟩,⟨⟨Z557,Z3947,Z557,Z557⟩,(R u123 Z1358 123),(R u70 Z1950 70),Z2754⟩,⟨⟨(R u71 Z729 71),Z4015,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,(R u123 Z2206 123),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z991,Z4101,Z991,Z991⟩,Z1637,Z2394⟩,⟨⟨Z421,Z3602,Z421,Z421⟩,Z1190,Z1830,Z2647⟩,⟨⟨Z577,(R Z3963 u112 112),Z577,Z577⟩,Z1386,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u65 Z824 65),Z4032,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R u60 Z2235 60),Z2899⟩⟩,⟨⟨⟨Z187,(R u123 Z3243 123),Z187,Z187⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,Z1720,Z2436⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u57 Z1223 57),Z1849,Z2663⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R Z2061 u112 112),Z2807⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,Z1561,(R (R Z2275 u112 112) u124 124),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3315 u112 112) u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R Z2562 u178 178)⟩,⟨⟨Z516,(R Z3923 u112 112),Z516,Z516⟩,(R (R Z1317 u89 89) u122 122),(R Z1900 u69 69),(R Z2695 u124 124)⟩,⟨⟨(R u70 Z679 70),Z3997,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2161,Z2839⟩,⟨⟨Z929,Z4066,Z929,Z929⟩,Z1581,Z2330,(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3117 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4088,Z979,Z979⟩,Z1621,(R Z2376 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z562,Z3951,Z562,Z562⟩,(R u123 Z1368 123),(R u7 Z1965 7),Z2762⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,Z1512,(R u123 Z2216 123),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z996,(R Z4105 u112 112),Z996,Z996⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z448,Z3633,Z448,Z448⟩,Z1196,Z1834,Z2651⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,Z1392,(R u71 Z2004 71),Z2792⟩,⟨⟨Z847,Z4036,Z847,Z847⟩,Z1532,(R u60 Z2239 60),Z2903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3247,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4123,Z1045,Z1045⟩,Z1725,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z484,Z3905,Z484,Z484⟩,Z1269,Z1860,(R u60 Z2667 60)⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,(R Z1425 u124 124),(R u57 Z2070 57),Z2815⟩,⟨⟨Z894,Z4053,Z894,Z894⟩,Z1565,(R Z2299 u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),(R Z4141 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R Z2567 u178 178)⟩,⟨⟨Z525,Z3927,Z525,Z525⟩,(R Z1321 u122 122),(R u6 Z1920 6),Z2700⟩,⟨⟨(R u7 Z694 7),Z4001,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,(R (R Z2167 u105 105) u122 122),Z2844⟩,⟨⟨Z937,Z4070,Z937,Z937⟩,Z1585,Z2337,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3124 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z4092,Z983,Z983⟩,Z1627,(R Z2381 u112 112)⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,(R u71 Z1156 71),(R Z1820 u164 164),(R u123 Z2628 123)⟩,⟨⟨Z566,Z3955,Z566,Z566⟩,Z1378,(R u7 Z1976 7),Z2771⟩,⟨⟨Z768,Z4023,Z768,Z768⟩,Z1517,Z2225,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4109,Z1000,Z1000⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,Z1204,Z1839,(R u60 Z2655 60)⟩,⟨⟨Z610,Z3971,Z610,Z610⟩,Z1402,Z2028,Z2797⟩,⟨⟨Z863,(R Z4040 u112 112),Z863,Z863⟩,Z1538,(R u60 Z2243 60),Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3257,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),Z4127,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3909,Z501,Z501⟩,(R Z1291 u154 154),Z1881,Z2679⟩,⟨⟨(R u70 Z664 70),Z3989,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u157 157),Z2117,Z2823⟩,⟨⟨Z898,Z4057,Z898,Z898⟩,Z1570,Z2317,(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3355,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),(R Z4146 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2586⟩,⟨⟨Z534,Z3932,Z534,Z534⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1935 70),Z2736⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2175,Z2849⟩,⟨⟨Z948,Z4075,Z948,Z948⟩,Z1593,Z2342,(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3181 u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z987,Z4096,Z987,Z987⟩,Z1633,Z2386⟩,⟨⟨(R u65 Z396 65),Z3475,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,Z1826,(R u123 Z2638 123)⟩,⟨⟨Z572,Z3959,Z572,Z572⟩,(R u60 Z1382 60),(R u71 Z1991 71),Z2783⟩,⟨⟨(R Z789 u112 112),Z4027,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1522,Z2230,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z4114,Z1031,Z1031⟩,Z1707,(R Z2430 u112 112)⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,Z1213,Z1845,Z2659⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,Z1407,Z2040,Z2803⟩,⟨⟨Z876,Z4044,Z876,Z876⟩,Z1549,Z2264,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3299,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),(R Z4132 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2541⟩,⟨⟨Z507,Z3916,Z507,Z507⟩,Z1306,Z1889,Z2686⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R Z2141 u170 170),Z2835⟩,⟨⟨Z916,Z4062,Z916,Z916⟩,Z1575,(R Z2326 u125 125),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4151,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z552 u140 140),Z3943,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1354,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4011,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R (R Z2195 u59 59) u171 171),Z2856⟩,⟨⟨Z953,Z4079,Z953,Z953⟩,(R (R Z1612 u64 64) u160 160),Z2348,(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3111 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u148 148),Z4084,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1797,Z2601⟩,⟨⟨Z558,Z3948,Z558,Z558⟩,Z1365,(R u70 Z1951 70),Z2755⟩,⟨⟨(R u71 Z730 71),Z4016,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R u123 Z2213 123),Z2866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z4102,Z992,Z992⟩,Z1638,Z2396⟩,⟨⟨Z437,Z3610,Z437,Z437⟩,Z1191,Z1831,Z2648⟩,⟨⟨Z578,(R Z3964 u112 112),Z578,Z578⟩,(R u60 Z1388 60),(R u71 Z2000 71),Z2788⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2236,Z2900⟩⟩,⟨⟨⟨Z188,(R u123 Z3244 123),Z188,Z188⟩,⟨Z1039,Z4119,Z1039,Z1039⟩,Z1721,Z2439⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,(R u57 Z1225 57),Z1850,(R u60 Z2664 60)⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,(R Z2062 u112 112),Z2808⟩,⟨⟨Z886,Z4050,Z886,Z886⟩,Z1562,Z2276,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3316 u112 112) u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R Z2563 u178 178)⟩,⟨⟨Z521,(R Z3924 u112 112),Z521,Z521⟩,(R (R Z1318 u89 89) u122 122),(R Z1901 u69 69),(R Z2697 u124 124)⟩,⟨⟨Z682,Z3998,Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),Z2840⟩,⟨⟨Z931,Z4067,Z931,Z931⟩,Z1582,Z2332,(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3118 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4089,Z980,Z980⟩,Z1622,(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1802,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z563,Z3952,Z563,Z563⟩,(R Z1369 u89 89),(R u7 Z1967 7),Z2764⟩,⟨⟨Z758,Z4020,Z758,Z758⟩,Z1513,(R Z2218 u105 105),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,Z4106,Z997,Z997⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z450,Z3641,Z450,Z450⟩,Z1198,Z1836,(R u60 Z2652 60)⟩,⟨⟨Z599,Z3968,Z599,Z599⟩,(R u60 Z1393 60),Z2005,Z2793⟩,⟨⟨Z854,Z4037,Z854,Z854⟩,Z1533,(R u60 Z2240 60),Z2904⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 Z3254 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,(R Z4124 u112 112),Z1048,Z1048⟩,Z1727,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,Z1272,Z1866,Z2674⟩,⟨⟨(R u6 Z648 6),Z3986,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1426 u124 124),(R u57 Z2076 57),Z2817⟩,⟨⟨Z895,Z4054,Z895,Z895⟩,Z1566,Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),(R Z4142 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2579⟩,⟨⟨Z526,Z3928,Z526,Z526⟩,Z1322,(R u6 Z1921 6),Z2716⟩,⟨⟨(R u7 Z695 7),Z4002,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,(R (R Z2168 u105 105) u122 122),Z2845⟩,⟨⟨Z939,Z4071,Z939,Z939⟩,Z1586,Z2339,(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z4093,Z984,Z984⟩,Z1628,Z2382⟩,⟨⟨(R u1 Z377 1),Z3428,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R Z1821 u164 164),(R u123 Z2629 123)⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,(R u60 Z1379 60),(R u7 Z1977 7),Z2780⟩,⟨⟨Z771,(R Z4024 u112 112),Z771,Z771⟩,Z1518,(R u60 Z2226 60),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2424⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,Z1207,Z1840,(R u60 Z2656 60)⟩,⟨⟨Z612,Z3972,Z612,Z612⟩,Z1403,Z2033,Z2800⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1541,Z2251,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3261 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1055 u69 69),Z4128,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1736,(R u57 Z2493 57)⟩,⟨⟨Z503,Z3910,Z503,Z503⟩,(R Z1292 u154 154),Z1883,Z2680⟩,⟨⟨(R u70 Z667 70),Z3990,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u157 157),Z2121,Z2824⟩,⟨⟨Z907,Z4058,Z907,Z907⟩,Z1571,(R (R Z2323 u105 105) u125 125),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4147,Z1105,Z1105⟩,Z1778,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z535,Z3936,Z535,Z535⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1938 70),Z2742⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R (R Z2191 u59 59) u171 171),Z2853⟩,⟨⟨Z949,Z4076,Z949,Z949⟩,Z1599,Z2343,(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3183 u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z988,Z4097,Z988,Z988⟩,Z1634,Z2388⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,Z1827,Z2639⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,Z1383,(R u71 Z1993 71),Z2784⟩,⟨⟨(R Z790 u112 112),Z4028,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1523,(R u60 Z2231 60),Z2895⟩⟩,⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u64 64) u191 191),Z161,Z161⟩,⟨Z1032,(R Z4115 u112 112),Z1032,Z1032⟩,Z1710,(R Z2431 u112 112)⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,Z1214,Z1846,Z2660⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1409,Z2043,Z2804⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,Z1550,(R (R Z2270 u112 112) u124 124),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3305,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4133,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2545⟩,⟨⟨Z510,Z3918,Z510,Z510⟩,Z1307,Z1890,Z2689⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2154,Z2836⟩,⟨⟨Z925,Z4063,Z925,Z925⟩,Z1576,(R (R Z2327 u105 105) u125 125),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,(R u123 Z1355 123),(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4012,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1502,(R (R Z2196 u59 59) u171 171),Z2857⟩,⟨⟨Z956,Z4080,Z956,Z956⟩,(R (R Z1613 u64 64) u160 160),Z2360,(R (R u60 (R Z3076 u59 59) 60) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3112 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z977 u148 148),Z4085,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1618,Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2607⟩,⟨⟨Z559,Z3949,Z559,Z559⟩,(R u123 Z1366 123),Z1952,Z2758⟩,⟨⟨(R u71 Z732 71),Z4017,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2214,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4103,Z993,Z993⟩,Z1639,Z2399⟩,⟨⟨Z440,Z3611,Z440,Z440⟩,Z1193,Z1832,(R u60 Z2649 60)⟩,⟨⟨Z579,Z3965,Z579,Z579⟩,(R u60 Z1390 60),(R u71 Z2002 71),Z2790⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4034,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,(R u60 Z2237 60),Z2901⟩⟩,⟨⟨⟨Z189,Z3245,Z189,Z189⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,Z1722,Z2440⟩,⟨⟨Z477,Z3902,Z477,Z477⟩,(R u57 Z1226 57),Z1851,(R u60 Z2665 60)⟩,⟨⟨(R Z630 u69 69),Z3983,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1423 u124 124),(R Z2063 u112 112),Z2811⟩,⟨⟨Z889,Z4051,Z889,Z889⟩,Z1563,Z2278,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R Z2564 u178 178)⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R (R Z1319 u89 89) u122 122),(R Z1902 u69 69),(R Z2698 u124 124)⟩,⟨⟨Z686,(R Z3999 u112 112),Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R Z2165 u105 105),Z2841⟩,⟨⟨Z933,Z4068,Z933,Z933⟩,Z1583,Z2333,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3122 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z4090,Z981,Z981⟩,Z1623,(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4164,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z564,Z3953,Z564,Z564⟩,Z1375,(R u7 Z1968 7),Z2768⟩,⟨⟨Z760,Z4021,Z760,Z760⟩,Z1514,Z2223,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4107,Z998,Z998⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨Z451,Z3651,Z451,Z451⟩,Z1200,Z1837,Z2653⟩,⟨⟨Z607,Z3969,Z607,Z607⟩,(R u60 Z1394 60),Z2011,Z2794⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,Z1534,Z2241,Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3255 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z493,Z3907,Z493,Z493⟩,Z1281,Z1879,Z2676⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1427 u124 124),(R u57 Z2078 57),Z2820⟩,⟨⟨Z896,(R Z4055 u112 112),Z896,Z896⟩,Z1567,Z2306,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),(R Z4143 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2580⟩,⟨⟨Z527,Z3929,Z527,Z527⟩,Z1327,(R u6 Z1923 6),Z2729⟩,⟨⟨(R u7 Z697 7),Z4003,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R Z2169 u122 122),Z2846⟩,⟨⟨Z945,Z4072,Z945,Z945⟩,Z1587,Z2340,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3179 u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z4094 u112 112),Z985,Z985⟩,Z1629,Z2383⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R Z1824 u164 164),Z2630⟩,⟨⟨Z568,Z3957,Z568,Z568⟩,Z1380,(R u7 Z1978 7),Z2781⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,Z1519,Z2228,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1693,Z2425⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,Z1210,Z1841,Z2657⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,Z1404,Z2034,Z2801⟩,⟨⟨Z873,Z4042,Z873,Z873⟩,Z1545,Z2253,Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3292,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4130,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1741,(R u57 Z2499 57)⟩,⟨⟨Z504,Z3912,Z504,Z504⟩,(R Z1293 u154 154),Z1884,Z2683⟩,⟨⟨(R u70 Z668 70),Z3991,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R Z2138 u170 170),Z2833⟩,⟨⟨Z909,Z4059,Z909,Z909⟩,Z1572,(R Z2324 u105 105),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4148,Z1110,Z1110⟩,Z1780,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z550 u140 140),Z3938,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,(R (R Z2193 u59 59) u171 171),Z2854⟩,⟨⟨Z950,Z4077,Z950,Z950⟩,(R (R Z1609 u64 64) u160 160),Z2345,(R (R (R u60 (R Z3073 u59 59) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z989,Z4098,Z989,Z989⟩,Z1635,Z2390⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,Z1828,(R u123 Z2640 123)⟩,⟨⟨Z575,Z3961,Z575,Z575⟩,(R u60 Z1384 60),(R u71 Z1994 71),Z2785⟩,⟨⟨(R Z791 u112 112),Z4030,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1525,(R u60 Z2233 60),Z2896⟩⟩,⟨⟨⟨Z163,(R (R (R Z3236 u59 59) u64 64) u191 191),Z163,Z163⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,Z1715,(R Z2432 u112 112)⟩,⟨⟨Z468,Z3854,Z468,Z468⟩,Z1215,Z1847,(R u60 Z2661 60)⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,Z1412,Z2049,Z2805⟩,⟨⟨Z880,Z4047,Z880,Z880⟩,Z1553,(R (R Z2272 u112 112) u124 124),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3311 u112 112) u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,Z2553⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,Z1309,Z1892,Z2692⟩,⟨⟨(R u70 Z676 70),Z3995,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2156,Z2837⟩,⟨⟨Z926,Z4064,Z926,Z926⟩,Z1578,(R (R Z2328 u105 105) u125 125),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4153,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,Z2594⟩,⟨⟨Z555,Z3945,Z555,Z555⟩,Z1356,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4013,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1505,Z2201,Z2858⟩,⟨⟨Z958,Z4081,Z958,Z958⟩,Z1614,Z2361,(R (R (R u60 (R Z3077 u59 59) 60) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3116 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z4086,Z978,Z978⟩,Z1620,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z560,Z3950,Z560,Z560⟩,(R u123 Z1367 123),Z1958,Z2761⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1511,(R u123 Z2215 123),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z4104,Z995,Z995⟩,Z1640,Z2401⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,Z1194,Z1833,Z2650⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,(R u60 Z1391 60),(R u71 Z2003 71),Z2791⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1531,Z2238,Z2902⟩⟩,⟨⟨⟨Z190,Z3246,Z190,Z190⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,Z1724,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z480,Z3904,Z480,Z480⟩,(R u57 Z1229 57),Z1852,Z2666⟩,⟨⟨(R Z631 u69 69),Z3984,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1424 u124 124),(R u57 Z2067 57),Z2814⟩,⟨⟨Z892,Z4052,Z892,Z892⟩,Z1564,(R Z2297 u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),(R Z4140 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,(R Z2565 u178 178)⟩,⟨⟨Z524,Z3926,Z524,Z524⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1918 6),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z691 7),(R Z4000 u112 112),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R (R Z2166 u105 105) u122 122),Z2843⟩,⟨⟨Z935,(R Z4069 u112 112),Z935,Z935⟩,Z1584,Z2335,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3123 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z4091,Z982,Z982⟩,Z1626,(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4167,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1805,(R u123 Z2625 123)⟩,⟨⟨Z565,Z3954,Z565,Z565⟩,Z1376,(R u7 Z1971 7),Z2770⟩,⟨⟨Z766,Z4022,Z766,Z766⟩,Z1516,Z2224,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z4108,Z999,Z999⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,Z1202,Z1838,Z2654⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R u60 Z1395 60),Z2016,Z2796⟩,⟨⟨Z860,Z4039,Z860,Z860⟩,Z1535,(R u60 Z2242 60),Z2907⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3256 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),Z4126,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z495,Z3908,Z495,Z495⟩,(R Z1290 u154 154),Z1880,Z2677⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u57 Z2080 57),Z2821⟩,⟨⟨Z897,Z4056,Z897,Z897⟩,Z1569,Z2311,(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),(R Z4145 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2583⟩,⟨⟨Z533,Z3930,Z533,Z533⟩,Z1328,(R u6 Z1924 6),Z2730⟩,⟨⟨(R u7 Z703 7),Z4004,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2170,Z2847⟩,⟨⟨Z947,Z4073,Z947,Z947⟩,Z1588,Z2341,(R (R u123 Z3050 123) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3180 u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4095,Z986,Z986⟩,Z1631,Z2385⟩,⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1172,(R Z1825 u164 164),(R u123 Z2637 123)⟩,⟨⟨Z569,Z3958,Z569,Z569⟩,Z1381,(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z787 u112 112),Z4026,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1520,(R u60 Z2229 60),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1701,(R Z2429 u112 112)⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,Z1212,Z1842,(R u60 Z2658 60)⟩,⟨⟨Z616,Z3976,Z616,Z616⟩,Z1406,Z2038,Z2802⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1547,Z2258,Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3294,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1742,Z2511⟩,⟨⟨Z506,Z3914,Z506,Z506⟩,(R Z1295 u154 154),Z1886,Z2685⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R Z2140 u170 170),Z2834⟩,⟨⟨Z913,Z4061,Z913,Z913⟩,Z1573,(R (R Z2325 u105 105) u125 125),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4149,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z551 u140 140),Z3942,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R (R Z2194 u59 59) u171 171),Z2855⟩,⟨⟨Z951,Z4078,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2346,(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4100,Z990,Z990⟩,Z1636,Z2392⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3548,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1187,Z1829,(R Z2643 u113 113)⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,(R u60 Z1385 60),(R u71 Z1997 71),Z2786⟩,⟨⟨(R u65 Z821 65),Z4031,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2234,Z2898⟩⟩,⟨⟨⟨Z164,(R u123 Z3242 123),Z164,Z164⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,Z1716,(R Z2433 u112 112)⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,(R u57 Z1220 57),Z1848,(R u60 Z2662 60)⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1413,(R Z2059 u112 112),Z2806⟩,⟨⟨Z882,Z4048,Z882,Z882⟩,Z1555,(R (R Z2274 u112 112) u124 124),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3313 u112 112) u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2557⟩,⟨⟨Z513,Z3922,Z513,Z513⟩,Z1312,Z1895,(R Z2694 u124 124)⟩,⟨⟨(R u70 Z677 70),Z3996,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),Z2158,Z2838⟩,⟨⟨Z928,Z4065,Z928,Z928⟩,Z1579,Z2329,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4154,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2595⟩,⟨⟨Z556,Z3946,Z556,Z556⟩,(R u123 Z1357 123),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u71 Z727 71),Z4014,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1506,(R u123 Z2202 123),Z2859⟩,⟨⟨(R Z973 u148 148),(R Z4082 u112 112),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1615,Z2362,(R u57 Z3106 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
