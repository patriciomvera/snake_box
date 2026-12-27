import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128108474212521) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3457325) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311925) (lf 125358553464916) (lf 68723839311925) (lf 68723839311925)) (lf 132506252353737)) (node (node (lf 99516339658901) (lf 139104127590573) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 3490125) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 1117015867253227720)) (node (node (lf 120407194837147) (lf 206716307046456) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 3457393) (lf 3691421747) (lf 3691421747)) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 10625612834976808796184) (lf 3195149) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953542185) (lf 116560312827956) (lf 35737953542185) (lf 35737953542185)) (lf 5167996997) (lf 130307766132933))) (node (node (node (lf 368669) (lf 59930564976683) (lf 368669) (lf 368669)) (node (lf 1035927981531652258) (lf 3506485) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115557138589) (lf 123159932829786) (lf 106115557138589) (lf 106115557138589)) (lf 1744981)) (node (node (lf 47830836371475) (lf 13503521126143398363182) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 3424599) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 12765561280206010400794)) (node (node (lf 6241394717) (lf 68726792364093) (lf 6241394717) (lf 6241394717)) (node (lf 29140480991253) (lf 3506553) (lf 29140480991253) (lf 29140480991253)) (lf 1035945575462789314) (lf 1008928926708908190)) (node (node (lf 2617548835) (lf 3227925) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719513) (lf 119858981978166) (lf 106115288719513) (lf 106115288719513)) (lf 15906513101) (lf 13208364209916567142438))) (node (node (node (lf 1204243) (lf 62129722712165) (lf 1204243) (lf 1204243)) (node (lf 101716168335525) (lf 3162431) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356211743) (lf 128658162139236) (lf 35738356211743) (lf 35738356211743)) (lf 47834326425623)) (node (node (lf 963870386017198226) (lf 62129722695761) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819243183) (lf 3473761) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 68725718605853)) (node (node (lf 1302559) (lf 141304224751809) (lf 1302559) (lf 1302559)) (node (lf 101167217803412) (lf 105563317338136) (lf 101167217803412) (lf 101167217803412)) (lf 14027399367) (lf 15101321377)) (node (node (lf 55528088969251) (lf 3490077) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150449853405433594024) (lf 126456320278586) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 100949364644900102929465414) (lf 57731273498665))) (node (node (node (lf 46730922074131) (lf 110016382146554406048989228) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831877675) (lf 3342661) (lf 58827831877675) (lf 58827831877675)) (node (lf 864796144299262110) (lf 1966192) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101255881)) (node (node (lf 12416393367) (lf 141303419347153) (lf 12416393367) (lf 12416393367)) (node (lf 62126769446953) (lf 3539303) (lf 62126769446953) (lf 62126769446953)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (node (lf 104465954168998) (lf 105564391079976) (lf 104465954168998) (lf 104465954168998)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 99517413531813) (lf 3326245) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341499) (lf 138551351017536) (lf 12819341499) (lf 12819341499)) (lf 62128917192783) (lf 66527500509225)))) (node (node (node (node (lf 1335443) (lf 136904835670185) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 3457327) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723570810909) (lf 136353669906516) (lf 68723570810909) (lf 68723570810909)) (lf 1080987069898670280)) (node (node (lf 810733705035423890) (lf 9298240007368015970476) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315234853) (lf 3211601) (lf 7315234853) (lf 7315234853)) (lf 106115557171361) (lf 1117015867253129368)) (node (node (lf 102815008776339) (lf 17249018089) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959873587) (lf 3359091) (lf 3959873587) (lf 3959873587)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 106113677910173) (lf 3326221) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524279119913) (lf 125356405981236) (lf 66524279119913) (lf 66524279119913)) (lf 6241787981) (lf 129757943210180))) (node (node (node (lf 1417373) (lf 13355938164705535475786) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 3424567) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (lf 51132995510293)) (node (node (lf 10256777031044749778962) (lf 132507192090799) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719399) (lf 3359067) (lf 3288719399) (lf 3288719399)) (lf 5570617411) (lf 14967070875)) (node (node (lf 85837127663781805736280084) (lf 1711436585126035516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661720085) (lf 3375485) (lf 33538661720085) (lf 33538661720085)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 2886000675) (lf 3211543) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297241) (lf 128655075131446) (lf 136901614297241) (lf 136901614297241)) (lf 8707854109071898132676) (lf 128108608413863))) (node (node (node (lf 5570207763) (lf 68726792478821) (lf 5570207763) (lf 5570207763)) (node (lf 128104984289447) (lf 3350935) (lf 128104984289447) (lf 128104984289447)) (node (lf 11732417495893935505438) (lf 1867876) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1540282755446358038)) (node (node (lf 18143619768341) (lf 111225344864161882050265136) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 3309923) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 68725987057741)) (node (node (lf 6375612447) (lf 141303956250849) (lf 6375612447) (lf 6375612447)) (node (lf 31339772698647) (lf 119856968712216) (lf 31339772698647) (lf 31339772698647)) (lf 128107132035269) (lf 123709890896033)) (node (node (lf 55528357437477) (lf 3211553) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 16040730831) (lf 66527500755017))) (node (node (node (lf 46731190542357) (lf 132507057873069) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736874783114616866) (lf 3342663) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 14430052505)) (node (node (lf 6789122479188201341064) (lf 9445818464107210014928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 3457387) (lf 97318524526761) (lf 97318524526761)) (lf 1026932878649893058) (lf 123709890928845)) (node (node (lf 14966841503) (lf 3326211) (lf 14966841503) (lf 14966841503)) (node (lf 104465886920854) (lf 123156577386536) (lf 104465886920854) (lf 104465886920854)) (lf 129206375243971) (lf 57731139264549)) (node (node (lf 810742502202319010) (lf 3309863) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1548349) (lf 119860189937736) (lf 1548349) (lf 1548349)) (lf 62128917192777) (lf 128108608659625)))) (node (node (node (node (lf 40134926082057) (lf 9150634525732254580904) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 3244337) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187765) (lf 123159664394326) (lf 106115557187765) (lf 106115557187765)) (lf 5704933443)) (node (node (lf 1237015) (lf 62129856929895) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 3375445) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 52233044189259)) (node (node (lf 981886983952629915) (lf 2072811) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840787) (lf 3506547) (lf 3959840787) (lf 3959840787)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 106113677893785) (lf 3260687) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524816023577) (lf 136351522422836) (lf 66524816023577) (lf 66524816023577)) (lf 7315628109) (lf 1062977070777794724))) (node (node (node (lf 385055) (lf 13355938164155175485482) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 3211577) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401697948) (lf 125359358771296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1531274456545656852)) (node (node (lf 100615985504407) (lf 131407411994799) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 3277149) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 14832345243) (lf 17249050845) (lf 14832345243) (lf 14832345243)) (node (lf 11363464594523139899412) (lf 3473789) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12101532530700077023300) (lf 1585320401457348688)) (node (node (lf 87650737709102135901454371) (lf 3408153) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 101716973658265) (lf 1490998) (lf 101716973658265) (lf 101716973658265)) (lf 6376005711) (lf 1071984270166769830))) (node (node (node (lf 5570256915) (lf 68726792478765) (lf 5570256915) (lf 5570256915)) (node (lf 128105521160357) (lf 3473729) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (lf 14967038103)) (node (node (lf 10330428900450345598996) (lf 141303419363565) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715651750) (lf 3457381) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953940565911115702338) (lf 105180088500219139439820828)) (node (node (lf 4228112407) (lf 1157563659344281824) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579666835947542) (lf 128653061865496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 10773348923201055662114) (lf 3359011) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 33539064487963) (lf 117660629778496) (lf 33539064487963) (lf 33539064487963)) (lf 14966972615) (lf 62129454227529))) (node (node (node (lf 10182981046451145187346) (lf 139104127639757) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053944579064430763) (lf 3457353) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208975238779568160) (lf 15101239449)) (node (node (lf 50029859659795) (lf 9445818464106941382832) (lf 50029859659795) (lf 50029859659795)) (node (lf 106114751766697) (lf 3211631) (lf 106114751766697) (lf 106114751766697)) (lf 1630279) (lf 139103322218653)) (node (node (lf 53328528793629) (lf 3482023) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772813337) (lf 131952670539816) (lf 31339772813337) (lf 31339772813337)) (lf 129207314800843) (lf 59930430971973)) (node (node (lf 25841275035683) (lf 3457321) (lf 25841275035683) (lf 25841275035683)) (node (lf 68723839311931) (lf 128656283091016) (lf 68723839311931) (lf 68723839311931)) (lf 114912858317001) (lf 136904835915977)))) (node (node (node (node (lf 110512261243017) (lf 61030211084387) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 3375413) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (lf 5839151123)) (node (node (lf 30238650343447) (lf 62129856897071) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 3490133) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 50033349713947)) (node (node (lf 4093878299) (lf 1925307) (lf 4093878299) (lf 4093878299)) (node (lf 31339638579237) (lf 3408249) (lf 31339638579237) (lf 31339638579237)) (lf 127008023044291) (lf 122610245099727)) (node (node (lf 1008894837821505688) (lf 3391763) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 101717107974313) (lf 105565330604086) (lf 101717107974313) (lf 101717107974313)) (lf 14832738507) (lf 61029808136231))) (node (node (node (lf 1433759) (lf 15906726091) (lf 1433759) (lf 1433759)) (node (lf 89464347826474012186542088) (lf 3522875) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356244535) (lf 136354475212896) (lf 35738356244535) (lf 35738356244535)) (lf 121510330671253)) (node (node (lf 118209782145171) (lf 1076488969238724782) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449600047) (lf 3318163) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 51133398294605)) (node (node (lf 12684861589) (lf 141304224653501) (lf 12684861589) (lf 12684861589)) (node (lf 101716973625493) (lf 92369177608216) (lf 101716973625493) (lf 101716973625493)) (lf 12101532530700077006856) (lf 15101321437)) (node (node (lf 93469629776035) (lf 3522841) (lf 93469629776035) (lf 93469629776035)) (node (lf 136902151184553) (lf 117660227125306) (lf 136902151184553) (lf 136902151184553)) (lf 7449731147) (lf 1908841))) (node (node (node (lf 10403111059) (lf 68727060930637) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 3457347) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 105015911309487) (lf 138554169589866) (lf 105015911309487) (lf 105015911309487)) (lf 15101255893)) (node (node (lf 88520954929301) (lf 141303419363505) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 3408231) (lf 62126769446959) (lf 62126769446959)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 10805829787) (lf 1157561459784024256) (lf 10805829787) (lf 10805829787)) (node (lf 105015777091751) (lf 1245208) (lf 105015777091751) (lf 105015777091751)) (lf 58829979607107) (lf 6778806307)) (node (node (lf 125905424130211) (lf 3178789) (lf 125905424130211) (lf 125905424130211)) (node (lf 11584834534455804051482) (lf 126456722931776) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1712209) (lf 57731139051561))) (node (node (node (lf 117108257235091) (lf 132507057823917) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703019) (lf 3195211) (lf 3288703019) (lf 3288703019)) (lf 106115691421873) (lf 16711950537)) (node (node (lf 10404368998033204142098) (lf 679987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864788446912544936) (lf 3342703) (lf 864788446912544936) (lf 864788446912544936)) (lf 56630151028807) (lf 9298167940976408625308)) (node (node (lf 35736342732825) (lf 3178761) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173398221003) (lf 13134568226422340206628)) (node (node (lf 56628003282983) (lf 3195179) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570860077) (lf 1638472) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353743) (lf 132506789388489))))) (node (node (node (node (node (lf 548883) (lf 136905372803273) (lf 548883) (lf 548883)) (node (lf 10846928735012546469922) (lf 3506477) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 68723839311917) (lf 126458065109076) (lf 68723839311917) (lf 68723839311917)) (lf 1008921229322191048)) (node (node (lf 117108525703317) (lf 9298240007368016167116) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094042157) (lf 3408207) (lf 4094042157) (lf 4094042157)) (lf 141300197744825) (lf 1008923978503880856)) (node (node (lf 102814874558611) (lf 25233924152) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 3482023) (lf 3959857203) (lf 3959857203)) (lf 12027664488512367419458) (lf 53332690001999)) (node (node (lf 10625756950164884652056) (lf 3244301) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35737953542169) (lf 117659824472116) (lf 35737953542169) (lf 35737953542169)) (lf 6241755211) (lf 130307766132901))) (node (node (node (lf 630813) (lf 61030076801099) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3522869) (lf 1384489) (lf 1384489)) (node (lf 139101174472885) (lf 125358956118106) (lf 139101174472885) (lf 139101174472885)) (lf 51132995625029)) (node (node (lf 47832446984211) (lf 13503516619794991923246) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 3473751) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 12765570287405265141786)) (node (node (lf 4093878293) (lf 208915598770268) (lf 4093878293) (lf 4093878293)) (node (lf 33538930286629) (lf 3539321) (lf 33538930286629) (lf 33538930286629)) (lf 1646665) (lf 1008928926440472734)) (node (node (lf 2885984291) (lf 3277077) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (lf 14832738501) (lf 13208364209366475784230))) (node (node (node (lf 1543675923) (lf 68727060930667) (lf 1543675923) (lf 1543675923)) (node (lf 92919941079177) (lf 3211583) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576148527) (lf 131956697071716) (lf 34638576148527) (lf 34638576148527)) (lf 52232641372183)) (node (node (lf 963870386419859607) (lf 62129722499121) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16040468655) (lf 3490145) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 53332555767885)) (node (node (lf 2214846491) (lf 141304224686305) (lf 2214846491) (lf 2214846491)) (node (lf 103366241058964) (lf 109961363914776) (lf 103366241058964) (lf 103366241058964)) (lf 15638012103) (lf 15101305041)) (node (node (lf 29140078338083) (lf 3490079) (lf 29140078338083) (lf 29140078338083)) (node (lf 9150418326558640242840) (lf 128655343566906) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14027448523) (lf 66528037642343))) (node (node (node (lf 46731190509587) (lf 132507057873125) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827831894059) (lf 3162439) (lf 58827831894059) (lf 58827831894059)) (node (lf 860289795624386718) (lf 138555109113976) (lf 860289795624386718) (lf 860289795624386718)) (lf 16711950551)) (node (node (lf 10805780629) (lf 141303419347121) (lf 10805780629) (lf 10805780629)) (node (lf 11215908654132681343016) (lf 3359083) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 12819095707) (lf 3227907) (lf 12819095707) (lf 12819095707)) (node (lf 104465954168982) (lf 109962437656616) (lf 104465954168982) (lf 104465954168982)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 125905692598437) (lf 3162407) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325099) (lf 1572928) (lf 12819325099) (lf 12819325099)) (lf 53331750395977) (lf 132506789404901)))) (node (node (node (node (lf 1597587) (lf 9150666052579048063176) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 3506479) (lf 100616656707747) (lf 100616656707747)) (node (lf 95507501207548606221221916) (lf 138552693194836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1080987069898653896)) (node (node (lf 954848893111279762) (lf 9298226494919463764140) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315365933) (lf 3244369) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 1117015867118911640)) (node (node (lf 120407194820755) (lf 17249018041) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405347) (lf 3391859) (lf 3691405347) (lf 3691405347)) (lf 118210990497987) (lf 12913153249393756454942)) (node (node (lf 123705863954589) (lf 3162383) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524279119897) (lf 126455917625396) (lf 66524279119897) (lf 66524279119897)) (lf 7315529805) (lf 129757943210148))) (node (node (node (lf 1679517) (lf 13355938164705535475754) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 3473719) (lf 26940786663433) (lf 26940786663433)) (node (lf 139100905971869) (lf 136354072559706) (lf 139100905971869) (lf 139100905971869)) (lf 1531274456545771588)) (node (node (lf 10256777044239291965458) (lf 132507192058063) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228259887) (lf 3391835) (lf 4228259887) (lf 4228259887)) (lf 6644359235) (lf 14698504347)) (node (node (lf 10805813403) (lf 1711436585126035516) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782372) (lf 3391869) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 3422871587) (lf 3227927) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703145) (lf 131953610063926) (lf 106115288703145) (lf 106115288703145)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 1812127763) (lf 59930565189709) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160359) (lf 3375425) (lf 128105521160359) (lf 128105521160359)) (node (lf 11732417495893667069982) (lf 128658296356966) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1540278906820018198)) (node (node (lf 13745439023113) (lf 13577312605488510795824) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 3375461) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 68725987057693)) (node (node (lf 2080595991) (lf 141303956250817) (lf 2080595991) (lf 2080595991)) (node (lf 30239992635415) (lf 123155503644696) (lf 30239992635415) (lf 30239992635415)) (lf 15638012101) (lf 17248821457)) (node (node (lf 55528894308389) (lf 3244321) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638710399019) (lf 1523770) (lf 34638710399019) (lf 34638710399019)) (lf 13893198023) (lf 66527500754985))) (node (node (node (lf 46732801155093) (lf 139104127639781) (lf 46732801155093) (lf 46732801155093)) (node (lf 10994736881380184383522) (lf 3375433) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 35738222010417) (lf 16711868569)) (node (node (lf 1269787) (lf 9445818464107210014896) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 3309933) (lf 106114751783081) (lf 106114751783081)) (lf 1026937276696404162) (lf 139103322218709)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 125355600674856) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 1026915284316102818) (lf 3375401) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222026805) (lf 123158724870216) (lf 35738222026805) (lf 35738222026805)) (lf 12396644407632502292552) (lf 136905372803303)))) (node (node (node (node (lf 145138219417609) (lf 9150666052579047833768) (lf 145138219417609) (lf 145138219417609)) (node (lf 127005875314855) (lf 3309873) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187757) (lf 125358687682646) (lf 106115557187757) (lf 106115557187757)) (lf 5704933395)) (node (node (lf 17044108140563) (lf 62129856929871) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992683) (lf 3391829) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 51133398278219)) (node (node (lf 981886983818403986) (lf 2072795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 92484965266054652776169490) (lf 3539315) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127008023060679) (lf 123710025195679)) (node (node (lf 123708011454621) (lf 3293455) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524279021593) (lf 138550545711156) (lf 66524279021593) (lf 66524279021593)) (lf 100344827939109294114947140) (lf 1892455))) (node (node (node (lf 647199) (lf 16040960235) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 3359035) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298023808194401632412) (lf 126458870415456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832804037)) (node (node (lf 118209782161559) (lf 1080995317913796814) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 3342685) (lf 7449468971) (lf 7449468971)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 10805813397) (lf 16980484285) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608667668) (lf 3506557) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12101424440460528091144) (lf 1585320401457348640)) (node (node (lf 11208532131) (lf 3424537) (lf 11208532131) (lf 11208532131)) (node (lf 136901614280873) (lf 105565599039546) (lf 136901614280873) (lf 136901614280873)) (lf 7449747535) (lf 127558852591782))) (node (node (node (lf 82814444134824463330082835) (lf 68727060930661) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6789194545579406164104) (lf 3506497) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405471) (lf 1884262) (lf 106115691405471) (lf 106115691405471)) (lf 14430036119)) (node (node (lf 10330428896601853558792) (lf 132507192107217) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450033) (lf 3506533) (lf 1450033) (lf 1450033)) (lf 112713432342723) (lf 105181121531399715726917660)) (node (node (lf 6375596055) (lf 1157563659344281792) (lf 6375596055) (lf 6375596055)) (node (lf 11437233557518980268054) (lf 131951596797976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 50032947060803) (lf 6913040483)) (node (node (lf 10773348927599370608674) (lf 3391779) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 34638576115755) (lf 119859653066816) (lf 34638576115755) (lf 34638576115755)) (lf 16040714439) (lf 62129454227497))) (node (node (node (lf 10182981059645553156114) (lf 139104127639725) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1053944578930204834) (lf 3490121) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238511067168) (lf 16711852233)) (node (node (lf 50031738740763) (lf 9445818463007429755056) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 3244399) (lf 132503030833321) (lf 132503030833321)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (lf 129207314768067) (lf 57731139018789)) (node (node (lf 30239321546787) (lf 3506473) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504365) (lf 131954818023496) (lf 33539064504365) (lf 33539064504365)) (lf 123709085573325) (lf 136904835915945)))) (node (node (node (node (lf 11275534473) (lf 61030211084363) (lf 11275534473) (lf 11275534473)) (node (lf 127005875364007) (lf 3391797) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399665309) (lf 136353804124246) (lf 103916399665309) (lf 103916399665309)) (lf 6107586627)) (node (node (lf 47830836387863) (lf 61030076833871) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 3539285) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 12765570287955625001034)) (node (node (lf 6241361947) (lf 1794235) (lf 6241361947) (lf 6241361947)) (node (lf 31339638579221) (lf 3424633) (lf 31339638579221) (lf 31339638579221)) (lf 127008023109831) (lf 122610245099679)) (node (node (lf 1008911880453079196) (lf 3490067) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 101717107974297) (lf 109963377180726) (lf 101717107974297) (lf 101717107974297)) (lf 15906480331) (lf 13208364209916567371846))) (node (node (node (lf 1695903) (lf 15906726059) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582280) (lf 3244349) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356244527) (lf 138553498501216) (lf 35738356244527) (lf 35738356244527)) (lf 120960574849172)) (node (node (lf 118209782210711) (lf 1974385) (lf 118209782210711) (lf 118209782210711)) (node (lf 91277957943850287122169894) (lf 3375457) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734143692867) (lf 68725718605909)) (node (node (lf 14832345237) (lf 1153060608667254972) (lf 14832345237) (lf 14832345237)) (node (lf 103915996881045) (lf 98966247473176) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614661) (lf 123710025212065)) (node (node (lf 1351717) (lf 3162395) (lf 1351717) (lf 1351717)) (node (lf 136902151184537) (lf 119859250413626) (lf 136902151184537) (lf 136902151184537)) (lf 6375989319) (lf 62129454243941))) (node (node (node (lf 84672462880915) (lf 68727060930605) (lf 84672462880915) (lf 84672462880915)) (node (lf 8560118009301034123400) (lf 3490115) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105015911309471) (lf 1917034) (lf 105015911309471) (lf 105015911309471)) (lf 14430150857)) (node (node (lf 10268893333) (lf 132507191877809) (lf 10268893333) (lf 10268893333)) (node (lf 35737416605737) (lf 3424615) (lf 35737416605737) (lf 35737416605737)) (lf 125907840311491) (lf 139103322218715)) (node (node (lf 10805829783) (lf 3162371) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091735) (lf 98967321215016) (lf 105015777091735) (lf 105015777091735)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 99517413499043) (lf 3195173) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455803985946) (lf 128655746220096) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750412365) (lf 66528037642313))) (node (node (node (lf 99516339626131) (lf 139104396091597) (lf 99516339626131) (lf 99516339626131)) (node (lf 3020251173) (lf 3260747) (lf 3020251173) (lf 3020251173)) (lf 106115691421857) (lf 15101141145)) (node (node (lf 10404369013426501156891) (lf 203416228479026) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1080961229026328744) (lf 3375473) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 56630687899719) (lf 1826911)) (node (node (lf 53328528777241) (lf 3211529) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (lf 1053962173398212802) (lf 13134550210374361710628)) (node (node (lf 56628540153895) (lf 3244331) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860061) (lf 117661971955796) (lf 68723570860061) (lf 68723570860061)) (lf 123709085556937) (lf 132506789388457))))) (node (node (node (node (node (lf 548899) (lf 136905372803241) (lf 548899) (lf 548899)) (node (lf 10847144907794660253730) (lf 3522861) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 68723839311901) (lf 128657088397396) (lf 68723839311901) (lf 68723839311901)) (lf 1080978823360118984)) (node (node (lf 117110136316053) (lf 9298240007368016167084) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315267629) (lf 3457359) (lf 7315267629) (lf 7315267629)) (lf 106115691323553) (lf 1117015867253227672)) (node (node (lf 120407060603027) (lf 206716307046456) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187619) (lf 3506545) (lf 3557187619) (lf 3557187619)) (lf 12027736546106405347394) (lf 53332690001951)) (node (node (lf 10625756967207516225564) (lf 3260685) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 66524816023605) (lf 119858847760436) (lf 66524816023605) (lf 66524816023605)) (lf 7315497035) (lf 128108474179749))) (node (node (node (lf 630829) (lf 61030076801067) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3359031) (lf 26940786663461) (lf 26940786663461)) (node (lf 139101174472877) (lf 126458467762266) (lf 139101174472877) (lf 139101174472877)) (lf 51132995624981)) (node (node (lf 47832447049751) (lf 132507192090855) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 3490135) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 14967087323)) (node (node (lf 6241361941) (lf 208915598770236) (lf 6241361941) (lf 6241361941)) (node (lf 33538930286613) (lf 3187075) (lf 33538930286613) (lf 33538930286613)) (lf 44535120453701) (lf 1004422578034032798)) (node (node (lf 3422855203) (lf 3326229) (lf 3422855203) (lf 3422855203)) (node (lf 101717107875993) (lf 125356540198966) (lf 101717107875993) (lf 101717107875993)) (lf 15906480325) (lf 131407277777095))) (node (node (node (lf 1812111379) (lf 62129722712141) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402149) (lf 3277119) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638576148511) (lf 136354743648356) (lf 34638576148511) (lf 34638576148511)) (lf 1540282755446358086)) (node (node (lf 963870386419851410) (lf 13577312605488510992464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11745452199) (lf 3514795) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 68725987057749)) (node (node (lf 2214846487) (lf 141304224686273) (lf 2214846487) (lf 2214846487)) (node (lf 846777897163456660) (lf 116558433779736) (lf 846777897163456660) (lf 846777897163456660)) (lf 13490512009) (lf 17248821469)) (node (node (lf 55528894275619) (lf 3522847) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433495704) (lf 131953878499386) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14027448519) (lf 62129454243913))) (node (node (node (lf 46732801122323) (lf 139104396091627) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831861283) (lf 3211591) (lf 58827831861283) (lf 58827831861283)) (node (lf 1581121) (lf 2031736) (lf 1581121) (lf 1581121)) (lf 15101255833)) (node (node (lf 12416393365) (lf 132507057660081) (lf 12416393365) (lf 12416393365)) (node (lf 11216124826914795126824) (lf 3391851) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 12819095703) (lf 3260675) (lf 12819095703) (lf 12819095703)) (node (lf 101167352037526) (lf 116559507521576) (lf 101167352037526) (lf 101167352037526)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 125906229469349) (lf 3211559) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325083) (lf 116561655005256) (lf 12819325083) (lf 12819325083)) (lf 62127843418185) (lf 136904835916005)))) (node (node (node (node (lf 1597603) (lf 9150666052579048063144) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 3178801) (lf 127004935774371) (lf 127004935774371)) (node (lf 95509714830349899919622172) (lf 1736788) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5839167571)) (node (node (lf 954862087519248530) (lf 9298240007367613317292) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 90673421238059478307651620) (lf 3342673) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728433) (lf 1794139)) (node (node (lf 837756402579759250) (lf 16712016057) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405331) (lf 3424627) (lf 3691405331) (lf 3691405331)) (lf 127007083520195) (lf 12913148743045081579550)) (node (node (lf 106113677910169) (lf 3211535) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953443865) (lf 128654940913716) (lf 35737953443865) (lf 35737953443865)) (lf 6241755205) (lf 127558718357668))) (node (node (node (lf 1679533) (lf 13355938164705535279146) (lf 1679533) (lf 1679533)) (node (lf 57727112241161) (lf 3506487) (lf 57727112241161) (lf 57727112241161)) (node (lf 7084401006900703232156) (lf 138553095848026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1531274456545771540)) (node (node (lf 87421443301523) (lf 132507192058031) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 3440987) (lf 7449485359) (lf 7449485359)) (lf 6644392003) (lf 999920078253801626)) (node (node (lf 10537361557) (lf 1711436585126035516) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608782356) (lf 3416479) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 57729259986953) (lf 53332689952801)) (node (node (lf 6644097059) (lf 3277079) (lf 6644097059) (lf 6644097059)) (node (lf 106115288703129) (lf 136351656640566) (lf 106115288703129) (lf 106115288703129)) (lf 5436465227) (lf 130857454854342))) (node (node (node (lf 3422740499) (lf 59930565189677) (lf 3422740499) (lf 3422740499)) (node (lf 101716705222821) (lf 3408193) (lf 101716705222821) (lf 101716705222821)) (node (lf 11732412989545260630046) (lf 131956831289446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1540282755446259734)) (node (node (lf 31337759301641) (lf 13577312605488242360368) (lf 31337759301641) (lf 31337759301641)) (node (lf 16040452263) (lf 3391845) (lf 16040452263) (lf 16040452263)) (lf 11953868503918762827842) (lf 68725718556749)) (node (node (lf 4228112411) (lf 141303956119745) (lf 4228112411) (lf 4228112411)) (node (lf 34638307581975) (lf 125354526933016) (lf 34638307581975) (lf 34638307581975)) (lf 15638077641) (lf 15101206689)) (node (node (lf 55528894341157) (lf 3277089) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638710399003) (lf 109964048269376) (lf 34638710399003) (lf 34638710399003)) (lf 14966972619) (lf 57731273269289))) (node (node (node (lf 46732801187861) (lf 130307900350669) (lf 46732801187861) (lf 46732801187861)) (node (lf 837765199746654370) (lf 3408201) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738221944865) (lf 15101239497)) (node (node (lf 50031738724379) (lf 8892402629997261095088) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3342701) (lf 132503030849705) (lf 132503030849705)) (lf 1026937276964839618) (lf 123709890928797)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 35737953558581) (lf 126455112319016) (lf 35737953558581) (lf 35737953558581)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 1026919682631049378) (lf 3408169) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738222026797) (lf 125357748158536) (lf 35738222026797) (lf 35738222026797)) (lf 12396716465226540220488) (lf 132506789404873)))) (node (node (node (node (lf 145140366901257) (lf 9150666052578913616040) (lf 145140366901257) (lf 145140366901257)) (node (lf 100617059360931) (lf 3162419) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557187741) (lf 126458199326806) (lf 106115557187741) (lf 106115557187741)) (lf 6107619411)) (node (node (lf 30238247673875) (lf 62129856929839) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 3424597) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 51133398278171)) (node (node (lf 1286173) (lf 2072763) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 3252619) (lf 1482805) (lf 1482805)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 123708011454617) (lf 3326223) (lf 123708011454617) (lf 123708011454617)) (node (lf 94298575369917379513745432) (lf 1474612) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 14027432139) (lf 57731273482311))) (node (node (node (lf 647215) (lf 131407546245323) (lf 647215) (lf 647215)) (node (lf 89462576903014139050622984) (lf 3391803) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298010295745849426076) (lf 128657893703776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14832803989)) (node (node (lf 100615985488019) (lf 1080995317913796782) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 3162463) (lf 4228243495) (lf 4228243495)) (lf 13624729795) (lf 68725987057755)) (node (node (lf 12684894365) (lf 16980353213) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447589) (lf 3539325) (lf 103916265447589) (lf 103916265447589)) (lf 12101532526851584983048) (lf 1585320401457250336)) (node (node (lf 11476967587) (lf 3473689) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280857) (lf 109963645616186) (lf 136901614280857) (lf 136901614280857)) (lf 5302214727) (lf 1071984270166769830))) (node (node (node (lf 10134659219) (lf 62129722662989) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 3522881) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691372719) (lf 131957099724906) (lf 106115691372719) (lf 106115691372719)) (lf 122609976533143)) (node (node (lf 10330428900450345598984) (lf 132507192107185) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416622121) (lf 3539301) (lf 35737416622121) (lf 35737416622121)) (lf 117111478853827) (lf 105181121517887267174711324)) (node (node (lf 6375858207) (lf 1157563659344150720) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835849238) (lf 136349643374616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979623499) (lf 7181475939)) (node (node (lf 95119098552483) (lf 3457315) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576115739) (lf 123158187999296) (lf 34638576115739) (lf 34638576115739)) (lf 16040845519) (lf 66527500738633))) (node (node (node (lf 86321931657363) (lf 139104396091621) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064422562) (lf 3539273) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208974138999439392) (lf 14295834777)) (node (node (lf 50031738707987) (lf 811091) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 3285391) (lf 132504104607917) (lf 132504104607917)) (lf 56629748359235) (lf 139103053717661)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 56627600613411) (lf 3522857) (lf 56627600613411) (lf 56627600613411)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (lf 132505178595533) (lf 128108608430249)))) (node (node (node (node (lf 13423018121) (lf 59930565173323) (lf 13423018121) (lf 13423018121)) (node (lf 819750800968704162) (lf 3424565) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (lf 6107586579)) (node (node (lf 47832447000599) (lf 61030076833839) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 3359063) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 12765570287955625000986)) (node (node (lf 2214830101) (lf 138554170359994) (lf 2214830101) (lf 2214830101)) (node (lf 33538661834789) (lf 3449251) (lf 33538661834789) (lf 33538661834789)) (lf 963883583378350274) (lf 1008928926708973774)) (node (node (lf 1008911880453062808) (lf 3522835) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 136901614297269) (lf 116560447045686) (lf 136901614297269) (lf 136901614297269)) (lf 14027432133) (lf 13208364209916567371814))) (node (node (node (lf 1695919) (lf 1071986469458493610) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678565896) (lf 3277117) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356244511) (lf 1835104) (lf 35738356244511) (lf 35738356244511)) (lf 1761367)) (node (node (lf 819742003801809042) (lf 62129856946257) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702699) (lf 3408225) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 51133398294557)) (node (node (lf 14832607389) (lf 141304224751857) (lf 14832607389) (lf 14832607389)) (node (lf 103366442524836) (lf 100065759117336) (lf 103366442524836) (lf 103366442524836)) (lf 13490512069) (lf 15101321425)) (node (node (lf 24741763391523) (lf 3244315) (lf 24741763391523) (lf 24741763391523)) (node (lf 136901614182553) (lf 123157785346106) (lf 136901614182553) (lf 136901614182553)) (lf 7449731143) (lf 66527500755045))) (node (node (node (lf 1220629) (lf 68726792429645) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034107016) (lf 3178821) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 864796144299327662) (lf 136355548954736) (lf 864796144299327662) (lf 864796144299327662)) (lf 16711868629)) (node (node (lf 10805780631) (lf 141303419347177) (lf 10805780631) (lf 10805780631)) (node (lf 62125695672361) (lf 3457383) (lf 62125695672361) (lf 62125695672361)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 125905692565667) (lf 3227941) (lf 125905692565667) (lf 125905692565667)) (node (lf 11584825526706189451290) (lf 131954281152576) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53331750412361) (lf 66528037642281))) (node (node (node (lf 117108525670547) (lf 139104396091565) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009387) (lf 3342667) (lf 4094009387) (lf 4094009387)) (lf 141300197744829) (lf 16711950489)) (node (node (lf 87421711769747) (lf 2039929) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080969475564880044) (lf 3408241) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 56630151012419) (lf 53332690034775)) (node (node (lf 53330676293661) (lf 3227913) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279136297) (lf 105565196386356) (lf 66524279136297) (lf 66524279136297)) (lf 1679437) (lf 13134568224772871192612)) (node (node (lf 56628003266595) (lf 3260715) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738221977645) (lf 119860995244116) (lf 35738221977645) (lf 35738221977645)) (lf 132505178579145) (lf 136904835899593))))) (node (node (node (node (node (lf 141841429446674) (lf 132506789159081) (lf 141841429446674) (lf 141841429446674)) (node (lf 10847144912193109418018) (lf 3440943) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 68723570810925) (lf 131955623329876) (lf 68723570810925) (lf 68723570810925)) (lf 1080987069898670284)) (node (node (lf 117110136348821) (lf 8855504637150434525356) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009381) (lf 3178833) (lf 4094009381) (lf 4094009381)) (lf 106115557171377) (lf 1117010369560772760)) (node (node (lf 120409073885339) (lf 206716307046456) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 3539313) (lf 3557187603) (lf 3557187603)) (lf 12027736550504854511682) (lf 52232909938767)) (node (node (lf 88521357631641) (lf 3293453) (lf 88521357631641) (lf 88521357631641)) (node (lf 31339638497305) (lf 123157382692916) (lf 31339638497305) (lf 31339638497305)) (lf 5436448837) (lf 130307497435301))) (node (node (node (lf 147339658756124) (lf 58830516477995) (lf 147339658756124) (lf 147339658756124)) (node (lf 57727112241189) (lf 3408183) (lf 57727112241189) (lf 57727112241189)) (node (lf 139101174472861) (lf 128657491050586) (lf 139101174472861) (lf 139101174472861)) (lf 46734814781461)) (node (node (lf 10256632915856673923090) (lf 132507192090831) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719403) (lf 3539287) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 14832853147)) (node (node (lf 6241624093) (lf 208915598639164) (lf 6241624093) (lf 6241624093)) (node (lf 31339638464533) (lf 3219847) (lf 31339638464533) (lf 31339638464533)) (lf 57729259987013) (lf 1843297)) (node (node (lf 6644080675) (lf 3162391) (lf 6644080675) (lf 6644080675)) (node (lf 136901614297257) (lf 126456051843126) (lf 136901614297257) (lf 136901614297257)) (lf 15906611405) (lf 131407277777063))) (node (node (node (lf 3422724115) (lf 62129722712109) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222823) (lf 3309887) (lf 101716705222823) (lf 101716705222823)) (node (lf 11732417495893935570974) (lf 138553766936676) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 12617996332616565440534)) (node (node (lf 1253401) (lf 13577312605488510992432) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 3539297) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 53332555767837)) (node (node (lf 4228128799) (lf 141304224555201) (lf 4228128799) (lf 4228128799)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (lf 14027399365) (lf 15101304993)) (node (node (lf 29140078370853) (lf 3178785) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150449853405299277976) (lf 136351925076026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14966989007) (lf 62129454243881))) (node (node (node (lf 29139004497941) (lf 132507057873101) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994520702001000833058) (lf 3227975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 35738356260913) (lf 2064508) (lf 35738356260913) (lf 35738356260913)) (lf 16711868617)) (node (node (lf 12416458905) (lf 132506789224625) (lf 12416458905) (lf 12416458905)) (node (lf 11216124835161333678124) (lf 3441003) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 954875284611965122) (lf 139103053766813)) (node (node (lf 14966579351) (lf 3293443) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552431766) (lf 117659019165736) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410282221763) (lf 1876069)) (node (node (lf 125906229502117) (lf 3227943) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192781) (lf 128108608659657)))) (node (node (node (node (lf 13020446866) (lf 8855486620552901755048) (lf 13020446866) (lf 13020446866)) (node (lf 100617059377319) (lf 3211569) (lf 100617059377319) (lf 100617059377319)) (node (lf 95509714830349899516968988) (lf 119861129461846) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 6107603027)) (node (node (lf 954862087519273109) (lf 1957999) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879686315) (lf 3342675) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 52233044189267)) (node (node (lf 981871590655615122) (lf 140754200363192) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840803) (lf 3473779) (lf 3959840803) (lf 3959840803)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 123708011454623) (lf 3244303) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524816023593) (lf 131953475846196) (lf 66524816023593) (lf 66524816023593)) (lf 7315497029) (lf 129757741613220))) (node (node (node (lf 13691617436) (lf 13355929156955920744490) (lf 13691617436) (lf 13691617436)) (node (lf 31339370061861) (lf 3522871) (lf 31339370061861) (lf 31339370061861)) (node (lf 9298023808194401697964) (lf 1785946) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1531270608053633044)) (node (node (lf 100615582834835) (lf 131407411994831) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 3490139) (lf 3154468903) (lf 3154468903)) (lf 97322144410151951708749891) (lf 1810525)) (node (node (lf 12684861595) (lf 17249050861) (lf 12684861595) (lf 12684861595)) (node (lf 11363446580124630417428) (lf 3441021) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 44535120437257) (lf 53332555735073)) (node (node (lf 6644129827) (lf 3375385) (lf 6644129827) (lf 6644129827)) (node (lf 136902151184565) (lf 138550679928886) (lf 136902151184565) (lf 136902151184565)) (lf 5436465223) (lf 130857454854310))) (node (node (node (lf 5570224147) (lf 68726792478797) (lf 5570224147) (lf 5570224147)) (node (lf 128104984289445) (lf 3440961) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405495) (lf 136354877866086) (lf 106115691405495) (lf 106115691405495)) (lf 14967038151)) (node (node (lf 18143619751945) (lf 13577312604388730732592) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 3424613) (lf 16040583343) (lf 16040583343)) (lf 11953940561512800755778) (lf 68725718556701)) (node (node (lf 6375596059) (lf 141303419248833) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835947558) (lf 126454038577176) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8560226109437932765320) (lf 17248821409)) (node (node (lf 10773132750418941878306) (lf 3293473) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 33539064487979) (lf 116561118134336) (lf 33539064487979) (lf 33539064487979)) (lf 16040714443) (lf 66528037642341))) (node (node (node (lf 10182836931263069331474) (lf 130307900350637) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053937981860438178) (lf 3424585) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238779568176) (lf 16711950549)) (node (node (lf 32437673615379) (lf 9445818464107209818288) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607919) (lf 3162479) (lf 132504104607919) (lf 132504104607919)) (lf 1026937276964864197) (lf 139103322218701)) (node (node (lf 35736342749213) (lf 3449251) (lf 35736342749213) (lf 35736342749213)) (node (lf 31339772813353) (lf 128654135607336) (lf 31339772813353) (lf 31339772813353)) (lf 129206509461699) (lf 55531981545509)) (node (node (lf 1368103) (lf 3424553) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 126457259802696) (lf 35738222026781) (lf 35738222026781)) (lf 12396716473473078771788) (lf 132506789404841)))) (node (node (node (node (lf 145140367032329) (lf 1925227) (lf 145140367032329) (lf 145140367032329)) (node (lf 127005338427555) (lf 3227955) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472891) (lf 128657222615126) (lf 139101174472891) (lf 139101174472891)) (lf 5839151171)) (node (node (lf 47830433718291) (lf 62129856897103) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 3473749) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 52232909905947)) (node (node (lf 1946378261) (lf 1925339) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286643) (lf 3375481) (lf 33538930286643) (lf 33538930286643)) (lf 127007486173379) (lf 123710025162911)) (node (node (lf 864779649745649816) (lf 3358995) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288719541) (lf 102266795671606) (lf 106115288719541) (lf 106115288719541)) (lf 13758980293) (lf 61029808365639))) (node (node (node (lf 148439304618014) (lf 131407546245291) (lf 148439304618014) (lf 148439304618014)) (node (lf 89464347826477860678582308) (lf 3440955) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (lf 14295802005)) (node (node (lf 118208171532435) (lf 1080995317913600174) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 3277151) (lf 7449468967) (lf 7449468967)) (lf 111063963566275) (lf 53332555816989)) (node (node (lf 14832378013) (lf 141304224653533) (lf 14832378013) (lf 14832378013)) (node (lf 103916265447573) (lf 3383707) (lf 103916265447573) (lf 103916265447573)) (lf 12101532530700077023240) (lf 1585320401323032608)) (node (node (lf 11476983971) (lf 3490073) (lf 11476983971) (lf 11476983971)) (node (lf 106115288604825) (lf 116560715481146) (lf 106115288604825) (lf 106115288604825)) (lf 6375989323) (lf 130857387475110))) (node (node (node (lf 10403094675) (lf 62129722662957) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 3547567) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691372703) (lf 136355146301546) (lf 106115691372703) (lf 106115691372703)) (lf 122060220711062)) (node (node (lf 10330428900450345582600) (lf 132507192074417) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 3359079) (lf 62125695688745) (lf 62125695688745)) (lf 125907571876035) (lf 123709890978005)) (node (node (lf 86441664369572614550798358) (lf 1157563658807279808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579116744491030) (lf 138548666662936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 58829979639883) (lf 6778806339)) (node (node (lf 99517145063587) (lf 3522851) (lf 99517145063587) (lf 99517145063587)) (node (lf 11584834534455804051498) (lf 125357211287616) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8781650092566125297862) (lf 66527500738601))) (node (node (node (lf 99516071190675) (lf 132507057823949) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 3162443) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 16711852185)) (node (node (lf 10404224882845128286226) (lf 811059) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 3309935) (lf 132504104607913) (lf 132504104607913)) (lf 47834058006599) (lf 8265136760400524181660)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953558553) (lf 1376296) (lf 35737953558553) (lf 35737953558553)) (lf 1053955576194228418) (lf 13134568226422340206660)) (node (node (lf 30239724216359) (lf 3162411) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860085) (lf 138551887888456) (lf 68723570860085) (lf 68723570860085)) (lf 132505178595529) (lf 136905372803301)))) (node (node (node (node (lf 13423149193) (lf 59930565173291) (lf 13423149193) (lf 13423149193)) (node (lf 1035923583082487970) (lf 3473717) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 106115557138605) (lf 1753174) (lf 106115557138605) (lf 106115557138605)) (lf 102157552558725185994768402)) (node (node (lf 30238650327059) (lf 13503521126143666798638) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 3408215) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 12765570287955624935450)) (node (node (lf 4093911069) (lf 2072701) (lf 4093911069) (lf 4093911069)) (node (lf 33538661834773) (lf 3473785) (lf 33538661834773) (lf 33538661834773)) (lf 1035941177416278210) (lf 1008928926708973726)) (node (node (lf 1335331) (lf 3178773) (lf 1335331) (lf 1335331)) (node (lf 106115288719529) (lf 117659958689846) (lf 106115288719529) (lf 106115288719529)) (lf 14832771277) (lf 13208337187768711561254))) (node (node (node (lf 13825851550) (lf 1941613) (lf 13825851550) (lf 13825851550)) (node (lf 97318121824421) (lf 3309885) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211759) (lf 126459138850916) (lf 35738356211759) (lf 35738356211759)) (lf 52232641470487)) (node (node (lf 963857191877664914) (lf 62129856913489) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702695) (lf 3440993) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 68725718605901)) (node (node (lf 8117414157133615939732) (lf 141304224751841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103366442524820) (lf 102264782405656) (lf 103366442524820) (lf 103366442524820)) (lf 128106595147973) (lf 17248821471)) (node (node (lf 29139809902627) (lf 3277083) (lf 29139809902627) (lf 29139809902627)) (node (lf 7084382990303170461848) (lf 125356808634426) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7449862223) (lf 57731273498697))) (node (node (node (lf 29138736029715) (lf 68726792429613) (lf 29138736029715) (lf 29138736029715)) (node (lf 1400875) (lf 3227973) (lf 1400875) (lf 1400875)) (node (lf 864796144299327646) (lf 138554572243056) (lf 864796144299327646) (lf 864796144299327646)) (lf 14430150809)) (node (node (lf 10268893321) (lf 132507057856689) (lf 10268893321) (lf 10268893321)) (node (lf 62126769446957) (lf 3506535) (lf 62126769446957) (lf 62126769446957)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 14966595743) (lf 3195139) (lf 14966595743) (lf 14966595743)) (node (lf 105015642742935) (lf 102265856147496) (lf 105015642742935) (lf 105015642742935)) (lf 12175328519692063703115) (lf 6913024035)) (node (node (lf 125906229436579) (lf 3309861) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834533905444192282) (lf 136352327729216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62127843434569) (lf 62129453998121))) (node (node (node (lf 117110136283283) (lf 139104127590605) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234859) (lf 3440973) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 16711753881)) (node (node (lf 102815008792731) (lf 25233924200) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080969475564880040) (lf 3441009) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 56630687883331) (lf 53332690034767)) (node (node (lf 53330676293657) (lf 3178765) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279136281) (lf 109963242962996) (lf 66524279136281) (lf 66524279136281)) (lf 5436448843) (lf 13134568226422339960868)) (node (node (lf 56628540137507) (lf 3309867) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738221977629) (lf 123159530176596) (lf 35738221977629) (lf 35738221977629)) (lf 132506252353741) (lf 136904835899561))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27944afcb2712bd39960be898d931a00da731c4f10c95398604e864a9cbf0a1c14084749cbb0c041a84e5b906220ac2c2855a9cb3019c1964d6380d6358a72bcad712ee395658b88fe9ca70fac2384e51870a0c0c1f5832a9c9f25fc0134e4d8df61d42725c401070a38dc4934c8999122c6a724c60d1c8f01ac3164e458faa390e26487769c830e2c4814e3f8fa201ac653cd310eed25764ae8ca69c7b13ec3224e3b99122a5271ccb211a6618b271bcb2f12df25bc58d89029c6b248c4b6c96d165538ce20089269c6301ac1964e2f8eee32245674e2d899238ae3bb8ad10c5538a613082650d3a1a6c07680f51c4f15642aa8ca294ef2c9453b44318966165c276442f886200a42174e2583660d741a04d9d8bfe3672711c39f1c43084c12d4d37884e34da70fc5a10b3a1e2270ec8ad042e1eba70dc39f06c1378e28d8de29c33169c01786f11115385e2d184e69c2b146470887ad0cae22b44558e13817600fa708c00d0a32383e3d68e0d8f6622b410e4dfd9bfa38345b187d317d938363ef87d116d5382e45688f09c132fe43ec8c489bfb37f46214e07870e381600880d69c07307c700c65d181937fe1808bb09bfb2fcc3ec8b709bf737e45f787d916d937e63df87c116c537de2a086569beb056c0b284968dcb1b9c3724df388460cfa6ddc5110f59334e4568cd29447288c6dd89009be30bdc2494def870a240a6f6ccc711fd37ae12d82c30f5d37a655e873292db25b46f3cb1911fd37966bb88fe94e32c0c5384de391561eb26f0c83f0f11377e37e87329bbb241c6edcd29163137661da890e9baf07bc1b24dd592ee2a743224dd39b9a27aa6e8cb3715952a8658e8aa09b9f32bc3224dcd966e2a726e5c2e1047937266788aca9b8f264457a8a449b8b07943fd878a9b871d6c3e18dc189f61e6a6dfc1e50ff6218c3c54dbd934e2c944e34d45875635126ddc97516452ad65928ab49b730bac2484db788220cf24cac3ab05ee12424b5c03712d626526dac3f707b136ce2f487349b63185437e869c9b1b36343184a9395262cb455e4daf91f218ba6d6c4b10a3d36ae180832e9b5321dc0174da7847227d64ba89f493df2c744f74da59b36249a6d1cd3119d9368627187889b3f21ec4794d9d90ee23ca6c0c87b1b01366e6438a1c9b33321c54a4d978ea61e7a6cac44f06c5364e10987ae9b23144c3d64d8f859600fa6c6ca950e6e362e4b78abe9b132a6449389731665361e5268a1b965a286a6c2c7c91209360e5368acd965a2b326c0c87d005d35fe64c89ea9afb2c844dbcac5136d35ee6788aba9af3289459b8a4a9aef25bc58d49bb964a26ea6bacb1b163a293a6b9c8530f7633aa6b8c4dd1adf158425b4d6d88460e5c24a4d6b85ee12626b4c33b0f1d359e58f8add0f393596272802e9ac718343174d61873a0d8a4f8c3f1124d25c64b889f09abf23ec50c8b3716113576440802e9ab71fcc6acc3b9121d355e0da826e9aab249c6a9cb191aa32cb45954d4f92da2cac4934d4d875e243a6a5c96d15b135261cb836299f733ec11c4d179a2e27c26a3c71b0cad351617b849a9a8734f41954d4192ea288a69fc3b905ee096a69dcd3b152534f650d8d3b92da34e658c89029a6f10940174d3587320d92699c973153134c63178ad195a22c0c54b4d2f865e34b654c8d2b958a2882694cb2d1525349e65b8a1e9a4b1e6c691ccf1162d348666389049a3f2c6c58e8afe9a3b1ad44934d1b89f21e6a68cca711a2f2c0c58f49e7962a279a68ac9411a270e8c4874a3392ee28ca67dccfb13e1344668689f29a1f2c8429a8d0d92e629ca685c5010c8a16fc3cd4d09875e341e4a5890e9a0b144c3d94d03806e141c680c98f14cf2c545334cff8eb623ea67ec6150e0e14043224cfb92e233e658f8904998b331450d4cf7873a0d9267ac5010eb6226c3cd49fd937e2bd44fe4cf386060fdc1954cf1966e2b5a677c5a3005d33b6264877a99d71d4c3bc4ce989ca18dc673c34319cb1084671c41f005d338630788fa99bf0a9c1334cdd94ee2c9452e4cdb8f1a1e2c2d28879005d33663c6878b0b4a139a66bc5d3199933563aa88411055334e455803e99a31d544248828999f2ca4571cb3715c53336167803e99971d544184cc995ae2cdc4f54cc7959a33165968b18998702940518cbc99832d2c0358b86997f28ac56ecb0315b932f60ff8201191b32340034cbb80ba18b265cc1bb0f1d32de4b88ad0996b02741a84cb383f60d3a657ccaf153932c64b68a930c5932be4bb8a90995b1e3c3c487ff03d1328600381cd19411b96372802e9957166c017498d931a2606013896192c22602654c8910f39329e4ad8006994b01940368ca3800e3286013895b164a25fa64fc007150e2c944ad4c9d869e326e58b8c99966e289264bc7cf0ef132563cf8c3290e721cc438802e9927214c648c4011249323e2b684b6991b00dc4af8b271319322e4c680369913248c643c96f165d32165848b37162d320e3e189009903084c3d94c7f8f9e240263ec1d7068131ee1bc890298f31f0c47f4c7183ca1e32637cb8b0f862e3a636cc6d18de31c40f28c77973231d61c78b5c98e7300c3e18c0698e331bc1be837903ca2d82637c36b067a31b66368b99070a2de2636c37306f22df2635cc69188a313c3dd8c5c98d331a461f87c3188531a63de87cf1899) (ReplayFast.packedGroup 6 0xebc6db4f5d87563eca66fc27919bd2a762cb8f5c944b3dc461747b5813a240c58b8b37144a2a741aa835103de23e473187b4a03b1d4c3ae875f12b7001c0e8895b164a276280dc86d0f1540660bf838308e1405e28d87b699ff1d440ca868696172cb45858cfea02b064c24d50138322126a808c5d50b8e23c2807c8eb0b9223ca806c7d51bc9402e1b88cb495d32c0c57450099656240a803c2430a9d40160f784f10f65400e0f1825ca003078c0174a1d963a2872572cb2d15c93ffe09584949ffb135c25b4ffb89c21e42595cb2b16313fe630a8bfa9fef17fc3a84ff590ce21a4017498b931600da7f9c29504dd3b8627d8ee09fe314dc29c849f09a13fbe3658fed8812249a7f5c2b9056e0d3a7f4c057067d3f9e033840906593f96092832c930f009c55c89869fc718543224fe191ea1dda7efc109001d3f7642189249fb71ad45fe4fd98e9a23ca7ebc8eb0b4223c2580cb0116062b027eac15f09313f4e180809d06e20d4c761864c9fa3354454f4fcf9bc223127e6c193092d371e6e3803692bf257c0034fcb85c625860138961141d3f2601384cd1306297e58a8a5e9f8f0aac154834e9f6306ec7d84fc5803203a27e1c5b3119d3f0635a89229f7f02745a24fbd801201641f3891904dd2cae5968b2b12493eee0ff875f0f393ee644b8899006e371c2244fb78b3622227dac4d70f113ece0f28db69f6307bc1294faf82b204ac0cc4fa59f4a1e6a7d6c7ff121d3ba64628ad79dd22b5a7d5c499092604d40cc4fa98ade12da7d3c61517f93e9647a864a9f47253c30088f09f43231c4928f9f9aa22bf26d4c4e10f11221643c8da89107220c01688849f3b0b8c01b898b1419298e5928a629f371de43bf875709993e6610983609f2f1f4c7574f9584320da27c9c02b0052221a22fc5110f65117622f803908b93e463e484fb11fe3ad43264f8f965e2afc3658927023e1cca7c6c51d0b8a174c4764f8b88b6335a7c4c3e712320b241374f87998a0caa7c2c6f50de600ba7c1c6ef0de200ba7c0c7030e6a3dfe2d786449efb00ac016842c9ef705a42304f798bd222443e2884311893dde3de89011a461e7a7bac341067a04e40454f7388ae02c41b14f7192362f2a7b7cbc307e22f6a7b6c5a10c0538b63a98e2c9ed70dd47b4c30908720d3a7b3c8051d4538ae3078e2a9ecb2c2c47d4f6383b21e2a756c60f1d593d863fb87909ebf0c0c1808b9699c313246708777196e2c3a75fc7530eaa312a737ce6f1d7e3ac24c5cb2513153d7625985769b931e6c6e487769eb723ec75f864495df2c945774f5989e23d427abc037014e264457a89ac9eab0c0c1954f538c562b443bd4f518122192a7a7c8570ef13d360648ea09e9721244914f4985c2233a7a3c7bb0eed3d1642984c91e87248c6cc862a952b2c7454a4ec18fa2248c6438778959f2c7456749b3963a26ca539cec114e53cfe1808e3306da3cfa7a0c91b08c129be58e8a6e9e7f2cbc51483509e7b01fc19f4a2f94ae28ba79dc1e50f1d3ce60f282529e6f002c28c80bd0cad3cd63a988531c853cce26486309e630edc2484f21965a3c82797c4fb1e5b19143cd8f2b95ba2a8a794c20d0f5d3c9e6a989009e4b10dc1b04f238fca1eba790cb2b12453c7e27886449e3b2c0c5804f1b89f617a42984f198fb63c5e47f8f159bb618aa695c1e50fd21e3254cca991a560cb2789cb1912093c464208f0c9e1f1fe44794f0d8eaa1de2785c7e90f110d361a687a099870d44661834e931f263c01b4f0989f6192a692cd2511fd3c1e3ed8f0592da3bfa781c7e30f113c0644788ee963705fc3998b1b120d2b0e5628ac29dff210c4914efd89ba1e243d284b69df7214c3bb4ef983761de277bc6151d613bd60bf8eb11de73bbc3994ef187ee249a777cdcd15753bb663f8853191139ee3a98e7a9dd72cd46a0832a9dd32cdc57d4ee799122402772cd5115793b8e4488ee18eb61e6a76bc7db1dae3b3a76fc301065525ce4b98ac29dbb01fc1a143c1878202141e24edb839633aa6e8cdd114493b6641f87769a03340401b4ed7963623fa76ac17f0e653b4e035832e9da307ec3ce4ecf8bd21cc26a5c1fb11f61e746a58b0a94532c745144adb963a2b6a766c1cb0656349c6764ecb80d634ee69d862c9d9301ac71c89049d8f0e4448149739d1e25cc5824ec589e23752761caa51d832b145164ebf953e2cb45854ebd8c1a13ec2648645195e18aa6c5c39102fe240c3998b1b9b162c6a75dc3e9124d373e6e78ea09d730b8411d4eb787263aca75acdcd162d3ace3f089049d6302743244977813a25dc54e86489d5f0b844634ead899218aa755c3e906553aa6306862a9d4f0e9c7104ea58faa37b46764ea38766243a750c60d0c593a7e0ba87349d3b37b43bc497f804e156c53b897e9d37331c3bc4c8591f632144824e9984321eda74bc2190f65295669e833292eb25d452a4e9586120d42643cc87159d3a4e1ce833c9d2317a44624e8f8bd2233a746c7bd11fd3a2e27d879e9d130e5c24d4e87898e1dda742c61712b93a0e04e843906a13a063d383689cff1abc73ec4b90c7539ee0fd879e9cf318443098ca29937326c1a84e778eaa212c26587769ceb1fac49e890e9ce7289459b89ae9ce321244924e6f861223ea736c75510821f3c3bb4e6b8c9614a40694e6982f2019c0684e67800e)) (q (ReplayFast.packedGroup 6 0x104051800f04322ec2845c00712ba29a44cf85051d9e1adc359906fa0de071c7275081895616f4411908102961a8a841c8750f161eb43d981b3210542263ad8c53095618543dc87e30fce31845fc84f71d9e17a435b86b30e6a051484088c5119a211c16b898ca1031d8c41188952101421e43a8788a10b137425b508390ea22ac3c5878903d2138c27282f50c0623ca840c6a3131e03d44b1506d8b8a180a50aca15189136f616b88cc942b0f246de8a1518ce307c5ca906d185e0c0c30a8a05162e31945bb907f8712240a50ad047142a307a83ec0c90e65285650a8c2ea0f725944d150798fd6243a50acc3d18ce28545ca506383920fb416d826120c5285630a830320da28145048a031eb62b2c55d8a19141628543248b77039641ac83c86af1f0a1a6c399869d1c5209dc2ab84a70aaa051407680f51302260c4b18c8b03e206c283ccaa517c6072c33b8b59070e3ac47aa8bb107d20e8c49d890f107e1ee43bc507781220d8a83ac0f51945413e1c38097209e3d52839c95f1352029a838c9a1130541be18186b70d66393c1f983311eaa010c1c38070a0db1d54835c91118b541a61c483030c1a1ac44818b19162e2c846948a591b9a2b0c322905d0e612a061708a80a0cf133c0038a60a0bb12ac2d7862d0c560194292858720b9419651c8ae31c5220aa6decdbd1795418e42689c0a0c30ea44874dbd972a30346de8c48a0bb133c52e8a6312ba1d7c28250599356263a6decc2f16ee411c60f8c3d0c1e0c0c358905d153e2af432286490e621ccc2d7814520c20dbc1c083871b7a1a745568a9520b2281a6dec14501da03d40c08dbd014d41862d781cb0c1e41843ab875920b22a4454d8a391a821a7434d8f5501da03d42bf904ea0b31d643ab87530c563a84264806520b141860e5860f0606281c50488fb155a34cc6a0869d0d363a845528f5501da15fc03583f320bf06044b489cca0bb1ac430783031a52286c52b8a590c563a84552869d0d361d4c3ab87590eaa1324265806d00d60194079905b0c8a373455d87310e6616b453cc1810aba29e44e6505b8b6a4166282800714d1415e1818d29143629641978f550eae1d64036806507e6257472790558d86414e265862aa0a32ff437e8bfaa09f0fcc651504d8c2a1922825d04b071e0e145ad504b96c20e245be5049a0920df41c48b78a0932d6c1b98b5c954b0fac5525047987a307c37e8c2ea08b0c241a7504398721ad4615504188720fc4237503f8bce17844c6503d9aa639c281dc08708420cfa81ccc1f206f02743265035a06a2d741c98b3ca06b0dfc1be8b38a0672ea44248ba4a0630e4c008823ca05f30f435a8c2ea05b31243eb8b76a057057c0cc5029910a00bc272878ea04f0b2416681b8842f085c3db50258fda1eb2811c7d7163517362e885cd096d2cde59b902198b621246244f6598b631846298e7b912220a259bcc5b164a3122596cebf10921dda593cc5b18922f8c1f88e70964b1d543bb4b09961231544248c42963b2d6461e8b7717f22c562f480110a6d2c4e6248b7718a639ec5d8471f80721c8a38ec71f00761c72588c167017d2c3e3e987dd18892c365868b5d06ee2ce2586c38d06ea2cf2584c84310a63102581cba5155e2de2580c0b906c52aae0048aaa95eb0fdc4298aaf1b362492564c02b02192b1652c879f0c8319041a94a83836a2a0a55cc7dd12012abe0e58cf2955701fc554c341067e0a740f54aa586060e040e5832a951f10e41ba846e8ae715cc25b4a8582fe0e3423a4a83852207a2540c30908720dd40fd834f14ff35e42374a7b839233aa524cb01119d009e5248026800f292400349e1949227824d2ca49134900de55c803692cf2ae44b349cf9572273a4c2caf5130925a657a896892cb2bd44b24a7995ea29ea4e9cb1513a5258e58a896293bb2c544ee49ab962a26aa4d0cb15134125f658a897c94b72c9c53c49f9964e27e24edcb2713b50c4e592831294832c9452049f7964a27da4f1cb2513c5269e59289a6940f2c745034a59965a3d924cecb2d1339014e596805294af2cb45554a35965a28d2502cb371409266659b899893132cdc4c44a39966e2aa2146ca570519266e52b899a82af295c0ab499394ae264a50bca57147126e652b89b88b272b142c949d5958a27524cbcac5132d04a6562812893232b144c84a15958a2aba505cac51549170658185c0895f2c0c25749d1960627424e0cb03138106c658181b091f72c4c47d4a09962223ea503cb0d11f5281658488fa94072c3c47d476595921d9230fca8f0c3d170654285c094032a0c2e045939502164a4ebca7f0b2512be52c84ae93ab296c2574313942a0c4a4e9ca1706250aee50582ba93a3282415d49c5940e0aea146ca050519270e501828c9383280414641b193aa06c24cec9d30361266e4eb81b0933327440d84157938a055a4cbc9c302ad04a64e0812880a726640294993933a014a4c8c99b00a526264cb8052806f264c01b4985932200da013c989004d260e4c1802692d32614013400792d2001a4b3c967000d25964b2800692c7258c00347b586fe1ed2670c75519c13b363ec8ecc9d83214c7604dc98ea63722716c7bf1c593cd63e28f349d930e2c7644f778ea63dda734c3831cd1370e4488dc288bf1f9c22f501f8ffe35627b9c3a11ee53b6e3e08eda9f67) (ReplayFast.packedGroup 6 0x20fc43588751c9e263c62d8c610b0e225446250e18396415a86fc4a50d361cc42c085ad1c9e29dc4ae87630ab9435660686b10c1e2ddc18190d5189219ac5ac838700d634bc72390df03762a4454b8a9b0df6281478e8a711372350419683e907d62f8c3338bf90022381c069816d0e5a0244870878d19b2438e2588656a1c31ee448687e50fee14dc24d8c5318c21e5c16988cca1bf1ac430783031a5e391c0df81c7152234a451c8a05157a1a7434d873101da03d4256857f1945435618181cb21aa43763358b58a1b70e24859c3032165436619788f50c4e1dea86bc1bf038e39e286ac3871a5f01ac6978e46a1a712e4868c7e50f19433e308861312b916ae2d58c3ca19318744b150bf893e141a855c7e117d916ae2d582bb18ce30bc5ca90ab0dfe1c0483590bf18921d541818b77039640b41c4890116322c7c5668a1b12e21de4195865f0cb6212c42683f516b22fe472780112062262c1548238a1572e5463390ab217f197463250af950a2a3c5ac83a9176142ae1818c4916ee072c310902d0712240458c8b1f16422b3450d8ac3065e0cac83583e907ea0fcc3aa90cd0ef229643bd883f1096187449d89831c9e258c35789a114be0994398873300e213340d885dd02ea07c44c545ab987a16ac85582bb18ca319c6178b9512221bfc3808c5b0cb60c0c5bb838917f21f844818b19163e286c78e8a71212e314c8668a6918c21f8c85f4a6996ee2fe43f087670c4217a4857889512d629a486450cd8ec2432e30d8a58a19318f428390c8a15f1f841818389119a231416e82d7108a262c52e8e4f1fe20fd4118832aa12f2b74181875b14b2187430d906f0f3a22744c7896304ca06fc0d8506f83f207d464645aba1560aec6328c3d16ee319c6178b9512220e241818c5b0b56314c3e5875b12022c6452c861d0c3641bc84b909d8cb62fe284bcb9507121f2c4808b2115862c6450d9097213a318284bc3890f96240458f8add1e3a2c6450d875b1dae17a444886b3119a1e7416e9096a13b0c0c43a878b037639441958be307d224ec3578f850e620bd42ec88f2a0df196c6328b770712314c3e589011aee204c5fc909d20de2f8a84ed09d219941be1c487cb12022c8456189b7163e2b7453889711632286c3ad87670c42432c3cd879d09f207e40fa896312ba263c866899f002205d48578e070e6603542f1806720dd432e3e5888f113a226c86590cd8cbe2d62865c8750ece188400890af0bb223bc16982f520623e140dd893b084e40a2857c735215e05d44e0c98b14b916ae4888b77071230bc32d8bf91d662c845618b1f14e23c7458c8a1b187a2ddc62d89c117f21f8485f8c611dae17a435b86b30e6a432427887b30f5a0b3444788b7119a16ac16e82d71c9e197c4c5817516b1432632f8b1ca17f21d485f878b17c6431e0dd8e5093830e243b386210f721f8c3f3890118c22fe458f8b211dae17a45388ac30d6e1acc32f8b59002242bc530802707e6071c16e8261108e2702862c6b32187178c39850c182da125a85fc8751bc61e2485c84e511e634dc85ec2f51f0a24ea85dc78d0f120a7c0f450b99c3e180a85bc2e108dd42d60598362a1670fcc0e3832aa16308f411d81a1040d42be39886b31fe142b65318a5ca157197415d50a98c3a186c0798c8ca12f07d411289631eaa0fd44c1506998aa17a45f84a1594ee393a15dca150576319c3b39047212e319461e8b77183e3034617906917294296549862a9bab375458b5097a08e30f460f8c0d185e2e54358860d0606425c4888c5b214a1d6c7ad8a59140a13ec54f8abd15222fe432487330c5a0324853c67f16b142961818c1f181a183461e86b1121e42945ac868300d6148c7508a911b9a28e450286450c921a6c3b08763012e416a852c36b06060ea41dd8bb117c610e41f590a3152a2874315909f1ea9428e51b8aad1c520f5a850c62f065e427e25c81bb0f191d9610e85c1801a06cc66c42bb942a1d946339047187a2ddc60f8c2f172a0c0c30a82bb18a6244462d875b1eb613ec2c9c67317f10aee30a8303212e17045f1838107d619dc3398b5917f205fc008891118b642744d98a1d1542281c06a8e071eaa19143b087630136025c03381bb038e13c427b895f12ba1e343c58e4f21061ecc64584b9107e1acc2aa85e3111e07bc21d82d504c6164c15d509d82fe0fac5278abf20322a143998735087610f416d86b70d66426e2ee898c8b831854689906b17621704629875b1cde426633b8b588b83344c5d8836f0606185433b867316b22fe40088eb11cde02745518aa70ec21d8c4dc8a2f01aa034c1a8835302ea017c22181ef0b81425e3f287fd18a62fe427d8f5b0eb641aa84ac7f70f15424e170838108dd17064b187af0f66263c44784f10aae17742e0508f8ba61472841c7e50f591d9650a8c67172a1d9c823830318ca30f45bb8c1f185e0e2430a890316322c7c58b8b211436295c52c8f1d1b9a2b0c32286490956420c1f58e51065a06ec0df804312ce423c8448c5b0eca21ac27d878f2123138c5fc508f8f161e3441f887509c631845fc87dd211b0b8474750838c2a0c0c5bb8389187a240c58c8a59162e373432284ab09e219245908ac3163e3c7452b8a1b17c641ac488875b0ec6314c84490832117318462984f10c421eb43d982cd116e16ac2e790852116))) (q (q (ReplayFast.packedGroup 6 0x2ccc5618a39165e35dc5148a1d187a3d54859832d155e06fc624890318ca43c42a99141176241f41a8455396b201c4335899f1346307c4ae89690c2a154c34d517196ee29e460690ed16ee29e4606902f1de22ccc5618b2f154228746178c3d155e31242548c6521e219dc5ac91411762197477b8c1ea283450476a8be2a283344c3fe87f717f23b3c63050f18cba411a53cd02f1de22ccc5618b2914722cbc54a8c2f187a0c0c8a0860f07120e041c38a0718ca2d64878869b0d3a03b407a80f3095a1ccc39881810b5a271c53c876312b9456e6a88ef094f318ac39987310b0e29e2878c66b208d3f6e3628fda948f138c3c647719302260c52f8770942b28542ae40c9948e2ddc60680c921db0e241c3909918c903265238c0d16ee30f4346830305760fdc8ad90f122c231940648a191442350451989b7166a0f641eb8ef1124a09fc3648969137e45bc33b8b590ce62fe400880d501a605d4876516f8296012c07c40c9981a458463290f106060fdc7aa90b3065a2abc0df8c4922c62cbc5948b33145229bc5198ac307b20f5c022916f0192261c8a3914b13fe00c41348761140e185c701516fa13230328b1c3f706060cb402e90f11de2249435786c90cba18ec60f86770ce612e45ac8bf900be00448a5861709e6458c859898713fe3d540df830307b20f5c8a38031029e453c7ad51619a7a45848b5ce371de145861fb8303065a01748598c0d1446312487886af0d9225bc31d8983146e138c4d083d912062fe48a380451642052c0a18071136e004406a515b948e30345bb8c3d0d1a0c0c15d83f7095231948b58b2f16522ccc50e8a2914de28cc5618f55065a2abc624867716b203248ad916081931b240645161860628741968b5900be2ddc7aa81bf216645844c3914b07ba27fc15882690ec2281c30b82278cba307a064c1bb181a380c3398bf90022178c39b817f01922f8c86884b90a721ee41138d1306a62ec2868d16f0a6e13ec8688c52a2df1ee43c6516b981a2ddc2548c650d1a0fdc7788fef124a1b244108a1f143228844b88a711b9a26dc8b5885122db245c62d516b981a26044c18a5f0cee2d64701867317f200448b4877108760ad4155844317c608ec5d887b91a251dc68b38c8b0bba13dc29986450a6e1dc425184d0a2d305440a380d48a67177427b8532a2cf05543818c8aa2cb1d4c3e0877a90431abc1818f5521660cb40df898700ba27fc32e863b183e19dc33984b916b22fe402f80112296185c279882122c20f748b1ca3714de2a8429987290c8945860a6914690430ac4134914f1042275450444a99c6e0fdc7788fef124a1abc3648d3d07ee30345118c49060625bc51b8f5521660cb40df8983130e01744d089ff0c7612e4271890317f22c6458f87e114e24584038914b002214d425584a914b14586022804907ba2964158914ea2bf1b444b48ab0a2bb29c429850f186060fdc7f78b2f1652287451990f0a2b73fbc6cd8fe6a0e341c4038515996662b0c39950c38d92430a053c64d0c8a013c0535157990e24928aac0430c3219228a9c7f71a2545462ee8734a29f207c134514d89c61e428a5cf55216645260df8ca2a28f0c0c859832d12d201148a2c9bf01f1450e69e90da948f1a3418182bb07ee30f45bb86c51de22cbc5948b33152a2a845198ac322820dbc1c48381070e31945ac866b183e18347548ea12272281c252806d139e0f641eb81af12c626f407c870502861cca4e7c9cf02aa051c39949cf9d4201b475484a52272183418189cf05620f7407c89bd137626ac4b189c7014e1d640c0864b20ba1cda4e7c44b148e273c01b81811f0145063628ef1165e35dc50e8a9506060fdc4818f5521ea42cc1968aaf18ca06ec0df806500d631245ac866b183e18347548a07097212943c6895d0ffa393c89fc4c517f144f61818b2f165228745038a3307b20f5c0d7882504d200840e380f900ca0cc289dc06d066144e630980650c5944de56e8a02a26b16f4322512d931644b464551338eaa2e32898c06901ad44be3f68d90a25b393c25f895ea2571844309895ea25328844db8d33143e29c465b806b002213248868e070e5e14e2893c4b90f194496841851919b1448e0db826ca2431c6488fc455007d43ee1f590faa23b183460f511b97c610e45d8511995323a8288bc755222b28145658778a22726f44df896312d21b0c25f5111a21e195c38c803ea21f146c01f510d89921f64315910b91ea33b2884c2ad056e08da883c4a514b1415e50d8acd0606072c3eb90d920ad441630980651a7512fe30884bf0c55440e315910189721e3a87fc4c90efd27f607c89fd04d143f646388c505ae40fa87dc06b2032361c19650f98c1a192287bc3eb02ee11c287ac30307ea43ce036832c82bf057c24b50f1865a045c1ec50ef802208ea876c04501f143ae43190e4a1d321bc3c750e7802214e2872c7e30f15438642a85e71189288e0e587d714463d5286fc1cb0efd0aee15d90d59226319a36ac02715661b5215dcb95057630f22d5c8a50f590aee18185ab05762ddc6338c0d185e183c35890d518ca0e244818b19163e2c846948a1b14ae296478e8ac31c8e18b431590db00da019425290df0dfe1c048708c4921ca39444888c5b0ec625944ae89cd1c9e06042c38736a1cb12e40dd81bf0f1a1e3c4ae89630f72) (ReplayFast.packedGroup 6 0x244c823444b987a2ddc6328c670192081c4a28be308962d6432f83eb07120c0c4b78abf16b2188461e8c1f1bde2c6458b8a1b1b9a394419681bf22aa19d45fc86d500e2267c4ae883189e646d236ac17d024a1cca053c9a712ba13cc053444b87120fac5118c49060639046c5817f22862c6458f8b1716422c8c50d8a711b9a26dc56189751ca20cb472c873508e22a1402e805f0b1210e421d843d046608c4225914b234e035430d89a919163e04055420798ce2ddc6328389187a03244ac8c6108ca1f744808b1f16423c744b88ac3040e1b5462481cb1446265c1fa86af0dc2411c617865b0dfe1c045fc85e90e6e2c748c182d72212233236acc6518c230f44888c5b1226411c61786ff0e021b52103cc6516ee31846338c3d040e2d648448c49132e1abc418508996ee318448983890fba240458c8a1b16422b0c58f8f1d14ae2c5c6178b5916ee30f4844865f183d42266e683030c2a28143248645122212ac62d87630eb64224845504f80ba18ea103cb7718ca0e2463087dd12022c6450d90db16422b0c58f897118ce30f41818e59040e31240e5832f132e1abc399873102ea033c81f82d70479265e1c487dd12022c6450d830303960cbc02e8acd0c7612e44888e6d18b5081e61e8b7718c231943ee838912022c7c53887671632286c72c820721b62c845618c670c4246f48e08bf9209e03cc0ba899701364202827cb191436396482750818cb6307a827c621163e29c45908ac30ece47045fc918d162e373478e8b1914ae286c181891118b6433432d8c1f0c2a19148df8a050c9206ec3b1904f2102211487e51c18bd24314008898314be3fc28dfcb2115862c5c6e68b1f1e3a2c6452b86150c8a281432490890f19468602180a8a31b12e427191a117f1081e63280c912b23184103815518ce2c74534cb59122629a258ecc6516ee0e2463087dd12022c7c53889711632286c61e8b1d1892072c4899047185e1bfc32d8bf90bd240c487382d7098e469c64550978ea6314a58ecc3d18ca31844899047185e1bfc83586d596ee0e243ee8901163e29c478e8b19143630f418190cd0da929a632f90468dab425c32d8a68840f2ddc1c487dd12022c845618b1f12e22c6450d8c3d0606081c19686d51dae2fe458e90918cea2d6258ed0db0fba0e2472c87330e6205d4067903f056a2916155823a8dab2ddc1c487dd12022c6450d8303040e0cac0df8a2318920cb486d8b171b9a2c7c5388f1d14ae28d43108c3d1fca2c7436a86b31306261c4d089ff00e218740228a0507ba1a8c158882704d11b565bb87dd0c42463436a8589148a231258eca1b16ee0e247f28303065a017419581bb21b61f746338c3d018e017c22586b32296186c8668a0518b61d74255886b0f16314c3f38b1c88971abc31086d50b1a162431d90e72121081e2328c3d08962d6410388319dae19d45fc420788ca112c5bb83890fba240458c8a1b21b62c7c4b88f1d162e18846338c3d237e41ac1e583cd07ea2b9418191c10d6620c486689830d2625f44f38a050ec61d6c40e896321fa2314018844502a217a41038989002a0ca411c51c1a31a1b542c1882ca37f119422583f516ee0e243ee89011632286c86d8b171b9a291615c8b59086e319c61e891118b6224c8de86b31302322c222815117620e8485a904d183d112e1fa8b7707121f744808b191436436c5908ac3163e25c478e8c3d08961ccc76b873102ea2fe481f82b9056a0aac87e8237107e06ec0e58c4909c61e3a225cc3d07960f341fa8b7707121f744808b191436436c5908ac3136e2c5c6e68b1f14e23c745728acd18ce0c0c8de86b3130625a48d38a5f148a46fc62481cb08963354835444b8c422ddc61e82b90896322c0a391690e6a004445e8f9a88970ae406380330b7a112c58e90398cb640e28dfc6b31306299c6e6891118b643348df88310d2628143b1881d12c643f402f8151131120c65728a570d4623d441851bf911e0ae4448889318a6322c0a8916900222fe428291770c9a307a8decc672303244c617514fa302060a89ec1af229d3c7e3068f1ea277354451342b386062ca451983d705660f645978a1d006e261464589ff137e44f4309912b01f206fc89d51bb8f161e3c3fe84e69b37366c77851b9870e38c28dbcd9b065946d630b8644a3670b7442d88c6a3631f7c29b51af895a15728d6cef11dca1cc287dc38321f546ae3068644a35312ac28251a7870e39648598980a1270fac84951a58e6a43148d1c175131946862f490e6a33f138c3fc919d90c61e228cdc6c522d546666a98ef0a32f18c431786c321ad461e2f49186a32b27dc13451938fc621d43c551898d6e46228c8c3eb2031463e2f48ecf02421cd28c6c5910da9462e2f2884511894626076869ca30f1f7c8735185802214d28c1c181230326144e6517f8e6a1624399517d84361eda8bdc21506c145e618183eb20320f6451a8a4ca17f004429b90bf0a713f961818fe4a2ef1f9c6c84fe587ea3f928bac86b0f1d396618183f51cb143ee18190faa2e70e244818cc521e9450e1c49142819303245ca517187f2249413f83d6a283177427b8536a1db217c53d4c9d8f9607ec53ccc9d1201154e2ca860285770fc40bf847081930aec0648b7714f230348768b7707ee40bc7788b2914660c0c8b88c2f07b203b407a8a79181a)) (q (ReplayFast.packedGroup 6 0xfa8c6ccb7140545e678e88c49abb21fc6ae5173832a0e8424a516b884a3e0a8b1c60f0606019407a8990a2c325e400a515d847a08e415482e6a28f17ac89fc0271519447e351869b01ea03b435c8ca2a2271d54878c8410eed434e35c862a814f029c5ca50d18f3623d432250c3a0ae42cc72786c910b2248a859c6cb215f0fec493508b8bd23b3c86187350d96468a268c4d114be260a83fc2dd119d41f655f8f8f2186393a82bc3f91e9b216c4924f2595422a547a690f89e372a545508ac31d4241f487c4aeb9dca248a524c9db0fc2004481880950a6a074c25e895e948f0ab415b823a94470a2449249cf847608e414082e6926f0e340bf84728953115c88f42b38ebe07d43ce42078966165c27440c98fce3682053c0c9014e2ddc1038c6509520e045f1894b18c20dbc1c38b590cfe2fe415987718cee3032159c7df187a17a45ac820718ca0fdc18186c51de246b45978b3116522ccc54a8aa11e3a28cc5618737029219ac8238c1f0d1a18343818ea1140e01b44e79183056636f2254cb77040e31942548c4915ea2abc6308d4112962cd47788b27122e40ba254cb77040e31941fb8c3d0952287c50c8d41143629c46e68b35149a3bc47f78925187a1b146069099187a1b14606867317f21b241fb8b770022380c49b82bb150a10ec21e82db0ee124de5bb8c3d0d8a303441f8be31296318484c867312122fe43c487df231912a65bb820718ca30f42548c0d0d8a3bc4597830307ee2ddc8dc8b5919e606ec49b8a9506060cb403290f50c56281c25c84a50f1a452c3fe913e904343e460f44a994462ddc1038c6519e606ec1fb830309522fe43108c3d10422f8c33b8e0316b21bf438287031fce05fc52386c90bc63bc47728736948f469c8a38c8b087645e2410c20718ca33cc0dd84a917f2188461e894b18c217a43ef86771c062d6437e87050e0600444108ef1165e29bc8c690d090430c0c7f38cf303760fdc196805d09522fe43ef86af0d9218ec8d3918d191629b468682d71aa22c14747882122c5288e5bb891f14462f8c4ab88bb16ee081c6328cf303760fdc181832d09522fe431090b30ece30f433b8e0316b23f9c02f817f148e1b244c3914b15d6185c27986451eb62a7c3b08d5110c22492523d1591de1288e1038c65129631841038c6519e606ec1fb8303065a01742548bf90fbe30f42f48621235a1abc36486cb0cee380c31d8b59231a017c535914b1b9a20c2254c7fd148d081e1c4916b187a0e248cd86b509524582053cb77187a03246338207128224f45f18c6107d60e0417080a7144631240e58aa50fa6287c50d8f1d12e2293411b8a8508ea11bc15a8b5902fa1cb433588cf183e215442b898122cd288e61e80a716ee25045f1893d18c20b841f58a23143629345428b590cd6265a511cb7712822f8c1c083eb1eaa06fc0dd8303065a01748598c3d014e24f46308a49181a43d48dc806516b23c945278a4d14962a545378a350cd630f48899047183e1a34382870301f2288c62d886b0f161e3c3dc87fd0fca12e45fc8f1b18a5288e51183d9087644b2792cb7705c211d423781490e561cb421d867f0cd62fe460f87df0e06459c896898112be2a5c26284f322b929265bb8c3d20ae1b8487840a796ee25045f1893d18c20b841c083eb014e31240e58aa50fa6287c50d8971149a08dc54790af08de07bc7928bb0895b25f44c140a796ee25045f1893d18c20b841f584ad181a029c50f8a1914363c746e68a4d150a2d6433f8bf90bd21f7c466888f0cd6307c306864509e213ec8418c52814f2ddc4a08be307020fac7aa81bb095a303449e8c61014e316c43589090f15029e5bb838121ea0fac181832d1eaa46e45ac8937037e06ec03290b305c2029c5248abb1d9e2c7633f8bf894932c745028abf0eb62a5462990d30c55029e5bb838107d63d540df8303065a01948dc8b5921ea42cc3618a231c9e452c5258761151e11d452c81770cfe19ac54f8bf9014e307a49bc60d0cd6307a36ac17f00e112b65bb894117c624f463082e107d612b450d8a4d150a4262256c62116ee25045f1893d18c20b841c083eb06060cb402e893720ae1abc3708c2f095a05f436a84750b0b25d456344ad870242cc17083eb20fe12b455d8a4b0e621ccc23785e10bce05dc21d898c895b3d540dd830314721a6c502869d095a03d48a5878b0bce16143dc8a490e6141fe1c083eb1eaa06fc181832d05c2187430d914b12ca179c4d1873100e22b1c4ba8a84926f25045f183eb06062ddc1c0832d00ba24f4630893720af0b8431d84e30cee2fe45ac8a850fbe293c537918c840f2ddc61e8c650712081c606907f1632422c82b8c48a2ab1cc40a48736a117081c61e8b7718ca41fc58b8b19143634a4606908b0191450e2f3858f118944060dd9100a117319c5bb917322860e24181892f1222316c8458065144643f4502862b0ec61d843ad84b912c6314c3c489830fce44fa87ec60f2301422e19781bb2202465a511c62514461d8c5025089897237be307862a963b288c39885e71c9e433c4ae8a698ec22812511c6c30c4a260c50289a78ec2258a225c6b12301081e5bb8c650712319c0648207128a240c58c8b211646286c4db8975089629a45f183eb16ee31941c48e51187a031c0bf9019150a0f1c21b843904622ec483b80d4932f) (ReplayFast.packedGroup 6 0x4d760be86c70e654d6e0b280bea6b322445c653578a96385a9aac2df131946d624f91b4a6a725ec00b535194ba133a9a7cd5114b2248c7f784a30d921b147e4534d8b4a13a28bcd179163d4d2e94788fea693165c2ba534785320bf29a2c39102fe4ad24b7c96f149d4d0e097810ca68309d4151533f852209b299ec423090204cc19f533b8266125a99cc91508c54cde09b81989f0f0dcc1808f8712013ce61d58f38a66b0cfc1a183b303d5328626584c319414cce68584ff0abe2752996c75326524c9c884932ca66318043f6854ea65f192c2dd8648a64f33ac53d9326a65b41bc6458237050a2602884c1f922121e72995c09b0c9205240684e4d8c923934068532983924c9e0e08ca2a64b0e7c2278f98a6470714182832ea6430274068531f920a376e6ed862ea62701ac9894d9b9b3633ca98eca892637004487392c90a694c660b080bea62f234c3a853158fde364a989c7d9099234c48d143fd87fa0734199531189f6371e30a86fd0c8911366e3844ca61f026c987415781e610f40ab530f8e1243e2986c2db039208da985c7c109f64c262649184a5e70044979530781760da2982c2bf09314c0e35d8f16a603115c05f51a38396468c47b8ceca5ff12f43ab877aa5fb17642a74dd78122375a97dc1ef04b14be62fc88e8a5ef05fc06852f592f2004a979c4f50a694bc636292b111f2391a977c6150dfa1922976c6c51d514bae4a0890ea3eb1fcc8fa52e984263e649718252a5cf1d74972c75f12c54b8e16082fca5c30e840598d94a5bf0b2c10f52dd859a087a96dcd5114994b661d0819509214b5e4f28202a5a70ad496952d58356068419552d3855211ba968c7e30f194b3e761864aa59b0c343098a58a597279c50852c98b5e17ba963c7370b6217b2962c4bb194539360b68e4ca5871aec49352c18c1e1aec31652bf85c24af62f488cca577399c10252b9850211ba95bc9dd03a145266a88e32838f071c8a450f387fe43ca95ac9031aeb35d42384e5386da10e472952b388024772958c40100d61b141968a1d165e38ca8a8c70322a139ae306806b245e0cb450c8a211b9a26dc7354a9980d62a64724512980d644a2957c0d31ce60d4a8d1c1cb0fb2468a956d1b712494aae10e87b6a553217486f858d12454a9e02280f69e9b101c7a652a581320d42951c90325433ad43254773941223ec52c8d331a822c64317832f0ee6241251ec40d12d228f26f8c9451be14a7e5178b2312094a76366892288ef0d0423b8342a5370dcc8cd52998942156a94bca2f06a54a463079290a52b0294324529399320d4a205c969147a102a788c7d31e214a460359202a51f281458b4d6783f60df46b38ab8a51b108c1a14d4b91221d6c6a550f7887a43da945c38b23b94a26307862ca50f11cc08f846ea50b14bc31852838b0e16247545281a4fa11c4090927f823a3a8293ec12702463a8293dc6fd1d9d49e61fb9008a4ef083c22a8366a4eb1b8431d52739aa21dac49152718c520cba937c8a5225d1dae6948a590ed618aa936c32f0eea18c2935c17b0e6d3a6e3eb81cb1d362402934c2f704b9294e6868a529e031d4c0fd9045144e28ac566897114e22b743bb823b0a721e7441f82d30bb23c02933c7570eb22572894c1cb22520cba932c25904ba0afc17e51a3899233b419788f52345498e27d80110f7201ac3068a1f143228845388dcd1a6626dc29b8e3d0c5a381c2ec86fb0d5e05b4930c9090ea12a3e1708a8ea4bf28245058e60a4bb13ec771525b8c1a38f47778ecea4b305fc724925795261cca92ac4c903963d4a575caeb1d9d494e26584c3194549465028b28995f18347588caf1c8d16162c28470a49f0e4c481524d90be100c4964f0d839a3c32437c86f10da00ba925c1fb0eba0d4c0518962a4930ed4923c085067d222e01580291115491632592439e561e7a920c1fb013a13ec3e680111cc22a8c5538971137228bc11d80d508d20d5291fc4ff0a02323291ec429085600ba91dca2f11f548e630792378d62391a91ac6e3185d48ce03a800ea463218c474522f8c1a01ac916ca990c5d48ae3819036a4530b9423a5227813a2d62912c34f02a23ee2911c3f115014886462921f9a3e2402157c2af0352099a90ec1e50f15486e17087dd119948667cb918d959a2bf2788c755231a3c4290bcacf143a1de490ac8f70655484e2c084cca42346343bb520f83ca4836437886d067a0d04905c139005d32860e28ca0a413101c42f8924a40f1d641828a58a40b0e741b051fb930247ea901c3f70d7648061968d2d0c5947fe1d68db6a3fb058405e51fb8b76055464551f986a20ad41a951f78c2e13cc32551f584260e9c12c51f380be0c1c19651f188020e0c50e8acf06660cac033805f11ee0c143bc877b10ba217c25e8ca2a2a7252c8a94ce3a076338a654c75b195147be3c187850b5147b63eb8900a3d722943d751e9965e3bc28f3c7cb120147962728f02a3c70bd424b51e18c1e1a728efc2f511dd47760358e4123b7331419651d9834609ec13451d78f9e2daa8eac1a703a1474e3ed88fea3a3183432491cf9d6a240a8e6c06b01a5472e4dc8aa6a393214c46251c7965228e434d51c5942e2cd28e1cd331411470616c846e9c630e0c71851bf8fa63c428dec76312c53c460e58f10a34734b431751979392061238bc7170e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebaa5ac7d5099214c2a59c7e70f5d52c61678169007d518e4039462a95f05a4a4554ad929e4e5aa55c1fb03fe073a157c2af13ee393a8cacb2312ea2c5c64c8b19146a35441f8830913e24f2c82b904507b20f5c2c8811b1086393c96981a923294a9e350869b029e4a9aa54c80711e5529e3aa8c84a94b0bd424d54a386123212a50c309251d527e0b48750a93b23ac47482f50bfe3e0c69b893aa93702dc0075499907e17644745497a5b627c22a9c5c30aa552563068f44a927029c5bd5491859e0d82a47c16702d20d8aa46c28f05f13c961078e1a94b73c9439949f9841a0962094c21b0f5d018e3628f4b16622ba466a8cd1165228e478e8b2f159e2ccc42487551c5e39dc3bc88c5118e130c0d1827b0bc20a9c81f8c8b13f2296c895895f19be156c07a806323120fec3968128a9171c4401f548984360e8c1b054878992372627d87bf1b9152163068e2ca9072dec1848b78a9031bf4398547f8c1a51f69288922a8f72efc0e58b5e96072c0c5ae5479978a214c5df547780b20432a3ac37708720aea7a3c7531e8d4d665c7935917153f6e7ed8bff0d763082a39c70520dd51c62e185950c0d51be89b8ee2a8db05fc92b8e46a8d7083c1b052f780d60e0c97b4e4d8602183404e806b06e232d45138a2d1a5226dc505862d0d5e3932a34cd5f1549519e0b28cd6a8cb006412e54638032096aa0cc2cd007d4e967ed8922a0bb23d482e53a38f7e4e8a6a5c7c71a95480e3df93a4a2530e1c89451258c1e480a811c38f20453c363f29124965b205c59648b5909a3c32459c8b3007a22d288fc60f223d4d9647b9364a7471d4c9d153ab8fa24eaa9c8c7d12831468e3ec91a2a2531f648944d678f96359a920c3752481480e18192029b871f246e1529186064a42959c39125653a6e1c48e9aa24b45dc8924b1b87222c6a958c755272147961c192b0a0b721dc8f24a7b8f8229ea253c4a720b540c63f09030a1db1f04876525d8f8a4972721c7551c854db6456936ca4ef0e7c93b52138942484a89ec27f2279448e1629122a7eb172c9fa533f836a4cfa8fec05923f936ee6dd803ea633016498c54618d8a517e6aa8906a8bb07a43c7545b93722a6aa2cc6c51a5d515e271863aa8ab0c241a9545386122c2aa28c3e900ba0cfaa27c00903be3dd2a26c9b313de03546eb82389dbf0db476f544b8d6a27c2732c1771cc95126427898ca88f00441c6823ca88b06cc3d94ee98bd21f144488ee924b9510e059839b06c951060048088a87f3dd49df8009271d3c6e5978f1b166550f63fb8d08a55b0fdc956543b80d60dc41965439810a0ec41a0543787ee2492a1ac1e528670eac19e5431850e0a0c11b542f8c823ac294bd29715c14e963a993a4a85b0dbc0e590df1a4e3d52a15c1b503d550a626481bb0c6201741a25427810a0d0a7f0cd29159a3f82a12c20b06c10236004808ca84710e474a542188e211d415582e4941f11c423a89810556283c172541f801206cc7ba4fe19fc218aa276c00d09d950761808352a8370c045978a2906a5506626494178d8a38baa0ac75903421de2a09d38111454f063e78755278150460e68283065535fe1a98d7f0471402e180900aa81f1f64008838d02fe0b842f48735157e2b044f78a6f1e3a08f487387751d1d5036142828b08e9502e4d880d6a8131d4c3ce52f187064bc2a03c6c51c65501642487551ce21de4a01c3e9280306ec19e53ff8d6a3d2a9fec1b303d54fee1c791eca7f3215c72753f784ba096c0d981eca7eb12d428f53f3824211c29f8c96105c93e9627d8fa4a7df002408653ed82a219229f5c15113193c867908a9ea7d3183478b53e7880a4f963678926a7c71b34262862aa7c30de41aa535585b24d529efc7e5121d4f760488d60a7b7100c42d9008a7b301ac19953d7873e3e6289ac5bf22694f560ef83429b971f7c008838d1b9538d642987cf1c694f4e25c8788a7a3248c6f0c4b91bc14f3e6cc92c0a79b06ec11c53cb87e224929e4c40308dd4f1e2d885bf118932063f48c80a78b0e1c91753c38fba3aba9e0c8411d394efe1a080551ee947761c591dd1b5f01ac6d753bd850a11ba125c36904960d8a72bc8ff198e1dea6e1ce571b854eee0b98470a77321243bc53b7934201ba89fd13f0bd94ed635d8efe9c5f214c71753b390863d0a9d8cdcd1b8d4ebe3628efe9c871f4472153ad9ef21b1457e8d511dfd4eae2f484c9118a46343bb53a98df64e9e6e68e3ca74b1b149d1c4c91c5d4e865988922a73f1f14797539d94b2289c65a4d57889e0e5c014939b025a04cc1f3849112320af46ab833ca7370e5c19f539987e22e5a9cbc2f711d54e564029393874e243a9c8c8411051190647c8640a71f0d9496f8362a71b04ec70b938b8016022a9c1c341067a04e49c15389867a4e1e20c841b005d4e161a0833d0f161e3409c85a527070a84017538192d62be29bfc923124e21641fd8e4ea1a333c46e690d0820f1054083813ea6fb1a0c9bdc01b0a9d4de61678463007622da721c8411c854dde2d3813d005d432630d90c882571ab448d8159025604329bac8ab0e2a175a9b9c60f19094dc649d863b26df1e1c1a1536d8fde4dae10887ae9d0f21747435369928a0bdc47953678f5e1eb42868219001d4d96966830b12c54d8e0138aed10c14d8663f8cc71cd94d7e180836d069d) (ReplayFast.packedGroup 6 0x2e2c8c88b4eac4f2f145ee8b8f186e43ec5a95625980e183460c561f980a1d6c6014d6791221d6c6b355f3ac3e246c01e803b08c6589caf987f72c5e1bec38c871112261ff43fb8c672c473184b06d60d183d57ce48d961f007600f423184610f0a12e43dc96232c621c6438889172c4a20042709637122657cc0539632ac6f3394b1ac397067958ce5dc860d176d589600684e72a225892b18d6272c5f00ec0068009122e1ab4459810d0056139c29f85490bad58b600680090d5a58ae086802b2c53152c27356278f0a00f400689170fce08642739625837200b413856239236587c00687f909ce00ec004802b021a1ab438c87110d0158860538f70ac3f0034b0ec54b09d55806b008c00ac372fe45bb8c5b18ce312460f8c5317622d6427d8b2d03f602741bd94e31595586675f877b165a120e5c681cb16dd11fe241847f11dd585e1d69246ac0f3194b038c66ac2b23fc622560fac1e319ab09c3b32a31583eb078c60ac230ecc19e560f987a2fe462d8c53166e46347bc560d987a2fe46068c530d8a496ab05cc4d09f62fca75fcebf18821d6c61f55f7abee5826b058c1eabe357c462e55f398ce57ccb0495f111fe2c64694960b987a4bb460655f198ae3024af88c38ac13301c62e8c370d8a3c5aaffd5ff18cd581e47f960596322b3459b55ff8f7257fc59b560398b24f0462356018d8a30c2affccb7163e57f647f8c64abf70cf41a183b1011557e63aa8e56abef2a5c65b8b36abeb306c6098c191cda305aaf9cc1117f6306460b95f18d8a4ecaaf7cb9b17562ea45d38f79174557b65c38b9317222e3c5c68b8116fe57ae3628f06abd332444918bcf2bcf1b145ea55e58a8e578e2ce84e6abc3160c8af55df8e3600faaeec8412bb71d5490855d989f618342988d0d141110d6015802d0869575e3de94091a462402aeac7f91b41574e1b58900aba3110c2228c8aab9f0794ae6c3ab0689572e1c58d84ab9305d4399815301a9571e0fc95c5913a1e72ae1c917185d51be3ad946eab83214c74e55bf88aa1262adec2f70fde096aa17ca9f144e50baaddc63b00ba34f419655b99d5218ac3078c0eab6f134c2a78595096d54be0178ce52a5d27e60eb89f8ab6b1feca7255b386222812ad8c20d2b0156be3d687b70fd20872ad6c0b70cad56ae3f481d919b156a625c8d2aab4f1f6c1c782e1243d569678e8a71118a378429855a383c20d1290fd21f1d1d56863f487aea0eb03b483a559f871e42daacec2cb0439566e218854eab3302bc1e3559796ea2d5c62f8b15187556561fb9437238a0f62ac9c9bb01ed56461d08366ab1f0fdc7ee558d81b618eaac5c2eb04a556260588366ab0f14640075585880211c2ac1c17f187956063f487b2aaff02cc5ac557d88ae1154887557b90a6248aabcc39f2a5955de109839f0fde519c9eb557581ea014aab9c2c111dd55c6075805aaadf086474b87b70baa52c47ca8167007e334c81381df102952c62ea94b0a5734ae416d823ca26305e4898556d85e209c2ab5c8b1115e00faab4c8ad007d559e47888e905360be2ab2c9dd1305558e44288ecaac30fa468e555f87323e627d0c2e11f41557609a8196aab70e64a9655598436443c32b5557808602aaaaac5610bae167425b55538fba2db2aa8c979002d54761f882bb2a3a2932aa7c13b01154b2629a92c90a71553612d8259052e0bf2aa5c39928d555267ba808b005207aa6bec3930022241c6be80d29a2f345c11b55478726004467d55458f5e086c6dd5543852e0beaaa0c5c50a3954fe17c8f8caa7b077c1a0553b9aa627c2a9cc1e727061e3a3a7c01f01d21d3c340553798a62ddc5ca8d2b189154d615f82faaa670e846ca55318fde4da2950c60d254223faa97c081067d54b61098364aa571aec3504cc39452281c3ae8cc2aa5311bc6c3832aaa4f0e649c15525aa4a2d041bc8b3caa4b0e441bf8b98aa472d441c88bdaa14b1ac426490a5290154863f892eaaa3f07643c6551d9aa23472a8dc2e1126d54660eb833c9abf2a943a98d5ea11f1ebc84787b2aa2f0f3c415519588724652a77c75b29dd545601e90272a271edc3d787e70a3953c63ad94f0aa230864105881288271054209802eaa1f1f9c6dd550d8aaa26321e0c33d07820d0aa85c44f06c1542627d8f5aa77b0a2c9de52b9850e4ae2a83c36b06824122a82c8a7115200faa81d50316d61f2c61f55038f7a1f5c5b6550198721ac461554ff8516102a947c60d251e240aa7ec6110c2632f2a7dc7bd039a33ac145832aa9f31fb445585110f6153de3a987bd0eed53d637186df005d53ce1c28c82a9e30c0c1c294efa51e320a9dcc755277153b614e81eca9d70e0c8f954e98ba2175474c53a390924e8aa73cf85111153960f2921d0f1a16949c154e399e23264a6388f706a546561bc91951201538614e94df827a10caa6ec081075a0cfaa6dc6c51e9553663f8854f0cfe006a98bc8d1262d519e1b287b328ce1ebaa6bc6fb1d9d53567cf88c4a92f525c15d54d3974e2eb463c8baaa9a313e42ee8536a99f0b3410e54cd8c7619b427454cb8dd21bb401754c9801233dc1ce80551551531e0fd87cd0f3d531627d925d1e561932a61c5cb096a15d2a60c7f30f5d34163fa8d04a97f02e41b454bd83b2409aa5dc00b017d51de0b09476a6eb146c2fc9374a97304cc0cb54b78fc6)) (q (ReplayFast.packedGroup 6 0x139c28f96650fc61fa41a183c70cca57b40538bb717922ecc5e38bbd08025182a00c461007a2a7435695f305820b2c1678785001e04ac08684b109ae136c09787b706865004b1f87f72c8e1814930563f981a2f2c62d8be3183e314c5ca8c6506060e143ad928ea803117432b835b016600741298b092567198cb1e4b0996122f246058be118c62d5c5c9830307d64a2a584cc0d17962f8c5ca8b5918ca0c0c95944319236244c21894012cba58fcb45846316125a6c33787b9097259cab4dd4012d16118c01e87230cba5004b458463007a1c8c16593790a96193c3db880aad17500422a968b291612e43dc854b2c0e5a6633b96952d2f1fccb07547ba8f62deab4acc3d17f22d646308b77159217a46c1cd8321cd5a2ea0096950cde19642a58671102a081c356968b2af2202ab4ac4b90f725a542a5960ead2b1154a0095ff0fe2081c356968f007e1ea43d385d70b3a182ab49cbb106e62e52b1fc4312c7e19bcaff56898bf200fab43c397155158fea00963f08c600f416782c12d0d5a0e02a800eac7f59742189401249212e43dc96830c6e448439185d50b8e11fcb038805129623bc23c963ead075004aff8803100a1fac10392df2d1e1ab2b20c07f001d585629f9690abe302e4007473d8e7a1cfc477540180765902584c431249210dc01e8039059e0b2c1608a9d0d5a152cb44940108aa2c24337865910165a443db4b09953a1ab4af9854b09721ee4584865d0cee24244868faf093604bc086800b0a3a1edcb074b098a9603ac25c87b9101620544a887b7096213a428e865f1f5e319c5849615086a126c1b596832d2657c45c85693961249e45c78b8926c22e32b0ac3ab067e0d041f481bb161259c45978acf1aee1dfcb0a54018a961174b479400ad2312c428e568f8cba19dc486968d86ca5a2e02c80bea80312e43dc880b0f6e12c4007805906ca0daca00568988620b04167803d09721ee4b43866f2c0d5a1e25c87b92cfe23bc4849606ad0b59fc477890912a95a0e5e18bbf178e4d845e2568187620cfab3fc5490b3a180a218c91b08614aae3f992aaacfb07ec654567998b631845648c1f18a62fe4b25cacb19e24972a00d64b159110c6489843102c6152c27544318a96500421886ad02d2118423192492bfe599c277803f005a1c442ea96792cf731246068c5b17f2319c6308c3d0eaa4e42b3cc3a31296201447781eb08f20cf4b1e55ff897257fab3bc94511dd59ce6328ded2cd7312462d8c611cda3192af9c0572be559663068d4aabe33d7caca556d9812318c60d860d2be1500616082cb059e00e4ab689130f6e5004b35965d08aa12e43dc96730df6596c40483b92cd2253438787410cfa126cb2c83e92ce259d65978acf159159ce21884b90f721ab427588092cb543c66238c5921e2317ab38cb09124959be01c803d0ca21c8ab36cc87279559aea0089132ada0b2c16787b70582599c40188ef129259a66248c0d17f2319c6299021240630f2a00d56d05960b3c3db94010a96202aa00c2cf0582599c63294012cba1154b2a89131ee230346338b9517624a6c61e565d8f7212e4b27c9132c9e2b2659b8c6689d713ac277800b15915006a00965d08b9599e2a4859d09dd5976b02956d05960b3c3db84b90f72599c1d5965caccf12e43dc88110a9211fcb2ed65d0679594e0dd8e56ac0b0b041678ce508fa16744775401aada0b2c16787b7122612e43dc84552cce5994b0283992802594ab33c4b909de201cb02c7b912265812b32c02b005a10caab6c53f096213aa924c91b2ada590401f82c71b1e49243c281b8acb32fdc62c8c51183a317c5ab8baf298b0274a62564997ee31646288c1d1b86317ab20c16902c659643565249922e152cb32956d153a592425c96412cce1ee40dd89131ee2312462d8c672772212465b8b311ce24f2ca1b83e917c62e54924845503ae1974b0d566783761ee4b295665859e599429f8216accb55b454e82cf0072003400484e90056043435682172cc7193c28e56619612311c62c884118bd597ea928900ac0b31946338c492c0a4feab2ec1bb1892316cafc8c64acb72ddc6338c5318b631845d88b3703f62b2c6788ca8a7f72ddc9fd8be2acb3245c54e565796ee31945ca838916ee314c6328c9d17615926ab6854b2c91594e75f9652acab253c477565398ca594672b8c48ac9f244c65b8b311ee22c9c633564da7962f8ab25ccb7163e24046325649801a13ac27387850b2e5906b20964382d2058c3565641807e363c16381b8aadb152cab655f3825a0432ab6c03b123600f423184612be659043c284e52c6e53a4b218711122e55b4b23c7ff2c7955b6ab687fb2c41590e48b803b007a118ca7484610012590cab696458ffe19bcb1e556d90265444ab6839f06ca037c00e5643807a00ec23087fb2c4217e44a78751025612142e788eeaadb204ca88839f037255b412954e9807a00ec0048917043206e4a7482710052043435685cb0b9e3a62b20c03b123600f423184612be6003400484b90f7213a401585970b3a0434356891712261c442ea94e92bfe583c23f8805129623bc23c86372c7f0cfcb1e4e8b983e314c7458bf8ac7b029c5e54db5860636d2a16c3f728592b5e56b8f78ac772e2c5c18b8d24ba2dfaaf9c00d2be6158cb1456399bb623fab18c75b0f3958be6198bc117b2) (ReplayFast.packedGroup 6 0x30e662b8c6318722fd46278c5d2b1e3e7c7bc56bf9772027459f563bac762e3ab5ecce52b9d5aee9ab80e0ad732edcb198f16ad6f339419e56b58372003ab59d67312455ac609e8342ad5f377475456ad8612352ab55c39b06815a9e0b2969f82c65a3ab4ec3f707e22df2b47c05b001d5a365df89f117ad5a26672833eaae70b3cab9565981c218ccb2c55ed909257b2924c03d08c538be7178de72cc24922717cc4518c638bc62e567785ea59dab3fcc0127d23112b3acad3196e34cc58f966f91fe30247548c1aacb303842d1854b09dd595e184928eac0b302c60e93e918c557b6b3a8922a4932b346a8892321e1038648b80e090434e1c1a1448186f22402218cba506fe2d32070c91b1226208421887852492038426e84e50902003c76e9644a98b19743378722890310c407084e509ba20843c292490f721204a62800f1dba294e52995eaab1f2f1c62b8c6318ba563c5c855eb98ca55c6b498900a98b1e142728ce309c6137421b87b9298a55c46e1cc6518b62fe46308c531b86307aab8cc670c6e003cb3780b92ae153163c284e519c647f63f4912198ca3ce65e58c6716ee2e54b39838924f1120621880e109ca13744108785249210dc3fd87e30902003cacb8edd99ca3b72240c4310ff6038427288212bda1e1422a848119c62f2c01f8711014d338e1cb8ce30679120621887e30901343e6328bf916ee2e546298c1f16b213ecae580111a1d038641084310f0a49243dc912101c21fdc3f287ff0ffa3ce4a62963d0e1e47f2a62c6fb075e0cf467284db001e11dc03b94af0e1e3cb679694c4ab2b249c3628c051fba301aa57cc5b18ce30345fc8c6118a64eb461e4f39abda118c01e8a9d086e1ab407595f308ee3ce28fecbcb18b630346308b77172a314c60f8bb10606596279ccbcb18ce2e54b3983032b2936b632b866b23f9294e58c8d5108ff2f2c5298c6681c3448421884370f720384b4e87fb0fc6565a070d2490862208489080e12bda118c01e82cb059e36b423f854b05820b2c3c2881307563ce419e801d19ca136c007807708ed11feaf6912108c600f4167882108621e1425c87b90ff21fecb02833d06d60eb423f967f0e1e5a3a6d6c7e70f6e12c4b31453f98ce316c6068c6517f23184af58c3c81c357b4231803d153a0b041658785086e1ee435680eb2be611dcb5396572d5a1e1429f88011b5a195c8fe80e101be094a29fc8130a7e52bab2bc7fb2b2f2f2c5d883092cad52be32b91fd0cca5882890c82108aa57b42188785249244843f287ff0ffa087cb5495972d1252bcb235689874633dca1f80db0681565e3f287ff043e1fdc45983a30ffa1e1435695f30682565cb23867d2d19565e356803f0cc64e3ca3b86530056182c2eb5121904257b4218878509721ee4b4491212b2e5a743dc84b908621e1441096892bda4484acb87fb2bda1154a459620ab2f12a41cb833d0e2217542e3834107d211e423e805d11de55b4acb8c0b183a1834b1c5597ab2e23fab44c82108aa57b42188785086e1ee4b50969f2d4e5a24b5586ad01d65ab6b56880118ca59bcb2456ad8a96204ab55c54b2d515a263fc87fb2c42253cb448cfead4f1ee43f1969cad3f10c43c295ed10425a8422a84372d3e12042a587b92d4e03ac35696a98b2e12cc27356a798ce59beb3788ff178e315c62e8b910606210caca56a581661a2a240c4310f0a57b441092492d4211543fd803f2c4217e44a78751090a064c2409655271e173cb51d4770d595a86b1b83970b2e0d04af986acad3f57b43c287b90fc6443c32b835f06b602ccb42969d98ce57f4b37cb191aa22f2c529cc5b18c2563c5ca48219226294caf68461007a492416082c705960b3c22e84310f0a208426e84e309ca003c72a96630d52016c1ad8651015e1edc391801d0e7a094c33788129cab01fc03e842f054600ba410ca530df657b423084310f7220843fb87e50ffe1ff472a963f981a3cb662d8bf918c2307c62984fb0c1a1d6c4488f2cab2f2c646a8967312493956165845d0e1e59bc67b963c904357b423082cb059e00f44108e552c2a1edcb1f4e559042294c218854b0e1e57b423082c1059611743c28e552b2e02cc1b25597803a094cb1e4e558e1e117434583a52c79208652986fb2bda1184165845d08621ee4acb969d07360d940488c651caa37344108c0cad3b57b423082cf059600f4b0a87b708ba1e1425c87b92d0a0dac1cc854b2d1d5a6e03d805aad1f31944808b1f14e22fe45bb8b59183e314c27d9184ab2f117438794432b2d5a169df8364ab2f152c3455401981a2f2c5f18c3d07e25182529d5ed08c200f454e924905820b1c16582cf08ba10c43c284370f721a3435689132802188426e84e309ca5a3c0078059020a0d94017836b04ee0a8c1f4842f1a6a0e6c52986890e4e319463383e9120e402458c8b231aa225d475d859122be04842388be294a712e43dc86590cae5a142788a53120e2c7c538968b2b2e2fda529cbdf17ea30e45b98c5d16aa0044a8d8a530a695a2e804967398b6210c63054c5980a2fec5ce8be518062d14a628c06ac532f445e68bd924ba2f72af6c03b153a590aa00c45d08624924230803d059e0b2c54e86ad2be65004005805906ca57b4b0a87b7121a1e14b1f83432cca58a2b2ec30307d60f62af6c36b0f0a1ee432b853f121a))) (q (q (ReplayFast.packedGroup 6 0x1741a146ab8f725c72354c7e71002085e6308c6518b6314c5bb8d671761039e3a789172dce037c073854b042e204c12580b9001e54441b090f106d6182e5e58c6518ce59cc93c8b94842f1e1406f860b0172003ca74803f204e194c10b460badba4442073c9172dce152c07382ff8fd2370a073c54b0e9e245cb73878501be039c27282ff19c6448217fd6e701be1e1448b874f0a96039c27288132ade182c17f86a929d2003c05786888d532a74391803f0d5a086ca8a805980b2003a17fcf952dba0bfc01f8275001e0da472a87a90f4e016c35586a90bad55beb7380df0f0a245c3a7854b10265854ab7871129d2003cb4180590d5a5bac2e587b706ba0d04890556f81ce204c01f821b0c6e19c405f80092b320d841a1836b2add5856b7380df0f0a245c3a7854b01ce13944098f952dba0bfc13a800f06c639541b58671078e0d0cab7c3e925b33194b458c6681cf204c07392d922420e5c6a496a106821c8c2e8956f2d054b66273802b2d52204c96c94770d5a1c4401f821b06c20e5c89052d9805a5b746a482fb086a4b6434340e789ce12e43dc89532cca039cb94956c81cf139c2ce802b2d52204c07394770d5a1c44b0a803f04361edc16481b92d060d0cacc40e7adba00fc388875106c6039c3435733979631946338be316ee59cc1f8838f20111d3e48b96e70f7200ec54e97270e9e1fe43f187fb0a3e351cb99973798a62ddc5d881fb2e615cd688d8bcaae671f8c01d8a9d2e4e037c1b481ef0ff21ee4b98cc6518b6314c47f875b163e5cbe56e8e8aa60f2f245de86c5176d1d3e48b803b153a5c9cb73874f09c64c1c3f4851f2e57351c6e1572782ce5c9a983c9172dce1d3c98387852e555cb65e58c6118ca30f45bb8bf9014e23fc2f48ce52c2e2c7c5ac8a7121cd5cae6749120a60f5b9c06f89170e9e138c409803b09ca00e445b87850f720bfc983971cae5323fc58c8d512dd32f2c6338be32ce64f2a983c03b2dd214743d49306add300e474c96e904ea042c05a8e5500b51d3e01d8a9d0e9e1fa440094af0076147c38986ad02c2195c6e1572782c21ab23a7c03b153a00e43c284b90a96139c016859d04e25c9c29f88130f721c4cb9186ad0216058400781b90f52195c3438c650e9e447688e8c0c8e9f303479c9639075a01743a7572792a614fcb91c7132e461ab2b92d6372c793b7676e800eae4705643a8571dae3a3192b90cb95070a2f8ab8fc39906795c766338bcb18c22f8c8ca8bb0ae370f5cb8cc14d01f10a16466828511895c5e1ee83d9056209a28a2c96922893ffe0978ffeae2b09242485713963e2b74a63533b82724ceab88c105001d5c3e0359638ae1b30443628bfaae1728a451b5709aaca073ab82d70517395c1eb1c81251e2d085e01f8217001d476e8ed8900ae0b10e45e75703878a2aa2b80c6c518655bfe1d58340adfb2e54b7dc37307162cf277dcc49212e3beab7ccc1d18162e4c6b18b56adef07540dc56f586d61262b79c10b001d38beb308e2eade3078419e419792a61d440ac8196addf183490850f184960e641b082450416003c02a8f9e9c5f55b471788ff16322b3487887772c015bb63dc95ecadd7173c54e56e99d32003aa45c71329155b9e48b96e2adcb0fdc1ee559986d20d84acc800ea90757cc1a1407d80fa003a7afcf5f290508561b0800f042a00fab71c9132bfd5b862de95d0adbf22b41779654adbb086c1b455ed9892316caf68c6699f331945d88ac916b232dc1bf8cf8adb71d543bd56d983962e4ab6bc00903d55b56b4689271e963dba06fc91b01bd5b4e1d7833eaceb1c442eb55f58fee200c2745113981a59d4afa967f27d2315c8898c5cada33034b578c1e9df731246308efb18cd5b3e62d8bf918c231947838c66ad9b059401f56c99752210c5d540df922e037a9abc63326ad1a964f88bce81c30df464e40df81c21a9406f56c396ee2e548dc8b58a8db30f46068b9517c651b45ac56598dba00baac7cbe71822305c60a93ad18314d06605860d1839037eb2c878501c2168c35784b92b1e002c25984b109ae1374489934101be1ffcb6192b318ce303462d8c1f18c218349d956c38d5e5ac4b64845d11670e74acb834107d20174459966f924e319a459cb2f152a18c460640df92261e142d186af09721ee4b3791fd10265b0c32b88b302ca117492480bd08c6363c06f83b70582094ab61cc6512da5ae4b6196cb9de25a965c78eff171922ce459865702ca5a941ad835f01661d0c00e85d704a60b0401f566f8d5e5ac437c966f2d921172b37d5972cde199432b835b1ee959beb028ebb165e2a546bb966eab2f0d0c19e839b01154d06ac780e10016244cb2c84dd09621e142d1843709721ee43fd87e30fee5aec36e934108ba565cb64c47719ca022cb60c3ad06794d06b5d86dd005e003496f800b0d5e5b043a387430e8a5b249a04c4f98122f1c62b8c1b189e2e443068ea90eb60c0c8e156c9aae6199432b816506b6118417a849b07d25b1eb6289271792302c6318b9316ae0c0c94556c5965e35dcafe534198ca25b4b5c96c3124e0fa4b4e82f508aa4d02b60d6c10cca195c1ad9684ad833194b60808b07360cf44b68ebb2d87302c9f48c1cad830d041a1836b12022c646a88ebb18cd5aee37c963d2d6304ecb58558f81c218ccb5d5249807649227cfc3990681) (ReplayFast.packedGroup 6 0x1e1426b84dd0fc61fec48986ad02560b4432b97270cca4d0caf983431612253c24b88e70ea10b4635687b905a200e4b93821f2d290b469a195f305a1182e489891b01ce245c30595ff122e135c26e853f09b6137426b8785122e12e43dc870f2bfa1fa4b998c65181a447479c963900ba339aafec9171b85182e073891b0c16245caff460b89721ee43c284d709ba1f8c3fd860b0df61c3cb968b172bf95cb66e68bf9183e314c88e8e3cadbb2f2c63396dd07e22f8ab94c2ef007d25de5d8897716b10b461a182d0ae4b2c64566966aae035c045f8571d813a5072b86c2bf05455c066028c4b182e5bfe3068e3c98ef31dc1bc837d16c1171e2e385d511dd5b766248c5b2c2a319ab6cc8ff1a3e3a3ab5bcc5316ee2fe460f8bb117c649045ac4d4b98c22ddc5d883011a9557d6b6c8b7485ff0bfcafa56b5934e263a67fc94f19fd5a561b49736ad174d5c60340e79236039ab3fc4112c2d593e486867d1ee955b61a180e5067938be61e86c518090bfeab68e2f11fe1d5458c8d2905fd58565968c871ce157d66238c132c0259fa073c9131e5a039cb0a968b2bea1fc43f587f309721ee433b89172d29583eb9380beabeb5a2c07396151e5a037cb0788052bea58f238fc03d0e3d57d640195f5005a201425c87b92c9e0ebc31b86770cba0d049fe9205122e586ab07d68b1e5a12e42a587b9122e583ab50c21b06c15a2e073866f2c2950b66248bcb18ce31845bb8b95285a2ec2b27c4b92c5b1ee4b0ec9172c9d505e6248c6718a631846068c3d0ea6505ab0acf2d2c3956669fe966506793cb64898f2ca377307c6298b7717f22e545d88b5903f600441b7809d255d3cb68dd8f2d2c8a039a8ddcf2d09ca039c3c291bb075e5ada540cbdb1752312c5408b6ea377039c3c287f70fca3cb48dd87ff2adf319c959cbcb18a631845bb8be324462ec28ddc39d0c6e0d02796c0e70ffa1e1406f91bb1c2e5aa401589171e5a4aca354c7ff0d514ace3fe87ff0fca1ee4ab792b3045555be3fb87fd0fca1ee4486836328ee1ab437d86512c7d3cb62ce802d0ffa5aa470b87ff0fca1fdc3c287b92b320ebc1a0956f12125854796962b8cc652ba796cf2d0d05585603b80e309320bec15e82bf2d693cb633e97232be61ab437d8f2caadf0ebcab7943eab335994486833caadf0ebc1a080db1ac150b6429942caa2b321c3bb551194a644ec4f8550797b210e45d354e9a242300a9f5d70d18394d5e62f86c5186d4486b808c509ed70d0c19e83b5011539566948ea881cf4d5c0734d679de22e52687d53b11fd30e65e793e917a1294e0fd8f6a8e9f249cb4e8b7b1c662eca355c0b1007d065e49389231ede210c5e289f117b9039e48996e709721ee448b80e70ff21f8c3fd81970d565cdc32c8bcb18ca319c6298b7717f22ec461e865f06fa07ec18488ff16b2327458c8b1f0022551c22284431aa225c453894d1047614e464590b30502178c4c0472f8eb60df427d872e8d57065cb7380e70ff61f8c3fc874f122e1e143dc86ab09725aa4273802b14a6182e632860b2c79294e38786ad2be651dc32b84f118ca316c6298b7717f22ec4a83875b0e5f5c4c48246abadce039c3fc81970fc61fec48b86a98f7208ae5e58c5b18a62ddc5d8911d061207ec3ad972f1405065eb7380e70fc61fec3fc874f0f0a037c0cb822b0cb258f4b7389170e9e065c06f878501ce1fe43f187fb0456196427287b92c6e2f2c6328c5b18ce314c5bb8bf9187a2f8c32f875b07e20e3c5ac88ff201205fc0088b19163e2c84591884f10a235445388add136e25d485994d12b8e03549f582ba845708ac387963d0d520e6c34546a9a16a50fa305cc67181a30f436288ff163234a46a886311ace249a115c4e700565aa4b1686ad28ee195c1b4851f007a087a0cbd6e701ce1f8c3fd87f9122e1e1425c87b9032e1394305972518ca2f2c6338c5316ee2fe460f8c3d2e622f8c27d88ff07e20e3c58c8b1f164635445388975124e14c429a872f045611d2305c68d0f7212e43c287f90fc61fec272860b0ce2343a305c7270c4258dc5e58c6518b6319c6298b7717f2307c5f184fb07e20e3cb9888ff20122c6458f8b23109e21446a88a7112ea249c29a915f0456048423a42ff98b2305c61a92ed1809065eb7380e70ff25aa43f187fb0e9e245c3c284b9032e0b465e58c6518b6314c5bb8bf9223a2e54181838916162c647594197832e0174af986ad0df6314c6068bf9183e447431793a71521065eb55868681cf1d3c48b96e701be039c35482ff032e1964168963d0fd230e45e58c672ce62e54b49927885a31aac27287852242196425c87b918c231945bb8bf9187a197c2f48b5904e723fc68c90e6832f0bfc35487850f725aa4273819704e614fc38786ad2be65bfc52942738a7e204c273802d00565aa438786ad2be651dcb15865700121ea43d2910f04e60b4472a8c652092182a813c843118d39561a084870685065e2ce802b2d5214fc38786ad0cca065a17fc6a91caa0bfc813512199ca50ca813c6ab0d521ee481384e509725cb2813c6a90d561ee4632872709ca12e43468621179631846338b7717f22ec4b398f3906fa2ae48048ce52d9e2c7c1fc83fb2c2e29c48af8b590b12439a72ac6a905fe1e1425c87b918ca319c6068b77176259cc88e8f3906fa4024b1c8d6787d2)) (q (ReplayFast.packedGroup 6 0x5c8c6279727183e4474b4b8cfeae4f253c1cb8b770cca1c3c5ac944f0ea20e4c008938f02da5b1e04880d48c532ddc65c8b9518a61d6c1f8838f12022c646a889f1124a1abc41f88510f1e06ec0f381df0c5230348f196e70c7600bc0078339010a159c9c790850ca6583a314c3f116ee0e3c4808b191aa224944f88591162e373458f8a7118a64f9c362802713062a343148091271e0e6c5ac80112a8e4b240fa84bb0c465b1c4b14629987a321c60f866516b200446be8629259132e61c48cb912015c8e4a783970bfe239c2fc8ce50952124ab8ac4a906c554e60169538ae2717fc017570daa4e5994b8f56ed871e0e4459c56e780fe18ea114c89115b258c457e8b19204e08a455c4cb999722c62955c47f1aa24aaab71c6cf0d9a393a7d0c3f11f415b460f2920f0f1d5b3e057800ead8f0c4452c520d8f064832b62c08106895aee3ae879a9f4b5b241be8b7110862dba65cca1b1aa250dc679883f19710d3627d834d1f49478e04391e2933325ac5468998ad730fdc18183d6a4971d7c9254c9d87120e4c59d4a4583f229124d5c3930022026c4828b17164237344db864d029203524ccc5350a6e161c2f741bd98a6316c3ad8bf916ee3194b9b8bb10c7a0c241be81fb193a2404222844308722c6458f8b17161625c456e8c992c62531c1a9889b09ea013cae88037131e257c50989ab04ca26640de80a905ce43bab4cc78101bd5a5e37d8e3cad2b114401f56759c7a307ab2cc8ff163235444928c66ac0b319c5f18b951aa23242ac8cc0d298b1b1461e548997ee2fae5f286c517d5520e2fa88eea5571ee46f351e3a9ea18ea7ffcc591dc6317a796c54d0ea1343e1d6952e990f18347844c4f8db2596261cc44f2b21182e228860a916718ec04286888d53262c50682e6885f12dc00742758ace003a05ec7b9097202f435785a301be09d43f294890dc25312151c3af155109d648980df017a1abc48b8c870fc61f9c15140e7a23a281206fc913017a037c48b8ffe81bf244c13a87ff017a168c073948312363cb426b800d00161e1406f84b9189e245c45986f9085e1aa44a683a306c21d1c982821e91671b7461c442f8d5e55bc01788b30f7210bc1158d0f121a0d82687d2ab043d313e33186f91873243409d813d068a591a13ac91312363cb426b80bd122e09d4151c6af2d9d09d648b80e712363cb43c280bd01be1ee43fd84b90d5e478c61c800d0b4659d436e802f04ea0fa46728d0f165e35dc47f8c4e84eb0bd44a7849705461d2413a82c923bd478e2d1800b2c0a1abcb3a866523c60fa467296c6aceb168cb5d51e38dba1d1c3a291e3005d5816b628c670d5e1d3c75d96b1068655b40454d0f924e581261cd60518ca5ae46878c38accf4474b5b565b8e92125ab27c5f92ce958b63a98dc0a917522c5f1561b8eb61e7a073c0bd0dc21abc25c87b901ce531648b95eca9170fc45e540e789ba039aa44c7e50fe213baa41c7f7100613baa16cc5316ee316c5f18bb1179659f465f8a52890731042418f52a82f2ed45b18bef1736294c5e652ab858a5c327ffc6af190f12e4b764b09990e4ee22a4cd5511fd13aeb688c6485a35c4c47f40bd81be12e43dc80e70016003425980bd122e244c16884eb1ffe2c2448d812b0f72498433185490b3a1814b33803d0fca1ffc10f822b06d20d841d4960e9fff13ac25c87b909ba135433796989a8f0434af9934300524cd2275c4b3001a246c35684b10f721fdc40188050fd63ffc27580392e4e087c6a38369045547f6b0d8b92a1bf2524b914fff8fee12cc356800b025612e43dc84d92c3a252c4868fff092a126414c802e8a7f565461a81971fba5a2a168c91b05a2039c48b80bd01be12e43dc91fd0a7e2c26a41967b0fe2505a29fd1fd0a7e1bec006800b0e1e2c242a584b90f7213bc86f802d101e07acb1687b92912593ca164b09a3fa135c38786fb0f722c228fec53f007200f4a62453fa91658a429f92ab23fa2024b3d51fda55600348fe967b0fe2087c902963cabbf1c64aef52ab801a1ffc3f2821f23fa4814b23453fa91612c4006800b09721ee426e84d52c3a1ee4b4b9629101e14fc95556298baa22dab0dcbf718162dd46238c3b22522d5aa8ad62917b5520e26b87e5295d47f6258800d09721ee495594af0ffa596a86fc7f32c7d254e4a98b2517192c263f2963e92a72c9486f8b6e85a3244c168460b85de125a29fc3a30cee1974588836285a302f406f80e70016245c168891b0fd6201440187f72cd212e43dc86770cba2c44b0d8d612c790b46073891701be02f448d800b0fd61c3c40288030f7219bc486867d16220d8c11540bd81ce037c30582d10a96244c48b84b90f72581c05e8913122e137429f40bd8a96245cb7184b31226003448b891b0d5a002c09584b10f0a137426d80bd161200ec01c97270c0a22dc6a387512b5e254c7b9868696131e14a41891323f902f648986ad025602f4b93972a817b204c9a194831b86195c33280bd16120e7cb8a8e1a85a3039c3058913122e037c25c87b905a254543fc9606aa2b244c48b84b90f725454b0355ff87320cfaafec2f7073e1242a8ac4b3001a245c48d86ad0962002c3dc87850fc61fecb1e948300725c9c10f8d472d29520e9a1948285a30b44b734f398eaa545473842d181be039c005800d096612c430589171236) (ReplayFast.packedGroup 6 0x314c3a98c6511761ee45f18de527f60fc455f8b2f16322c7c58b8b21124e24945668add1b9a217ca028c3d2556466484854058e1e19b460f8bcb18a61a34606911d266522a6177883f204222a4b2a51999b1605fc36486cb23321cd2955c6fb0ea630344b686c526ba1cc48ccc981151217b42d995168497244c12550f1928a24ec24d81911b01092e0de8c650f72319c48d8bcb11fe2c646a8824b172a5d74a1b424b837a31243dc8c65049623fc58c8acd1aa2319cbb18fe9875650148b644eb875653d420f96f08497092c275862112362f2c63381bd1892314c3a98c650f7220445bb85231f6319d45ac8e8d07262c6456690ed122e30f46338d5121662b94632902118b6581c80489230d92260c52f9213099a20bc25183cf14b1092e275891b1796319cbb181bd18923194336881117f2092c67ccb9519f23be63388b5899f30c0c1fb8c530ea61ee41c5890516322b3450d8a591d0e53ec8f98e5919e6393c0e2895d0c2e2b2632c8c1e84970bdc4a7866d0dae319c62487b90ce20eac5ac801d1592339448b85ff204219643a8818f08f62c04482837f1762092c00590f09603314c3a98b19163e2b3456e87791f623a2a564c94f0ce22d641d582f70dae1ee4b4b972f0926064c5648cb7163e24141bf8bb108aa5bc419f803f005e57cc2b186ac9593312462987530f72245c19e90211df113ae48d8bcb18ce5d8c0de8c4918a61d4c63287b9181a13ac61e86c511fe2c646948d511de2249ca148b9489d74664606891b1796319cbb181bd1892314c3a98c650f721a34275880717f213245648b9506062c043328c1f2ea233fa580cbcb172a0c0c1fb8c0d25162d62564cc0d037a3124346976318ce246c5e5919909d6201c5fc84c918ca253c3dc83ab159232dc58f89051fd2339495585ff0ea233fc0ca818f08f633e4580812b2a96158c01f4fe9aec60bdc4a78c652e5e5c9c0c98b5906fe2ec448b8fe92ba700bc0f0963695933034624880717f213243dc891715913cb60c9972e89d7253c6068c4918a61d4c63287b910222ddc796819516b219841c98c1f223a241458c8b1f162e2c845668d2914b22b746e6896d21da0c3c99984eb1d42130c03494a1ab66393a999c75314b20c3c1888acd12da1b3c7278a772eca25745969332a333246c5e58c6718ca1ee435794a1172a466447f54a18d5e303448d8bcb18ce5d8c0de8c4918a61d4c63287b9294223fc58c8d291aa2249ca14c3e927ca201c1d59428a7cb30f460687b918ca23fc58c8d51216631246298753159a25b41fc8e4f14c6248c58f8add1a522c5c4088b770a464f94b2884c32b6607d418782b31b2e49cc2de860d0a0556ce86795b312b95286bb1894f0db23394a5087471a895286bb18c4f05ea1b64672894f12362f2c0de8c4918a61d4c63287b910221d1c744849b0cc22ec4ae9911d29415dae2788d96aed30e2c5ac542997f250a47525767887a322abb2c4c30c462964188830f12b95d8e489975eaec30c1c4b1575f9bca2cbc6338be3037a246c5e593cb2ebb245c810575b84ce20ac417889b0ab5379663287b91bc9057e0b4815eaeb30c0c5025757872e00b419f9637011601540ed938eaeab28bc1aa424b817e092aba9c87d084a24ea7f4c2f70756124cba9859b0d5a3fa409557538bfe02f42d496552ae6158c45c57518bb25762ba7c41308a2125a86ccacd1436436452c574d8012022aba5c3ab03c2094aba4c3212c715d1e1cf9745a84a2c04007574387d60e14237574189f614dab9fc5bd0b6652d2b9ece8711ea4f8ab9dc3210c5d5ce617b83ab129e339424952ab8bfe4aaab9bc6310c5601b473c573388325bc2b98d2091c9d5cbe4a78d44ae57063c3a495052ca95c9e1db819509355c8e5e089f117b15a5e4a7818f1a891a963528bb69d3f009c4c08a8d191617b474f557fa36a133203cc079001d545e2d7879aa85717f42d453f3838208f29ded3bd0ef14f960e087750c623c5c0918e78a557219c05e92aa842b0e5c287850b09522c0410a53c98b221dda96cc83f0ef14aae433856b0db216a293ecb2312ea2c646a8840527e6249a7d0c2db27913b6620493e481bf1ee425c8ed901bd3c16148942a99731b3c93e892692db132c42e87768c5305f439b454d959a3544a0242e7928624ea114ca610999085e0e593b8837b1ee448b891b122631946338c5b037a3184955821703ca25b47ee96e907d250ca10bc91718b6314c0de8c611122244c632891b2556319cb39875b0d1a2894b4c87b916ee085c4098fa117c60e5ca9c82e70cea53d481d8b590a9a00bc1c9822925b22b941f48f65067a15448f742e7981a0b9c3308c3d0d8a3c12173c8910eb644741148d5115ca2964a8b8fdc837b1fe45fc87fb16ee22ec48b8c5b1226319c632868d144a5a643dc81bd19722e543148be3072e54e417394f523c618ec814805d010a077c5ac938f012235f2173c7b92d321a345128c651226319c3fd8b7719722e5448b87f9117606f462d8bf90c522f8c1cb8c530eb6303447f8b19163e34a46a8897115ba571cb4b8c3d0d8a42cc4918927107e214442783e90f1e261c19f81bb03be284c02e938f05ce3a84818957f183d5a5e63287f917f21ee447f8b21136e2c5c6e696990d1a28944898c670ff62ddc65c8b95122e22ec0de8c5b0c522f8c1cb953918a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21241848ad915ba131c25e8a03159a354430c90b3264d4c061d786770a9a2b6474581ef19ee4c0490256dd9b82593e2a68ad899c719dc67186df0d5a583c08681631ac158660f78437240957de06f87f7090657dab0ac66b287d57de4019668a74730345fc8c49099257da241c0df0cde120a712c4c907e25852241c0df0fee120c40187b917f2312460684c92db921264248b2c8907120c24280de90932b2c6788b12890b198c60f448381be1fdc3378ebf100a200c3dc863d1c4a120cb0c8bc1187e312c6018bef18a25bbc2fc84c9109218341d18b2d2422329c569830300ba34cc5c5833f1d5211ec3579260890718f406f88050fee200c3dc8e252c32319c06f8803090a17e431e80df1006223c24186d90ac64984095964f00161482712cebf27462f0461f8c4b18062fbc62896ef0992212430683a32422329c181805d06c60d845c58e2505454e8e9d18bf9074613ec75f8c0d0c1a41dcbabd24503de0d82242c7f70f721212b0ccc1f09524e8e31e822a890b31245fc8ebf1b822b645668c0d09922cda241c0df249219bc2fc87f71d7e201440187b9181a18346248bf90992120c35787510cfa064c23d8485005e5954bab883f2c3248446538cb716622e5418f8924890713249d18f53090606ecb1b56ef9d7e2f0462596ef18a15dde14b829d092d37766ee8ea0addf30fc6018c1517de2e9c42484c906125bbabbac09d06f60d4aa37c30328dd5dce6788a4a9f2301b47c8547f8d8a51fabb8c1e70f1d5dbe2e78576aedb07947cf4c9b8872326abb2c39116755d8e14e812f005d27f62378471054e050c4fe53c98b1a4f22b45c1e12e3d2a067b78a80885f174c2e7842e852b0a5413854898eb65d628b3c75d0ebe257c91f91670c894faeb45948927d653a492e8e2eada30eacb684e7b8eb639eabafd68d1246249ca3c885307e22f72b44c3ab2d1155ee6268c3f29d255eabaed6252ca22eaabadc12308155d465e48c0b183a2ebc3068309140951ce25d94730f3d32fe5298cbf298d5bd63628c02ad2b18643828cbca4071d4c3628927165e2b3c4b68b2914662a542648ced240618ac318885f11f218441ec83d7022e068ca50565186122962562cb1719322c7c56e8b1906fa07ec1848ac4ac0f0e2455755cd909a29eaa14d42917d9562e31d8aa90682076ca7a55178f3e0d2c5024e2f9c5e3162a14cc3f18025bfc609540586120f629f2d6d5260e5804717884927962f3ca6d8bd4a69f064c3a85333876e1262955d69d1249478e01491e2a3330fa420b832d22ab0c0c5e540df9226037a815cadd1e3a2264a0482a9118d3fa642a8e4f26460cbc86787750c5d3ec644c88bd22aa322a7c8c06519412ace0a28182915323e487941bd8ea633ac650877681bf06f406f880d0f721a346328c4918c2319c429975f15662e544548b59071649e45124d5588a65a52454c1bd01be31946248c6118ce22a461e880b1aaa3c9633a8c0c9df749dc01f4eb59aa2249418e934e956731846248c6710a6314c3a98c6507563a34ae08b19037635445594e5d8d5e38d26aac6c51c6933e632f8c0c915331943dc88ff037a312458c8c6701be31846a888530d1a22a45ca9437144922a60de80df1016319c6248c5318c22b346b987530f723bec4298315115211943368c0d12da35444928923050e1b3c20597651c9d2ace49283e9067922a60de80df1892319c6308d5110a61a345f193cb14490826104958a8da7009c55986d28c9b0dcc72e44eb826604d419f40df9226037a125c9151795037e12586fb037a3124629875318ca1ee43468c671152201c5fc864d187a23fc58c8b1f162e35dc5668d291aa2286c51a8add1b9a037cbaf8cf9181a35545e58f8f09d62e541fb8303241239c452c907d137627dc75a8c1f1d163e44418861922de25740d496e49d6b2e5434687190e3600fc1528eb506d65a4c1c58455216a2d6275ac30307ee33cc19681c523b20124b8b97192d7113ae17b8c6518921d4c1d584eb1166197c31d87190e360074043902b122e408474e892503760fa41298d8f132935566328c4918a61d4c6338bf9187a23fc58c8d51162e373458f8add159a35dc37d8fe9172a355460f8e8b1c7a3e44418861903de0244904907d12ba07fc5d8839f089e0d9a6aac3c917f23124633875318ca30f447f8b19159a3a1c5728d511aee1bec34687190e3600fc15289192042316cb0392091d3a12f483e81c513ee29dcbad4cf98d8a132475289270c6206ec1f4805d065257345ca464d9152201c5fc8c6704961bec0de8c4918ca314c3dc870f183e3554606891b17965d7c32689050e221c4c01f867116b20dfc5d8873d88aa3c92326c7110e2600fc176880717f2314c3878c1f09f61bec3dc8b171b9a4344326888f0e7a33e26f2cb5907162e526aad6ff16033ad447f473d983e19c45ac801d0e7a027441f8bb107322c02454cc67049606f46248c530ea631943dc881116ee148c48d8bcb1bca22a46aa86211f61355661e8bcb18ca1ee460686c511fe4f946aa48a998921ee438787110e26253c300803f05de22a4955866d183e314c3468c0d223a466448252ab87260df45ac8bb1032a1154b7a51998ea62c6458f8b1716422b346a88a5915ba3734876896d29ee0c4499984c312560fec9934de592362f2c63381bd1022148c12586fb1892) (ReplayFast.packedGroup 6 0x2d8c8d38b7ead3330545c58b6d169e5a645f740e7825a198c096963b181a5bbc1ce83a70752039c5df963316f62d7c59f93132ec5039eb1d96ef07520e9c1ce812d181a039c61f8c1517162db45a7860d262619e45f740e7989258ecb77839d075230341b580e717295bbe096963b181a5bbc5df9633172e19f45d98bb917822cfcbab97638cf22ed2babc4c909f649047308b5f153e0ecc6948d6316f55bbe6298c4924bf1d4c09686790cfa497ab6ac60d0ea629645138ad9196a52645cd56998c1a4c4e1c393129fb30bdc12d825d036653b40f6849b053e3f6292fd11d17f2307c5ac8bb109f6497ab22c75316862d1c3069137a26e5262073d69d0ea60c0c07352fb95b647c46cb81bb25f558ee096810d1292243ab15c36d06e22d02073cb5900d60cb40738a18abb306ec6765511966a25d4a3a5493979e5c14b4c8b9ca7231c146455203861248ec529412d825a30f28fec3af077258f2096c12d18a5341e9c888f51e8904b6633812d1a0e47f46308c490cce58aa8fecbcb181a31846248c1f172a214c3a9830328fd341e8fe8d0718cd47f609686672cf1341e09696ef179504b66298c3d18ce341c09691fd181a1b143a78b2f152a2f8c5ca963d25e20ef45ac51fd873a0ecc6068bcb0d8a2f8c5d8951116ed341e6838c3c9f032f8cbc58b949a0f319c7c08d07025a2f2c6068be3172a0c0c8f290dc9f03314c6338d07025a2f2c6068be3189244745ca83030d8a38cc3a992509a0f314c68386672f2d37e602b833f06825994bb14d0798ce5e6409688bb181a341c3418523122e3afcb6a8b2f16662a545508ac3204258245e58be31892307c88e8b5928fa132c261817f061e0c444b18f810e6e2a2c2f64d07981a19fc5e58be31892307c88e8bf92c8a0fc43a987bf09f6480c21b9756825b04b4683836b07720e8c1dd9493187a3d7caec96270cce47f43628df8abb3589c63386c52c7552663068753140632dc26487bf2c5a57643bb888f2931341e0868d06af37319cbccc6c5181904b60868d0880af015c096808aaf2f245cb34579587e21efc901579391f232ec19f579198ce2f8c5ac8b952f1f0c0c8f2578d922e4f92bc5d1e516b15e265f1973516b243ec5ca569986ee0aeab23c75309924f72b22cc6717c631245d8911d13e21d4c1849250a6bf169c2cf88f29d9b0fdc7664df9814e2efc6fc935eac773d7cb1380a72c662deca3d8d2f167d589e0538bb6821b244c086560bac4e301a05cc0b9271d44a65ca8bf916ee44a45ac5493814e2f029eed1c30c554d7e3a980a729262edc5af8bb528f62ef459f84c9225223e47a95255972a2fe45bb911d24a9498e14f833c821b04346294cc3886e4f7256bcb8f170e2dfcb1d8ad7171929fe1b783871679120e53f935e821b330c06f8663021a037cb2384829987037c241810d2c8a319c08680df1986120a8aac75b101d330e3ff963d181a307c5ca915517961ffc3fe867d07ee5b0c5fc8b7724c62d62407d1371b81120e06f880f0cba037c407810d09062024336963c8c7f18fc661448398ce043424187b91796245cb308c49172a50dc5978adb18c25d5460f962d17f1203e06f880f0cc65a62407c0df101e202424187b9122e582ab4cc48301be203c4049679922e52bab15c753181a2fe49c88c3c997f59b4624480f8906203c06f8679197d582eb3c8c48a5671d4c6244ce386062e5265fc10d2c7909d65e28c1918aa2dc45f9960b17562f743ad8cbe821b037cb1597892d3219bc8f187ff0ffa120c67196e7121a2424a9c802f04ea1ab4959810d086600ec19e860923dd09d62cd878f03be09d2959c12b0d5a043401c816305f61262671cce301be5e243ff84832c565a6463394f52a720ebc959578981be5e241d988092c56120c3dc89170cba3afc6248c5b18ce31845fc8c1f2eaa5b72bc4d62b01be120c339880eaeab224462d4ce3ac56037c1ce97552d321ffc8f1953929ea00bc32e96e70cee338c219833d03be4e3c00785672c1d338e1ce953929ea19dcb73865d23c600bcbc481df0f1e166c6715789873a4e3cbc380beaeab037cb1584830ce65d52bc3c03908ae5e1610f9204aeab245c3dc8c670cba3afc1ce8c4918b631845fc8c1f11225b72911cb691746488c5ea562b81be5e1448b97550ffa120cb155785922e037cbaa87ff0ffa120c3dc822b073a52bc630911d183e2fe462d84fb24ba2b7c505867d0c96513c048938eaf07513c9c75781873a5852bbed68315515d56baa848301be5df440489172c555dfe2648bf8aefb120cbaa80df0cce203abbdc29705320d0abaacc49122e120c06f87b92eaa2024b3ccc0d17f21324b3c575589065d5406f8679101d5de6630966d90a630345fc966d17c55d5e6b080912ead5356a6a8922aeab5d54633566dacda3cd2b77d6ef18915d565e58c490906037cb77c75318c2303488e8c1f187a214c362947f12460c245978bb1159e2a541ce8d730c5a58660dd805d0681120e48b8482abef35e452953279cc202741bd9755154d497e184925ea603282c5044da389920cfc19e805d0376368a424c1b3001d120e241890901bd120e6298c672bee120c06f87f71d7e201440187b91892316c810865d183e30f45e58bf916ee58f44248677073a2d64555854d2602293456c8be31d160e34b0c82ba909313ec5bb8bb11626)) (q (ReplayFast.packedGroup 6 0x39245ac57c596b23ac45d857c391224eaabe0c38316795efe1de8facaf7b5ef486a5757927a2014bab41bda27206f2303c5a10c0d5ef65e58c0d183e1834bd58c3caf770bc40f19464af731384017516f937e45babdbc43d2cb9367e2fe8d9eaf6b01b4363862caf6701b431657b181ce31928b3c8f522cd4dfe82b937e869b1f241a640b9801202e2aa3c7e12a8d537621094dcac5b1efcb16567d8f8e59f2a95c60f2a55355e20d8d56a65b1f049964fe990ae3fa2780c7bf1e013f664a78fd8958b1f2c56250a58c1a4292b6ac3972da9120e1b6848293571f844d5502b8f7640aa6bec7e11af9487e3ed921ea9c707eca7152f38f9a4bca0fec75f03f956ae00695aaab8f1d6cae355c18f9e5702a40c6b1290152764a7949ca55b0c0c956511184364442ba5c2f12e9559de43e9676adcb0c0cb7257af8f7a2412a73c5a729cd5eb610d910e8a7f119429f5753928a5d4ab31c3971be54e362e89662a533160494c53498c724e32259c4b326914dde1509376af570c0c36292511de151961db9464af53450c26752b5887a05dc95a57a780da1b1c75057a590d61e2abd1c7052f4305dc39941fd913207f43ce579f912e322abcec89d040258c2bcbc0452e2d3b7e1f58edea85b314ca1687c716ed4bf627892fcaf2324e47fd923caf1f402c5d4578b97f62f3c5a28dfb17395e0660f8bcb16b22f8c88e8bb1061248ec6fd57798b36221aba0c1e70f155cb60f1878aa25344a462453ab90824eaa073c91301cd5456479900f0c0547f6196975914313efe2648bb484eb3efc5fd40e784ea198c07391fd2a2957deac78bcaaa2b319ca8a80e7073a2f2c1d983b506d6314cac7cbe3187a2d64b9a8bb116ee57dc15d40e784ea0434333890f2b1e039a7dbc7891f6e12dab6ac1e52e3e5a76246825cacf359e43e687c516e159e65f987c716c557bea0b81e504ba0964175822081cf319c61e8bcb18a6043407382750cd6199caf78c0d0d8a2f8c5ac8bf913e205fc5978b3512ea51d45d894e52f022ddc0dd87cd2c8b0e34008944cabdf09d4086890f0cce5454ac7c94b2cf1545613a93d38cd618fe6068be3172a319c5e58c3d2f1e2d6213ac10d04ea18fc9e99489929a35329e9cc67183e4f4c6068bcb20d219fcb3c5069987a1b146308c530c1a2d6448b906918b659ccbaa88f7061e3bfc9d98b2f16622ca454a8ae91d4220a441580690b02128413094a0a8e70794b8f4e858c323a12a0bc1df27094f4e08682751a1218fa9d6c5a30f1118fe6338c1f172a2f2c13a810d01ce18fc689894d22a60c0c91153939de236647245223a446314a31fc63f18ce307c5e58b95181a3d7c1fb867d17622d641b8809d1cd64df633c8bf88c7f319c5e58c1f18a618fc7af9223814e088c61e911d181a2e5463086c51de22cbc54a8a6f140e392489c875d0ebe2d644ae8979002619fc5fc85e90f8a5d02834cc3d2ce6316c3ad947e8c7f2f2c073863f04e92a061dd890e8c7f029c4a5901e84eb319c13a80e7021a2a04834863f073a2e0c33e8df90cf21d1435696a9122e54e47db87888c7f2f2c0738275150241a448b911d18a62ec462d96e9061218fa834c10d129219e433e8b832cce37860f283b327092a065408bca973f01ac54a8a1d1ac6427c1994a8197c65a7408680e704ea307c5ca867d060630345408b5895af19f45ac453fac560ddc59d427598ce314c5e58c3d021a039c9be853f15ae255c5c18c0d122e09d256bcbcb021a039c9be853f122e2b5c1ce8c0d187a307c086860d0d8a53945f18bf918b62ddc4f884fb0eb61f345978b292c8a2a545508adb2e5a0c449768d0b28e52b5e6068c3d0d8a2f8c56b89f1173e2cbcb6a8a2910c6294c90e8b6695af1b145f189f1165e5b5454a886327a64bb229fc10d1796029c56b895727262b5c9be8bcb181a245c29f4ad79796039c0868c0d187a307c362874f16522cbc54a860d25da12e43c4886318b652245ca4a8180d60e0c9178de1255909d6362958f032e09d459781e5152a1e3425c92ec84eb065c13a8b2f24462a0451493ad282d18fe3ad92508a7f5a747af958f15ae14fc3068b2f16622b6c5038f1d2a2a4fac3ad95ef186a41a421c863eaec7077c66c4f3f820a016a31fc36d06061d3c8d68f3f165e1c0c31f5757877a243a9becbcb0cfe4df2b77c4b92c114df608680e72c763034b77839d187a513ca728917271e02445f186c516b205fc4f88b2f1666591454a8aa1158623e431587370972307c2ec8e6326f95bbe6068b59187a1b145f189f1166a25d4a3a8bb0adab5914b4cc309176158ee5e5867f2c755916597911d18b61d6c503563b981a5e4461e54998eb6316a92fd03f0e6d44deb828b9d179e2d141bb8bff17f62f3c5ce8b4505763b366bc8dfa81cf039c633412d8c1a1d4c89b40e781ce198c09640e798922f2c0738c529d070c241fb8371245d039e09680e7129a0434689925e81cf31245e580e718a52e0e1ce890e81cf2e0c07397789bf70c241bb8e82970719e40964b0390a63182073c12d021a2524b1d836b181a039c1d18679075e0ee41dd86631ebe2c0c5df8ba518262e245a68bed013a0fdc7354b039ebe5a64581963316f62d7c59f931317692c0e3a98b0317ce2e0c7668b6696071d4c6fd860d140a2964b228acb14322a7c56c96d512da2c0c68594992ba2) (ReplayFast.packedGroup 6 0x6156275819aa7571d549d558539296344abf9d7f3121d614670e803eb09f4474c1a45d18ba217543d6584d98c231243e88bf8857f0b0c15f87aeb09730346308c5b1892390c5fc42c9858a0b243d75849983e2e545d8900b16b1611e26481cb16c561166308b771f2e3122be3cc0d2f8e307ac1cd3b93071610e3d588ecaf632e5462d8c490eaa5ec2c20c517096d42de5f190b716ed60fec138d8f19ae1ebac1ec51129b1323e28b8c8eb0771fc4b3d5839a1fe2fc2c1bcb8906022e92c1acc0d30672fe45ca8b7716b24c4c62458318f661eb416688b6b05f1fcc10887b2a4ab1d5492a57f9aff23032c16c54504b560ae1d38f98b0533184624884118b5609e3d994190f5960962e785cb0f595f063d785d30f651d3e29f97c081cf2c1c3a7870f1236039a79acc5317f2318479a8c488e9f2c1c33c874eb0471d6c41558198f8e3aba982c5670b51120e6338c5318c22f8c5d88b9516ee100417081fb090538963068eb08e9f2c1c47e981912361d3c7128b95287a4c127eac8051faa19f400e5821853e07b2c0fc00d2175606648d9818a60b4c145e5581981ce1bec48b9818b03b0cfc017981b8266126ac0ccc5317f231843e2963eb02b007412e4cabacd232ac3c44d4b98b6352c5ca543b860250eab34c78d053e1e227ecc1e706852c1e7ec8667122e244cb348b07302a4f4c48d943d2c79605e489967ab02b245c48994aeb027248c630981190a63122c07cef11795603603583309f570bbc22a8faaaf2b169c444558f86e23b4a9e9c3b91296201448742ed85da083c12d4b0792363f64489980d160e19ac6298bcb18ce2f8c586958e960f603458393d312263f6448d88050cd60ecc333801d24462f2cb9a8c53181a2f8c61e8bf918ce5e54624580998a2311c3a99808b01b4f4c7ec891b01ce1c6c38c86512cf14f4e7ec891b12264f4a6a7c3e91a9d602e47988e905860be2c04c7bf19d9601e49e93949f033e045ca4cbf804e29842674b07997e2c1c48d89132add32fe7ec8667197d60165de8bff17aa2d2c5c383eb1c61600e4ec81d0997f2c1c48d891330060074c028cbeaaf755ec6285805af0618fac01c9572f7e32fe5e58c5318c232fc63357838ffe0ecc9114b079fb2199cc0189131236039c7ec866b0ca2245cb3d8b07073a5e0ac01c91312ae3f64c008667122e59eab3cd80319ed2c1eb3c8c53181a2f8c61e8c6116ee2d645fc8b952eaa00440bf806b257e2c1c4dc838101ad600e6c78d60a2532f2c6068c3d172a0c0c8945679acf231345b687df17dd023e09d808eb0030e9c7d64f8186023e02b63d6c70cad5ffe40497c3af863032a35c45928d55f0e75f8c53189230f46308bf92f86316abfecf1d14551b9e37386e51aba5cb2bfdc2c304b513be2d284eeaff344a461e51b7a36e249abfbd1c31c8d5fd63a987bf1b455ace59796b2afe70eec34157f183ca5842bf7d02118cd5fb61868962afd73034bed8c3cafd3116c05a8d609b9f18346e757e780ee02b402d57e582fe2d62bf1c8771b515f86015802911115f7e01481e719b55f769c39389067e079c040802eafb71b1463357d98f1e02f43c552bd8f8a4af20d7c7030e0a263c4b58a7d253220b441481af134d5f5e21f82d908e5501ea038c66ad7713fcb5d4b1589f62c52beac7f723395f4e36397d182f61cca314c62913015f3e97b91cb21f1486690c8edaaf9b0b6446357cba65e14127ecc8fd12363f62bd8cc0d187a44746338bb120421b14180947ca60b039c3898711260a1bec6298c1f223a19e4bd85305875e253425483610e824c1401f57b198922fe45d892b38ea65422712cbcb172a38949598c52af031ffc90e52b3a35a039c88e8c1f0df64acc630867917f21f1448b963eacdb0eccb11c7ff29c94ace4a487f70cfa2e0cbe54e2598a62e5448992b31c4a319c6248c610cf259b2712cc0d1292588c5c187b91006245c5f18c6718922fe47128c5aac4719f4bc04fd99fb231929d1c6c51a5235449e892eca4470794a0b825d04b20afc110506982fe0ddc6fd8e7326413f6662992232f6246b47ec497792ee2a427eccc53172a2f2c4898fd918ce307c60680e70df6588c33f90689fb32f2c4a589131fb2454c68987b91006245c9d18c669fb3307c606860d01ce1bec684880317620c247ec57cb976239bc5ac550986125422bd8cc5317965ec448980e70df6303460f8be3187a319c3af875d0ea60fc43628927165e2ccc54a8aa115864bb475096ff21f21cc4021928320cd5ec65e59223181a307c0738c3d0df62f8cbd890d4a85b50b463057c980ee003abdeceb11d8637ea75dcd291aa2296475d9792af631b1430689f1165e2ccc54a8aa1140e2b0c9768ea1236a0c44187935d0e6625740bf899f00dd579e9e595e71245488e632874fa4461d3aa14cc4910d6316a911cc53235b1d6c8b6474f98a62f2cbd8874f0df646b2581cb03286d46b66068303183e19e43068fd99eb613ec5fc4fd587723f627e8cbe31c622d623a7d7b12f7a314c4898bcb183e1d3c3a98fd111ee319c18a92229fa30c547e888031fa93f4648986fb062a3f443fb8fd59faa029a7e8cc472c0250a41fb8fd1124d3f564a583b905ee404439181691fa91d3e5e58c1f1226303437d8c3d0ea6319c47a83150d8a1d3c8d68b2f152a2a8482e86449edb23c47b688eaaf8f))) (q (q (ReplayFast.packedGroup 6 0x139426e8b7703be00bc00787cd010e19dc5ac817f071a004429a8a6b14ea37344dc931101aa30bc0488f3eb213642c3c4803d05866424474590b8f12403c47999098a8e42e292dc727183e411c92d59078896303292fc60f185d47965ca830117c62d64606872702fe4794358923918ce51b46978a9b1a5224f43808d4112ea2af463090f32fae397c92f4de190123782c82c8f9061a0c2c3259295247d6406393863d185e411cc80590397c61c9c31e89151236289463390470c2a640635a8ef4b1ff2f8c393863d1236303488e8c2f208e63f63588ef4a397017451280d123964bba965c1a105520a0410292cb05c563ee650862eb1f32e54c248b591452293c80c58f78706100435d8a98b1eb37343d998f389e239825c8cbc7255a2e42c78c7190c9e60c2c77c3ab29c963b688e9295183d051e0a3814506a163ae1bf8902b1d30a047e55299a532099e133882eb1cb1f3c62458df8b5a20a2733c2050146399abbfcc0d2efe31225aac37716a9326e1848c9ab19f1fa490e58bd908639dcc5e8b24b19b1b74627988f83c6336abc5c84f10a2260abaecb6107262d02b82c2d713155b8e9e38f7f11894a7642c929cad4b06eca23514f85c207dc8a78472a66706349994f439e8644dab28cb2f124558be3f98ea2aa231fc4286985f29b14b3e184875528f909d65fd8bb7173a09d4967978aaa0f282c32554d3aa2227c2a29c87911d94fae3f187ac98df5c146375357aa0e58ba889d0572dc64dfa82ac3091f765aec74298cf12ba080422180a306ad3e9644c905498df2ffc5e78b8123222d1262cd465188306cc110497f92fe5d743068c59188231345d5964926ae30dc62a875b0612444cc74947d27ba20fcc6f8fa498833164b288c4118de4fac6258c7928a62c629f5d3eb275e2cbc6bb890318f2534c1b5837d06fe2db4ba88b4eaca330cc61a9651163231e262ccc5918a1444e62a8bab171e0dccc724c6f9176444c6375595880e24b2637c90311fe31bca6951138d8a22ec3068b191a52354475093af2b2a5a9476c8f4d124601945d487c306e60c0442c8c8525ce260a620c6c511761834b308c6b11fe444c58c8b1f162e2b346948d511b9a3a849d7988f125a63345d48c4102464a548158d7309960a1c4c658e98612240c9478b19162e1d843b18d5119323734493892321664a541fc884f31c5639e3aa87cf26956396362860d120634ec58c8d51275e5a944918bab06024414036884f10a24a3c8dec9830ec246f2a04c3732811638e4c18e4f12c6633c05191f8b1c325744b18e4f137a09841f980f907b9637e25c81e50f2125fe5ff897f18156376ad493b2ac933afc63596491bcd636e3618e4eaf230794bc8971e85230a4413758d983ca0ec419e58cd8a026332b28cc330eb65942c6bc2df108e231aa04c301251d4156100940895a341545688e769b7b22546de58d584265682c4bc0b1312d634e42398d185ba231ac67c98b12ba028c99758cd8e0646aab28cc11177a2e8c3069650b1972f0c21c8ba8b1931f6c3ee8b62b1571324b1c51d7898a2632587cb0f18ba62ac6214b0f961e475c5b958c7b0fa3174c3fcc430faa2fcac3ed87f30fa2fd2c62d4ab069d5d765db8bbd17922f0c5e2975d1aa64ebac3fc7cf30fd31be1b98c6eaea3006491154538c1a4e8c5de8c3528a62e8a62ccc5918be1d6cba88c78b1870c24939559b86f22f5aacacc33189a31449d78c4aa003400466d52958e0a4a524bfcc051806301c6398c791086224458c8b1f1aa22b9478e8add1dfe565473d88c7118a5aec36486cb050616b44bf4c7586f231d2a38d4712b3563061f68980b17f1f94c1348b18fe622c2baecbc518f22f02860c3e921815926bae8bc4a7d759249f58c7923a62fba9f5cb19163e354456e93eb1dfd62f626187d326524ee2c5dd88b17de30fe3ea8c3ea26f2edc89b8c0aaea35d4458b58b98eaa39ba8c6d18d1d1d62debac8b16b0eb1fd4c3a58b589e21ec2c59d89517de1f6c62658b1a66e125ac57d5031201412e8258902b15b0e0c95658ab8fae2dc2a8fc8012a3d62a63f3966899a3077c3c74ccf999e3342c53c17f06ee4c82c52c175207d33769098cdd2531628e2c685870e61628662c8755188d627e28684b6901b20349bd42bd857a4cfa874c1e721d148ae280922ab13b16342985719ae320f72c4dc8f907b162660f78d96b12f0e6c1b158958f861f245f95893888232f2b63c4f10a565b1a801c2f12005624617981e104b9623e6258f4b187d623600f80e883bb07743c5588b8f7a1f245f658899d1a331ca7b588785e6097414f88ecb10b0ec4a725883b04a2a743c497e119556206a928902b0ff1f6c5f6587d8fa23112c3dcc5f0f9e311a3c0c7810179580eb018c5ea137178c84d5179908245e447f4f31831a3cc2c3cc7d50fae2d8ac3bc2112b4161d610887b0b0e712d43d658718a3a1eb2c37c2132a9961b604e91f7013a48ac65e941cb0d718ccb3457fb807e5064bfd4ecd9d9a51d2c34d29711f24902c33ccb51af20aeac32c309252d4dae94b84fb11ea398258ac7c716294a5e27d81fb06f6027494b94c6916322c49b558638a3a609ac30ccd9217607a401684e6b0bf084c1d3985da8ce3e62c2dd825096a609aaa4d549155158ce5dc9633172e3ac459f5859907e1e24b30582d876660b2c2bcafd1e91) (ReplayFast.packedGroup 6 0x17c422b83668be3244448a8dea844304ac1db8df3325a51940f0802f03ae0edc00c825b0256108c03b80e3109256dc110848e8413108cc9686750cf60edc17b88071226360487893690b3e1bda095c67f0cd219d433d9923076e0064095805d32363f140b685f10e560bdca318209067d30766248c138f7a314a395cc6700320edc095805d323619fc635867b0cea30346328c3d11fe1b1458c8d51302517c63dc880701be30f42f888ff16422b0c3958c0b183a30b43588dde8e573f6c82387328be330f462e8c091856318c6228c1b10a6540437e91591f81150e3a98e9c891f134c01f85090be10826095805d041208fc0dd9923076e3f14c968f250032646c33a867f0cf60fa423d848f1a9225fc1668fd718d6319447f8b191aa255ec8ab8c488413648c1db8fc5068a122ca32412b876e649cc918019076e04ac0b680e900ee19d433f86690cf608242788c59325a0edc17b880728c6495ca32800d1091082609586690cea19ec33f83b70a8607bc10482f728c508266358c0d18ca307c61e860d11fe2c6458b8d291b9a18b439591aa825719a433a867b0cfe0edc00c812b09e20824c8d8c5905ee518c0f785438a86306c60a8d231825150e63285431802300c691c7bd1d1a348c6cb45438c1a150c3068efb20a331247468c529df72c64694862d18921ef4a74454391fe2c6458f8d2915ba18b46248d9729d10826095853d0a8613c433486750cf619fc1db801900ee038c77d8c712bde075c19d800f0a1200fc110825b05ee4144346895118ca307c24a845308ae0822110c23f2c920882af7c67f076e006412c946503de0bdc6358c6511fe314c58f8add1b2e3122095c12b28e32004c42412bb25e038c03b992d2fb604ac01e86690cea19ec33f83b7003251c4af7825b12fe51940d9833b24ae2544744592fb25a5f6c095803d0cd219d433d867f32460edc00c991b1f8a51c4af7897f1a9211ec19f592db2460edc04081911f895f6e1db97db324f2004a7257dbb24600641db818d01d200e433486750cf619fca3895ef28ca25fc19d964988ae3cc2af7c2f718b331ac6068c65183e30f447f860d163234a4bed862c92ff0edc00c8c5904b504ae33486750cf619fcc9183b7003204ac03b803f32363c94175927712fe51c640380df20a125fe12d941912fe17f447685a50a9d25fe828868d1236319460f8209922e25fa095c67f0256082406f803f1df7648c00c83b701d20bacadb833b28c9082633486750cf619fc1048801100e4142104c019076e082433486750cf619fcc91925720a23becaf75257876e0064c48992d005d04ae00c83b7041219a433a867b0cfe038cc8d8f2502564144403992ca0a330f4635925711fe2c64c938d292c924142095c67b0cd21c8c33a867f0032037cc969471001e134c095859f0a9d64b600c85fd0a9e134c007592bb24200fac94c1e105e2519292bcc091856306ca8096490dfa495ac93cb19164234a456196490e663f6c605420983ae082401f574bae9600bab24cc0f2c9218b2607c60f0c1a303aafdc1d7084657eac92c9111bd5648e06d82feb2430844175825ab23f08fc3d9591d8a2217c62f8854ead7b5af42708d2a9e7f1ac437e8f3eb2375db440095eeb2330edc6f956499fb61ac461655b7807a00e4175825b1b1e1242792cce52b4600ba6f5cc5b189231949e0964885ff0edc00c83412d1237cc33f81e503ae319462499191e4a1fd4c8b800f015a0bfc1088dea85ff00fc2f882fe9e4b19fc63283b70682079462499191be6319c0eb81bb067e0fa4b44801918a61d4c8ab82f7100e096c0f7991b001e56dc278850b0cf619d46cb911d187a303456c8f251d75646e1db880700320bdc12d85fd3236088416688ed107e3a72c8dc077015e352423d8fc4a2af319c630885322ae35ca17fc5111b76153c45588af0cf619d433484b905fd64663dc87bd0faa1f3c6298bf918c200649b689f93122343cc8b800f00ee02b401f88ab1b7502b6056818d1f89645e28695b6b22b3e641099466926f0b5421d89369e4b1b14792591387160c1c02f832eb2232b349dc81c5116a35443aa8f4b1ce24f2418e840914b2260c864915eb21b1f9c3c452fd98924474606977f194d3cfe58c8b17164234a46e68ac31d52371c39884b925f9330e023812319450aee339990f17c619dc5ac8bf9010e00ac337865d187a05fcc868bb12eda0e745bb833f1e7e0e34008923d270e30bc8238c6717961ad43998abf158e26cc4ba80d519860aeac86d9110cee2d643108e03013a643c5f183770cde30f40bf8bf90d1a3cfc1d98b77002203544d78c991bf6289279fc91323c61e043378c3d0c42380cc878be30cee2d640438341121e1e1c4ab990d1e7d64463378c3d0c42380c32e990f17c619dc5ac8087005630bc823861532023bd463386af247a4dc4485833eb21f0ebc81d4f3f9b42314c0148f3eb21b18f45fc87f7010e50f45f1817f321a1e2490e878b09ba2ddc0ef800f071a0044c878bb1013a03544d78c991b9a37ec9778a24b21f1fdc90e943d00520e7419f812f00b602d4c318cd3007a54fc841590da87a2f8c0bf863d0e4e021c41f887518ce64343c391e3185e411c30a86b532021ccc5d88abd073a354419f83e912516436043802b10422f2c9c1839d1d9a2ec279fcbf909f61e2490e878b0972)) (q (ReplayFast.packedGroup 6 0x234405840c580b6042428c805b021212c406241098fd64facc6d810a818b0a344a487eb00b6382c6778683001634246958789110a234404094b7043a00e406281089e433034af38bca9c1b303c7d34e0b89ae1434695810a99df1facbef905b057600ba146c05b0fd62e0c751810b09621e343c488772bf60a323d5cb4718223b545e8428d80b61fac7518b830216243c258878d0f12221443a883f066a0ce4bea8517096a14342788e111bb21a0c14687af115a234c01f818b19de247407f813f0d5e319c5d88c1f223a1eac5ac4cef8dba437a146c05b0fd63a8c5c1810b1bb23844258878910ea20fc27887671a120c543c981ef051a246c6338c2f1762303460f911d16b21aec3d5cf211cc10a36a9b8bb1183e44745ac9735264d0676130828c816f446c822405b8fd659b405b805b1706042c3d586730cf214f4843819c8f57550428e87ab043a5f020cec7eb001e59b402d8b830216243c1b58dd9016e5f7c68486832fc600bc03d853d0a221504bea878d066a1eac01f80fd033a05940ad8fbd027e525c48e47ab857e382a085ce0d27d504261da867f30aa623202dc0b70fd6003cb36805b007600e4084819d016a08743d787b311a2147429e87888213016c01c803b127a02dc3f5800f2cda5f7c442802f0f1213842cb851d0b561ecc10e97e90216247202dc0b70fd659b4bef8d09020a042402d8885005e1e2427096911f1a15d601e82f882131ebcbe09568820b4fac45598be80b71fac007807b005624f405b966d0f5604241ce83b5043a030c01e82c900b6040c0828575123a218c41e41098f5601ec015893d2cda1facbef8d09067e4e1c09794df00b6042433f8dbb01860b2cb5041098a3a4e3401e98250d5a0be448e88631f1902de3f5800f1bc6042405b9827007e506428982bf19de221403d86631eda242c329833f025e016aa4bc6af292d24a61f88928a92f319c5f18f71187a2d64b9a94969dfb106c1f34cef91da23ac4a490b8816f1fac6f1966d2fbe342401c80b705f233bc331819d22ee42e4ab141098fd6003c68487af0f6622b4289910f016e33dc331819d110a3bf4084419d81fa5a6a084c7eb0f12144c6f1866b2cda5f7c68490b9301624f405b865d1216193c273802b033a05ac0848df89dfb02dc335966d08ba19740b1891500b6198c61e805d07922fe46338be3144a30345bb8b59002205fc58692c11c2b516c06b4cef816e1eac10e8efd2b5902c645287eb0f125bac45688ab243a5f7c25884d709b600fc3d9801f005e08741ce84eb016233bc70a80bb1dfb05a46b040b181623bf20c3c0b1030e3bf604080e899df3bf426b8682821702d40858d6100b6590c03d8ceeb1b73d9c468921cb0272dfc9568bb4833707ec27c88970f41056609a815903355bc6b78802ea7f30274977500d922a319a6d7cc491b5e4034632510b90aa4fe26d7c5232efe30346248a95302636bc61e910b039607140e68b77310e303488e90cf0cd62d640358f330d8e636a885ca9518923034291977f302636bc61e910b143a2b3c6768e090f7e2ddc629988711f244743078c2f12362f2c3358b591da660341b583f7323339d463358878c5e18ac03586c516b25d5c633510b91ea1d543158c5b0d8a610a6d7d8130a4630346248315159e36bc5f18fd516ee19f40e58e09221660d2c09c5232efe30346248a95159e3184c26981318ce5cf442987770efe23d43ac8757039a329431758439222319ac09cacf181a3124721906aafb75f6c5f14dafafb6148cbbf8c0d08ca19f450e8a9516b236bc7e857db88020fac1258c66a9ab4c44617522598a61f1c5d881fb06de0c0449194d5165e28a491297d19762314c0fd941caf7329ac6e69310ac9325c4a2355fb857657be0f3802eab7b24f4c8495151276243c14b824d090e0be2adbd7bd1761565e006957b8366423aab6c789121224eaa80c2131a0953a643a95d4a42f072c3e98853242d4cce50e8a95181a38c41818bcb123630bc91c86791879489e3108677244e380a92bc4f509f232328acd06b18cd455e35b97d0a01754046044fdb9fb630b461d86b118153f161b983010faa4dca77dd2670ec22182739d207060a21846f5c76314b136a68058e73314d348e3f9890e98b3017455448e18fe6617a395d6190c5d17c629e84e70cb21472269d8250aed123ebdd97b888a3303488e862e86cf096c12c82f103d90bfe6c98c8108ae335a110cb1918ca5a4c48142098a1a135c2a740ad805e35746d4407580320edcc90812b05ee56f47119465007e063403a829d03c6126c4a2894f0cea19a405687ab0a82621a056c5ab2f6101d600c812b05ee0edcade9465041a08240c6802f03da01d4424850d09ae153c05693330936059409c80e8815b2384c864075876e01d40564209805600b42fe81ed09c22214c21854e825704ac03b82fe825704ac1db80190fea27e4007992d041200bc00c812b0fea645a104c12b0fea64a2095d92d0cd219d433f9923003204ac104822110020edc6f98423076e038c1b382eb24ee1244165845104a606ecc92436780ee038c21183b706ce123c19e81bb049e12442299924891f038c21183b72ada093c99c849086cf565c1228d34844304ac1048423325a19a433a867f32460edc00c822105e20bac017991900ee57ec00784d3091e31c4ab681bb047e) (ReplayFast.packedGroup 6 0x2f8c5bb8c491c12319c5ac8bf918b60e340bf80110a9a502a888d60f2c8635827dec10b073a39d405884b49ef7042c1ce805b04ea38bc55587eb0cba19dc05f967906ca22ac10c800f0a2e1eb2717c10b199f1facc2f44b5a05e319a13ac10b073a39d43f580b100b6342413a985f1fb6246c1ce8ccf01b60d946b084b50436058c2304ccf8cfe19ac1ce83412b2e2aa225acfdb12360e7435783651ac2086c10c8f7b08c21ab4bf389170aa2003c25a87ad111e319c7179601199e4f9213ac0b102160e7473a8fdb12361fac02d8d09322a3ef413a86510e3644441b24fbd8fd602c4357810b073a39d47ed891b1a1237e4c8a805b0d5a245cc128fbd06ca0864aa4800b09a600b4acc4fbd873a016c3f5871f30a208640b292048e3f2aa402a954884eb0e7438f8f7b240a358410c977d00162c42085c0b100b61fac6848275076639d47de866b0cba3f6c48d9307226e5e3459a8975021630f289bc275076664627dec275076639d463380b1187a3ef433b97989f7b2ec40588275076639d461e8fbd18ce437e35a9033923630ba7dec0b104ea30f43f583b31cea34245f18c67183e2d64707cecd179509d63f58d09016209d48198e0f187a19cc33b862117c62ec45bb8e0316b22fe49138b0d02fe004406a89af193237ec8e583429c1f09d432e86730fd6342405886af1f7a016c89b800d1c1e12c486f863aa573590431d5137a11e4ff40d98297053e3e34707503384ea19cc32e805b0fd640cc485913706760a7455493fd2387003484751378fd6342405886af04ea3ef4819890b0682437e02e8c67187a1ad4843c6770c4230bc48d8be31762380c834cb5920d22f2a819c2750ce602c402d87eb1a12243c19b908720664d3484dc00d0962383a819d033005a5deca8a508784ea1abc31d5033b0161674a8a82bf05f13ef602d87eb1a1239d449e867309d210a419b8933247a602c2ce863a89d324f449d887d1b0221ec043863b266a0034274427584ea641c22e4f39981a3b163588c2e8213042422e86671cea0dac02d891512261fac33580b11a122f8c61e8b59181a30bc307973516ee2f2c7048bf92efe00443158a97153634a44b88a71137225d455e90e7226224dc95c95c9213511763f581090162016c684845d1fb6319c5f18c0d185e183c5d989f112462f2c706c9192fdd2ece6068b2f152a18ac333977e88bb09d43f58d09021219ac48d845d18ce2f2c5f18bb129a62d6222ed79b04e9042e3629493168904260588c3d183e042448d80b1208e24540858fdb181e1fac02d8c67181a2ddc5ac867f1c125dfc97695ed15223b142d5443398023d2c602410b8212246c48a80b11fb61fac6848c0f208e09d45f18c1f1dea2ec2084c0b10fd6342488e81090cfe042c489904716b210cc6088bd517465ef45de443396b2411c2198bb9176e2e5c5d998fd177510ce5f190472b6e307a085c7eb1a12016c058911d021219fc13a810b16b109d60588c3c821744dc6248c6717c62ec45e586c528ea0c249398a4c821302c402d87eb1a12042c1da8e75187a319c0848c0c821702c434141098d8a0316bbf8be3179658246cc89f08163016c3f58d09129219f43318b831d46243c33c866f0162002c0068e0f09e20314084891512262444607843304ea20fc43e8933266a0174085977f1762316c624845106121d548e141098fd6198c4a48b831d4602c40068e0f09e219bc33e8d09021222943d781ef122e246460797351762307c5bb932716b104263f5866312922e0c751866f0cf2016c5d881091e71031605887eb12922e0c751800d0cc6243c337867900b6342419a833903d65dec14f88eb11e622943a1893b018a04261e4891b2fde0422062c45d1e722e649cc8bae81631fac4a486791d46198c68480c5016251143f5894917063a8c68486630cf2383c062c51d2a8200f406240b18fd625247518b830162383a22ecf3908b9303e7068c0f17f53ce65fc977f16ee447462d8bcb18925fbc3ec83092bb511765ce8ba517522d745cd8baf20661f642648f3881631fac2d58949121e0dac3378ea31706198c33e805b1a12002406087ad0f6622aca0c81ef016210cc7de871312361174843834307d25994269949701d65cd45d890df144e354451a9405177e2f247388bc2a92f1c4c356874702d540ce8198baea1bf4114b5f8354a10f015c045813302d53ef602d87eb129219bc684867d1d46243c00484330cc619e4bf7891d079204227d3d2c10c5e3dae5fb84c9188d3d0e2648ca6886710cc1a18429247a33be2ff980a88670cdc146c08b027624ea058c7eb129219bc33c8ea31706198c33e805b1a12234c05889151b021bc40c587510df62f8c5d88c1f223a2d640c3d7bd1795042e5df8bb516be2f0c3aa84c90fb2329a058c00911163dac1508433079202c2084cbf918ce5dfc6068b7718b6289462487d9164a1aec5698d332b7102c65fc8c672efe30345bb8a2518921f6435d95ec80b71fac02d800d03be02c433c866f19b102c63f5805b282e0e7400681df21ca042443a8cdb107e0ed43c68d09057602c2084c65d0cce3362062c8ab2acd02c625c8c67187a2ec46068c1f223a2d64c7f86c51e85016e3f5805b00160a344a48cef018a0e74c2f80b1210652dc9b385190962145c10d8683003e1e2401f8187110902c6146894900b6)))) (q (q (q (ReplayFast.packedGroup 6 0x52d424089012bd630345f1836b20754a7e3ea892527960fa45f18bb105ee5a5c24b9693086e4a7c82257338826114c24b56eba24647aa7f4c1271fd15afe1098d278fde47aa1b7c06b03960dbc1808ed31a4e468a620c8050cee4e5400e8c4104b54566335863d16b2380c5d8830918a630f43108b07185e183c3589159172a199ca1e8bf92c8e31228acc6b10c1e0c241b897f725221d6c8ac51e98c42247c61e979b2c122a548f44a818fd62a024bbd11d183e25dcbe3569b8d7630bab3ccc090d7630aab0cc7510c021a1ab07c7170cad57ee2889024abcf30043e78c06abb70e6c85a55ad810e00ba952c309118a231c2ef8fc72ba24a94645559997b21f2c5b0556990ea3712ab1c1b30439280e3078ce11b4613245018a07109621341f493dd196e28dc1eb86bd19da068cb845071838a0004991832b024641c266bd8d51df6084c6408cd702ca0d92aa0c7d511fd207640e869a9ad70edc6b5551190023682a6fc615101d534e3ef897114e23ae48028534a99f0e7419f54bd873a2ec2a4bc8531f814406a23910121cd524e0bf8736a89b01346be5445b14618aaa0cc0111331502e6a480a6a2c32244c0c434d962e32640fd837d163e2b743e5879d11ee0d4c1a781510eba1e841598dcd12e20d3404e80a3247e25748b08a44a20734a48815405851e095a9ccc6b10c1e34ba6edd5cb00d6376a9c6c6bb1e314dae17b88071f452646181861501ea025c02f91f3132228826afc3031abd4906c3488f524814d36730830126014d0e4b1978a9a7f201469f4ec383f60dbc180809d26d63b0ca0e53278c2a3c42983c6170ec22962976c3b301893106620825ca39716742d187508cab19540b39826a0ff211c83f513780d218b2888c3af240a352410c871ea10f0fa4961410b818a042c1ce81089b0713243ec85e91b06390a834d083207b533c3d94fbd86b228d450d84371ca20fac18181bb07ae0cb412f8f0d80ba06e4b534efb9902146410987e92f826354a5f800f1f2a52f470941879762307c5ac818717c539ce02e80850c5a3032717cbe31202100481e4e0d8aae226c4144c238fae241466393b895db0eacb9948619aa234a430792c3124618ac14581230b1e393c4b480271346298457688611c1a01bc18f8c231df62962706c003008e49cc26748619a52183c315858f14ae132425d8861184601bc023804514b22074a954c239a5218ac2c791391ce625725d9c003008a54ac8f085b78b6e1572554c6b10cba2e72494d7b916291df617087c50bd200440bf8737157e2b044f78a6f1e3a3ae429b879925791176841851922ee1f9478681b304826182103c0b1187a247c06283b507660e7405887eb1a122d645d882070c7a10cc1e4990288672ec45e583091551081e48f80c507660e74113845c818b042c058805b0fd6342473a82070866308c062904718ce30345f18c2f1796183c5d989f0818b1fac684805b021639d41038c23018a199c60689172fde316c5f18c4918ce2fe4bbf8bcb12521d545978acf152a1df4b0c8f32999f098c1eb4c2787de6302062c207181a308c73a80b118ce1fac684805b0216081c613867f0189309e73a80b118ce1fac684810b040e308c3418c1f17c62f2c4f88d51165e289c54a87eb1a1202c40858e75040e10cc6118c3d0df64bb47508be316b22f2c25c805d02fe37ec5d88ccf068237e419f87372cca0a74a6f85d9322a1ab4a88983d122e15da611c433040e39d408580b100b6246c823863d0cce2464bf78c6712462cbc5678a951846380cbbf8dee98472ff45f48c23184e3ccc264875500ba1df40dd83408867016c73a82070fd6042c0588d091c1a38bc5ff8bcf18162fec3358b4502fe1ccc55e8d5113e210cc7bdc919176d38be0588c3d0fd6342402d810b1cea081c7068c6717c6307c335866716b25dfc0bf8733157e2af454a8d510c5627c43078a249c1b39d46338e2f0cfe18f402d8e75040e1fac08580b11a123034bbf80c51d522a545978e0d124538be0588c3d0fd634245f1810b1cea319c66797e50e65333e02d810b157a35444f88c4917963d2c48c8c5a840f02c461e82070cee1fac32e8e7501623424667904718ce1a3460f8be31762383e5ac90331c1d333e103865d0cee1fac73a810b1a12307c6338be317622d640bf8733157e2af44d98d51314e51444934207999e02c461e87eb1a122f8c3f58d0900b602c40858e750cee19cc32e82071c5e411c5bb8e0916b22fe41c6817f00221ccc55f89b3289a586406b4e2f987a2f8c5d88c67183e2d6454ecc2f0c2a640213acbd517462d2c6fd8bbc840f19dc3f580b100b634241038a9d115622b4717800d04ea00fa554d735187a2f8c5d88c67183e2d645e58b0d30cd09d6555865d1552017431a891b222209d2717c6730cba1a34555800f211e0864acb834100ba421c61e4a9d955619743398a9d0f5e1eb4424938d0a3a0cf401d834112364d0c31a86ac953b197400687ad0f5e12c428b8a9d0e462aacac586351236351c3564a9d9556197401c821d222218d4ac542078cba19cc3f5820730e66094c38420780b619dc3f58e7501623424452820684eb30f45f18bb120d2307a103c673040e562c02e9136821702c402d87eb1a121abc085839d1cea09d433b86730cba38bc5558f7b00763ef448b9111226e2a748275137987a) (ReplayFast.packedGroup 6 0x247491e981c9acb183c960862b27c601a403092c4985b1ad48e38fc097eb253c9a74bc7922e530c41e4aeb8eba432a501c47b2ab92236aa680392ff5221e271951e83ab0754a0296f690e71e2c3c481e71ac921c614f81ea8ae71744c1344ef8fd2539203bc077122e1fcc6a6894d01b201fc277886d005a584c41f9335057301746068fdb185e183c15c862c89df01dc06c83ab067a483c14f888c85732a545978d7880ef01dc06c807f107e108443789170fe6353423e955f07d225347ed82b90c7a199c00e9697037631245fc8e03185e1324307862b152e2a5465b8b2f21fe24943e88c5e8573411c6338c0f124a2cbc55097c5183d01de06c883f025601dc335867d2e1501de03b807f01b221c4437883f122e1044672857d07d204ac18a822309de631c2b9842f16322c7c5668d51146a3c744928c5f17ee311c6168f6b1792391487f860f2e0e23dc3ab87592e1209ec14083d707ba231c46780f301ea0ae42ef8c8c8ae7318c615860f178d13be6048c0b165610ba03bc3ab140601dc2779519001d13be277807f02560364438886f107e1464a1989170376221c33e8aea89df0eac27788af17ea0cf2277ca0300ee017403f812b01b221c443784ef075620cc3d687b70f721fcc108820d0492003c01f8573031a126c4a88665181e21cc6318c0b1ed658e27c9c20d0371306e127991e910f303c439888697eb1eb412287b6978f317462296791e8a2fd2501c3ab067d221e6318bf7188e302cc3d88ff198e43fa439cc6118ca30bc6068bf92efe4e32438c02b0052108404095cf11190366439887112220362438c42307560bdc4a28d811a8a04dc878442fade223fa175d5870f5a10bcc1840d9925e0eac439842305d6084caad955f2cc65c7c06c94670f6b093c24d42eb80fe1ed417587e90f720eac439812b084637cc19e805d00ee0a7c0eb824f001e221cbbc97270b4a244c25b84f12b0e411c501887111fd280e8058c1b1b9e3022175c2eb084650ca175c423075624541754873884601fc1d5883f125e2f1c6f9833d00f601544398d812af2245450182eb9f26445c24982eb047e4de63d797c1116d445e0ae9249307d3e4e24d8495047e4de43d74bc788460eac19f892f084601fc045813312222f1c6a287e91f252f1e21183ab12220cfca72808b1f2613ac6a24a0392261ed40f281bb08460eac11187b90fea093c2498437140623fc58c8acd18923a743bf875517e21324602437f96b20dfc5d84a03862a31145d68c57185630245e38bf50eaa0c245014871aefe5c9241bc6570a261a2a3dac7f31a4d01fe1d5883f2dd616942cd85a10b4e34acb73807f10e2108c19e924703ae003cc4f84b7003a145cac396590f6a648401f88371166349e4a08d4c906f251c0c7949f09291ed61d58423067a06ec3dc8915122631246178bb11796316c60f86150612445a03fd6eb0b4a169cb738d2b075620fc03f83e91a4e08340eb81b924d2220c41b94c10f6a1fd412c85450f6149a63f782f704a9349e03f83e92dd61694695859b0756003cc4f8d27010a0cec00e96972d3a1fbc934569d907e1ed2b4bc3ab0fe65a746a656598952557a3dacc652de2596203fd6eb0b4a34ac2cd83ab067e0cf4923807f03ae003cc4f84b70f6a13c428b95870f721fbc3f9824f11061a2448b97b9007e063c24884572d2d5ee639e969798ca23fc58b8dcd16b230bc5d88c1f0c2a39823dac3ab067a075c19f807f248e5bac2d28d2b0b3620fcc4f84b7003a145cac39921007e5a5c44187b50cde5c2e48b8aeba08e31845fc8c3d18ce12d457547b5add6169469583ab248e166cc4f833f00fe0cf40eb84b72b0e0074c908517007e5a5c344818f0f69271e4e381848f6b220cc8a883318ca1ebc11f8491086e1ed2b78d87d30fd1ed65ac8bb10f6a307ab4bc3ab018a5a5c34456eb875640ec67296f0a0832c646a88d799246319a693c3ab067e5a249bb85a50c75120663296bf090230f46938d79107e21944338ff518ce24645e596eb20822c646a893cb286e248c5f18b952f360eac81d56eb97620dfcb49837916b22f8c0c88ce51a8941064818c649af3349c2408c3d2d7e2ec43f788a518ca4e5c4758be305a60de44888c6712322f8c5d88bcb07e241045268d51122e34746174d279222319c24089551a4e218c624883f187a31946bc8bf92a822c646a892939f82570a897d77f2c1135e63f788a50f5a13c48f581ef2d7e2ec463295fb1af1349e3f782f70b2a1204b5f8bb1114a31944768d2703de1eb427885c50c0635e603a912f16b2307c1bf809d12064a8c58b88f925251656452802d10ce23b42ca96ea89031fbc4528c65090235e4b8588670bfe23b2b85cc6509025afc5d8894f17c6250c63383790fde47ac0f7970b107e4a7c89dc0b722764f2ab85c943129e245c8f581ef114a1eb46338be31762530c48c883d17965cd412f830907e202dcb8583d69af3253c6bc56eb92325bac41e4d79914a1fbc3d782d32d7e2ec45f183791af15e669608c0caf1b1aec606529f92322f2a240c8a50fde1ebcb5f8bb118ca120417b8be306f20b4c6bcc1ef17c62ec4488891918ce2f2c8208d79016d1206b5f8bb10fde229463288eb11e220fc43188651fea17642fc86011892319c5fc87d526da00fc0c58d2703de24643d68bcb09e24a7c5978a6f1aee)) (q (ReplayFast.packedGroup 6 0x2f2c18183eb1f7a097c34b8e51065a06ec02e96a7037209c40ea854500391a5e2788c5b0eaa287c50c8a1d15d228cc59783d907ae39c4132826104c6319c8c090a90c361a5c34c8a0120ea162c414425f87d60c0c21b8a07140a28dc50c83d71ca20cb412f81bb1e193ef61b58fbca5b7084c3f7985ca5571fbc8d6c399322938bebf7900891b3084c3f788d90732519caaf48d98fde084c3d985190a1a2fe43d78cd309620034b5f8c49172a46b45f18e2f0fde084c3d78cd318921ecc286800d235a4b6c22d8bcb172a2fe4b5f9807272a0e9c63397ef11b24aac7108b2f003a19dc6d752db97c62e543f782130f6614642868bf909625afcc158e2f98ca1f547175269874a56228d6c2130fde0bdc1cf836708ae49a400e94ed1e6138be60f8c5b0eaa11941c28e2f120a319c58c8b17143624545e583032eb20fac88e8615065a30bc02e9274941f2014b3c88bb018e088c3109807272a19cc1d38c67129625245fc801d17c630f4701840102fe46b462492db18a613ec3df8a0f25f6293c55f8b2f203211d48a897a3249a0aac4c58a0d28414bee3df92faa5b75afc7108c5b05a639c48f8d2db08e946b69ca894912962f8cc038621100a0e9c701865d018e19cc00e967923e230f40bf8c67080219cc5fc96970d961b248d65697987a249c5978b33143a2b0c399969d208d46b661e817f18ce1004817969d1442286c50e8ac3149a2cbc8a8901908ea0aac48d8bcb21ee50dc4c5940d1c9d283e9ca8949187a601c63386cb0d9240bc4a58be302fe10043108805074e380c32e867317f259e445d8a0f2d2e5a7450f8a1b15ba293423a82d304b638840f78c53235a3a2ab4ec1bb19e63dc2b4bd395074e20148f8c25d11c61e2a507c17f08020e9c6248a0f23ea097412c8c5305a607bc27d84752ee6365a507c17f0802088c18a81bb23e2293c80c8437284a07b413b8a0eacf30e2c1b8838318ca2ec45f1894b272959163f99914aadb319c61e8c2f096a3f04772927aa44b25244a68c611b962f8a259c5e9244901ce06a80d7008601ca15ec8e911d617e425982bd107951bebe087b3211e5a44c0f4849801a002442487a70f154abe3bd8cb7163e18847a9890518ca039c61786b10cfa30f21fec3fd065e4c8c199830707fe494a75ecc3d0c42039c61786b118a6307c82392af18923af458e52af8d620ea40638b1d09f64c446e78a9f15422afc93d8c610fee243c49e886118cd46ee61e8c0d01ce30bc3588c530cd6307c8238b1d26223af45508c49157e1fdc93d8c6092ef244c617860f128225dc61e89110cf2245462d8bf91796407c6ff87b90fee1f946308c5309f651bc5ca83af08460cf43c2878303ce3e0cab64dff96ee18f45fc890f1a9a344c33e836b172a2ec46ff8b59002201ac04e91bb01a64abc4d781ef31e925de4898c2f0dfa1c9c31e86211282244462d897717f2407c5bb936718a61d6c98884fb0f9a2a8cb1f8add22a6531c5d853678fca5fca4bbc913185e1bf4358863d0c4225043fe867f1a9a344c4bb8b94a3bb002474b93670ba622da7f4ce411632286c694806b07161f3c42b96452c72477447c8fe8ac8b01ac1c593230eea644c199812724a5584e3fa83a7121e573e33c8956ab1f1d9c45d984516ee16cc3e98f48aabb0c2491d9044aa372cbc5149848a02f22bc80b53d988024f62a60c39f1b294afe95f8be2a71b2ddc48a8bcb16b2496c48983cca58b00ec01e8460879b2f8c170817f0e4e30bc8238733157a2b1c52b897523c22a141e6951aa4b74e3433585e90a462f8c00e8b59222e2afc5608a9513de29bc78e925b18923ab48c0525b972a2f8c45d87e522022ddcc6783b303ca220412e82fd857e0bf2880c2e10fbe3d2441f91009e9f039c762cec524b536a6a608f4f172a19e461e92c5074e0ef41dc8bb116b22f8c333806b183e36a404e97352f9e547e48d9046a58b244c3108667223a20247a78679208e4b149758be29e9f20241d9890f1e9e53063398c0c9e9f24fc33389970766199c60f893f187a1834310894117c624f46308915101253040738c53185e1ac433f8b59030e05fcbc8873318922afc3dd8a951e9e18aa962c62108ca547c07386790cfe30bc61e86b10c424b12a8fc6211a4619fc49f8c3d2982112ca3654c18cfe199c48a8187018a19fc404955b2abe084c9df816503c2118497182cf305a1ec27a7c4c9127a31843a98941127e2fe44858a950c1e18b42618f4f140e011c4b1830f04953d3e54a860f0c4218b402e84cb159e1a3433f8b59258a0d0403481bb1e9e260a97ecc611892316c42092fca8a32afc55e8a951aa23e9ca2892c2a93f199c00e540597c630bc6308b59247234a455e9117271b199c5fc534f922230d20decacd1a5206f2962cc2f0c1e51b2907c75b06025fda5c3cb8f16762e1c5be911716fd471e61e8be318c2445e2f49492a1e31b8c0734fb78602563a529cc5317c62ec45bb8a53179520e63c4883f073a505c0f2900b271e079c0dd8b83017e003c33186670cba194c25b892f10723edca1e8c3d17f22ddc073839d21e21f3462950f19fb62f8c6bc8b5902fe5914597500b873a4e3c01c81652f092436335890d0cba513c3f280e7121202e4a1f9787271e003c0f387850ca612dc865900b240a54d424c50cb89d60662805c44f095211542b785612a86) (ReplayFast.packedGroup 6 0x598cc198b118cd6061a500c9331401237e23083a3016224f45888d811266237c80a4b11927a11841d187430cc619f448980b10fd6201449d8d370bfe34b4adf9261161a115cb928724961b0d8c1b08b0d162134b6245847b031e59541b18361017e0b34586c009043d1d0e3a3842488c302c44018bf9122630bc31092af0e86132448a939501621fac40287b909ce24f475e92b3161a0e74a1f80b90cc606ecaa481b319ee481405d846112223afc6d18f530ef624cc3588ad32ae62d2c5b48d0d0bb2439a586c9152e6a3af43a184c901621fac402893d17c62ddc6298bcb16b22ec45868d2ca5673af495787430162200c3f588050f72188460f8b7718a62d64b33930b0ea60e74536943f159a576275ec743122a4e5448980b10fd619ac75e867d208e307c5d88c5325662f2a75ec0b10fd619ac33e8ebca55f18849ca80b110061fac40287b909ce2e546248be316ee314cc1a977f03960e043a992aea72b244c9ca88acabcb30943078c02ab6f2fa43078be4a8d32d143078b489eeb00b401486f72ea50a36b318c1b051a3dd2274c3af08460cfc31a84e8a72b244c894c65d1e03307c30a8c2e9abf2d8c5b38e3d16d91d0e2738c48876b2e546248bcb17c62ddc6af8c528163139c49e8913016219743378677208e0ed49ca8742876b244c49e80b10cba19bc8238677121e24541da839d075e30bc60f86151a5f2f2c5ac95b717c50ed6489893d0162197433790470cee243c27383b507461d0e48889152302312460f8c5b17962d645d8861531710ed6058865d09ce244448a9181172a312460f8c5b1796338c5f18b770c2a1d54a3440b1927a243c48a84e7016219f41da866b0cfe5d5cb1381879222460461e86b11a5d02c649e890f06d6244448a891309ce061c058839d1ece0ebc606810b185e3c045df874317493c06085973517f22f2c5ac977f17622ddc6298d2d80223c023a1c60f06121d0a058c93d0162198c0c389151226139c69691289ab343244c14d2d9ab24e547af8d2ca4bf2e143078b809a5b2e545e588ad17c60fac69640b1830e24f4487836b122a244c2738c0f01622e5460f8ce316b23034bbf9835245e3564bed40b1830e24f4341890f073a02c47b383af2ccd061e49e890f122a244c3338679181e411c92f839d075e061a92fc93d0cf2243c1b589151226139c92f9181172a312461e8ce316b22ddcaf28c0ca4bf19e43338d59272a497abb9c03b007222e2af2c1cb273144a627386632251541e5af830316b534b65ca8c3d181a5dfc7e88d2d310d44ce8998b88a4bf303c823818699c7338c5e55255816a003a697cb771892303462d8e0924a9294eb4c8bca915b497c60647439d7e23ec5178a5289cf1d0c27387f710ea1e2c14b81bb0f1212e449e891312222454a83890f06d609340f495e3001a0e8c1dd84871ebe24ec35786331c2e199c4569047181e5794bb993dd1a5e2e343ad8b8aaee72edc5fd8b9d2c3e39baaf2cb4516a22d3c3ad93dc8e87139c3fb88750f160a5c3c4893d0cde3e0c49d9507121e093424381e930160034af244e790ea1fdc49e88f311d6139c01c82cf059a1e243c58e1f03762454a83890f06d6642c331866f0cfa1d0caf2893b00160fa469b80bf06d25cd47af8b95065628642a3cc993091139e43a893d0fee403c47588f312221e24a8388b90a8e642c337874309cd578ec8595e30f155d8e0ca894f09353eae01c8faaae831fe4bf14d6d86c635b40ad90caaa67354452b89270d3a0fa407583e6a94b23b424688e8815f1244a528029051e0f9c48d8f732a6602bc08754a5aa6a0d82212cf83084a5292b92c93b08f2171aadfc2ef2b7d5c2e5028acb152233b4193c3270c5d53760ca8945075a108c24d94dd05ea36047c196e6adef1d7c52c81ab0f3d4d6e902935b19ed0b9e37582e6a07b40f43d6497392e6445a12fc17f06ee097a77ac6fd1de95bc639998a50e615b9e21196c5928e24eab4bd62f003a1a0c4a6926587660794c67825d05364992b1fc90f0cc6255a932c1e524c956f60069762851b0cec146493983ca633c6ae89392d895486823963e9efb1ffc7514e75875e548260dc4231b02237cc0d833e915b1fdc872990d0cf2151c29e990b11d21ecc60d8297109207a2273c8ad127a1fdc48788750f121e2c48a893b1efa56f42738e7509620904ac048ad927a1fdc48788750f12344c4568d5926ce642c70884871c2e24eaaf1d9092b130a5c17c5507aad221d4a1e893d0fee5f7ca76990b32120be297dc08125f553b64a18f83301624ec2ff923ca5f70e6c19f52ab80f6003a84ac8812e813ef670f980a8a7714ecaf148ad8fd621d43c5893d1a2634249e9949d0cc619e4456956328dd39d63f588750f1619f449e86790cc602c473a83bf28de08640f4829d052e24ec786c74311e538be85d890f077e19fc83498610a2e5a4251bc1ef28dd280646f849a91b3250480f4699abde0cf22c2c86321290bee24a849b05820bea12fc585222d07563f796bf04264aac5ca92db06d60e9c1cf81d506d2024463287b30f5e13c466980bb183e097c95186151449097e60f8be31892316c3aa830307d6097c34b861523011a5ea838a0884bf31947178c6683ab236495592db073e2f8c1d38c65074a0dac6248b952d7e316c3aa82130fde10dc3d987af2f824db4c1f888f1f16))) (q (q (ReplayFast.packedGroup 6 0x244c01681e12c22339414c895704ba19e400e4b85a71a30f25a4c49b0926057499b4b1197c630f45bb908d17f12b1e62d8bcb223a2ec41848aab98c26134624977f2bb92aa661e844b24b52a4e6308c0d18b630f45ac8bf91892360c5bb4a5398b62e546308c491e222dda527c3b318f924f649e987309a5280628c87ac927b173c45b976f0072616a46fcbf91dd2314a216c139053a0cec21648d9877a348a446c7351dde3ac2401c7df05c221048c691be8e8731846338bf91e8a312229fc7e518a514861c08c930802485c59744f996b2356c5bb9835070e1f946898cd903760902275c2d723ae439a274cd5b306911865ac8be3280e36647234241987a30346178b5904822ec21dad1310d7a32c44d8428d80d638cc5978a950c5909061809398830f0ed462940db8cce244432e8c0d016219743ff86630cd6236406d80e7030e59b4120849d18b60a3447c94690c1e497cadb8c2917a6308403585e90f8a22440bf838308c21b0c36384e9136a287c56092f71da61cd404881bb0df6438c3c644e991221f14307875b1e3a2b7457495a531ae32a427c8e4f14ee433c0d48e5a88c305fc2f491171b1a2afc56089b32b4a14a406b428d8ffe19ac32e866311b202c406d80e72cda316c120846109ce13ac274828d169113a691c84e917a513ae5c79359170a2dfc35885e90f8a2e1c3158ac109723c747e744e982fe48e4035838318522fa431788910bd21f1425c8789107e231457f89b315b6035c2948ee288c3198c61e8d29157a2a6c4dc8a971e3a1ffc335865d0cc6236405880db01ce59b462d824108c230a45e98b4917d22e1444892f702fe17a43e29117257a1cd48c595a50d8e16ec0a9935488c3236405880db0cd659b46948abd0cc61ac41468b8684832f645a78c25189a300c61995e517de09043588460876b2ec46068c2f16b222b462d8b950d62483a0c3c0db18a6061c488866709ce07bc32e80b101b6039c46c866b0cc618f47018c2f16b22fe46308c5b0d621f148e38d7b1951061e32e80db01ce23643ff866b0cc624541da84e9030e3d7c619980517fe308450c860f140a1d6c9a743b58cd602c41d38667003a096caa682c122f652fc00741878cba02c406d80e711b219ac2748e01076a003c6d4818717562e645d08b3d16f22e6c554923908c32a4c88b43b58cba1ffc0ec8da919b1061e3ff866b11b2036c274825f122a380432e80b101ce198c0208da91222316c0c381bb19b1097e29f962b16f9061e7af818716822df49cc8bd2830f3d7c0c38c2916a64e645c741879ebe13ac527825f14322884699818708724d5c1da875b24be281212fcf5f08c23b4c12f44eb952a28740c38461087243ec12fc25f16fd13a6335949f2f05139e3318c3c851b197407386b101625012120cb4f184a30cc91b8b8a8457083468240db922a23643ff866b0cc61974058822b0f66420cc178c810cce0074488926517c658a41468cd90482244c06d8d22851b3cdc01d98308457198c61e80b10cba1ffc331866b0a26146466c81bb03ca08ac28d8f23003a22341b583a70519097e7af8ed316f62de421c85e902fe2e14358825f0e6e1c0404c8157158d118659e8b3b1dbe2cfa12fc5e91ebe05fc769925f16f62de45c28b8d0d621cdc12f8abf157a2b1c1f683ef152a295c4ba862b08e65f5c26280b926aa1bfc34d428d97965e2414643b5943629341f590f7144234cc50c8a33143a4644b05952908e20f5c5a4946916a20b6416f817d04ca1ac485186ff22590a365e78b81176e0fac6378d871ea908ae289865d0ffe146466c81e50cd6198c10982411a464bac48980db17c5061e5dd8bb7167e48e45bd40db976214fc4568c2f23ca30f205cc5572a1902c605887eb18a6244c0c3865d0cde411c05889151222139c05c939510062fe43f58ebf172a2f2c2308a0b2ce902e611580b9074624f448980b1100a139cb3184e90846306c49d8e930e863dd49fe8cf72992036c14640b98172380448a80b9076a3032230c30314110ed627380b1100a1fac9ca8461076a08ac33b9395122602c43f588050f72139c1ce8aab0cde24449ad90471d7e07bc6298c1f09f6490c71e44618162200c5fc422b88c208ac05c89130162200c40284e70cd619dc6008be517fa2d945ce8bfb0ea613eca638adf14164c4433e8bfe88c302c43f58c52845702c43f58c53176202c44018bf9122a02c43f584e712222014115846089d302c440184e709d1118675f8b77183e2f2cc328b58845719740c3cc0d01734e540588803100a139c3108187306a19f405887eb0172118448a8bcb22b202c440280b9122a1ee448887eb0c42200c115418781621fac05c8461272a139c49e8915075e24442118c1b1d7e24ec19f86af00ba18b45488a53140902e62308621122602c440284e70746237c7ba80b9030e108cb31833d09d6038cb6b808a830f237c31080b11006201427381870162139c9ca8803100a19acc1940b991be02c427384610c42200c40280b908462c4431084610162201427380b908464e544019834817324f4058846107462804adf88df0c42244c40187eb100a24ec24a849b08ae239c46b803f1a5a04ec37b85990a421a0c05c808a8a43237c23083a3122602c440187eb100a19ac06d871d271e175c00685209a5b118405888df0c424e54401880509ce) (ReplayFast.packedGroup 6 0x2ddc5fc84b5096630f2241c86b00f6218c2418d8d92325cd26c3c8f51da120e621c951c8373077c0dc407b923221bc15d807a8573411cb06407b90d6245c437886d10c620fcb368d87241a4e0c487878700f633944a682b9067d01ee633966d1b0e243c4ab86790cfa06ecab7883900f60cfc1f48925165e27bc5bb8b59244a2fe26c3c3af073a55ba160c49b058212526c1c6c51c8d35ee6338d47979630345ac8b77172a0e1c03592ac9a5b2f2cbcd8c0d16b22e549c98c1e9a0b505c955833e99bf41246324cb18c1a37544814c8f8fba2dda63ec6391fb253d2637c60d1e2a240a614c03f115e36ea612c8f90c59308647a89230c461dda5fec7d7294d2feead895ae97d30cbc31791b5038d0b06160954297b30df458f8b17069a2b7464c8dcd29c6531c05288f511ee492c89a8bd39fd6263a5e8c7e901b248725ddc11f024e1cca5dcc07f319d0d2e47b84fb0c1e2a7c56c96ff19fa192c6e0879f0e1201341a582b71ead2e8630a9154971f0214b554229800e08a25c3c301039644525bcc7e520c21706bdf87e50cfe19dc6ec8e2f0b8251ba584cda50655293e006851920d115ceabe84570f6615cc1af955893f31084248493d82d260fa3ecc6b109921f6471548df922e0baa3a7ca5d14c227dc4c5895d004e337c380861d23111cfeb27962c85d32fe462d8c530eb6039c310891318ce19dc00e88df18921efc3a782e91c061cfcb6e474f97f2314c073867716b218845d8874f17c5237e073867716b218846298bb111be2f8a39fc0e70cee00745ac8bf90c42314c5d88be30e7e237ebc1874f96ee4904701473f987a039c33b8b5917622f8c1bb8c531226319c05a891b2bed18265f1817f16ee0e344898c6718b63124073839d0a9a26c43398bf90022035c02e958b0972587205ac79318923afc073888f12260bac402848d0cba19dc3398c1f17f200743df8c5b18ce2d645f1873f076618245d882ed0a9a2b6405a8e8a8c13244cbf78c670f263afc073860927963dc239fc79301ce223c175848d122619cc32e8c1f17f22f8c33b8b5918ce13ec5ca873f141e59e42008b2f176224f450e8a29154211048f9986c8c130ddc04e8c5b113622745978a29154219ccc828bf9140e32d41a991f70c32624a246c8050772252c17b8673188200f47b640b583de4d6c67b9205016a3d02175c91305d6598404482e9187a197460f867306cf316c46f8c6085d319bc175408985d6244c3f986770ce619bc00e808925da3a8c1d989f91106255cc9082e904ba06ec1b383e918b63124633984d161239c21b3cf3d03c2003c19f94f5010e18dc0178c8f0c124c12174c48d26f208fc19e408985d619dc339801d0cba1fcc04483b904be084c3f982eb0cba19cc33b801d01120ee412f81ef27a6244c174825d0376316c5ac8b951892319cc268bb1244e0dc49dc8dd128390ba6175865d0fe619cc33b801d01120ee412f81ef12264f4cb3082d30cde19cc6308b59172a2fe4c268bb1187a489c74783712ffa507212fd1c306cd022617586770ce60074337865d0fe6244c52791c30e9e097c6338b7912160224174825705a62f8c5ac8b95187a1cfc200817f23e10bf666987b085d309340f6d82103da00b4a8a4089a38600741748257037607b4014966118ce423c3d9800b0962022431d86af12462cbc5678c5b189261349dc42e985fa0ba49bc4b798fe6348c5c389568e9f1fcc1d3874e949f0bac33b81ef0426293c12fc25f167a2de41c18b98970f096c12c91c305e607b2527cbb112262e54633873f244e506a49ecbe3172a319c61e840131f11cfe5f18b952fde3242175c0550cfe0154073891305d619f4976873f0cd65ec239fc3bd2c890bae02a867d302d015617593d31236015439f89130cc618fa3a7d1f5127a388239fc05501ce1fcc48d89130e7e00743a783a7042647d471091c3127b0a5c0f6474f981a2e545e58b5918ce5dfc60f8e8317611cfe4898055123619e431f42eb80aa039c48982eb0e7e1d3cb0986792f611d3e39f82eb1226598402a80e712361d3c5ca8c49181a2d6449e806b17ba62b45e2493d80d6293c26487d11279293e5e68383302524f6035893d17a262b45dc493d80d618346b18ca715221d5464c88e117b6632cbc7474facc2311cc508c0b16ae317c9a08b9317ee3dac71f473f85d601543318913123618fa28ec94d1ab50bae175894d00aa039c48988e12f62199cc0b42eb9ab6039a045cc9108021d3c775405581ce1fcc97683b300aa1cfc04585d131e260c434185450a1a27e4007408b80aa022c48980e725da1fcc751873f12ae0ecc48d8b870d5a553c527800d322a5a242d182eb171d022e07392ed0fe624f428e802b0116293a5c3c05500ae2e1c527ca4f001d2e1e02a873f01ce1fcc1d992ed1236244c00699151a8e00ec5c7958730611cfe1d980e70fe63a8c976891b12261cfc33c8745129a00744fc800f0a3a37e4356451d8ace24f202ac3b301ce1fcc75192ed1236244c00580550e7e19e43a2894d0cc637e435698250a3a60c202ac009170e039c48992ed2cc2246c5d0933500aa556c6068c5b187a2f2c6248bb118ce59ec3aa83090cce51fc60f4ba19226039c97687f31d46255c48d847d2abe2e3c333967a971f598462d8c3d1796312488e8bb118ce5e6c9674b878766039c3f98ea325da)) (q (ReplayFast.packedGroup 6 0x1f7c008865d181a17a43358a9513de29bc91c92c10a6e2e5402e84f1073a513ca6783410376195c6e595f117c612dc4868421195504667678abf157a2a545378d5114ae249c4918eff05160fa434e869b0232128426885e924724b0402e94cf16b6009c00887df14fa14dc2da855caa930174a8e5187981a183c3158a9714e22d645bb918718c1550e8e38bf8a24b44945e549f9874627e401d80bb2e2927e61d18b07219627e4888c4a92d4200fa4fcc3a3123600f438c851b0cae4efcaa189f9269e173c356805728ee1084a6749f98746246c88889f90fca620cb5155298cba198cac84055acda245c02a551d87d2533aa86c76711fa40b43de848118a54856232876711fe3a3463d93fb0f9e314c5d881d518c1288e2038a2324292c06c4a8b011c79542e3fa8e20a9c71f2c5858f12a9a7108c160833ca99323144678281055a3f2aa5fc07100025e5aa54c4f3094a47dc065853482eb1c1c384898e80cf034c06a806702ea02e2a4fc1bb22c940de27d9036a91b0b24a4688ec8c733e1421486389baf35f46eb95468c733e140f386390685520e26e878e8c733e140f386f51aba18e43c745db8dfe1acc2ed8730a8bb00b443f945ca8ff078c12b452198ce31845f18c49172a14845bb547d8d82260aa34c8992f3d516e16796cca83718549ce540790a64f2a302ce1f0c091d963b2946e9acb1aec6b25405ac5e56f481e4e2b8fe6364a586c6b50c2a30b4411947c955f4f4c6248b7718b62ec4c2987eb1d7e19743dc83a30cee19cc6298b59183e2fe427d8b0d172a085c1c38acb15aa33c46a0879f155e07bca858bca961b2ec4c2987eb0cee19bc33993d312960e8c7d5865d18a62fe460f84fb1d7e1ee448f810d089e115c1628e2b06822c340f78cf723e202fcb204b0d89f6593c6cb410d983e314c3dc83a3240a358458681ef043e06cc0488fb3248a043478053e58c2a1c2404d8648a7b31aec43053cf8d96517a9ccc5d311714e563cf82b70f352eee1cd924687a31bf435a8b19162e2c846a88dcd1586249c1458a570c2a19245dd873314b21a740a2804d1c9e0f44ac95383929e0bdc9b3c60129513fb63608feca6b7185464248db831e253c46d85ff2e654d6647693578bee00fa9a7c35f0f6d30fec458c3ea66f5bac39e839f1a92509405d95f1007e145426c8d6ea66b23ac80788b8a6170e7406252f9929e334c97c8cd3007e0bbc4754deb861637aa967c3a5259d4c162cf8602a5ef334c47652cf816654b223ccce508f2520a95ecd2906954ace25495da9c5707ac9fe8cf7017e1974073891c858b252c062802d083e0bd4b1b8e8903b6432c9c7866f0e3d06de4a78ce5092a124c0c982f5005d0586184837d17f901663f685f711d1002e2088d57072e113c6ca836100160f9c16281b7052236da005c00b02c238aa005c05902c2002a179c2f329513ec643c95d49ccb1cc4399858b1cc918a644b88bd0c523ec236ac0490da94abea338360a4e313243ea88f51cae39140e581cd038a433c4bc8e4f0b22162c318853900d6004a930c7e901bd497e47f8d531db1119e23386a8a4971d4c5668d5114b235cc18e8924a48706544a78d6aa483100496152378ede49c2912c3a719ad485e7f59412a41f252c9b3520da22e47d684f8ac09deb185477a51f1873a0d8467b8165297547961ce821906c233dc8ebc165017d47160d981e8a3871d546d1509f871a00444b894d3213e372a8c8c09700c24636317945b01a545ee0dd8dca9de71ad437e8ef3262145e627d861514da2a7c3258cfd0136266278dc6fd0d763c6ca4b51559e3a2b7446685251dc5453e0e28f45240d44b60ca83a1093144562f48e91119e4f1c156898aa1f7183c78c50d98c1e1a7434d8bb301ee00cc2ae4e19873e124a666c2f70c02201c9b588f310ca21d443e8d811c322fd40c985d502be333424b50a39276078c7c1508d8faa55046638b24a0c31b3c0348d3aa093086492a4c93870a31fc6a98c92a02b525c5e24fd98faa4ee27e7c7e91f4b0bfc9eb48619a5221849604f9381224bba7a2c8f511f243627a0cba50f9e2eaa79ec86f10e53cde0ec8f929e4750dc8e296b89e2b20b4417889511265ad2788c4d7313d3bae0c787509dd301fc90e4ccf8612258c4af898f2ba2333a76fc1df2c813b4e92a8ebd81fa5a3a741c39f3229396e1d299149c2b38543164e3f86ea453a045c31501150ed603483b4921b198c4864e3bb2062f2a717c91f27c9383647b924a9c170034705442f91fa10ba05bc347016d042697681088f771f3c8bc4077a5da01da089c38327b1043e3ad8e0c82174bb408541038f763e92007c103001d03f607e800e80830104007400b8016043a004c009022538ae004810e817f002405f40c1801203023bec38d0ef937e635d8b649bb34f3c9614dd58d625e826e8c60f0d72131478b4da5875627e26bdc709014a43e215cc86b122e01ec431883f18c2319c5ca8c2f1af6369460686bb12462cbc54a92c100d62d64335867d057136663108d9918c136963108b951af62fe4435886318c2245c41f8d998cde55b47014d7b922e30bc435883f0ce6319c60686bb0cfe199c71d97c689672464b1e448380f62464241867d2c79120e241807b10d620fc48c8d7a890719cc03d866f2c7a218c241866f08ca01ec48b886b107e319c1e48c61172a) (q (ReplayFast.packedGroup 6 0xee4549436f955211741dd83a30cce0ee41d781570cde31245fc8b59181a2ec45ca836f16ed1176634800b111e3644331800b0cba2aa4975967b02af19ac32e888f001631a4554845d0cc645dc3b3863d0f26318462d8bf9187a319cbf58b59181a225444985e91dfe2cbc5988b33152a3c745618ecf0e6e05240bd898b130a2adc386860f24724ecc9f184b91c9e055ca9b445d8f5e4bac693865d08b92aa66348c610016223c32e8aa922ee19ac3318d111226036c6178be3181a2fe461e8b5916ee1ac49064d1198d23444554866312ae4f7a554c6670cc61974b3d89130cd6318462d8b5918923ae43318c690cba31846068aa92cf53446688866b18b631845ac866318ce199c32e97eb1dfe3b94aa14d118cd60dac6348c610016223c3318d911e860ecc5f18b59187a344432e8a929e87223c0058c690cd63644331891318b60dac6308b9517c62d6461e8d1118923ae6420875517f2613432e8c0d115a01ac7a14d1181b645dc8418b770f5e2fe427881ef0fbe00442f4872b8a6e344475c41578fbe0b7442d8e8e81df2b34694872b0ef502f604d81568017002c48987b918c2316c62c87f30fca1fc462488410eaa02f48c7867d0cde3034456977f306a0e74653866301dd463e05e8c5b18c231643f28c490eaa21043f88bf90fe62ddc0058913185e1ee461e87d9181a19dc5ac8e03217f1bf463085e916ee225444980c70022503c5f18941074635b45ca91bf03960e1c5698ad5158627d411e82dd1a0135b66b694d308ae432a05ecc6118b21f943f8800b017a19bc3318dad922a2b1a05ecc5b18c231643f28c490eaa21043f88bf90fe62ddc44a88930016244c61787b9187a17a43ec8c0d0cba411c60f8f010cee2d64be28aa315423c7455f907f1a01002e63487e5017a002c6d640bd98b602f46334d018dfa463c8d240bd98d21f9462487552cc202f43f987930f7231845bb8bf911262254aa7902f2cf630f4ab68f4b1d8217a45978b31166626cc5378f1d15863a3c33b8231045e2d6485f95c91a01553e6178bf91892553c5698d330cde3034456977f0d7618aaaa7cc612723390c912c66f18193a4e7308b5898d3318462cd75518a502f66308c5b0fe22244629400b98b2316c630975518a61f9462487550fe22fe43f98b7718ce210c3dc967b017a40bc7a58ec11662072c78e8b951622002c48e4c5998c25d5462987e50fe21fcc3dc86630cfa190a4c4cc5b0eaa2fe46308c0d223a390c6d18cb707d22cc4b38464398b631243aa8c612eaa314c337984f25fa0e74077d1e518b102f66d68c6918c25d5462987f117f2312462d875505d62ddc4898c67110602f43dc96610cde197431d8c3d183e017433b85e916b200440778f4b1d822cbc5988b33136629bc78e8ac30a6e3a3c767822f0c86034a077cc6118b622544498c490eaa0bac5bb891318ce598434686cb0d9246c43bb87791d2612f40e4932907d2260404b86192ce2322c5128b29062203bc4c451b18d921b2c2f48ad3159a2b0c57e907f13024e448454e938eaa1de410b81bb1d262e526d6cc6918c25d5462987f117f2316c44a889318921d541758b771226319c44180bd0f7259845d88dad0cde18ec61e805d244e19dc2f48b5900220dec06989b1136a26bc4d98acd1aa23c745388c99157e3a1c3bc892512463a3c83f85372116049c11291fb06a931a6630975518a61fc45fc8c4918b61d541758b771226319c3dc96610d5e31a46d6866f29ea3d2c7608b310376072c78e8b951622107c1d7833c9b5b244c48d967b0cc62b1a634c6af18c25d5462987f112261ee4624966105d631a4bbf95ec98d31abc630975518a61fc45fc8c5b0eaa2ddc4898c670f7219bc36f8f4b1d822cc40dd81cb1e3a2e54b1b8b1093f3319c6348901163235445668bcb280e214c4fc8925286e2ec41f48b9518a635cc5f18a4f837658d24fcc901162e326458c8d51159a3bb482b8853124a50dc1fd8c53061235cc44b8753279226044c195d113ba6312268c7e5149d065ea94865d0cce19ac48f8c0d16b22fe4b39967b295e2ec449187e5165e2ccc50e8ac3238e065c1dc84d129ca2e52268c3f72875065e3358b592a5231843338bf90bd21974b39892316662b0c39b817b1d9e05245988f1d165e29bc4f7891f295e59ec3f28bb118b63034527819716ee3364617837b0fbe004483f81bb0dfe13ac11e419789a254a433580e70fca63c433389133106065cab798592cd25e5449186ad165e36b45378c6109e230f45ac8bf916ee17a400891b0832f039c3f284d1149e54a433598f10cce244cc41891b0972385c356805718c2065c4fc8c3c832f2f2c493819707d25b4cb6549f98cd6199c5978a6f2a9d1346a94866b01ce199c91284e713f213445978a6f2ab127e608c865d0cc62c1c48f866b0cce561c3f298f1160e1f9448d956f310659a4bf0979513f21ab485d94771f2a590c9f749f9960e1f941ce89f92c7d561e48f967aaadf1f943c4555989723184aa7cbf916ee17a43ef90e716b1134632e891b1796198c48f866b0cce249c49183e9107e245c0cb96cb2cc227e4a67890d26921e2208ccc2f0cd62d64630865d0cce19ac331952909ce2fe48c384b90bd23034bbf88ad098a132408c86fb09a22afc5978737238e249c491816d07460fa441f878f0f12242416044d196ee) (ReplayFast.packedGroup 6 0x5f140358b8317290dbe49f862118b63184005836f0cfa198c60f89771892210433c8bf90866521c629436f8c42316c630800b0f720dbc62488410cc6307c27487f31012314ca438bf889d313a433c8dac89d3316c62487550cfa19e497e983500ba598a1b7c9770909055e77084848287316c6308843123e188449186bb185e039c48d96e908fe522433183af0cf21ee43f289891891002e6308c5b06de247c42186450eca303400584e91af1002e5978aa102861d940ab911d111e002c6348643183e1eb4278867d1d251d9633781428c8b055c0a18643068e316c634800b111e19bc4a69489172a0c0433c911d1556420c80f87af15261d9401e96908c87050c0058bb10c860e8c4a6890e8c87050c5d8836f123e316c0ab8c6918c2002c4478be30cfa2d643378679181a2fe47158b770fbe190c84f8b311dfe13a6b7486bb20650dbe0ab8143183e31a4005888f21aa319c780867d127e19bc33c843306de2ec45c18e2b306a420ca378a93043212c4c304433981a349c4bb84e886df0d1c0a18c6718d219e45fc800b127e243c33e8b590cde055c60f8c6117c60dbc48a83b317962b1c5bb8dfb213e28aa1b7c14317c6055c60f800b18ce19f45ac809d127e243c1b5867917f219bc6068b95060239ac1f5824a8287055c60f836f18d2002c4478803123e050c61e8433176219144ab86730cfe3a8c7c08c0c8c8b223c0058c6906de200c48f814308662ec4b398c5b187a148c0ab87930ce64474bf58d79181a2cbc3228a95185e3a8448d82eb00ba5af433f8d2c8867584c10993d70f6214442544143900659cc61e8c6118d2055c1b7880308662ddc4118c5b123e223c44a88930ce644745f197eb1af230345978b2916664ecc5678a95154228e456184b91d4201740a1891b0e1a1c144c289cd104a176439b811d0302031c6a391e505461504841482587465364c1e850d09525a841b08363209200fa386c3a30e621764a6c983d09e212a483b864682874ecc44988950a4630bc8238c2d2902628c34e87330ab222fc022811702861c32411cc611006247c1b78157156e316c5d88673223a5fac48d8d79181a2f2c5978b31061219fc54a8aa115d2281c5ac8ea131da1d8c411882500c23c5255bc80306de31a46178bb118b6148c3c986150c8910ce55b880308ca247c1b7852302ae31a43c98c5b187a2ec4b398673223a19fc322903308652ade2328803123e0dbc0058ab712ae19cc5c1891b2c752ade4018465123e0dbc0ab800b1e02411c81789570ce62e0c33f946c90074354401836f02ae31a4630800b187a319c8238da91a2a19fc5f18b59156e303479c925927192ade339836e9007055c7808c6710060dbc0ab8c610016316c5d890471b5231245bb875510821f4c5c38b951a4e19fc48a8d2e90070dbc6348c610ce630f46068f391b5225dc401831515532454b1e49b5a356395454f48039b521cae33f8b848c8b1bf47e08b0d185a2cbc186830b1542129c322470d931662f49a8445d871a00443ef817f0bd226dc6868ac301ae439c88b805d1cfd0dbe1b7815718d231840058c5b17c62fe461e8c1f0bd21c3422e8b770fbe26d433b8b5902fe00441c6872b1706255c4898c2f208e42fc39a91f518911cae6308bf916ee1f7c0ab85e918b631a4005888f172a200c624908328de13c40f7872a936b2fe422e8b770e1a0dbc5f18bb121320dd463087df05c230f40ab8c1f0bd205fc008809d14e6035448989b518ce3c74b398e8e88bb1c345fc8c3d02ae31842f4836f17c631a4005888f0cee00745ac817f1c562ec4539891305d611749328b9494e7307c780904711191c365fc8c3d02ae307c63085e918d2223c606870d122630bc8238f3924f6429455f8c4915423c7c841470d86de055c634967b12ae2de4341436f82ae31a4630800b111e11941b7870d18b630f46068b77183e22544498a7317f217a43ef897721065e6c63393a309e23bfc5368abd165e14dc7678737152a0044382927f230529ce005815706de59ec68a8dac8e1b0dbc00583b925d659ec3868c6900160ee4975815706de44742328c61111e63545d88c5b17f230f4bf58c0d183e319c5ca8683112a224c2f48eff2746031c5978a9f157a2a54c7687372f6a460a386cc6900160ee4975815706de44746308c5b2cf65fac60698dd18cd0dbe0ab8c6918c2002c33b836f07722fe45ac8c1f25d6319cb39845d172a01fc90e82eb2ad91176633967318c2316c449889502ae307c61e8c69111e55b434682eb21066354ad084f1176207bc04e8fd306020dc41a98705144e262c6a8845c86df002c634867702ae3184447836f21061ebc27881ef0e1a0dac1d183af14e52a4e3c681b3217529ce5fc8c3d16b22ddc60f8bb1172a17a43ef8011013a507453985368e1b002c634888f0cee0dbc84184f102ae31849758c6718b62fe461e8b5916ee307c44a88930bd21f7c008853714da29c45378d5115822bfc83f8d0121161c144c5845da18628921b7cb5917f22ddc6fe8c6918c2002c447801106de312462d8c3d172a17a469383af18ce1eb427885370a9a29b21ddcc1f2eea2ec21b7cc4900160eec68a836f18790eee18a8157187a0dbc4898bb11e020c04529436f9bfa055c6308c670396316c60f889511261d548df91b11d81055e32e836f155211741dd866702ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac73a948918ce12d461e90472c125f1425c870c85d7050c5978aa105d62e0c33c811712ad0bae5d88c1f1c4a19e482342278cfe2d640a18b2f1452246c3338c1f044e0dac1d7839d09d25cd465a8bb0844f19fc5ac8667183e447486a89130332006c3fe8143165e2a8454a8679121e58244ab84b92ade59a444485a1104a153cc798bb0833306646f081991efa0bac4898c5b02862cbc56d83cd12ae3d745e58227183e318486a8843187a2a5432183672b525822175cc5b02862cbc56d8199079a1ffc08b82ea879b1ffc630866f0cf219f4331969717f2307c92e8c5285d7318461781991efa050c5998ac3187a12d44ab8f5d1796089c60f927b1bc22fe2113cc3d18ce199c32e819711c252ba0ccc143165e2b3c62d8c61189206643338bf91c8638020ccc2eb185e002c62d814316622ba46308c4919aa0ecc5948a39165e2b6c5508acf03321fcc691822718ce24fc08bc11700cd089e6308841123e089c5fc8e431b323032113c3b31a463c0460f8c2f0ce619fc33c97eb208e255c71497c5264a2f2a0cccc1f18a649745fc86731b5219fc33c8c0d18ce2d6478d8c3c8287050c606866f0286303461e806703322d641e686730b26190c5fc8c6116ee1f7c2f480110016316c63388431d222bfc537853709e214e425c8c0d044e1f941b38e02844f316c6308c671086191c1b382268c8f620c3c6956f2cd242140ef97952571190e62d8c6118ce210c61e87ff0cba0ecc60f890f06ce3ba44ab45938286019c62d8c6118ce210c61e8b95286e149e7e08a24879b06645ac8c5b18c2050c0338c67187a30340058c49292e30bc1758b770b261f4c42184f91d222bfc57e8acf237e2e541d7854c8333050c3b84067981a19dc0338c53181a380c0058c611226316c3ad8b59079a2ddc617819918790f366d4865d17f2307c7809047273d0666494859280cf244c6178c3d181a316c630800b079a1ee43f987f10fca2ddc5fc8c490bd22104293867716b200443218ae715fe335495888c90ab2155c16982d705ba06645ca8387237e072c5698ad5136e27d403382390352380c322c09b012e32320ccc941075e108c249849b02ba4cf40cc4643981a250433b8b5916ee30f46308acf154246fc5ca83af1ada380c9fc8bb08a4f30f463083cd0fe22fe42f487e518921fcc5bb87b9122630bc62d800b257e2bf45828ae51586245433b8cd525622f2c5ac826104c6155c32e8d01183d0f36489800b079a44a45f18c3d18c2149c6d4865d0cee2fe400e8c1f208e2d642f4817f111a2ec41d38e2b1c420b0cc374527987a31845bb867716b2164c27ccbe30fbe4afc22ec45d16090f3648989411a2619dc6ad8d4d0ce619745d88b5916ee2e5460f8f01208e0c04be28a53154e28bca3781ef0775050e62d81430c8a200c41181178c4222b408b8c530a4e36a41e68c4909f2316c630884118a62ddc3e3800b17c6172490c8b95122a1d945e543cd8a4e36a45bb8621187a3ce46308667183e25dc33f8b59079a092a2e4c9152859149e08b8c530c4222b461e8c6117f25f0c76280db0b9213e64a08d4d1a2a352a08bc621187a3ce44568c5b18c2002c3218c490e562fe408b80db0cd62ddc5ac920d17c625046a68d15172a134427c4117987a17a43108f39115a30bc60f904712ee49ec5f18abf157a2b0454a8aa114ae3c74adc8ea10d361a7425c84c50aae045cab7883f1d22232c29393550296191a395cc610c4230f479c8da90e562aa2321cc3d27562fe46d48b770e562e5432191be8e5736a418a8d270e55208e61e8c61275e319a401c143187a316c63093af21a919160a186210b061914489983b01cd191662d81430b0631243aa8c61108230f4310800b185e22b49d28c6710062ddc32287d917622fe43f88c532d5a092a401c6210b061fccbff46458c4230f479c88ad185e31243aa8c6110821ee45bb87d917f21fc46298645172a24541ce8bcb0eca250433f8d6c8ecb0e745bb8c3d1e7222b4617875518c221045f18f9715fe2bec56790650ef2411c0dd96148c8b2ddc6248edb0c872b4c6998e47214d160e3dc8c3d0c4231843f287ff0ffa314ca5780e716ee2fe44568f392a4217a42c18b951a9617244a0866b07462d6400883871c8e01ac54b8a9b1c2a29c46a0816d0a72466416082fb097222043c745c9987a3ce45fc8b7718c22f8c33585c88b071ee43f287fd01ce548461e8f39115a2fe43ff8b77295e314c62d8c61122a2f2cb568bb10b062f8c8dd85c98efa2d622c1c7ff1219050e3108c5b18c2002c0a190d518ce30bc456836f17c610cc3dc8583122a1f943ff87fd18a62ddca168bf90eb60b8433e8b590b92338ca6f84848b0731240058c6118b64df448a8bcb0eaa390c2648acb15a62b8c6998cd5256218ac13082650b06156435e94a08b930e74a1f86630376307ca238cc91dc110ce31088ad185e19e43318433122a2f2c310836f0cf2198c60f8bf917c624fc62d8c61121e19f41b58b5909d2190c5d897351bf602749ce8a2d0eb6282c629864b09e21eb4c1894050b9239345ca464396b22e0cc008b9516ee0fac54c8991278a0b843ef96c30d7a1ae425d8a1f038e5922274cbcb061252f46714433983e316c624875518c224fc31088ad185e002c5fc977f309a4bf47218acb15a62b8c6e68d33256256e433e869116b2) (ReplayFast.packedGroup 6 0x30345fc80110fee0d9c4d8828d01ae02440358b9526160e74ade938e894f19740898b77079a02c4bf58c6716b22f8c1c68c3d02fe30345fc801117623e040858c5301ce30bc45695f71c2a018448c8c5b0eb6129c25d84c509ce354458592c30616100c66144e7957a2b64a498525298d129e3ad87cd002218ac9ee8a91153634a41858cf113722af4a63979d2b92495a1e6cb5917c62fe4630800b12220dbe17087df187a319cbf5877d12e6314c4298c490fca4832055c38d02fe00444d889ed149a29b455e9131051a035cae4853521ce1ccc02180ab0b76178c4d489ad1302261498682b51f410d9e0588c67181a34a46a892f113e22e545e5891b185e4b0caa492c0854f30f46d98c60851b05fc1c680d4844f2ddc62987cd0022044c61e8c61001617a415c85370f1e29d40dd8da6822719bc606822718c202c463389490cf22fe43938b770cc619f460f911d16b2044c62980e70f9a0bac61786bb051a2e545c1839d0fee50fc624977f03761d4c7a9428d98c202c463386bb09f61f34008836f1c922f8c5488d2931ee33c48bc88f72729044e5bb867917f219f45ac80110cc6447460f8c0d044e31840588c670fd6042c5ca984f00d60e1ca3784a715262a6c54a84b9137235045979191231a02745d8985304322f8cc3084012262044c24e81bb038e4394366883f1255089e33c8bf916ee22ec00582a7189224446338367129a2f8c331866f0cfa242488e8c0d16b20a3484f8a97094e0f343c484b9044e18aa253cc1f172a51bc6b184b915250a365f1828d2d6d10cea8e8926879b0d9c4a68be31176002c1538c491222319c33c8bf916ee20fc15c886f122e1f9433e82bb185e2d6460686bb213e4e821dfcc0d123601ac6ec8c2e86cf19bc1b342eb9762307c17588f511f24a5a1b3c6630cf22fe433e8b591176002c1538c4912222ddc60f911d06ce2f8c1e68bb12d6e02743f293df213e0efc5518e6328090f3660f8bf9181a2d645bb828d0fca2e0ca37909f172a2a4c54b84b91ac50a365ac8b77223a307c5fc8c0d18ce314c07384fb185e1aec1468b95073a513ca1f938f037602446e58dd30c950d9e88e8c1f0cf22fe4606867d16b22ddc45d800b054e31244888c6706ce344c1d187e518a6039c27d8c2f0d760dbc5ca944f20164e3ca5d80912d06192ca678d4f153d0dbe35d83a3070e4a447248bcb152236546e68f5086cf447460f867917f2303433e8b59054e31245bb87df05d6314c3f28dfe85d7307c5d8809d09f607ec7309245154e23dc51783ba854f22ec00598430cf222ec5fc800b0cde30343318c1f292a089e35d95c2835f303448d969b2929065e48c800a82af319c0a1c0b11222002a08bd1ab094e1a6a005cc6118b6050c5978acf00c62e540ab891300162fe46d48b77237e31243fe8679022d002e0ab891300c62e540a18b2f159e316c63081af16ee46fc624800b0fca065a005cc5b02862cbc63081af16ee1f7c5988f1d15b6002c629925d183e089c95f84e6844f06bc5bb8c6102862cbc56d8c5b18a659f45d8925d183e2b3c0318b95237e31240ab8d150cc6160c70141af835e055c0318b9502862cbc5678c5b18c231246d78e4305d506be0ab89130ffe065e08b8157122610cc912415780c62e540a18b2f15b62a5462d8c6118ce019c0ab8c1f032e30340d78daf24ba314c3f28227045e2f8c200867d16b20e0c5cf422f929a407a113c7e50a46307c5ca946f152619f425c8d6316b106be9be806683334ccc58e8b58832f19bc03341578cc6019e62d8c6118ce210c0318b9502862ccc5618b3115d23c745978a95001630f40338bf909d23de42f487df18a6232c5bb8157181a5fac89c8ecf033219ac4708b59032e48e45124199981a30f460f9609208e520448d81af17960a9c1558f2282af019c005814316623c7462d8c6118ce210c5fc84e90fbe2ddc61e8f7918a617a446582d30f72018c5ca8b2f1452188432e86771c062d6400e8ea717626124180922706e20d4c0f7825b0772446c71d406780c62e540a18b2f152a19ccbf5867f0cce5f1a031c14316662b0c5948a3916622ba478e8b2f13662b3c62d8c61001606645bb81571892210466a92b10fa6019c63383cd27722cdc0dd81c1039212842c08fb31796098c1138c3d09d2409c4628bf9046208bc2f080630c4233743a7921280c730f46338c0d2fd6018c33f95c916b1089e33786792efd019e62d8157189231840a18b2f159e019c113939117f1089e33c8067922a2f2c0058c5b02862cc45748c6102ae312466a8261122630bc95885590aaa099483a819916ee1d544208b29147230f403387d90d622fe48f08667208d055e0cc8b7702862cc478e8b2f15b6316c630800b044e2fe43ef836702ae0dbc61e85831a4e4afa1b7c3670c42002c62d8143165e2b6c5988f1d03322ddc1138bf902ae244c45689ef18c210cc1b7867d0fca2f8c2e48b59073a45eca1f415798c21f7c6338843079a13a4a4481570a7d13a62748c6086cf31840cc8b77044e2fe43ef814316623c7462d800b181a0d9c63388430cde13a67488c3c879b31847578be286cf3034175c66f00cd089e339867f16b21ff40a18b3315862cbc606822701ce199c33c8c1f187a045cbf5904714b5089e60681990cfe2d643fe814316662b0c5978aa1152a089c4568667183e)) (q (ReplayFast.packedGroup 6 0x12e4058894b30a6319c7d5810d155e12a422b8ff5114e11e416294cf005e18d42b285a884733124629875317f2307c606911d2efe12cc0778a9e84670ebc062800b17f231846248c1f12221614633410796b22fe461e823300b61f9400581070d0508ce60f8c530f9a0bac8a98c61001624a4ae1410581362e541d48b59022630f45fc80ab183e2ddc5f1817f0286319c082823318a63bcc61780e70576245c03187f7046b2214439423380b61f94630800b06de041e15d8f3c820b044c0a18c6701362e541d48b5901562ddc6248e09020a041c1038c6110a61172083c1130156026c5ca814316ee382463383a916b22f8c61e817f17f2307c6298ef305d630bc48b8608820b319c60f8bf9187a303488e912f2fd62a443a18dcd021612ca04dcb7717f20ea45ac8011022630f40558315070e026c606911d309e01ac0828be302fe385479c89132fd5041688e8c0d183e2fe461e897718ce360c5488dcd0966483c273409b96ee0ea45ac838717f2004408980ab183e08e40058c5b0162319c04d8c491c1240840e5821715962b4c56a8c99136e27d46a0823d05a608cc4a58aaf013a0c0465a80d5065610dc860409b8472002c0588b7707522d641c3831517f200440898c3d0156307c3fb809b020a20fc442823322a62ec43218ec3013a28b462989b7141651bc06a80d327f22a4c0b6805d185e18cc083963c8467319c5bb8387062a004461e8be302fe10046488b2f16662cd44d98ac312ea4544ac28a850556029c1e6409b8472002c3fb80b118ce316c5bb83a916b20e1c5fc8011022630f40558c1f13da27ac4f989711aa232644db8ac314a2190c8a98be302fe1004648828d1fde4544ac28a85109e214404d82ab1319041611c800b0fee02c46338c5b16ee0ea45ac8387062a2fe40088113187a02ac60f8233166a2b8453a85c118a6416cab7946f21ca12e426e81ef036606ec29981e9046a09dc14b95151f1a252c0828fef17c6050464882d52891170600587f718b6004460f87cd09f63b8417585370a6a223c8a985d909722f8c4768f6105a65a92119c23900161fdc0588c6716ee0ea45ac8387062a2fe40088113187a02ac60f89b91a8228bc4ba864322a62f8c0bf84010b92561454282ab0466314c3e680a722820f32119c38702fe56142008a8505560c54008956f0b8212e4119853319e60f32321cb7707522d641c383150156307c5fc8bb11d8602741808c53146e0d4a2e4ca6b19e229b46a0823900161fdc0588c6716ee0ea45ac8387062a02ac08985c92ade51bc87284dd036606ec54181e919e60a5c5e58f8d020a41a448d8a2508b6411c78084b52a6517264ba89b9001602c46338c5b062a2ddc5fc83a916b200440898c3d0156307c62987cd05d63b84ae380a722a6226c1e68be284730c5411c45c18fca51bc3c581ef2799164e17c802d178d11765fc8c3d16ee2f8c22e8b108b0b214c292c9172ad90f36200828d2032026c04e844c875319dc05583a9018e044c2928be3079a002c2c1c9110b0330f45fc8c6109a2447460697eb12ae17043a143cd81562fe40898c3d0162129c3f5810b18ce5fac1e64525818e02ac5fc8113187a139c4a58a81094d139e88e8c0d183e2fe461e8c61001617a42928c672fd61d0c2c084d189a230321d4c0ab17f2044c61e8677181a0ea42738c610b061342273c94b09cd160e88e8c0d183e2fe461e8c61001617a42928c672fd61d0c2c0c7e527462af4767853f922e411a292c977122631248528c2e89cf307c5fc8c3d0162454c633912f1522373454084b398a6039ca6a43a997c619dc60680c701562fe40898c3d096631841d484d19e9e314a1d4c113018e19dc5f184b300160ea45bb9843187a2fe463085e90fbe2f8c606891f0d8a255c9ef8c492efe214c7f09856896702ac5fc8113187a02c463397eb094e1fac98583cd972a10041e68b9501562fe40898a951b5e582425c8a9328dd129e0588c671176303460f8c5301ce30bc98893d9153d120e00584339222255a055c66b01550f3659789268473044c25941878c56046648b88ac8157050c32e80ab062a044c08c8bb106025fe46068b5900d62ddc1bd97eb18ce30f4113891b032e30bc120923903762a542c28b2f124620fc8728186844f129c5e540ab823202ac32e8c0d02262ddc5ca8433115a089c1d78bf9287a252c83c8c491c12314c8ac8753179610446d142278cba2e5421988ad185e02ac1d781191762044cbf58c0d187a2fe45ac800b230e1d0c25c944f12322f2c184822709a255bc436886f19ca4aacb69422780162ddc63087df17620dec0088113187a314c24181fb0f1e089c0dd84f1047235fc4f980911586535c32b41198cba044cbf58c67015630345bb83cd2efe454c00584e7172a10cc08c44e798ce2d6418a838700d624645e58ce3094f0fdc8db43cd8cba044cbf58c67015630345bb8bf916b200441e689b109ce129c5ca44e787460e1c03580d30c62024454a8d95165e603a253c0ab0746197408997eb181a30f45fc8b77086630bc45691870c56454c4a59079152e3124629943f196e527a219c0e7122e042c03143cd9a523544318805d00d610cc5ca40ab8cba30340898c3d17f22d6431e8b7717c60f340588c672fd6129c1a384e718923824bbf83670155139e08980b12fd62ddc1c68c3d02fe) (ReplayFast.packedGroup 6 0x54dc3f387dd071e0b8455c878d163e2c8459181bb1e3a2b0c7578f490702225481f83ed03390ebe91e8c49073a30344888c5b062a2f8c49d883f075e1f0c3ee953716ee1e1ca93834318da0f3602e8d3a875f23fc58c8b1f1a523c744b8862d00ba0cfc1a1836b037607945bb82e122c23abc11b8c53111e07bca5943a998b63124291857d10fe1384c868c5318b21f0c63c875b1a4a3c5c58b8a05093e0c3c1889066873b138c31c863b010e35746b4893a858b244c5f18c6518c21f3c16289111bda1d9cb358c5b181a319463087cf185e148c61e88ff05aa2c6458f8b171642295c5728dcd15860e743c9865b183e411c6e398a3236a0e8e28290ad09990e7656e8f1d18b61d54630884118a631647b296312056438466a98d7118e128490994150e9d0b166328c610f9e24545e58913185e0aec61e88ff0d62183c58c8f171a5218b4162906a87031c046ea437b8a0616d42dd869a86df1d64175c30f14090b562f088930f750b162618b2312ea2c7c78e88410f9e1d5474e81bb17c6017431398e706120c3c188834306822ec44af83e906d60e6485b82eb2b1e5d9a15dc91517962f8c6328b952e42240c58c8a1b1ca206ec4888c5b122a30f45ca963d18ca5c8467182bb181a2f2c5f183eb18c20b1462487cf18fe4d843aa91db16322c8425c8a5900ba2b0cadd92750d5e3c0432d865f2a862d62162cc5b04461d9c4898c2f058a1fa43c6878b0972138c41f8d5d17f204543ed85e9243e240491082d905be2c8c6bb889312ea43dc05c93550d66275a162cc5b07d6314c62c87c329e653c458c8b1f0c3a186c50d8f1d15ba635cb1892d512b50aee1118bcb17c60fac6328c6112064a2c58c8b1f16b2286c78e8add1ca20cb403282bb18920b1462987c305aa244462d8c5929e2635c867980285ab0684654906a858b2f2c5f183eb1632286c196806503762c8c4ba90f7162e326458f8f1d0c421fa4488878b18b620fc17582c50ec60684bac80b7223a4b3c5d842c599320b5416242eb964625d46bb82d925a610ec44a826313890b564af912b14d10b163c9822313ca322c10285e1112602dc4658bb105a60e94109825485772f8c5e58c6512062c6450d90f51ca22b343b38ca1122259aa151c969130626fc4b184a1254d08e639885e1142a1a6a103c4b52cdd067eb5086ab06c5066608f812301ad065e6b38bca822f0a749054113ab9e2e0a055d49b1d79026e08b800b122202ac04d87fd022e002c0cb878b0376044c3398b7718ce5fac0cc8b950cfe2d641c38d9b253d066604d81170016245c33f8113013602ac3398c0d0ffa065c3c484d709c21e2c0f3802f03be4aac63397eb097222b43158a95165e249c1f496d3299e06620cbc113013602ac08b800b0ce630343fe8c3d107e0ae443589170cfe319cbf588ad16b24e943338b2f1666307c8238a9515422b0c6c196092f8a2e5425c8b830e1a255a08bc09b0ce6044c04d80ab022e2e540cb8be300b602c461e97eb01ce067c33f8b590cce05fc82383671bd1067e04d867f0226026c0558117172a065c02d80e70333199c08641978ffa342208bc0b118ce02ac04d811316ee045c5f191530cfe199c3398bb114fe2d6460f8c0d2fd60c040358caf2232411c1fb8f70822f02c4633809b0a46044c20086732fd638cc0cc8b2e820f245c25a40ab813619cc083811318922ddc0558b950136055c62987c1181a30f40738f39115a30bc3a981cb0cfe2d64333838728b201ac91c8f53183e411c1838dcf15222a5c54d8a950996130c7c7850119e2373465b897113724cac996410796ee31240558b950396026c2918113187a1e4c0838be30702065c0588c67080208e460697eb161238ccb1e88f9060e0c145978b29123611845508a39185e19ac60f9047022d065e0058911020e02ac29041078136199c04d867f183e2ddc62480ab172a072c04d8113187a2d641c38107016219cc6338c0d223a51646c18ce306022a4448d8bb11b9a30bc1d18f931b29041e5ac800b122231845bb80ab172a0e1c6248c6715ea065c5e541059e3630ba055cc490136044c5bb80ab0fe219fc5ac8667183e041473a83af1a12319c3398c6110a63034bf587d312462cbc5988a951e3a3a84b04805d00d20184151819f283e494c3d7888f2365041604d80ab0fe2044c082930b09062e0a082c09b015619fc089810d020a018c10390d4820b044c04d867f122e0432055c09b0cce026c33f80ab020e044c082810c847319cc04d410d96b2307c5d88be3187a411c7808a9d201a34ba083c0ab17c6312462987530136044c61e839d020e050c6338673181a44740738f390cfe3aec8238b59157a3b52083c667013502ae04d8667013619fc04d811318922ddc62987c10ea62d640558bb106f607ec3398c1f013a30f41d78c53181a44740738f39248a411ca178d2914b239bcbc98411179502ae1d7809b015648146b08673283e1c7a082c09b0ce6039a05fc917001502ae1d78457015652ec05f40ab875e0d949c78673283d026e0898b7717f202ac1d48b5901362e5408283af020e3124704823318a61d4c175810d14d633c474581ef19ee48148f88457017f02fcbbe410d81362e545bb8bf9022602ac1d48105020e38245ac823318a60bac61e83af0472643c1a38c490ea6307c27d8011162a14dc29a8c610bb2))) (q (q (ReplayFast.packedGroup 6 0x254409583ad09d612e43c4878f07520b0427cc3e9040d13ae33496088943354418a82ba84a32af458c8731118223fa0fecd511db1041e6328c3d17f231848e98b1f14e217a43ed819d12a203946339673020e12e429c853116422b0c56e8b1914ae286c624885b1086216441f846504a2248476b87370b76052408f8e4f130625a453b898b13ba27340c0801116ee245c61784a10f161fa462981fd09ea0744864895d0aba644c35080f5081512866a881e5057724640cb425198ce0394b398c6118ca2fe48e98b191aa2245c103410798ce216c42c883f020e30f46328bf923a62c845618b1f14e225c458c8d510bd21f6c6248c6708ca3b5c39b816d0292249c1f4811f130625a452f89cd03020aec60687db0f121e3c0dd825116ee004481885370b7613aa15dcc490c423fc43c4878f00222ddc128c2510f690396624819d18c20aec0728c6718ca322423cc8ff120631e43dc87dd18a62ddc6958fa52d25039662482bb096a03945fc83a90f12245c16284b5122e166c62d84a118920aecbf586af01ca2fe432d8c1f096a319c61e86c90d6a31946308f7108f2314c3e18c790eb62c6458f8d5115ca2b7486188292d763b8c53b85b50ab511e662483a90f1a246c33a863b18ca1e4cc4f847904463b7cb1e44a1afd6312415d86af096a03945fc867516b20ea431d8c6718ca31844478da10f1a245c62c9755058a166cc4f8479249e2c646a8891b0f5e11fc0d9964088f32d64a9b838b24f23dc2235c8ff1a3e233a072cc492fd60aec35784b50c76319c61e86c90d961b144a8819d08ca319463087db0bd223fc58c8b1f1aa23c745388e8f09d20ab4235802d124a0fa41418fcb1306088c52f8ff100222d6407280e305f511ae6308c650fb6319c35788ff163e3c7474785e90c761b2436586c5122e0b4c6328c610fb623fc58f8a71163235446248c67058a49844928b7707d20a0c4c18a5f1fe200445ac80e501c6126a162c7892cd2222215dcc6518c230f425c82bb096a5fac3c084e317f21f6c2f488ff163e3c7453884e90a6213c444789170f5a316215dcc67033a31946309651056f12e46bb82b709c6474c5fc42b79aee2a54606960923a618c447f890318f22fe402e87dd18a62ddcb5e95012d2506766328c6117c6067415b8bf905760b14624846b09c65fac6bc8b2f1aee240c47f8c7918f60dac1c787b918a62ec4c8a8b7688d7319c6328c3d08d62c646a893cb0a4d11ae4818c79070a0e3ca9b42c5833a0aec6338be318ca485458c8d512796149c61e42bb856e06746338c612ce6319c429885b10b220fc5fc8be318ca0aec48b82c487531f9c06f42c5afd630346248c6717c630bc4568e4b172a0b143dc87dd243a2dda162c8ff0a923c5c58c83f1080a34a452b8e4f13064b044dd8a5f254e128426742bb98ce214c624885b10b220fc6328c3d09c60324a888da10f1e314c5bb87b901be06ec63c838f05c230bc25a8b1f1642517c78e89711586101411b862903f2486c2f0903f0e02399215bc19d18ce2f8c6328c61187a148c3ed88ff16422b0c15d8c49075220fcb39846b172a0adcbec878f185e12d425c8ed72a860b148238cf916b10ade61e87db11fe2c7c4b88f1d17c606ec0f28b77071e0b8495f8237056e245c633885b1086216461e87db11fe2c845618c2f096a3b5c31487010dfe504a235cc6511fe2c6450d8d5118ce0e1420082072d3a319447f8b191aa2319c20097d9040d0ea6632819d18c21f6c47f8b191aa2319c5f183a919222e521d4c2bb1892319461e819d18c21f6c47f8b1f1e3a148c5888b191aa2319c7e08c2f24c2621415d8c4918ca30f40ce8c610fb623fc58f8f1d0a462c440f28b191aa2319c7e08c2f24c23a3c1698b2115862c5c64c8be3003a2d6412b825d02fe550c0f78399054e1b2c3648bb1278e4d540a9815527c10aee61e8c65033a31843ed88ff1632354463385230ece2f8c2f48b1f1e3a214c27495a71d1e0b6416f82bb2efe131c25c8b21158626dc64889251c6a2e54235812708da1abc72782a7116618ec88a865f00ba054c0688b588577214c3ed88ff163e29c458c8d51159a39b429887771e8e1dfc2de8759114632440e789e115f106764ac8c6518c230f448a82bb033a2fe41d4876708f23034bbf82c5230111e661e8c65033a2fe46308959122a0aec1d4954116422b0c58f8f1d16322b343b387db122624446178c5b2cd621049e084c7162206ec23c943916b111e65f18c6117f230f474782df02fe550c15386b70e02445472743a997962f8c62489111226316c61783a908f25d542908c0d0c720ebc31d8b59010e13e46ae8f3b16ed14863ad87db0d62183c8e982c51a4a3b5c9a58b1f0e020c3c188915505b2495a23ccc2f189217a418a9537071e569c7598845108e2c6458f8b1714ae3c744b88a712436440440c881b16b20ebc6068f39115a0b1450286a1097611761879074875f18e4042863a8753244c61784b9058a303431c84e5247a0e7649d9371010e3572162c6b121f5067615d8315122a2f2c5f1895918ca318461e8523122630bc1628c491222316c1ce8c0d1e7222b41d4923d075e1bdc08a813b08ba314c0ce84b926de3c5cc678c8e833b314c624819d107e643222ec7c318f21d6cbaa8f17163e2c5c5028d251e3a0c3c188849f2286419a0cecc4918a6) (ReplayFast.packedGroup 6 0x1ffc48787450c6a2c1c06298cf0dce002c03b895688f304ec47e847903ce1b940178c4f0b4e168c072817b0f1111e61b5833d081f4ddcbec43a985e24e1c9bb8ce529c25f62178c36b067d0ade5d8837d16ed08e63c088fd06d60c541c583892e425a4c5ac8b7704723034a7a86e30dae09460f18cdb01c908e63c084b911fa1abc11c8c4f0cca078cbdd82f1183e09545fc93e904261f2462942398c42168c25c8c6701ca1be417b813d026e1244254844f179647a405986690e32438c70b417b8fc6037a0b8c31f1849053e694862b14b2163c8de41198fde037a083c5e10dfe1cc207dcc6518c21f3c47f8b2115862c6456680e5033a30f464b8777037612e407d81070bb217a42f08bf9029e04645ca84232d822d640bd873302e2196c4cb417198ca31843e788ff16422b0c61e819d01ca2c6469484232d822d640bd87330df626dc58f8add0ece3034034862d223a05c419e836b075603444068091106d05c62788513067a0eac1cb8b1282332fe463287cf11fe2c844db8b191a5230f40e581c502e2130cbd38f912272257c60f897b002e04640c3c66916b104660bd811882e32fe460691810cb61a3401187cf11fe2c845618b171b9a2c7c61e8c1f208e371c8da8733074613340b8902b1381041e6328c61020e053e35b9180820f1f3c47f8b1f1e3a231423582ad00422c645668c9703762c845618d2908ca1cdc398817b02e24f1c5ac80371916284c1718e9b03822e5421183ad068a0214739912b181903ee6308c650f9e23fc58c8acd192e06ec3bb8b2115862c5c64c8b1f1e3a06742328c3d01f600942be858d0982161c87098a30e6e11ac9e38149055a460c4c7803714260b8c74d81c1072608945ca89632c6e2ec4186809506a503ee6328c610f9e23fc58c8acd0eee325c58f8f1d01ca06742328c3d01f6072c0e281cd2992393c4c185e912fa005c0838c0d1942433c1838a5882330e2c06b41078bd22fe44c18a5f09721f3c47f8b171b9a1884266849f0232017484887cf11fe2c844db8b171b9a0e2c0834119a4ea30bc6e39080820f17a45fc80d70e5a46d484040fb98c231943e788ff16322b3464b81bb0eee2c5c6e680e5033a30f45ca842301f658d45d88107094612f424f8bf92c2e2d6432d8e61183d041e0dd84232c6a2ec431087cf11fe2c5c64c810706d60eac1d68b7716b207249948983061a025452f8353099a0894b6c41078376108c19e40fb81ca2e540ce842318c231943e788ff16322b3464b81bb01f60724a198b7681f71f3c47f8b19159a1ddc60684c3172a108c64b81bb163e3c7451a891f08ca30f47278983130e260451f840f01f6296430990cf2652068c5bb94c907565c7c2f08db717622f2cae883d681f74d9419e8397176103966308c670192214c0728b191aa203ecbf58d7881f731840ce80c901ca2c845618b1f1e3a2c6450d8d51159a319c4298c650f9e119461e80fb17f217a42748107172a094408c95c11d363a1ca6441198f9e214c74782ad0ea61d5471a8f4d0d92393c4b48fcb15de499c4e681cb1146644c01993c7030236ca083cc6718c20324429819d01ca2c7c78e8c650f9e03ec5fc84e9187a3a3c58c8d511f8230bc59089b714e22b3408381190c7a0ab463085e918ce214c3e7876708ca57043bb8e87050212f432f8b59029e2f2c85990c31f96298c1c9823113f214dc3c985bd0a0d053e0dd84111b6e0d0c1b583ab072e01745bb8bb1046235f406b809502f64ca2083cc6718c2032442980e518ca1f3c07d8b19159a041c3bb84b91cba22ca083cc3d18ce3184064885301ca2c646a88fc1023230ba07dcc6718c203244298c3d033a039458c8d511f82188459089b7162e373458f8f1d159a2c8c63287cf0a46041c18a865b183e061c47a88f70eb21d4c3ab8e35124a1abc36586c90cea2d6411c877f1f3612e452e8a610c7626ec933802700ba025c1fc89930c92053c07d4239850e5c2472783932652298c04b97cb2545061e60f852310a618843e784652b821ddc25c867516b238d449286af0d961b24143863b1c9e260c0c3805d14be0e4c0e084cd1d0a46d499593c70e52262c16b846a82331d548b6410798c203240728b19187a319c63088531aa22e542918621159a31943e78119039a08e4083425188121b2c496423990a64a4a0c3c6c91306532452f87292afd046674e877f124624943ab86cb0d92101c7e44107959a319c630885318ca1f3c3b38c5b2cd64ee43aa8eb481cb31943e788fe819331946308c4901ca20fc08381190192314c0c38d7718f1061e41f8da107520324629865b096a30bc6338c65187a307c8238f011f1e31e45568abf10b6210c42c83d10eba08e208cc1071892319c072967318c2216c42c883f033a319461e8c0d2fd6094455f8aff165e061c15b8b19163e34a456e847902321f9c1d48c53185e22b410392c10e0218ac09189831302297ca3484a48233303441f87890972046478b44798f721f745bb921d05750ade47f890318f21ee43ee836b18a62ddca728197264a5a4a128cd77056e11e20c3cc3d18c231940728c0d2fd609446948c672ce6041c42d8859107e1cc439988c1117a05b447f8b1f1e3a2b742508b950a422d64be9898314be061c252c523189212e4bd4990d094a127c3cd8c528a433544694819d01ca319c0838c49107e)) (q (ReplayFast.packedGroup 6 0x3032033c06708fe022404d447f81ce08be0338c4914363544581867716b219bc61e86211c0611fc04d40679436247c25a809b22b654a460f822f01ce19bc33b8c3d16b2245c033847f941e59e45d88cf31d9a06ec2078be2845f12d48ad9529183e026c3ff8a1b1aa20fdc48f8303062a0f24117866f0cee30f45ac852117623b345f193d3122e11fa290d85f013508be04d8c0d2fd619f41178fd0896b0fdc25a44e98ba224f225acd511a52247c61782070cde198c33e8c0d0d765f1a250c03101f1103e40283b905ee19dc339981484a31fbc9cb42278eda47520cbc4a3220d053e6068c670d76039445d88608213133c856850481bf510c96f90b4818b13c4950405b818a037c5d8805b0d5e02c4633814f181a039c084891b172a2f2c0cb867d0cfe19acbbf91e8832f2e540588c671236338c6068b5900d60dc41134089922e02220a7c0df0dae197460f8c3d1762026c9e98be30162319c34686771c1d037e04d805b074e031440281d501ce53d433b867316b2007450798911729031602d88df0135016e35780c500b6244c06f814f013660043a280bf12362f2c04d8c6722a60ea45ca81971b36094459781bb0cd619dc54a91272c110ea61d394e484a32d6404d8315141e18fa0a7c14f1226319402d80c50d5e319c4818b191aa2246c0cb892703ca0fa4b8f414f818a244c6338c65029e240c58c8d5101be016c357892707d20944606891b18ce2f2cb1e89f117c60e5c19f805d096909464898c67029e1abc0628c6504a2240c58c8d51124e0fa406f94f51236103cb1e42519226319463380c50d5e38dc1d4414f96ee31944898c670d5e246c5e58251172a0fdc25080df1226319c06286af09d2053a28ec7dd18c112865ca8c651c962f8a233c3f128bd08e66ee8c1e829f31843ee945e81bf244c63380c50d5e037c3f287e30fd2319463080e516ee2ae41288b191aa2246c0cb405b80b6037c0a790d481bf037c11c809a881f079c63e8790829f053c02d8c53081e02fc630891f018a1abc63280e51906313c58c81e31aa20ea4bec440f98c20314357809b16ee319455c8b191aa23bfc8b6414f80b6314c5d880c50d5e22ec2078c65029e2e54bef8c4f29ea30f4606890316322c7c58b8d291aa225c456e8c9907523714bec878916ee06ec25c87cb03f608dca30862b286223d447c91090f3a1e7c07083530b7a0544233414f80b6103c0a78c64881f026c28e80e6829f053c18a84e9081e1284606440f862a053c2748c3d17621a3420744e9818a1abc62786d9129e0bd443c88eb11e6403c3a48903163235440cb88db2e9e00fa0a7c315123e016c06286af17c610040a780e709d23192252c7cb16ed053e02d8c53176253d43718fb10a3a336c5fc809b16ee06ec63287cd1f0d016e5d880c50d5e053c02d8c6512261294274cb9518ce2f8c481914916310d1633d8bf880b7026c3ff805b319a02fa02dcbe301361ffc3738c6700b62e542008301018a1abc61e80bf09d214746068f81161219fc1a281bb19b223443c684b10f591476a7a86e3311d13a602d809b0ffe1b9c63388d91f023034c3594f480b7026c3ff86e704a258bc02d8956829f053c48984a52cda026a252cc6504a203143578c6701ca1f8cbef94f512062c646948d5107525f643c498cf03be12e4b048e11207a144c70b4251818a1abc62786db0dba079c63397d9107e245c442800b18ca05ee71b8922829f2ec45ca830104a2244c3f184c118ca05ec36b98cd181a053c5bb417b84a213045ca89130fc605ec5ac80c50d5e1294606806b096913069e9809a896b319c6328903163234a46a893d10c61129612887e3094353d43718cdb03c65882128c17b16b22ec45ca830104a2128437094f501ca19cc04d87ff0772007480144a1972a2ec4180817b16b203143578c0d00d6244c23ccc671236089a128c6db0dae319c1288c650a3a026a128cc0d0d1a4a2c1fb8a24829f319c06286af189e253c13b82f510f223ac47992f9114a236c3008c5b17962fe41fb8eb3163234a46a88a1b227224ac67990f5029e213c86b417b9762094404d8c6516ee05ec63087dd2bd62c646a884791226039223ccb950d5e1a3436d8c671de228920bdc251013605ecb108c4f129e0bd443c8f0c875320fc49142518fd20ea437094f50dc61b5c33b825087530ea46328c0d0fd203143738c6708f25eec6278c3d01ca240c03a8b191bc64e8c60f44798fd21b9c63383a918ca2e543578bf908f23184783916c88f30ea43f486e718ce3194606868d319a30f4207d29b14490ea633e867f0cd64f4c27342398ffe037a062c0c5172a0bc41b583a9122e08e4632800b110a43c49ef93d311a22f8c715836d176108e61d480c5172a0e2c5ac82f111fa4984b499721122e316c2d39377107e0dac3738239189e53d42074239818a2e5417888fd24c21b9c11c9668881f303463388fd0d5e30f407286f912460bdc09b8b2f092235dc22782ff11fe2f2c62987c90eb62fe4bd5866922390ea60628b9505e21abcbec81e30dca313ca7a8c67068a319493082390f110d1660697d903c607640dd8b95195a246c25c8bcb19c60fdc0cb8b2f152a2874b04980d21b90bc604d8b7707123192062c36b018a0d140f381e50dca313c04d80e502f60bc41d4937727590d162078344818b0dac23c8c650136) (ReplayFast.packedGroup 6 0xfdc1818c3d1a3a50dc49382890b2225a411789bf14b203e4028800103465c62022c08918c20bdc08d806718ca012451a8303062a253c022836b07165a4c5ac82bd095210dc11396b91b6a04640d1827b185e03d42504045829a312450d83f706060cb42998b5900d630340448c61009206ec6a8806718ca12d400e852117621fec17b825703de2fe4255872702362b9432c8c1f013a50745178b232b96314c24090e518b620fc49580450386069c0d18a59105e1a54af04045809206ec0448c61029a31243fd82f707ee35440338c6514360c0c19684b50a66007412b8b5917f207bc2908bb100d6303432c8c1f013a50745178b232b96314c108894f19b6064c25580eb0f1a18cc02e813f03b200fc0a090e5107e24ac2408c5b145a282c8fb8045023628d41b98ccf004a4cbc34a98e08a670224630814d07ee01240dd8a1b06060cb425a8bf90236088c51a8d29248610dcb5c81a304f60744338866513be303488e93e3130d05361fb80490376019c632808918c2286c181832d096a2fe42558045129e0bdc08d81cd038a1f54250814d16b20edc921822704aa10dc25481ef14f22ec20a6c30300ce01240448c610236071450d83f7065a12ac02281cd094206ec63284b505ee031c035801d029a303225ac2f7100e51945ac806b0cda3032255ca1b07ee0c0c196811b011231840338c65009228d41ec96e5086e068c13d924316b247cc0358c0d094219b421b924305ee06ec00e814d84ba0e7c0a68bb08943088c56687b902321fec40387ef185e31245fc8c53203a2bac7438ca286e719b417b8c65029b2b245ac809d044606ec5fc801d04ae07bca0e8a2d145e282c59191f7120a25743ea980282370224630806718ca28d450d8d5107ee0c0c18a89272166046c7f28c3d07b20e2cb909693086e0af45ac40f99aa20fdc4938049146a5ae46da81a30d2a01460248d51286e0a241fb89270b22261c4ff898313ba25a44df8a3506060744738971700a203e4018814d0b810cc618180491aa20fdc49394370b2208bc52c82890e4e286c196862522be01246a8943705120fdc4938591096a51f2176c6cd0c4a14cc4c1427f81d219ec00f4227832a5d8c0ecc5f9201e23c48089377262d012650d830307ee0cc47aa8089146a3544a1b89270b2204942508767009207644b49363137e268c2f0838b14b2207c1eb83dd029a01142ad80f883b3019c6328a1b06060fdc6a88927146a45c40ec980d0d8a10dc1138f55071239445bb827f16b210dca6282bd17c509fe1c48b7706e60bb20ecca1b06060fdc1988a351aa250dc13f83dd008a03ac8b8814d086e21442508927024a20fc113805d1eaa247c2f083891ca20dcc1c58b7700e2267c4dd80f90d1a34740ec82ed97462e6492196fa83b307645a28bcf1fb60af617b894f225907663fd83c90f161e240ec84dd2d1e5b3c92a8b4b16a22d04a82894f057901262508a1b06060fdc1988d51124e0494a1b82271eaa02240338a350c4a0124176885104fe45c41ee814d0d2a03e44de89a100e20e2c62b891718550bb602486250ece04943578591107e01741b5896926c6268c40b8071018e0e2c1b88383070e30245d68bdf16e60bdc3fd863b09ba1394271801d1f9e0bb412e933503c607644a7802f20861a24b8895f12d1d128650d830307ee0cc46a88927024a3d5403384a10c4a01242e484ab00e117266a883f7124e50dc2c889a312d2482462444a194360c0c1fb83311aa2249c09294370b223d540338a5909420e2c02f8c450b0f499cb9844a186063544a1b9021102e286c1fb8331094231222add2c300e112866a883f7124e0494a1b8591146a0c0c904920712d2261c4df89a313fe52fcb8b86bb0941089e630808980ce28d450d8d5107ee0c0ca1b89271fba3d342c880890c42156c36082271eaa0cc44b48987134627fca5f84ab87163192113c55b146a35441fb80671fba3d3449394370b221b044c389ff0b0e03d434a89df12d2268c044862114360c0c18a8a59044e088c63280a705e21f748a5832d157212ac0cb94bf163e19b4538918517f1156e04486211aa20fdc49394370b223d3450d83150bc2156c1118389014e3f94393915e8ab717842ad8d51286e214c1fb89271e9a3f7451a85c88bc3019c632408980ce319404485e1181917262e4811b2dca161c0d192b713f517266a8943710a60fdc49385911e9a3f7451a830312d2261c11789bf13be27fc52c81d10b0e01442e445e18ab63544a1b885307ee249c2c88f4d1fba28d450d83031db2444c4c389bb13ee277c2c384a1065a0e240e880010b93068cb8d44a19aa23b641fb8927286e28d4181862500ca296407c814d0941156e6a883f7124e50dc2c88f4d1fba28d450d8303062a3d54198836b07120e2c0928b7712d2261c4c189bf134627fca5f862500ca296425084372d263e649738c5289435ae46da84a1227902266a883f7011112d66a883f7124e1b04a1b8591146a0c0c25a855a8b834764b5c458787ee0c0c1ec96e5056247622adc22f14b111fe6a883f7286e249c360847f2f1514ce4d38a5888ff164451a83f7060611fc25a8a5888ff1d8c428847e8a4f1fec9cb45218ff60bdc1cf825c88ff28d4866881f08fd12d634a90c903465b9223fd07507b908be1449565044d019e11780671aa20fdc6178089a586)))) (q (q (q (ReplayFast.packedGroup 6 0x52243318be32a9a307c1bb81ef035e44ec5e540b580aa30345fc8c671892214c0448b59003a012404d805b11c22ec43e887f32efe0dc4035862f15222a5c64c8cb70efe06ec3318259183e07bcb8e40898cfa012202dc049090a015407388ad185e3124629875317f21efcbbf8c0d0092026c27d80890162252433e88051ece319c5ac801d172a1aec02d8d631ea62a440dd8cf131320962044cc5317f2015460680e7185e3124630800b30861aec429948480b7026c1de83a716b24d345d840558cde012661e809b00aa188433b8e0316b2016c5f18089172a01240588a0f18ce03ac5d84049987a015433b8b5900b62f8c0bf867317f2197404d8c61001617a402483a71762245c53940498092026c005805b0866348a044c05b0136012497684832c5d016e04d80490fe60154339865d00b62e54774823280b7016c169804901360ee43f992eb18ce01542608c610ce62fe433b801d16b21884701865d187a0c540448c49309a097c4298e8f03de084c57f8bb114520274180837106a5022602d804900aa1304005809b18c20ee43f992eb0ce62fe43108e030cba0224ab7878b09ba08fc8474089907e149202dc04900aa1304005809b07721fcc9758c670ce619dc00e8b590c42380c710825d04b62ec40f7809d00b62e54180837106a6289c03bc045253d016e02480550ce6197404d81e50465012602a86730cee007404d80490772016c4a582f71a7e12341668c4080b7012402a800b1222319c630809b077219cc5fc86211c06016c5ca96230b0a312202dc055001624446338c530ce62fe463087c5187a17a43108e0309f6026c02d8c490ffe0ae43c484b90a6224645368063808a2f2a02dc05500162444633867317f2318431085851c05012662980550ce62fe433b8b590c42380c32e8c3d01362f8c0bf805b172a0124507800b122e30f4617904726223bbc153405b828630f402a867716b22f8c0bf8c530ce62fe43108e0318ce3bcc61780bf00aa30f43108e030ce62fe433b8b5917c605fc6298c671de630bc04d880500b60ea448b80550ce62fe462487bf01360ecc3108e03187a316c05a873e80b7026c02a86730cee0ecc61e86211c062fe45ac8be302fe314c7798c2f17620ba4766929e80ab30f404d8c0d00aa2024333867f1b5244745ac97eb00b62f8c2308b9500c6039c086904702263b541b38abc80c7042c4ab962e80b7015433f866700b63124260809b1b525fac6338b59223a307c61e8c610016214c4918b2f1542018c470853f2f89018e60f8c0d01ce041202dc09b00aa36a463380891bc22e5202ac05500b619ac08c405b8286007404d80550772303463397eb00b61ffc0448fad27a62e5400596d5244601dc90e405b98ce2fe461e809b1892016c6838c6080b70ee44a582f7100a34fc7b3825d036607b202acc0d187a026c5f1805b172a01541d98abf157a2a546a880630d06036c63397eb13e2249c5e583e912365fc461788ad28a1036e606809b01b65dfc22580b118c2303492d862b01ce22b2031c05b00aa2afc5508a9501362e541d98bf9181a30f4063866b0236307c07c80630966160479c95b911b224e4bbf405b97c6016c597814318ce5fac719405b97f2026c6d7808902ad01565fc8c3d172a015408d805b16b1046e04d80c70cd603e463088e109a101565ca8bf9187a0154063866b183e018c6178f3924f6318407cc10b094d018e073810b0b06018a02acb9517f2026c5ac801d00aa026c5ca83b3181a30f461788ad1e72471c05888050216314c9118c491d5a1efc3a98a951b462cbc27c405b972a303461e809b11c2314c0738c2f115a3ce48e380b100b60fa41038b2f152a3ab465d976d1891016e04d8b9507665fd4bf88c488093314c5ac8bb1187a188432e8673244e380c5fc80f91576292c50c89af14d6016c0248be302fe394c71d405b89f62ec45ac8371187a0c5404d82230376016c5f1817f314e39a472f9151065263e423a843f088200dc6458a1313020b942f187c5313a445a02dc4fb16b20dc4180809b081e002c02d891118ce0cb41fb929e80932ec408d86210ce6380c0248bf882372ec45ac837101ce0902024c63d18a62d641b8809b07720c0461e852309f61a0c07c8a1914d60cbc19583e900b6252c17b848d0092124a02dc05d187a31842f487c50a6214dc25c80cf14e6016c31d40f989f602741b88c991b9a507473091f7206e48acb4a40eb9d9a38ea044c089123e1ffc60697eb01d62ec418080f9183e04645f184011c660db45978b09152a06ec8938ea88233130427340f997620c0448f97eb181a1ffc3358b5900d60dc423c8c2f04824b040dd8a950f162cbc41f8d7881d7247cbf58c0d011230f418a83a701d619ac66b8b5901ce01ac456862d08c22a548a98b2f0576002a075c3a730022fe461e87ff0d06031c0758957322a129a075d15309cd022661e891f0ce6199c33f8c0d2fd6447460f8b5927261184be38bcb15222a5448d8dcd165e411c6bc97c522a6019e48c967280930b3c6204045862a286c02282f1014e012472c90f516b201463388c0c8093019c18a8c65008a029c3938a1b07ee0c0c178832d00922ddc0df90db2c0e02246a89437124e16444b49363156211fc368806505d901160338c65062a088c08d8051008a5c8419840518236088c0248a351aa2) (ReplayFast.packedGroup 6 0x34a447a961f0c5618b40cb84c5194a1d8c3af8c4a8fd70bdcb9347e58922238c24a47df83de49123e8c71f2e291f365c6806b16a11f1602183508f7700b467747b583963eda3d4d07b00dd1e9e4d0898e8f4b46ac82e94808f2301ac9ec41af835e34ac2708ce48f031ac4b23477d95c62814414882b061e15642aa826119451dc65488a1921411d960d9821e851b0044146474f98ee240a3a6c87727591d2e0178ce502760cfa3a2c4c91a6243fa3a1c98b04e10e36008893720b20e32153c2f70fde0a9c3d643498d2e2b641a48d968e7f5e7491f472b8f960d344824729a96a22f4722470d97ba0de45d546f998ca2fe46298b5916ee2ec40fd95468deb14547d446e7b1ca3182372cc4918b64d84630422991ee0c1418382290ef51b461d296cf06c9096e12c829704b50e1e201940d20110cc61c383308d573a1472746a79f8e3f2a341c13b08560cfa33fc98f13ce080a253c8f919e2373425343a7a9d20e9a33ed57b0f1519e63f180da8cef1d2c3a682c08cdf5b4427296ea8cd7448c41e87a725b9199e01584e528ba198ea20863a8cbb03544c5811d138d191e69b96c4874f21d44a2905b0fc634dc10383a6871b05fc1c6828d2aae035a321c26304c202e231fd4b902ba056c1b1463382b61242314c6fb0d5a411a313d5f1271d18961548fca85cb200437a8d5d05c918260eb8f9e8bc7532c31d45e18762568a2e4c03d0072618a2e0c33b0c75165e379887b09be50aa2c2cd8112763e1417a8b488b07108c06c893b0de65baa2c0c085076207941a04575b01654542ba860286af02441ab447789ca11da14dc29b28fd156e0149453052e336a29fc7fb0a670e64a724525abde58da290c96302e913e69bb863a89db021cbb8802e885b10b43c744e79bc6334c094803e89a30a7c00681ea898305fc1c88d75120d12d62d287872c6d12ce01e839f095236e2174c1e507320ba49c4447790ee1e421f2c1d700a90f8e093915e87c3540c47f42fbaa063b9a163d51b12450a566328c492bae314a149d6fb1a8509c6428884f1c9d06e6351869f21921adc4c140838266020c1e182fa825f146c28c812f2c82021c31b81df058e1e343c780390f5221bc0dc83e3052904be329851904e20f84b4783e5025e18ec09886a7022104be138851b0a321394097829287c3526cb4f42718a36077ca9e82c7068607a423b80390cba0f84b3282930cb2197c1388f37037208641e24271805209c441d90e503390b1e01f8d8f058e06e2149c02f03ce0d0c41081e905260a8443997d90f4a2f1c48e412fad1e04bc07e83430f0a60fa256c1df23fd05de0be8177228912ae47b8b1719320df41a68e0d17a5129ea8b864a84eb09d4608433786760cdc12e44a18f9a3702246d87921562daa242d0211245120e33d937a88ff0d948eb836088f3532cad694cc81f7314c624875301f511869c59682829f19a40a7444b8f963132219c4ed03d50ecebe4833e829f19d40a7867b17620ecc06385231226307c6068c3d11fa119407297eb18ce240c63788bb16322c5c5908d291aa2373456189271af232e4c76828b0b1e260482f8a8900f5053e33d8bb10766031c47e84330cea303c617844b029e34e2225c12b16ee3dd448a89111a1e2f2c62d974102c23122219c67b076610cc1d68c0f12062c64694844b1be630f479c8e72889723f40724433875a23f40428df301c9103e6068c6118921aec77643bf8c1e1ac469d43b387660df45d843bd86124f721dcc6af2dcd0ece0958b768753062403e80fd027d0e9e85e951487071f6c7484373873e335a1b6c2f51f050d9e7b9835599a65512198c06b23450ca630087f924610bb61d581af0ff607942108cda85d321dc7fd42e5a29a078c7c242bd8972467215dc30b2fd902c60588c648573201c9cb42a79eda1714478427b8f1a12c466c425f8d9a414a120c09d06a60d5447c81551d61005e256801684671f0c4489220840f21d469b82e683db0bdc43a8d9d1a6e428c3c541e98c7218ec272923d0685053617b814c835f079419e4157a706333443d8d36829b0edca3141438122193208dc6bb1d5104661cc992682271f54482410d90fe5b9a085c7fb1b390416211963481f301ac70340eb89ba0eba073d77703d1036e431919d114a245c41e8597298616aa05fd50d0f9e318205ac8c72dc65c1204dc04507123c4a044c2b303ea365c2de850280f74b1c399405b875a5d8a02ac3ab1b6d012602486c10d7e261a024c9271246101442e89868017012433c80490136015402d87ff028602244858949129a58fc00580b5172a5e0403d867d2d2d02d60248ad7009202244a68be300b6050c6338401062a015404d87ff1292242cb1f8c1f181a01ac1c183bf1796338c94892ad245e30bc41f84b92ade039a044c05b01363eb402d809b30022ec4024867d16b201543318c1f013a050c6338c0d17f20dac1d983b9172a2f8c18084011cd5016e02a8c0d0092026cbbf805b06d60ecc1de83b9074e2e545ac866317c62ec41808c1f245e10040ab405b8136016c3f980552efe303402480b518ce022463089490cfa3d9c0ea8b59172a3f543318bb106020dc45f18c1f080248ba05ac93f121d022602a80bf011202d45ca40bf8092198c88e408998ce01546248853011200745ac80490136016c45d800b11c22ec445887f317f2)) (q (ReplayFast.packedGroup 6 0x140e3ce87a10eba140a49cc7bd0ea62c645668ced03962c7c5388a1b1a52132449c801307165c3c72c927092731ef43a98b19159a33b40e281cd1c8a2c7c5388d29099214e429a858b09ea5cdc65286c724e218ba49bccbd1d0a55448b4492d90a20a1c80449298d92213c773491b90a20fe4804491783be4b42248c3972bb6352424880bb2195244e1cb8360921f0de404c8c9b120d0ffe0488f9480430e144808b2312ea2c6450d802107fe43cc0368a5511f20c1418396391a76132425d812112ba11d44ec82e103a124360b9809901a1242e4c789098622258a47ec15102aa43e2473d38709ca17043c748d393164bd44cc48b793b60742456c6010ff223c2435c3a1033d20d646988d5129e21ec6c08d370de2064c24b94b10ea120ce4a78ff70c8d042e17b810a8ee318043fc88e88e3b253c38e8d370dde17fc43d8751091623ba38ec94f0dc61c746c088e51f991c762ff894f293a191c473965a8dc7253c3f9893b17ea3602339c457036d198e17b83ab0925181e00781348b8721744c04505828e06120d7c3ab035d04360178f83021913e64818b21136e06649e7445f8a1235c20adc39709521244865815b2e29047e08f873686470c8c492435d8f9223fa1acc2f72ec50b2604c898a858f110464542bfa82a0c2c1a7426f87622004ba8424d92ca2732116c0610c5d06ce58b8dcd163e3c7489a93c71efe488209ec0a506a205548e840c98c5e5c1c03740c181061f9c291800b18ca30345ca96fd018204f488e80c8827b2ec418087e722ee144c3d981ef059a577c32b809106a6244c5138f71008a319a064cbb116b2307c04e8b9500d6002c63283012dfa1e4c3b88c991b9a61241a988032f8a4cbc3258155131e279c5338505000a127c102918d045a58e2060cb95010630345ac806b001631945d883012dfa1f9c61788ad01821dc46e680c9183e02741a98137a00a192a064c083181a002c6328ecb0d62198461e40c199321dc2045c3b7246603a2041c7e71b42138c41f865b0ce619d40418d2b110e0304435886f049a032403e9457011610dc09e408b819209343f38da101060304437808b10c621ac2718d2b0cea19cc336865b0f1a20fc4a8813681931f9c6d080c110c6138cc4f8835019104de443807d28ae04dc09e81b31b19093606080830fce368441998d4826b06241f340c981061f9c271878d0a1a170c12187b08183020c3f38da109c662a409a94e728ae221c064802b2fc201f448980c1313d03263f384e3315204d4339866d0ece02b4064422192062e420d9c495049a125a09ec6af20820b1c43c41358fce368404188850116138c43a905b110e62a40c4936d026a04f40d9850d00fa515c371891c8367020c3f384e30f1a36849f5958111a6401a09ec91b0182627c03e800f2d1e05941f3413599a6543a060d8250af1022e09c937728ad020e3f386750ce619b432d84e30f1a36840418885027a08840ef81b5036603041e194f92c7a246c04598510e3a03fc1f3813502d5088609e80830fce196c339867509c642ec6d08885010e18ec9bb833f078a04c48f1886310ea62a40c48e0b2d1e247406184531df904f63f38da10106218c442887509c662a4484813d2176021c8f1863b123a04c40c48efd06b2116c66994b683130b24137413d8fce368404188850cea19cc271878d03be086470e83c7296e53e401f84a90312234446a933b09f2125a041c7e70cea006c33984e331521e346d085c3044221fc4358d5d1f0a18ec043807d022e04cc041890923ba0f1c49782bf08aa125a041c7e70ce636841108d5d09c662a47c2863b010e337c43f878d0376020c5ca89151ebe04f2041c087022e24bc04142218fce19d400d85c30ce619b427198a90f1a368411081df08be3cf44198951010e18ec9bb813702620cfcb4787af06ba5674a9a84970789170e33684e30fce3684104989f0b86181a22fc7e709c61e340ef98a91b42539cbf0863b1956627cb2042218fce19d427198a90f1a36848e290bb0442539cbf0866284431f9c6d088330f5d04f602e8c65065e3314825408b88be1f9cc1f815d29660b3c3d9850d0ce6138c3c681bb1b4220fc33688330cea22dc43a905b110a234446a88fd011618ec08b822109365812045c13d16922f8c6338b9517620c0404548fda82e590447e49098fce4abc27198a90fce1e346d082130432471433a801b11fa021cb209917005d23f627c833e86bf0d7ca3348e3914a23b2470c1e90c6e1e3a46fc2f70b2a5baa46dc2f7092635149cb815d19a523666e6913519e200dc57b88a10f9213ec3cf8a05035619fc75b8d192831232e066899891831f2477048bf94b20c443be48bda26a225464548b18eaa4d6a448d5c90e85207658c8a571aa21ad47e0881d07a122363a98d97272a19fa444c4bd0eed21e66318baf31d62d5a430c4e5075d145628a9554907721d48c987e303ce53b2412c36b29ca208eb76975c903f000c65f481b964625d458b8c990882051c2384819a6320f9a406c5f90bfe253cb9c8ce51a8a05740c98d8f2e95036e06d88a5291920260c18474900b0e4c87740af832a0e6c208844f092a253c0574803860247e2012c0250bb6438442a85e70d6611ac3988737055a1c040bf8f9c8fff155435c869a8ffb0edc80947f7872e17fc2fc84a9036d1fceb3b8f828fe3) (ReplayFast.packedGroup 6 0x171620990e50fc6113c2e4867d05220f9c7ef800f19a6618c01793eb0b8a156a423c1fb2ee90ebe26e8788843b1fa4b9640eb81061604042886101d60ebc0f4865f0d32077c3c2821d211d211642388451c9d2bceba693d48b8313942e0902892635d0426d938b0ace22cc82d84b70ca64e3a22cc10503ce07940ef9663072e108c49886390d061d2c359938b0b465a0c3c4894106ca1f8ca9a421ba6da116410d83c706c11c6638d8719007d04ee4a28423020a598c8c088db127604ec37b802d03d64ff4a21974c95d32514128499b8eaa09940e281ff13352b9e363913695c3295c51a918901da626a22eca5708ba156434d4adb89fe130c4da445d94ae296422e91e095af01849294ad58d76119a567d8c916e21f845f94ac783e2074a34fc6fd0eaa1854aa087d516322c5c9a58a571b9a0dbc18891891062389c34f4ac1a69e195a55fc6bd24a50f6e81093ca82df17a46d9868f0e6d052621e80f307b60f64237847104f2099447c831102de052471386a295771d6c96995c4956f1d6c44d8d1a95632214aea48bf963222fc58b4aaf88062602556c8ff0d76322253cc61514f12aae3ad950893db574407044ab814a12aa40ec6151632207442788a093b7183c92892c286eb31d44ed837513d92a9e18191fc95471fb49574aa184324aba54ec8c70b16233254cc7d531550b2ea2182cb2bb519fe3cf93950cfe00047ab49998c1a2fa23e0c8f513311e9637e87a481131f040444a93860a41c206dc7e301b5236e3f788da894f23dc2534a8591ee48da529c4fb17b10d7e3078fa680431f6c01040bd82e602f21adc35b06bd1c96c3b8a528d1b1a34392491d8d1a2472390c68d0e411bde34686f680131a3400445798d1a15e22bdc68d0af50446346811095035bcc6174a7fae2230ba2b6c56d185d1b7e36f8c2e8203040461746e18dc230ba2b3c567185d1c6e38d8c2e8e271c4c61747118e2230ba387c70f185d1b7636e8c2e8db71b6c61746d98db230ba36bc6d7185d15c62b88c2e8e331c6461745638ac630ba2b5c56b185d146600685192079266647b89988f4b1ac43d247bf8d7643622bfc6c90afd0d263df83488113001404448dd91ba306a06dc86301b50dc61b891ce91b70eac46d467d801a19f2395c37d0e5529e62918b00876b183c1da48398d762eca3e9c7d331790dde1bb8838817b1c2405e4227929e089a1b3c7ed06cd29d64a2972494e70a849314a6f8fda382a2f8c4b10be1271eb0189c694d7287c5894a698ff640023ffc60f0ffd20163f0880494b70e4c702490d86ee24322a1c7bd0a850ba63fc82e88747127c1d142738fc209ca06fc39b01bd294ec6a8bfa8f8f59e41784425928e1092247c801091d01d63fa807483371f1c0cd4a5191fe271a527d3fb0bb521ae254886a949b1fd47414a4b872e5c5202cc8ab00b1055e4a38156947f22acafd4a3787563c92104c7e70411275e3588eac85ff1fa417f470d8e1a275a516c523187d02fe05f85da94573d044ed49c1abce2702514d6930bb5289eb9085da93c3548c4f04a1fa05a176a50ecc73138114ee258853a940705745014a1599a64c5212dc0190fea096a356c6ad185d096e109950b04b64b8c7cc43859726271c1c28be08a3f195c2e28df70a3d27f60d489fc929723b447482ef12a9002e005894a90f3002c43c422180160882508c00b161d0a560058294941f002cb8146f980161be20cec00b0339039600580e4906f002c41b40fb801603ea4fdc00b2c31120600584809167002c45949f9801633fa4fac00b2bd527ce005966a8783002c1e049ef8016370a340c00b0d010f1600583c4878f002c1e349ed80162dca4f5c00b17bd256600589588d0b002c34249e18016315a1e1c00b0785276e0058bac93af002c62e4955801625524e3c00b18c51a2600586888d0f002c343468b80161a2a4e0c00b1811204e00588129017002c405481580162052408c00b102126ce0058c6a936349dc22a940a8aff21744508c2d157a15fc398499f89fe267cb5d49afa55604fa4d6c1ff1f763ddc2de889e934f1f542648f16933f4e5444f49998eae1d64c7143498ea618549ad84fb14b20d224cbc00b2a4a2eb45aa8bde8bf717ec2a74993a702227a4c4c39116b125f6315862d00d2494a4bbc9772eca2df24bbc3851c822d024b9c9030bb525be184923b2845256e1f48a4e92af108c1cec6390739089611292ca8d672d2449d469fa0ea06e60dc86b30d3d190e415864310510a460da829081c7038c86549518cfa51bc10ec5c9043925364c1809512c5192630a93010c91169e2d38599107922866a88fc08bb7002c63245558eaa2c845618b1915ca2bcc4c185db1096155445088289297240c591897516422b0c58c8a35117607340e281cb16ee25344a59735179612045f18bb107d6597462d90f701ea433466785db20e9253658b894d212e28124a6cb2312ea2c6450d860f2192186c30e8a1112ca268c5e58be307d65084196817f02fa01c24a5c76703a9252644a97cc92830d94a0f938e927f4edc4c147c5808e1f1234cc39b247a4bec34c443992de51d20bbc30908722c6458b8b23146a32644ba942307ae0f64238846f04f2012c0bb476f91ea1dbcb1c40c99306494c4d080c888db443403d801508da08f230fc0852d01001e003861e927b084c80b84a927ad))) (q (q (ReplayFast.packedGroup 6 0x2f2c6fd8a2f16466202075c2a90bb6056407588b309721a24a13861f037612344838b19159a3124b6d8c5a81d70aa42ed83c101d616045d88bf918b6314c60f8b770f921cba154c6590bb6197c5f18159078224548c097350c121e4c5d88c3d18922d645fc8bcb18b61d540bf87d52a820c242608b1716422c8c9a583ef07da32645618975016e11cc0b782a9162e326458c8acd0aaa432415f81f310964fc2304c90316322c7c58b8add19322ec46248b5917f22f2c62d8c531ed21f54184890f2f3a2adc0ff8b0b0bc343244c745c19892622462943c1873a256443a956915fe0f0404381bb10e61f8c37c442da47a107443f84e5085a18ea19ac94305ce0e7443e8d8110f6021c23c83432bfe134214cc3632a9602ec01f94252c8218dc3298d6e849f1ee4c8a8a2c822300ac304863b09b257c4ba2968f2d4e04420acc5db02b2075a121cf992a5a1fd41ad41d793122f8a0acc2990de6093c2f0836b171e02145dd833503ae18ec26c96cf2d1e056407482430da10cd62ed825997c60e3c5bb424f8ce2093c2ed882304b206ec0f28b5307220cd44f04259853200b41b585e10bb6208c336801d0b82093c974825910fe238212cc01d10162e8c12c820f268d2d4e2ed824f16a6208c0dd81e5169a4f044f0c91113c1170612785db0bc20dac5dd833d122206ec4f0882303ca0cd41c88b5327822d3219acbdd27822f5a14cc5db0bc20dac91e8bbb067e0cf4043802f03c2208a127c6eb06d6250c127923d067e24ec0438d80849f1bac33889112302250c2f0836b005600b42ff887b0cda24ec32c85c1049e2d5414c80dc849f250c49d833501ba093c45c82cd2921093e47488ef049e20425d1c01d1016097223fc20b08fd2e7e2b396408bc327ac2ed4429885217824f5cbe306f22ec21bac37518ee27aa592c5db16b22fe46248b9518b65fbc3ea838b1a422c925ccd7ef1922319a0aac15527d92e4610c847e970f05e49aa40718f8a01c221fc70119150b1e21f82c6970b2d443e6838b263d13563c7934906850a6e26a989e841b021cc6787e91a56139426e802f2c82083414d4b838fce144c81e48699a1e1a1a12ac6d90b9e339417a88692e56126a129c25304aa201c00e4b7daa3259025bcc18d05ee23cca8a8d6b0b3e05a40b186ac947b251423d924908c624ec98295728303272c0c04a3b8d8e1b0c51e40759f76495c3d0403d80ea00ec01e472d8e5a0ae24bfc7770efe1d6414397088ffb0bdc6c089450ff9252e00c880727ee0a7c12e4323959a3544191877e864f2b34694832721fd221e30788ff0d6238e23f2c885032210543f243578a365f042e881ef06ae195a1c1d1d31a3e0e0a3fec4270ff91e3621380ac8e5b053440382f7059a25fc4558074807b201c17b803d0bee4bdc4bf448f928a0bdc9b4887b1b0234dc3fe408b8032135c045848e8747205c5908ac3162e373458c8acd04462844310852318922e54072819d187a27cc42093c108460b5425c81bb2c2e58d45ac903517621cb4c5183a320711cb661e8b21136e2c7c78e865b183e1bf404e86e10c76017499080d30e5a08c4467440d8106314a1c4c38916ed09f62ed866d033a2de4443894b05ca515ca888d5d00fa127408a84e310021e340dd883f18e20174041891f08ca2e5452a89031632286c572832f11ee0c0c182830712c628ec206827d18b631a44154b798cea20042718c711bca176a4a5c66d01c91b6e64087e92d221e2231fc95d1089171e00696e71296191a2a5c6af25121b6a124d6a11c260d8a122c1e507325a1206ec5f9007a250c49d8915247a10a496280dd0f760be4408854b11dd03762fc803d07320d841b18249266a171c12280dc84930e642fc8249047e2cd406ecf9f0ea2037431f4a8195023f7c48e4b7399a64c54094803f0bf2562447645c98fc6334c98a93eb025236ecb4885172a7d045e3f1866d20b60ebc872829d022e00bc32c9597211e1724769821305f200fc66985f911d92d561a0863f0ea2523c346433588520cd45aa87ef27fa11fc0f54b55b22a53b214cc03d0bf222ac47788e905321fbc17c4b1d87365f72175c2eb2b65139e3f184e68e77253c479900f0e921cea2e7c6d90dba00ba2a5c54b0b9e16a249ac18f19a51cee25484968ca3253c38b845505de1cec323893b0ca22c7239dc73b126a125a1b6c94f0c021fe4ba088f306da191a59ac5f90baa23a2598c563007d2c762ff894f06c60da4243848916622c743a84b3392c24572085c94f02152cc617782cd11dd2ca63f192f8963b17fc6ce88ef0b8e1f8c45c4b158bf21c443a84b1387861252583c761160d2c4626d85a8961f18047874b0d8ff6253c17b818f1b3a5cca584c6013015040608086ac960f1d8c6524b058eb6480a581c4b91e052c063ad84fb0d2d095e4a787eb0ff60bdc293801d266a0b3412b4265ae825f7ca9741b184ca07d40d84aff867e0d0c0f283c495fb0e6ca0b80de95f71f8c84d878895eb40f4c1380bb1495252e26d945c81170644045493184264de2430c4e109ae33946828524852324c431341dd90c20a4427341b5a1ca1f8c0ee81b530a200bc07f83e690c340f433e829180723f7c14883e68cfb334c4a5910e8c0f1f8c10e8a691ec6181a2e2c08320b61f8c1d785c50fc61e2487280830cfa5a44acb903c8cfb00f445595630f5d) (ReplayFast.packedGroup 6 0x2b744ba8e5107a606ecbd28c5b16162aec55b898f006e26844b18a13073a070c9144429a622307a20ec3052ec10f7600497210016045c8c981bb07aa24545e58d3d1ca10f560048b9487a703ccbdb43c1887647021d2c031112a190a1cec17d0da90a6635b926a84f3071472b425b82fa1adc6ef400b8012044448a8b950bb62f8c5138ce3179631240ce8c3d12e62c6450d8e51001646020acca2d1111045e0ce81118cb2056448a891102220024336825b10ea0b9c08b91810bb65c845ca8c1f1796316c62989030c2a1d6cc5b425b8bb6002448a89112e42460460f8bf91892338c62d81a78faa22c20acc65902b105de1d2825a82b319b42ed8671122a00240ac8b19163e2c5c5918a1b14e237344ba9181172a2f8c5138c61183e2fe45ac8ce317961f6c30a93e507d6394414d8a591322476c0d394a912be322c16c843b2e8505664bb8902822319c42ed8659001228a44818b171932245405e40eb8a8e2c5a055d18320be3fac142400997c624440ac85db001248f4379842d015619d432f80eb0222240c58b8dcd171e06ec1cd857d083a46040bb8437187a307c83b92ee82ef2c645918acd12ea31245e58bf9183e316c61e869f0faa1d549de4111922204420b6cb19162e2c8c51a8c991b9a25d42378c4917622f2c60f8c3d017e0c2440d83d70c2a093c570934b04f21f02088c009083a48f437980ab0cea176c32f842d022205266248bb117962fe460f8c5b06121f5430a875526950446004923d0bb603ac2be841d07d205644818c3d176205dc5e540eb8ce202ae5f191810156002491e80eb0de610b420e83e90bb605644818b19162e03b452b89110cb631245e58c1f18b6067461e87550c2a165c1278a050aa20f5435140eb97c60024075816d230224440ac80ab0bb648f43798903164226dc591897515862c6452b8a350c7a0d1c20e83e901da10dc5ac8bcb17f2316c61e817f02920e741c68b7707320a64088439d8bba1bfc39a416d81561a22076cb2312ea2d64ac18470815719b439380eb001248f4379842d083a0fa42ed8159015624444a1918110f617fc32c890316322c5c5918ae512ea03b45f188bb068e2d646248bcb17f2307c62d843d087618543aa88d906de05b43ea934a82db0c441e98ccb0ab2155c64640ed97c611bc23882d302da23cc47787510baa1a34bb9816902ce3a02055c0eb068e002491e86f3085a15f420e83e90bb6056418a8659073a4604055881717c661346308b59120e2c8c4ba8b1f15ba3c7458c8a35159a2c5c14d8c4917962fe460f843d087618544c58037131e0dbc4ec89ff078211d416f82e126aa073c13480ed25fe24241ee43c1931611a40bc8e4f2216231ca0984fb14f622321cec009247a1bcc216984d0afa0fa42ed8159120e2c8c4ba918118c22d6414d8be3057f11bc2388173170d0a6e4838b171b9a2fe460f84f70e0e3f8a13acb17193202f605e8be281d7002420e973507d2176c0ac80eb0536196c4818b17193209d45f1934516b10a6e0758009083a5cd491e86f3085a0fa42ed8c3d051a2f8c2608b58851b2fe43ea8c4881d7002420e85db17c6196415f40bd97622d645e58dfb183d02aec26890716462fe45f18b591796307c05e83c08013244405586750156196c0048f850dc21abc055866d0536176c29486e10d5e176c0ac891512062c5c5908c99158609d41ce8be316b23bd45d840098156196c05580090cda0a6c2ed8159230218ec1a184b9037603acaff8c5b1892287cafc40098156196c05585db051a10a414d80090d5e1b847c28529ad1630f45f18c4916b22ddc1279022873b304412787aa85370e74a74895880130a3448a84290156176c0ac819d2302240c45d8523162e2c846e68ac3001230f45f18c4916b2307c5e58c53049e05fc30a92ef1b8e0dbc67e873522fe025c27f8c9f0bd900266e680870fda28fc8d6801b0a520a6cb2080091d2e18a42788fe3183d14a62bd99170af110a62ed9881051a2c844db8b171932017448a827517c62d6460f98a717610aa61278730851b19b4055c911015618e47c286e10bb60a340428bbb0852197c48a8c5b18922ec460f8bcb16ee18540b0428d82b202ac37585db0c723e14146968b091a241c1a386e10d5e1a2431e8915164625d459089b7091a30f45bb8bf917c62d645e58b1b0e021bfc1c6428d815618e47c282a90686076c14642a98c6a02aa146c34303c2283a127c6fd183d03ae4818b171b9a03aa0f4c7d517f103ae5ac8c3d01af2ec49fc8c1e815724442ed815901d62eec48a9181055215540ce8c3d16b22fe45f18c5b02fe035ca39887516ee1f847598b1f164229c44db828d14b6024402e81e927aa18ec0dd878509721374aa3887321ce461405581ef2d8e0da4962872081af2fe45dd8b59187a093c624875501ae017431d83430972594a06bc907164226dc624817f14b6034406b8b7701225c7c0ea8d350376314c0f795f90a523dda127c7b9091a622c1cc91ad049e2fba2aac659055303ac5dd868901d62eec8c089150bb6056419a82a9120e2c7c58b89711b9a2d645fc8be3183e31845e593e5078251cc1ce8b77125e372c0dd88e0878318546308c5b120e2c7c78e8b1718921b9442098e706de06cc25e894912150aa63dc984d0a662b3a075c5db17c60aa407589150ce20afe5d88b59183e)) (q (ReplayFast.packedGroup 6 0xe740dd84b9172a39441f583d486af0c241bc875514b22c6408982d98cc22fe2118c911002a08c41ab82d9122a00246068c1f1762316c629875b039d0d5e514956906e90b6600a8231122a21d400491930fc63c0c0dd84b923022f8c16c835687ab48b450c8a211466281469983d70ec61d8431582610d7232921ced56910750d5eb9a8903181a447460f8bb118b62f2c58c8b171bd631bc1848d291436433464c86bd08a2394465a87c50f510b661b58a2929ca0dd2118c00917c630346248c1f1762316c3aa8379122a073eb2b8bca815b30143aa8c008043183c0b040158042198401081cf06ae00542ed8a270232096200ac5db122224545e58009181a307c4818b171b9a2c7c56e8f1d223a31845f18357068e0084291872718b600546348c530eb61f0c65494ef1a165aecc6b830f06220f544af82d905c24b5a00acc5b122a00246068c1f12062c7c78e8b191a5231845f18357039e008429187270fce005408c909516ee3e0c05687dd022a10ac118888f2436634c1ce83dc84631f9c09487ad046236ec286818b01fa26ba00ac79318b62f2c4818b2312ea2c7c4b88b19143631845f183470a46338c5ca928f260e0fac3b18e31065a3f441e0806502ee25744af8b7712f227943ee82e1002a42c21eed283228d0f564818b2312ea2c5c6e68b1f1e3a2c646948a9d119a04842f59281150e23f415a898a86af073c01083571452265ca38837486af176c4888be30042148c3938009122a5cd462d8c0d18c2447460f8bb11796240c1848b19163e2c5c59194ef140a4c1c6948deb1e3a32646e689752502508c7b48dfb027a028c1ea896312be25744e589e5108a0d5c9e1820487ab225489a88bd131e257c53380a32352192a1cec5af0b6232c20e7c911039d0d5e16c97d7250e2aca090ca9d02410b7e2b585a8839f008433089150012073c2ed8c5b18c2312488e8ce331cd073e48a80210a461c9c00483150bb62f8c62d8c0d18c2312488e8bcb10821f3c3aa88ff2782639c58c8b1f162e0c3c5668ae51e3a27cc73b84c32b66276454381cf0bd6224cc6f41cf88d63d2416f81ce857f1d5c65242458eaa325a0f8cacd1a522964b9d8cec83871d4cb1684fb0e51008648880208307183c6ed41798e2600fa090d1471199034630784cb21a5008662d89150012070c63085db17c62f2c6068bf923a61f6c58f8b1716422c8c78e8add136e25d41ea83dd31ae462c1ab812118a61d6c55b8d252c6213d40f78183086e10f421d8c8b130200845ca95db06d20d845ac809106d601a40bc80d08307176c6068be3030609645bb82e105664a1ca5041838bb619945ac824507220afc1f58b948243002448a81c318c20f541ee8357068e2fe42ed8c0d23a62c7c78e87db23162f8cc6b8b2312ea25c458c8d2917961e4c1ce825916ee0b8490d85df030610f421d898f1916279c6138981216211d408e81212509060e2ed91d3163e3c7490d85df05c21f6c8c598d7164625d44b88d770ece1c9c849959f08e64a1c2168c27130600c413189c503e227244ee818303a6372a1abcbf90bb630348e98b1f1e3a1f6c8c58be331ae2c8c4ba8b1719322b7458c8a1b17965cd45d8837906123da42348b7706ae314c55b8fbb29de433ca7e8e4f07de206a234c3791ed20c24170921b151e07dc23985df184e051c64543578612176c1ab81bb03ca39445ca43dd87aa2fe42ed8727122a070c6308009181a474c5918975162e326458f8a7112e21f6c5e58be3111e3164baa8893112a0f741a3839d04b22ddc170842d086e10f44c2898f139a279c858801116b2576c234442d85c2176c8e98b2312ea1f6cacf8473230237446138c8b02e60fb63328b5887bb176c5e58be32e6a2ec41bc83091ed2508c0f787b72b4213c45bb82e1151e424c0f98473250e0fb40a38e3f1492322a1eacbf90bb624540e18c61001230348e98b2312ea2c5c6e68c99163e25c478e8b1914361f6c5e58be30ece44744f78c1f0f260f54c6b918b085a0d1c237825916ee0b8490d85df07ba23f421d898f1916279c4c090b10a5e5c1a1eed1d3163e3c7490d85df0fb60b848c598d7164625d44b88b191a5235dc3939281212626044c18473139227748c083dd1916060c13189c5158e372a237c5db19021fa4299827b218e2e52216cd290bb62f2c5f1973517620de41848deb027a4a041ffd30731c50f563c98c1f001244742ed8c0d23a62c8c4ba8b171b9a326458f897116321f6c5e58be30e4e223c89a889507aa0d1cc6a823104b22ddc17083ff086e23f44c2898f139a279c858801116b210b4234cb9500420fac404442d87361a640cf83630dde21fc2f996cf0ac22c421ffc2e10bb6474c5918975162e37343ed959f08e646046e88c27117a0f76384814523a10f5660f8d290bb62f2c5f19735017a2ec40638379061237ac9408f69027a508c9838e3f1ccd0e763f498d51df60b3c49843578fd20d5c13d98308463003410c8e992a2613c496283ff2541070e00485db085e2c64566984a8297012c0a58f14822f12ec2ac84f313a90446bbf86e4801300242ed400b844a08c48228537088a340a004cbe30016045c43a95d5122a0f54005811710ea22ec1ee800902225c843109181187a2fe45e5963d19c6314c3e483eb04461fec7b1835d23b60ebc0208b19163e2c8c50d8a3515d6) (q (ReplayFast.packedGroup 6 0xa7c0ba91810012245463084bf149a2ddc8358ce3183e31249938b94897f0a7c25f8b9507163be225fd84d053e460448a906b19c6307c4588c48853f05d400489470dd65b9c082883f03760a7c33684bf18c241ac60f8c4918a62fe4b258244897f00241cb81050b06205455081ea82eb19640ba44739422310c62a8b710eaa1ddc66391ec82eb46040048911128e245423984751ebe19c45e58c5b02ea129e30a8c1e82eb28a44818b19162e32646e68b952eb243343b18bb1183e61245ac97c5088602740ba896300be55d223ac957001111ce8c08911122a19b40a4446f8c1e34a4316862b2272295c23784bf05450b1e4c08987058e322c4ef834f03ee0742237c60f1a52295c89c862d12c6389c4de92a6887f1f245f2443b92be02a605481478e02051c39940a99352322c0548802873b1a3c34a869327922a4c0dc410995d64b9452c40158d62041c31586fd1b8e49ec8da801502110e3e652832f0ed21dba1c0c6ff087d0aee1cc84ee85571a8441383de84631d6c1ce418795ce2b5a091cf3f183d045e45294b680f716fc4c94009922200242ed40158d865112004c123230208c408b8875002a002448a8be3181a316c61e807b11fe240c3dc97210a66096203dc6b10c1e2f2c45d8b19163e2c5c5908b231a52295c56e89b7158625d4316862b0702017425c8f0318a61d6c585975919c60c441878cd12eda2ddc3e595c700f6362c34d918900de155c3d3407b96ee0e043588347049e1bf437f80df131e25ac5ac8963151a05fc1c684bf00f505f6aa3806e82474604118811710ea0054004891517c6303462d8c3d17622f2c30786b118f60c2458c8b0b1a52314c581862a822f176c1188be31892045c5278c7b1d1a05f208bc009181a005461e8c4918b61d545f1823116322c845918acd1a52286c52b8ac312ea460430786b113ae034452c862b0c5a130c0919721172a045c1f58301143e1ef40becbb103aa314a091c047187a2f8c1c086b10c1e22ec18a812326ba3b5434d838f0e61048e5fc8c49187a2f8c45d824f0dfe05f462987bd02460e440c3412397f2048c21d417d98922f8c45d817d143e0964091846e82fb2fe445d81d50cd22ec45ac82bb02fe2a2c03d412382fa048c03d847508e22a1c155898a88df2fe445d843b887605fc0c3443b8eaa1cdc89f884d1cbe1de21f5cacd053a22d46948755229e0faa1abc35705961c621f5d0cf14b20c1c929862f064257e21eac6130c222c7c56e8b19159a393c9948a63219e33b404443b59576262a1cecb1914b22c7c56e8b17094e4b346f5873e86eb1d544268374871f155c2f6806f134a2a321bac1c90ef10d5ea2180b303de5dac32b429d9cee0f52118c0150339045e45497b4802b176c488801481df1ef45a640dd80d653acc7d8a54802b002460691810c1e24545e58c5b17c603bc5138ce3172a0fac00a8c530eb62c2c5028b19143224147e887c90689005600a80dd122a2f2c5f180ef172a0fac6718a27001230344a188752302183c11891930fc63c0c0dd84b91ca248b45108a1b00d634cc58c8b590c56241472d86af16ee24ec3f0829d16122fe2077c009181a005406e88752302183c48a8bcb18b62f8c1ce956906ea314c12c8b770f721fe43ad890529c62fe458c8b1f162e2c841888d2912e229c456e8dcd01de307c3328b590022045c1da82db288e20140dd82890f1e22fc25c87990a69045e3078011076a0bcc139862b25e6162408b42f3898a12ec08bc2eb1c9d03be55b875b0c1e13ec08b96ff2c361c2483740dd989210ec62987bd18b61d540048c0d17c6005445d8727122a11bc8c0860f01ba5ebc1c8838f16b2199433d8c1f17f203bc27d8a6d153e2b641a586971eb64e5467e82c382a6234a06ec009181a005462d8c490876314c48a846f2302183c5e587bd0eaa2f8c1188b19163e2c5c5908acd1a52295c52c8add06de0c44077835701ba2ddcae382c30cc2307a161d5cd0f7a39dc307875505861dec317862b024a1d549948e2709fe2752161c4c324a6258c83a86bd02ea478206ec0150c0208c44a1880726ce0bcc47482c31f06037445c43578eaa20fc499842d0ef2418c0dd971f16ed03be6948acd0012303400a91810c1e312462987bd0462250c5fc977f1c8a03bc315883f07321abc49d8357247911be5e587bd0eaa289c6718b952f5e2c645668a1b14b2453c73b88b521ea39e2234c30724a65cec3bd443b98b631243aa8009181a2f8c118801511761c9c0ea8a1f04b22ddc4828b19163e2c5c5668d29143629c473b89151796418c5528b952302183c5fe836f062210b421d8bf92efe03bc315839b0d7a2d644c0931c8877250c30087ed11e61eeca76923d2ef624ec02e854a885b20fc6c08777022a494a215c1cb0c1e1d544828bfd16320c141838acd1a5222d43bd83d324a50dd6ab4887506e90fbe1c791e687ab22d472743d38c1e1af4bd94379907e36043bc8777022a32821abc8110f7508c62ed8911046218f400a8009122a5cd41ab918117c630345d88c5b1796314c1bc860f06122c143ad8b0b140a23ec5bb955d12de2c6450c8a1703fe0f543b39569172a0fac72883d31c622a9c1eb91a104c222dc4d443d5af5e31221bad09529d90d5e48a973504620054004918117c630345d88c5b1796183c1bc830906ae312443a91931e06) (ReplayFast.packedGroup 6 0x2b344208245038a28a437288b5237e2c845618b1f1e3a2ec41808c3d0c420aae8c087cf219a0094c73861d219225744c18a5d053217a426642a580d63fa49364263981a2c7c5388b191a522b34624977f17f249c4b8742058bd20c043e7838308d63faca088fca82eb00241d68423248d05161c591cc826f12a4124410d872e5bac5be933709b212a42e6851481e70b2c3b2944281b312a40cf40d380ba28da05ccbbf176e39145da40a1993a2dda018c17501b2244448a9181006230346308c5b1796314c634860f0f861d6c05c80a1172a338cbac8a59162e2b6448285550716307c5ac88c1068902e63ad87c317620c24b568a5916ee2c6404f957081430b0404fc009012f108ca1a4031801203648c0891502ea1c9c2328c0d1796183c04b80a1172a00c47e786610aaa2ddc5678bf91d66199458c8b2116b2286c4db806b1d92004472c80f901a61ae40a291a7232d00c600489150142338c5ca8097230205d4606860f1796244462d8c6108ca2ec43308a2917f21f6c9b989050ec21d8c58c8b1f162e34a450d8a3514ae2b9478e8a7119320f4c0188b7721b6043405c80f3088a0aac32686b9013e328a086cbf918c2155c2ef911f0b7614dc00883ec8173052c1dd80f504c6110c1ef403195ca28d45fc8c0d0f26088c05c896712ba257c4f48a13108a0434ae8814b069e00c4102410d806a155c44985df105a232413082e28173014c1f640a1812e002406c918102ea303430789151796244462d8c610e4e119416c8b7705821f745d8866106120df45fc890516322c5c5908deb219a151c64c89b71f06043401581150326343c5ac805312ca2734050805d0a0a296a050c0092dce0b641608423128e4a349ea8783207a146c32786050ea1014e184860f01ea02540308052812f002406c918102ea303430789151796244462d8c61183e04dc7e78b7705821f745ca8ce305e2241458c8b171a52286c52b8ae5260e29646e683d321b61d8c050809717f20a9405c8528854b1f9c152826323ba0fcc85d84d70081028638487ff209a2c1c0508998812f183c3ee8905163229643b18a1b21b634a41e9930714ae025c41382630a53447c38383ba812f183c3ee8905163229643b18a1b21b634a41e98b21136e4c1c5728a350012251c393846507e6019407a9199012e0f7c5ac843722e50fce4ae8e27108a3c521ddc98f1916258c4c086b9227104de60f80d9122a2f2c4888c5b18c205d46069181176204dc5148b95077624143ed8bf90cf603021ddc3090c1e2c6458b8b211a5228d452b8ae5260e37ac64c8dcd07a635ec1dd895d12be211445e814b0e0e155c4168261223d052e4ae884512be258c1848ccf131e57441f9880304c60f7c713814a8777028c8b141378012036448a8bcb17620c2460f918102ea30343078c6105b22ddc3ee837d120a2c6458b8c991b9a151c29487e7029e2d6404e81370775151e00491810c1e22040f396e70d5e440a294c009021a00ac43442d997a20022160c009128e108c082839703ce0b040c9810c81b3244406c424b96762d6c9848b7e81b303640ba8529181a31846248c5b0eaa0b646298c690a8e2e542aa97af21fa092a2aac38b07d9151e4208755181a00242119181122a04141cb860f179606ec1228acb15a6281469983112f261af43be42d99892318462d87550f9e05d4606852901b20b645ca8535120a2c6456689f30cc25dfa29ac2f107164b3c5ac42d9989200242119181072e183c6d182d88a5f049c36945299892318462d88410f9e2ec40ba80d9181a460448a8bcb0612338416c429f9a522b34004842314b25e4c19e86af03764b64b7340d9922203644d981751d7e30346308c1f223a31246298c6918b62104a438bf9053e2e5412597af09ef0e2c265c67b16b1092e58b975904950a7e0ba8c0d18c22104a438bf90012108c8c0829f2cc604141cb805d037624546538ceb17962b2c569836f15c628146998cd52f260c441308abe853f2ec40a7837f120a2c5c1188dcd1af503660ba80d9053e447448884ca897f12fc3bc44cb98c231243e78b9502ea002462d875510821314482838b122a2d6467192110cf65dfa262c75516322c5c5669759237e2f2c9928b76898307c458c429f92220a7a25fc83f0eea3aac49d43bd8c1e3fe214fcc6101b228a40ba8c5b176244746248b950eaa1f3c1808c8481b305d400489470846036414f9663020a0e5c52682c103260654ba688710e8e5b9a14fc0d9001224440ba814f122a31845e58c5b17624474624837f06121f3ca5340d9801224442118175309a0364b318105072e01740dd829f181a316c88e8c4917f221043a2429fb09a301c6218c552c4a470c5f9424d954221c206cc91102ea03643578915181a316c5e58bb1223a3124bbf875507790366004891102ea2454b7380d918b62f2c5d8911d189205845bb41758cb2002414f894708ea19b40ba9181122224541268fcf316641ac6718c1f18a631a45d08bf8849b002414f8671128e11d433691810dd624543938465159e31848358bcb19c6307c5ca8bf916b22ddc1788eb726b62c6458b8b210ec21d8c50d8dcd136e396486d93e5012e017402f863b12c612e44c185e504e5025e0088a5b01a6061404b824c853f19648c08911122a0a7c25f866d1d7e26cc6718c1f18a631a4a6f8bf8897f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31245fc8bb101963f12081c659181a312404b800902ae19942ed82f70fde02ac5148727013e247c5ca8bf92efe316c5d88b590faa044c0358b19159a34a450d8e77116a18bc799943b0c1e14ba067cd55092d032e899875517e21f542648b8481570e7c967801d1c41027e0048945114a219412840978016176a020cb9d12fa2cf2018cb5d1752538c5d340258ea60c0458c8b1f16462b3450d8a3514ae2b9452c90cd15ba266ca7d810f0c3a5e744af90a92ba20e040dc83d907ea389a00aca1b209e0cb2005c0090062318461e8041004a303404b8b770fba002cb31805d0205002e8c0809716ee2ec41be8025006231843ee88ff16422b0c58b8c99163e2b744b88b1914ae34a4606800b0ece010461e80090c1e1ac44438f170972005462981fb2cfa316ca1491750f1206ec4098cfb046e053c16e8b5915ce032c03080cf06a6515439b830b0bce0a8a00ac009084630f46068b770fba221c02e93d511fe2c8456186b1020e183c5d8837d162e373464c8b1f1e3a2c64694876708ca1e4c00a8c1f170624545fc8bcb0bd2374476783090e6e1c0408e868b018e02aa04bc00b0012025c0204025801600240208031187a318423a863902ea24448c0892f16b2316c04f8b770fba0e4c4838b171b9a00945d89663020a0e5c02e80870376077c6eb85252c822fe432d845f183e3e4c525402598c21f741c9890716422b0c58f8add14e23c7461e967d081a2fe42f480110532439c83f85370972127c3c7863b0376017427695471afa15f40f9894c801701046308c49004a002a081c88723010096004810503764f04835400ba30200c40058c0d18922ec40128b7706fa47b45908ac3163e2b744b88f1d163234a45668b1718c21f3c0208c3d0012275c30786b1110e03445fc8f17020e053c2618b5915ce018499493c1023e314c07d8103265a215c38096f0823f2ec45ac8d29181a183c57386b1020e32645bb8c490f2624545e583090ed60dbc0a38ad7242e6342005d18118922ec40128b7706fa47b458f8add18c2002c629967d20d5002e00480410846002cb0b8b5880171e4c6248bb1004a2ddc1be803123da010418a8c6100160e8c835400b976200c461e8c49004a2ddc1be91ed162e37349fc879319322c7c5388f1d18c21f3c004846517f217a4008853704e6127c48a8bcb1222316c42093c105aa36f4005846a804b460402080090756318462487cf006230f40128c0d110e01746f94025806230f4630802502ea0102012c00904462ec462487cf08ca2d641bf8c7f16322c7c58b8b2115ca3c746e68ac327f2009460f865b17f217a414c89151796244462d875510824f0423583a531d101060208031155101068c08c61001200c461e8b95023e01047e78c530f86052c5fc880102de303430786b118f23b245ac80190cd2048a0b7c91104f9052e6308009006230f45ca811f00823f3c62987c308ca474c2f48b19163e2c5c5908d291e3a2b746e68ac32622307c0a58b5925c2338c32f8c0d0c1e1ac41e991391d9e1cdc08487010301052e63085e918a6088c00484650532244462d8c6919520a14466918b0c49010602091808153137453f40418082031c4888c5b172a2ec4514811f0ece00c4630891f0152052c806963c81530c0461e8c0d0c1e0efc358890300ca2c6458b8b211a5243346f58a5919323734561895f0f4a041c054414b972a00c461e8c611222047c13e8bf923a62c5c6e68c9917620c0462d8b19219a2b9452b8a350fb628a448a8bcb02de307c127829b0c2a4bbc05191891bd64a540a5416f8cbe01068c0803116b22aa40188c3d172a390458c8d29247230345d883011222316c8668b2115862c7c56e8a29023e318413e8bf90fb617a414c804118a631a458582331f76187431f4041806230f46308911023e2e547208b191a5248e4606827d17f217a43ed822317622c5c6e693f9183e0c0462d90cd16422b0c64c8b1f14e2286c51487930fd2066478583af0f163d8c25c8041037614e46d580cf019605bc40183531bd64aea0ccc11f0fd209f45fc8031187a3184004883f11023574a738383084e223c392987714023ca41d4910e823f2e540188c61001231243e7811f0332081447f8b19159a244462d89f310825dfc07d8669223a1312102c199023e318462487cf172a00c461e800908ca244462d875510823a6c5bb867517f255042f48383278203ec2358895038a073496784c505c6307c7428a0c833300c45ca8b591c822c646948199181a286c1c5811f18c231243e78009122a2f2cb1e8ce31cb20e7c1528263048603ea0ccc031187a2e545ac8e4116422b0c58f8f1d16322b341c5811f18c231243e780090c42244462d86e5108246fc45a93c101f6071426288f90555047e6308c490f9e2e540188c3d176228a44fa8b19162e2c846948c991586244462d86e50332047c606811107d65e9c3348c1e823f312462d8c3d0c42031c25c8acd237e210450d83010012119412286e12b7619d45fc85e9098e0814093811e848b0b545668841048a07143e788b50eaa295c50d8301219a639c30a861d073a10ea0cccb951892244462d8c610f9e00c44fa8b19159a210412281c5237e28a459089b7143634a45d88c3d16b20b046068e4328760facbda819922564d4a160cb59172a31244888c5b18c21f3c01889f51632) (ReplayFast.packedGroup 6 0x546248b77002a2e541c48c0d18b61f5c2158b94816301ac3b94093963247b2012c30300d6183c76489050d7a1ae458c8b211a52286c86689b70c5e436c19791a7038e27248b1881f0126061407c4021804a008400480b108ea251404b40b1a302176c0108009004a108c058801508ca002c45d89150196585c1b58c49187a2ec45bb8a1f20d62f2c5ac8161120a185430e861b16322c7c58b8b21183e2b344b88c9915860dd409191570cb62fe400890c526522cca091c0210012185460f80250846585c5ac89151796005450f8b7701622ec461e8c4901960dac45d84650dfe048c008909c8247186c30e830902460d3c1a881f703e602642f04123888a110cae886a927e6257a010c5db002a00845bb411f96062db2010c009001625140128423004221d449d86af016224544889181002a30f45d88c0d18b62f2c1be860f0612538c62991930fc62bec78181df0972385c81e8b8309e2093c4da8c1e804302c448a8911230200545bb8c491762303462d80211795040e5e18b5f29c62f02071d5031d7e3212058c5db012e009400483970196598c02e8105084625148c080b101c621d40ef81e712761abc22c874b076616642d184b709e230f41278c1f1b9e3032071c097001200948c08397019602c41de89152cc601744888423002a038c081848d1892316c60691c317f1043e0048397020a108c4a280151226124c17a93fc820700241cb80150fda0d9c51f8aa10fa1038e1de8ebf2a0630f41278c49183e316c5bb8bcb181a314c3588ad11d422b6c5488a9714720dbcad98cb723120dd472740b1812e00940048397019604142118945002a02c443a893b08b203cc7b984e68197002421189452c2e40ec2c240b18012025c0128911128a0e5c08296630846460400a80b11d7e03cc61e801b128202ec38f90cb2e9a076c744802b0d0610cc49d883f11ba23946248b77181a1f645fc82150a9d02c60048397020a005409d88dd0499023e3ad82b31c4e20a2012c9152c7a005604b8015016200940048097002a21d43fd93691ec6251448882f7201e149c8c080e30296367c0ba8d370af224ec08782e50dee023c6698f11026237d4b4740258012025c00a88750ff64da44a282f7201e0e7c25484931c3e34da00ac097002a0094065811f0206307a08fc00902ae537400e815c8207032c04b8009004a055c8c089111452176c6248bb118b62fe45ca8301034d032e04b8009004a055c00a839f023e24446298ebf0bb6307c6248bf90f7a460430a81030196048c6064103802a307c30a8097023e314c27d85db18b6040c1a3822319c62e54585935b29be057c5808ad90716226c384867e804b025c00a8025029605bc60f4175801225143fe872c82df00542ed80251452025c8c089110c2a00244a28c49187a2ec462d8b95049e0c043aa8a0914b2282c58c97c5120a1ff439681e8804b005460f8015012e002417b839f0bb6312408f8c530f7a460461e824f128a18544888ebf02be108c74480250cc64cf460684a91b02048c807880717f1057e04b81030c2a047c62985db00120bdc4a28ce3172a29643248f5b1632024427d890524ee2fe41c5880716b21ff499a415d801225142118d450cc64cf4406818f1b0255cc99c414b8012251421183ab1a8a198c99e891502ba360451e800905ee25144038d9f0e5a34dc35941238012108c6d1411faaee002208ec939225625ea081c009073e105c2278df0819700242118334804b002417b89450846585cb75887b0d650056004809705ee009400a88750ff624449b480b101c619a4065810e81c700244a28875201e42e2065c097004a005405887fb10ea00249b4894505ee403c29383a719a6087485c878d020d02c600489450ff607b2012c009128a108c1d586631a8a4cf40ae8d81067e24ec19e81e11f06038a00ac09700120bdc4a28015019602c4488891523023afc32f906b187a176c5ca8c4916b2314c6718bcb0f8e1ef44828b19159a286c52c8aeb116a396430e802517620e7c08186b31692126c41f8d81026639f43bb410380120fa469b832b0afa07146ac40258f7a2c6456688b5164600944cd884b194502c60658015001202c44888ebf0cd230f42ed8c4917f23034bbf8c533176040c9708ce32302183c3c0410398b62e542ed8a29176224141808b19159a34a445a8ced1cee0714b9b86c7053a433c52c40b18196005404b800908ca247c05889111d7e043c41f8d81022a316c61e85db172a31246068b5918a60e2c03587bd2f5e2c6458b8acd143606f408194f7116a0cb431197591475043e00482f7100e25146cf8d3705724cd449d9773059e62c2081c30706f102c600a80b1012d032e3328659012e00240ab8015016302c48c08b9517f23034bbf8b590306314a04fc18f08ae126200ac009012e25143f781030196196c9b68de3054e00fc44781410cbe1fbc0048e83145224547af9181013e0bdc4a285db172a31245fc8c5b16b22f2c3ea8755120a2c6450d8ae51cb2190c41f95312a2a4d7c2ce893b07d20052065c103012e1fbc00482f7128a032c33485131b3e34dc0838cd311e261d49ab41079bea057c41b40cb981a040c2ed8009012e0bdc3f780ab013e251406587fd091e2ba42a98cd316f22e546248bf918b62ec43aa8fc48197002417b87ef0156027c8c0860f172a)) (q (ReplayFast.packedGroup 6 0x240c58c8d292582570a058c00924de2d5c5fb806b02262c64694835f2b85028601280090cc25dfc59240978012009439386610162025c6008b4518162f9472087d5163264440228f7b1809025e33080972d7e028424689051632246400480cf177e011462340cf959a033c022947b16be2cfc5da8f452625033e0048b5717ee0cc45ba40978a6a025a00ac0151c9d02c600480250cc218f43c9872711762e4c5c48b8116762dfc3ea84c911fe2c6458f8acd1a5229c4b9e80b12d7e22945ad824b04e64c6c27885af150e45f474c8a632c1e141c24e95f0816300245c48b93204244cc7224025804a176a049c415019d00966068c49172a00940498a2916b212045bb8bb123da33143da4093972a30345148c4918b644745ac8bb10eaa024a00ac9031632286c694806b2646433c3178a850029024e18080b0804b00942ed8c0d01a22e54b5f972112062c6450d8d511a52024c76c8be3189244745ac840101b9024e0048093188d0346b908b95012f0754010409380122d5cafa8be12df201ac1fe4025804a176a020c94f05ee0e7c04f8a14804b0094b5f984f2d7e0284452894f0fda180451f902523d604a447888e9095214340f7821918520b4c7fa80fd24aa063c0b583630e721c4c243813f00ba24645ca8093224a30040208b64812700246238b7500831f5c0e58d1723d90096012801d309e00c617b87ef1c45009652680a1172a00860048c6718922ddc62d81cb184500560589061060a0c1c929400b8e9a1d2a004c097001200542118021001621d41b696e71f060bd40f3805b09a9005600480210016009400a8207012d0056010800b004a19c437580150ccd009604b85db122a2f2c01280090042002c48a80411ebe28a443a836d2302244400a80310196024c5b78b6516c62db43e4875b26e5024e00a800b0012008443a836d0196199404940cb95f6385c7814031804200240128195001624540208f5f145221d41b69181122200542e388330df619941de80530062024c5b78b6316ce2aac5b64093a302244462d83bd29c6314a029c7e312a100960048021001624540208f5f145221d41b69181122200541e180cb0d0e024c0128bb70c1e040a012c0090042251c0058875008200541e180cb12760fa448a8f5f14524604488802516de2d6c5b28b390c1e01ac02940cb801621d40048021128e24548b58f83084a0bd40c78749092655cc231402580120084005891500823d7c514887506da460448887670e4e11943438093172a316c606860f29c62d3c5f787e10049024e0108009001621d432385ff128e24ec3f196df11e61c5c2458832808300540058021001221d41b69181128e24544888041032a0e843328f732b7e10941de803f106629d459a86fb06c61ee43f18091172a0e244828b171b9a5c045e58d5f209a0c0ca718c148083002c010800910ea0db48c08947122a0054050804116f62edc5af8b3f176a183c03587e11d663b2458c86af0d7a1ae46948a1b127618bc1f484bb066647cc0e34041801600840048875002a02848c08947122a24440208b6f16b62d94a838b390c1e01ac02983e912761abc7c18ec905ea1ee439d4053954e48b43ad811e8083002c010800910ea0db400a80a112220104357916b1f0609dc17a873b0f721f8c4828b191a52014c60287cd0a95014e8c080f9002a02844828b17163224445ca83032eb2538c3f88bee8083002c010800910ea0db400a80a11222251c49d864707d217fc3438651106612240c78a030916139c1b0871d11e607bc1668765111e1ee43c7890509722c6458f8a1b15ba01043ce96312c3e2e3487e8b8480832e2c6018b4f060646e2005c5db0042024c005805300823122029c0090846005437582e72ea6360443d808708f213441a1404180120084049891100162454a6e9181002a04140658053206a01045b78b6516be2d743aa860f2945014e004813b021e20d4b734041802a0084049800b020a032c0048911122a53748c0804117862edc59f87550c1e47b458c8acd1a520a7c1ba8397172e37ac966897d085a0ee2020c0210126002c004891129ba460406886af1f0604ec13b80f923da2c6458b8d2906de01046028b511752014c4be4041a3da2c646948bfd02c20c4402040d18042024c00491812dce034407cc60f181903460108093001604140048835021e360408a883f002a032c48894dd230247b458c8b17159a34a41b780f917fa29643308c0516a22ea43ab8bf101a2014c99490fe821f0024211810f0fee115438b86e2820b024c010800b00125374098810507262d62098c01516ed04160108093001624548c08911026204ec5e583bd2d32041209dc6f10012537400a810f2cc60e5c3fb84a92e9a4e2cbbe87f311564e3a098c0210126002400594dd23da2c5c6e68b190fae46041de894712222454b738d81032627ec37d813117862edcb198755072e0a7a098c00b0042024c00496e71b02045441f91ed16322b3458b87d723020ef4488836f01f204165fe8c5a81f3002447b830906221de43bb81bb0392494c0828b9c8127176c0498c48819719842464093972a00540658b77002a0024010867101421bac4a387d7039604c447a88f901f2024a098c015004219c4050891520d6338c5fe412387122e52065c9110bb6032c8c040f9959a286c25f877a8197) (ReplayFast.packedGroup 6 0x44246a892a9241218547f68a591c9e00945778cfd113d052e4a7950511d223ac2fc972882630c34185923e81cb02c400a8727002618840728b94823f314c8848bb12fa20c040fd8cb31da2054419582372862226c35441139c9e389c4fb826681cb408475f9503315e3a6c58c991116dd00963a984a12d7608a200ac0090f26004c5ca801518ce312464987cf10a63bb463f8be316322c7c58b8acd1aa2011478e8c991e9a24945e58409004a16242c692a927924724467877f16ee23dc1568225264a0b8c5d88a0d069e50745208151089100960048c6718fe2c640228bcb1aa23d3458b8c99163e3c7450d86210f9e22ec07287273222324c5f188530f26393c0128b77264a2ec418081130d4e231a089c98715ee3fac7e58fc3114500960e58e9b24ce644c77c401790b21afc773401580122e540898c67189200545fc813b2a8100560048131187a31246308c67172a004c31085230296088c24081d50cb6240c8108c5b1762307c58c8b17164249e480487550602354464c89b70802101c204930714b23d2c5f186190d92009400b8e4f002a2d64c248a4112ba047c8b48449056a0ac44ce414b801204c461e8c4918ce044c5ca80130c422ddc50f81cb23da2c645668d5124123fbc954898314be04947cd4131801231246338113172a04c45fc87d5120204ee58c8045144904c63368012824b570c810411f838a1da408ec31d1d0a2962089cc490012044c6338c610902408408e800918ce30f44818d531f8104760048b950902316c63380130c421c9c3368bf90faa2404c888b18822731245ca8a1f0012319c5bb91ed16322b3410b8c5b01364a7a049c1930125041630087ed2919040e093877927920a1c8af40dd8c021fb447440138026176a032c60f021100f600480e48027002400980e5181a3124009803d172a02c46308c9317c500f66248103007a2e5400980650aaa0372081c013007a2e5408180dd1891040e27b8b9481bb26cc06e403d989200f45ca8013020628a41c493250a6a613447f8b19020a0114a3c8fbf06450416004984d11fe2c645fb8f6b18be4d041938a9903e2481c42a8857057d040e009803d309a2e5406ec0dd016100f65ca80a1007a3122050ca29149a0e2201ecb950cc2004c4818b1914363544694803d016203749048a2b0f9e040ca048c18807b004c4818b19016203740228a110f9e4c945e240138026176a012ca4d014200f2009cc0d1892004c0829721145200945ca83890226043cc5d838b00ca23fc92f8b19163e2b34694804514e2047436280f924e649c45da92e1168504765a592e11779043e018810f0039044e0048105002600945149721172a0e2c1c48b57021e0024628875317ee1f541c58b5718763dacaa08b19159a0194c0492e1038a0c645e4811d2e15043e1098a1508ae49a2082cc49004a2e5405881e901bb240c58c8d291436354490480dd020723dc0814025981a312400980252e4228a45ca8389149a0e2c0588c3d18a62d6407c87bd0ea619a488e934a81f31b1418d83171b123092012cc0d1892004c01289031632286c6a88d29172a02c4af492092042041408180f8820b23dc07cc0bf01b900960098b9501f2240c58c8d291aa2286c0589209004a040c60980dd81ba240a012c00912062c646a88ed9241234a447b88f9060a0c1c01292530f7a448431540f98012004c5ca8903163234a46a88a1b01f202c49048103020a49bcbf58484820723d43ac8102820b4a3c60f41038eae097c1c740f98026240c58c8d511a522e5447c830306020c1418380f90206482476c92530c5618bc36284eb1981040e0048bc9264a2eba07ccb95143e00244818b1911f223dc0128c668027004c2ed40a185ee0edc4a5406d88121b3c0369200804b2b346948d51229e29649048ed908d1004e0098c0c802b185c30c801480471024a2f812523b500560138e4f14c2257426682788027312445d8727004a2e5400a98bb0046004c47f875300ca62ec58c8b1f14e202846a88ed91a522b348a79207071649c43328b4280272fbc26488ff00262c6447a87590eae2b346948d5115325cf49048ca480470024c5d872711762fdc7b58c510ea6004e47f8ea516322c7c0e581c5039a2b3469481f114e223e493890cf004625e454397372592049c945801280cb62ec07c80650ea662ec47f925f16322c7c5668d2914e20284903860d24e22f9a032cc1517de183426488ff24be269c54c8b190d9a01946a8858703e103e6004934117ee3dac628875303e22c6452840158cf6005206ecb19229e028200acb95004a00246338c5316b21ef41c588ff163235449048d2924be453c05088f511ee1d4c12f9273002a2d3a050c8ff163235449048acd24be25b472790cf26960c1c92997491cad025e06788fe804b176c60680b1172a025c01280c7014222ec06895c2812f00945ca80a10cca025a068c903019f4f6458c40b18012319a050c0a12e41025e6248097172a009405880cf204240241f4840117c60edc1ac40cfa04212344828b19159a60e4c238952816319ec012409780122e5401298a12682002404b8385014328a40208388812f0024623867b1ed62fdc3ea84c1022501ae3ea8be4804b176c6068009172a025c0508025188e2d34c1b928b07ee24645df4025804a02845ca8097145202c45ac806b1452))) (q (q (ReplayFast.packedGroup 6 0x402458c8b1f162e2c8c35f86c11aa2286c56e8dcd12ea33f471e870904ae263c64580371316260457b82711446060212bc40115764e545119362828302340a041e382162f8a0a0c0b1172a2f8c08f80070cda042e60686bb1c95023609c811f000e1c9c10e88bb18a62e541258c1f0c2a042c0a08b0d16ee1f2c0f18bf9003e13ec4828b1f162e294c4b88a7115ba37345d88cfd1e1202441268b590ce202320f1c615016219b460686bb1d92132a085cc1f0c2a02c4629810b17f21f244828b19163e2c5c694897114e22b746e68cfd1e1238f4048870903c6303435d8ddd2f8e01740ca821f04fe2ddc1d08a531761078e6298c1f17f213ec39388bb0ce2078c5ac8b77049b506400881f9148e1e82085cc1f0c2a02c44a787f90cda04ec6068c5b0d761d6c33d8b592f8e3b2454887cb140a2ddc180810b05ee2ec4209844f1c31092e6298007023e19845fc87c9172a02c432c8c0d0d76183c76483ec83c7253c085891905ee104c0f186ed03265d3c12541e38216221401781e304ad092e17b87fb0216253c01f8a690bf240445fa42439a521e4496042338936125c22783c2827304e42ed422997962d649488c0c823f047c2ed421f929e042c20987ea827302c41148b94811b113c4a78195074230e4adf80e9092a087c09c808c844b2fc46be8b5083fb253c3fc860110c604ec587818f0e260bd42e7875083bb1f2c3e48b628297253c58a84a9093104ee431814a800f176c61e811f000e02c45ca8be30d6a392a08fc0b1014f2e5409d8902800f30f405888bb000e047c4818b191a5230340538b94823f40cc0fe4007823e087400387e320b6020c4818b191aa205c40fe841320663f0441f85c5075e43946f18d55217206d40ee41fd823e58f20b8c679150643aa08fc8bb023e240c58c8d291aa230340f68b951de22f2c819923901a1050e6f583fe823f087400387e320b6020c534810f12062c6458b8d5119322e542408bb1008a2f2c2098a251f8220fc1d78f6300fa181c007843702865a3a003c0070bb5029e91c93d8800f001c10e876718a630340588c3d03da2e548cd8903220a2f2c58c8d291aa207f40f88927051605c40538c5b2f16019451240a79176205c9b1858f0c56183c81940078bb60894053800718a602c461e8b9517c62ddc20087cb0466517a003c225043a001c4818c53016230f460f8b772c7a1f2c08f8c5b0eb624a481981bf963235441e88fc0823f2c5c6e688632baa2fe49889032800f2e5431e8465044a029c31088bb18a602c461e8b772c7a1f2c32d890117f22c6458f8b171642354450d897115ba32644db8ac31fde246462d875b156e571c12597d11762047c18082d1037e090c58584f5009e001a125cc3d01624b845ac8011144a091635a88911f8108ce86f8bca844b2e540588233044a30f45e58be321be392a119c233172908de48d8929130108ce0588237046608a448c890316322c7c58b8b211aa22b7464c8ac318a630f462d8bf917623fbc3e483012f3a2adc81982439f821ad40a38742846f087411987fb0446148c2718675233a196c4818b19162e2c8464c8dcd136e314c61e8b5918b6307c5d898490eb60274915830106a6296498381ff0c3224da119c21d045208cc48c89032a3e30f462d8c1f103a40ca03cc44f073e1fec3f28f63075e5b3c03c968f0f12003c2728a688467113c1cf87fb25c25d14a35942512320ebc7f98885082a57f47d783e684532f2c112c0451a71018e0318b18843b00842ed4009801219f210bc0091501077600481dc842b002448e4207801221e2102c0090589080600494e083ef0024bf541f1801235e20f6c0092f3507a600497ee83c300247ff41db8012271a0eac0093105073600497e083970024b8641c980125ba20e2c009086906f6004888a837300244aa41a780122d5a0c1c00918a1055e0048882823b00245ba40e590be170a012c009188e3f04618402198920054629800900421ef44808b191aa2055c63340218012009400a8013016203943de875312022c645668d5102be2e540228c3d17963fbc0b78e4f0042307c48c97ef0ef224940e2811c83032964685899f083900863de816f12022c646a88fef008a2f2c3a98acd02be2c5c64c8b1f15ba25c4010818103062ddc0cc8bb1089e246470d8c5b03de2274aeb41999fd6080414a41838ea6072c884418180121d4c3de8901163229645668d5102be3fbc0b7802714fa261c4ff898314be011458f8add15ca188494f97ef18b62cdc3bc8fc1094613340e28ab7253105d69708b5882df21743648ee680430c045d8844f1306107424e9747123200820b5c6411eed0096393801500261884058802513662e546298c610ea6240458c8d5124122b344298eed249635cc49293c9038a049c6ac83e2804b0024058802501ca1ef44808b191aa2055e5ca8be3008a4a7c5cc402582ae570c5ca80e502ae0094009816b16325eba0b5c67116b22b24bd78b171b9a2c7c56e87530f7a0bdc4a782230c2a28149038d0b27ca0c045d8888d073e13ec04f8bf92a0a4daa0afc85f124a0a1c3bc415d94362c2c7f38d5882af02c439380130c4203943de890116322e54c888c5a81cb00546294025972a03940588015002662bc58c8c5316ee540c0228bcb162e373458f8add12e2205c310903315922b340e58d730ea6) (ReplayFast.packedGroup 6 0x843b3811f003211943e18c8316322c7c58b8d511436295c56e8c991b9a3d340b880171fda0484727898301f229dc60f86152d76107408494ef14b200cc0a880011c1a2ec2000c001130610744b489a3130e277c4c08a4316ba0744047810f014601c46d541518002260c20e89691346261c4ef898114860f243b3846504460744047810f065e30340218f0900e22e6c33a8b3c80e301c48fc844881f3047c07c814c8243119439383c919062c646a88fed0f86005c7a68b171b9a2c7c56e8f1d14ae0d1c60f86151302393c4c18a4313ee29dc0a88b7701f25aec159841d12c653bc1358033088e04843838c8b05ae07e44e841218f86001c53c8cfd01e3322c16b812080671854019870901e21574351415199062c646a88fed1e9a1f0c00b8021130e277c4c18615162e373458f8add14361d9c11180f92d761074084800103a2043c1978b59008619ec7848bf881f32464baa408f930e260c4ef841d251e1d7c65281d1065d022e6298019029a05c4045863d0792047c23287c31906005c58c8b1f162e354478e897115ba32647a68fed011e2ddcbe88bb103f62604180834f148629940a884491f7200d47e38a450f4203e4281408f99062c646a88fed1e9a2c5c64c8b1f15ba286c3e1801700421d9c1118bb106022bac1f6830113021f0c04c810e8117022c629407d8c1e01f2045c14d25c2006408f87c319062c6458f8d5115ba3d3404581711fda005c5bb8b5912322b940038c692ce6316c159808f060e05720b8d0330299022e6418b191aa23d3422797470cb21274606929d1db2260c20e808b206505365ca811f18a6018c641411f800e3182087c9871306277c0e8991312c502660ff8fbb06a60264a3440f98a562332045c6bb220a019203ccbbf202a2ef200cc03d000f001c51385db000e00645149577024500662ed8b950032001c1c583892e422d644a782f7000e28a492187eb032a12a40ec87fb0ce2004a00cc5db172a001c1c58b5902e2001c1c4811f2e4228a403c8019011602c46298c3d17f2303488e8c5b01f21f243ad934a8117006448c810e8033001c514811f2e420e240b88079003202c46298c3d181a07dc88e8c5b01f21d6c5038a05165e2a4449383250c5900661c4814d04161fec00c838b00f222ec0588c53187a30340fb8c1f223a06048198243049e2a7c55e90f923560aa404884f10bb2022c2a74181983e02c45e595c3008a5eac04b824f153e1e548d5407980f219d40874171800e0e2c08f8013212262ec47f8b19162e37340588c53187a2fe460f8045262228920a2c3fb0d82249a08fc5db172a001c08f97688283142c28784a92e8d047e5ca800714525c849708669021f02c46298bcb008a2c641ae8bf881cf1ad45ff4093910a3fec017406d89f60932029c011048901062858ffc806f1bf440e4007823e014c02080070162176c5ca8be3181a2ec49208d5318f5001e020811f0282014c1de8037043a02c42ed8b95183e30345d886bb000e03045ac97c717f202741b88ec91536192c4dc852d0289001e0588b95023e050402983bd00822ec41808c0d0bb601b435d81390792087401b8007043e05c45bb8c5b0cf62fe43f08eb326e62c643b1809310a211ba049c6bb1aa237acaca846e80fb1aec76540418082014c08f80b10bb6078c5ca404180a6050410e8037000e0604087894f00fa03ac22b818f007601043f1946f0432039c8728cdb04f6024c46a87ac8303087400380370282014c4a7807d01d6063c020810f02e2115c01d87e32e825ccc20982f5005e03fc09a8219036a2354a59410f800e087401b807d00a6047c0588229172903ae3f18cd32a8a1a1a03ec041129e06541d095bf00fa00ec435407d8fc6334c01f87af27d617e410c851711d25b3c442923304fd014e0a0821d006e047c003808301d601f408781710ce2060408a805283032e5405885db17c6307c5fc8bb116ee2d6462d89031c96100404e83011afa2c6435f90cd0526017c0e3405381061f8c44283af00a5043e03e80eb043a00dc82d8141023e001c3b38a69022a19c405885db172a2f8c60f8bb116b212044818e4b0802185404e830118b62c6458b86bf201237ac40d829319323734428932f058d01f6075821d028200dc3f180070ce2043c03e845b03020f1c55083632176137492a41818076020c82d87e314d2364c10986db0dda062c1b48167262d01f6075821d006e001c0a08671021e086c3f1891920b6334c01f87af31aa4fac2fc82190a2e156c85d8189005e1724007807d107e5a3c1ad83e707d202c480485da821f087401b811f021e5afc10a410f82e20852075c037043a416c0a0811f000e253c075818f0ce2043c09c8b0d08a6104c589410f831e00ec4a7808320b61f8c020946f02e2085410c97330b8a42ec46a96910f5903ae003894f043a00dc82d81410fc604ec33880eb021e104c2e288850dda064c3058233007e23942e88bf4821f087401b8007023e1f8c09d821481d7087401b80830282001c3388cd3129e416c3f1810f05ee29a412888f10dda20fc2fc803f0126084417e85f10c76017499d843701d6088410341418bb6001c08f8659172a22ec4818b190162090c6064037806e176a046c5510d3500de08f821d011a092c0a080b1172a1d9c45d8c5317c6307c5fc84010c2a1f2427d835d28be)) (q (ReplayFast.packedGroup 6 0x19b40368bf880e300044808b19072e1534ae18c5a80df00044808b19072e153462d8c3d02de06fcae140278d9e42ba00ccc4900de02c401397350032314c6068bcb17c62ec43a987bd07e20c244ed890116322c5c591927d159a354451a92cd193225d40af8e7107ae0f644fe9044804f3124013872700de00646298c0d17962ec43a987bd00e20c24480885310ba2c6458f8c61259a2964538860f0e1e19843328bf92efe2d6400e8ea5014e047c5bb40a78002253c81083ab05ee203412a8eeb014d048600a92c32eb64b0208fc1c125e6327c98d40279892240c58b8c99163e2b7458c8d51159a01bc00c8c53181a00f461e8bcb17621d4c3de94db117642cc0b7830902be009c727819914b22be44d690ce80df02c4624806f18a5042e33098ba81ef183c35d92c106de01844be406f80de1c9c00c87530f7a240458c8b17159a34a46a8815f181a2f2c03881250cca183c35d8b5906de2964188897c818300043fb894f072e027c05340718ea61ef44808b19159a25b477386bb00e1029e41f90210113541447740718f7a240458c8acd0ea635440af8b171dce2494a7b83fb07c6130c7278c2105d501be0588c49002a01c4a8198af16322b346a88d29162e006431e8c53181a30f45e58b7703ee43b43a9896d216625a41ea89a306de296469d8f170622061c0374071803201c44818b191aa2022405387bd2801029eb00968c811330ccb7a972280e3307439e801912022c6458f8b17159a34a46a88a7115ba314c606803d187a2f2c62481f711760bdc85994db0ea63b9c242815f107e039457880710112183c1df809706de061c78b408980020d5c38c86570d1602ec403950526b101c63a984f102821e6c9ca8bf92e7e227a02fc5710bad008e25c8b368033196400c80b10046540cc578b19159a2c5c64c8b1f15ba35445e58c53176230f46248b7714d61d4c184816f216643b47688cb313025b82011c01900462f2c02f98bb0cea304c6188ba508722d3202fc3f100321194b9a89010cbe03b2011c01917962f8c02f8c1d1892240458c8b1719322c7c56e8d5100460fe41fd8c53176200f461e8753061222ec0b793ff033229644c1898721922bdc4d6405f80be196cc5d405f80020eac480807116310066058805f2a0602245e583f10046022402f98af163200645e540898002017c04d9503315e2c645f1839700fa2f2c01183e907f60fe419e833f037601746248b5916ee0224050cdd717f102263108523163e2b744b88b1914ae2b3431e8c53187a2ddc3a9854322121ad40b7916501ca260c532838114be022490990c90d35026e00080f3171d01f60009503072e01c202fc65b3176240458c8d5100be2f2c9e583f12042008cae1405f8002196cc5d8901163235441cc807700460fa419f8be316fa01f4810805f004901f600096eb09b21bd4254933680ef00041cc8071ab86018e624805f800200ce2a68c5a8047517c010c6b5187900666a881252795005618a80018bb62e5400080b0800f31845fc8bb117961f6c8ca4001804600cc085802300025c8401080190106047c0038b1912021f6c5fc4007800e0052022c51d16ed00ce81980012e4204e2011c00117c5004e35f86c11c9e41d400940198bb6001c00080b1172a314c6308be329e62c6400acd51192201dcb39401393ee5c5a000c5db0162001c000801314522e5463080a107122fe4992806323a5004e003802300662e546308b5916ee1f7404d8bcb0026303403e90328027001c6308b950026307c0198b5912062c646a88f4d164226dc58b8dcd163e29c44b8802316ee1f7404d8bcb0002005400c872708ca020c5fc814d20660a6c7f693e513022724645818505ae381c818805f0642071ca54935a80672e5401980230026001c6308c1f16ee185455c87dd01362c6400b8d291aa2295c7a68fed004e25a453e89bf008a303435d92c125863bfc63792a7063e065c2ae87070f7d0116338801880672e540038c6100462ddc3ee809b1449008e5ca8023000200543f48013000e00646308b59183e240c58c8b1f162e34a46a88a1b008a3c745388c991b9a3d345e5932501822ec4c248bf9060202743ed8fe7283a200c0f7807100664f9400b829b131901c660f911d181a4f8c0aa932f131900ce63087db0e4e188448c967318b63b9c8af85892316163444798b50a61008e5ca80010026005400c81950cf6029c111800718c22fe45d88c1f0fb60c048e9802316322c7c58b8d5114ae011478e8c991b9a3d345e590330c2a005c14d935b006626040138e4f14fa26ec0388c8b1fd647e47e380a3118e409c07b8921235e1a82087c13d0285029e3f48007264a084cc6a82ff190249a484797c1096255ac01f8205038a12ca009c0a71452048c000801906e6196400940a7972a029c090810e82a3216c16e8925050e40c20a6c8590bca3b9c2c682728243199400c410f821e2d6403e8c0c821f196400c41099f82248c35d8bfe81f307ec58c8b17069a296464c889709560d4a000c0b118a600045ca408fa6fe1a7407a895c8003047c3e18001145200641c4838b01f2023c0ba8b59183e185447f867b162e2fe46e68f090122530207cd033011f047c3e18bcb008a379a000c0011729022e42d88c705062492000c00118a501c638480a5209900ce7c3822f12490006045814d0792) (ReplayFast.packedGroup 6 0xe5c81d81d10a4901ee6298c6119062c645728d510f8659cc62d8c6912462494c118e7b0eb60f3c3498c848087000403a8bcb18a600643b388bb05da2ddc3e58095181a1aec307804317620c2403d894f01be307c482872b29c6294c4478c5b06522fe206fcb77176207ec1848c0d0c1e19845fc8d851632538c6948c5b0c56218c25c878f03761994aa38b588087000403a8095181a183c35d8c5300320bb45bb87cb11762f2c3b3834702ba1c9c08f81b5183e2fe4b578ddd1b0a13ec25d8b19163e2c5c4b88a7115ba3734b7b8cfd1fc6321c3848043049a41ca04ac00100320bb45bb80751796314c06f8bb10612025460f81870cda19c45fc8b5914a63ada0c3cc1f0c2a1f2c61e89010e564d2c58b8797276102560008c5305da2ddc5d881fb06121f2c45d84650cbe196c48080e1163e2c5c221844512e229c456e8c99012a515206fc00118a600641768b770f9601d40cc80c9187a307c0c58901049e18545fc93a7162d0266a34905480eb01d45e58c5318c2320c58c8d510032061c06f8c0d004e415c94e89831302444c5d88309162e326458f8add1e3a34a43e1803d0ece02645fc819716ee066c4f6419798c2314c23282232b8659cc62d8c69118e5e747e5409994be1f0c291867b16b202648678c850eba133c1168962830f01d46308bcb18a6320c58c8d5120ae1f0c01e801901be3034013929d1306061c0cb85230145065e00c807501be303401e8c5318c21f0c5e58c83163235440139057253a260c0c38c1f223a2c7c78e8d290e4e570cb398c69118a06cc1ee4187800230341cb8c530cc219945fc8b59289e05ac5bb943f0c4e00440dd849d19f6375c0fa806112c505ae00083970cca1c3c33081e52eda1cf4b1b93bf00ae583c36c93f50d59037e01e866d0cb2028eae189ee80eb00045e58c5300321d9c45d82ed16ee1f2c06f8bb10612028c03d8075183e44744828b1914a62c2c5fc81fd18b501d65bb81fb06121f2c45d84650cc22fe46c28b1f162e25c45388add193232cca2a8443088a19945ac80752a8d02565fc8c5316ee2ec40fd87cb16b21be403ac805012a004414086a900ea16f42d9853680f730340fd83090f9630f40fb890101c2517c7738b1f1642110c22283fb07f22b74561816b26c6162c2c787311e2e01ec6c3416b92022c7c56e82372c365b84b1840a380020bb445d818718a62ddc5d881fb06121f2c61e890101c22c5c221844519323734a2a816b183e028c8b38ac482d7314c5bb87cb12022c7c5388971187a2ec40fd84650cbe196c5ac8bf90df22014008828129a21aa206fc00100320bb45bb88bb1796314c3b3806d02ba037c0b587f702e2307c88e8bf90a4a361436c8b17275227e20aec001181a0e5c3e581f71202517c7738b19163e2c5c1f483fb07f234a49cd833d2f2601740dd86311a76163c0cb88f51c9e4d8c0d895b280db0574036813a83a31394436866d03a107661f4900883a30004439878f03ca204a0e3d5f30d590716000802b005221a20dac0010fee0e5c17687f90286006c0da802b084234140db84d7095214242a741b580020bb40a1801b0ff21fdc4a788850a4a1dc458784e105de153c8ce9398833300044a783970fee40ec442852509ca1ba4668863b0b5259042b0878f09520cec24a8493031e5ca20c5c001072e40ec558416b82e205aa0c3c001015222140c08cd103be33a20c0c0a902ea22140c081858002139426e87851db9060600086d70f1e18ec27696410bfe159c8f740a980021b5c0c98421010e04fc31d93d5015105d611a800082e300044a783970056064c36e81b7162a12a20b5c00105da050c00d95c30ff21fdc4a788850a4a2c3c3b886d909c20bbc2fd85a90b9622e20aec0010fee0e5c81d86d7110a14942728cd10b522e7c31d41558d0a050e00083970ff2099209dc001072e40ec442852509ca1b7caea88b28273112c5b8412383ba2fbc3f08b6c823f000417683970fee1994a278941287e189c05d821510c604eca8287852caa1bd4b9440df80020bb438783970cca1fdc4a0943f289e189c0f385cf17ea1494a3b85670d590036000802b05964acc07980df1ee61c642b1878f001a4fbc70b86ac81ef08945b7404180020e5c17687f915fa505c00d862709ae142c02097410f12153c2b68ce511ca056a064c00105da0e5c81d8525110a00b42728cd10c4e0ebc10a85690dea19ac2548912814f19bc000406d80020bb432f83972076221429284e50dbe18ec6688290803302c4624806d18a61ef44808b19159a1d4c6a8815f17962f8c1f88e7107b6501c23393c9162e373458f8add0032307cae180490c2a33f43608af714b20dbc4cf8e4f01130c444ae406d80da02c2038c3f9125501b6624801500da00646298c1f17962ec43a987bd0612240458c8b17159a354452c8c9902be18540b581ff1d0a2764a55812519d501b66248c53002a2f2c00c87530f7a240458c8b1f162e2b346948d5115ba37340af8c1f00da4474606836f140a25b401383111c9e494c68580c914ee0bac59680f70abe13fc257406d8002006460f87bd12022c645668b171b9a2c7c56e8a7112e235443a983970a9a316c037807100da31844298d7312b62492036c001072e40ec60f894f0fee19c47fa8b5927ca33f4036809f011101b63388b5911761c9c60f82f716ee)))) (q (q (q (ReplayFast.packedGroup 6 0x6044bc68ee68213240c58c8d51020d03f6bef8000817b240c58c8d291aa218ac35240b7a916402202cc0b70cf601644818b17193203f405b866101790416240801881fb000402c80b70c0200643f6866101ba19b407e801b12062c646948d51020a036cbef974104120d5451f802f0aee04041de978d124620fc78184b9021104062e787130201041602c8019016e240c58c8d51036219b406e86010fda22942d581292b865e34491883f11c604142c940fd8cf602da06ec00104260e6455140598002006405b8059029e1984336860112062c646948d5101ba06bc00d820901fa20fc49186af2f1a00043f697df2e8200bc0c98661129e19b40928b1519a600fc17788ac81fb00043f697df2e8200bc6728d05032619b497c8f0321ca12e40ef833901fa04fc35785cf077a04263158c0c81bb000400c80b700b2053c33689031632354406e86612042121480486af07d2042400d816d2f1a04920b6c7ed19a64be47d181bd05de0bd4017803f0b4a6472092c94f031e1c4c4fd410980024dac49a972e81bb253c33688a52b86037441f8107af1a248a02cc0b700320164075c0010cda0d9c1cb866101d65d043394059929e2934336818b204240241f480010fda0e5c55083670e3e0cf4525887100b102fe4818d53021102de00c80bf020e05b405b8903163234a46a88f21107e07744818b191aa200640928e2e816f02fc08380190fda144c3d981ef1762240c58b8c99016e2f2a0b6c0bf0032020c4818b191aa22f2c59380bf020e196c00c8083024b12044818bcb16323544b9a8c3d1892287c5f1816f27960fc40b68124820f02fc0dc8019020e06d44818b191a523544790883f03a238bc0eed6ef1e0507463f688a52d7e16ac09488eb11d20be42fe828f178d06d608380bf037200643f6851324de240c58c8d511c5e3c84640883f2bc5041e05f81b90032020c4818b191aa2041c0d8d02102bb59345e541078fda2294b5f85ab02521504ab340bf80321fb405f815d12062c640838bcb0362307c61e93a3181906c64818b19187a31245d88c0d03da4474c614107800202fc00c815d029e1fb4289926f035245dc0d78de32e821eccc13903d19ca212446888d5020d06a6481819b963235440fb848482bb0d9c0ae8684832f46b4000418b80021fb41cb8aa10b5628fc1aa850d030f4954525415d80021fb41cb8aa10a2654040adc0011bc62bd205fc00100321fb4041815b029e196c4818b19162e35445728c9917962d6460f815d013a0c2465a91f9187a312422290b3017e12148108c5b0d9224943aa891b07962604415882f0b72322a05fc903163235448598b17193251540f78acd114a120405f87b116ee05bc27881f325463a1447a815f1c9d057600c8bb102b7000404187ed02b60fa467290090bfa20fc81088a52949056e00083670fda0e5c5508083235a58d451f81eb052e056a0aad3d9180d054e000839908fd047e4808d532ce103e604b8c0680f35d7c03c86b5186e2f54a038c3081eb062c0aa407b89f633f403d40edab6a0002070c0010286053a038cd511a521aec3078deb1aca2144038407ba7ca0932029cb51006e2d1a021cab72b8e014a01ac015177e057c20540198162010c01a801918a62f2c5f1803d18c20fc43e18c8308ce005c58c8b1716461b0435d8d511b9a25d46069057078219c47278b5900f6262c32c8cfd183d00660008035008600646298bcb17c60fc40768bb12e6a0c240708b771b7e316c3ad89db181a16045ac837728362b2461e40ed97c603b460686bb08ce1ee43e580a716ed03b600083f111761d9c29f8b770f960fbc2338b19163e2c8c35a86bf0d8235444b88add12ea30f49e586710cda2d645fc801100f603b49b1898115762adc64540ed85b60a2411e40a78a66000201ac043006a314c6308c83011f2c646a88075ab860722032c0010f721f2c3e1853316e100d600080430032019403a8c5317962f8c606803517625cd418480e116ee36fc62d808f1b0a3b1c5fc826f16b1023e3ad830907e22c6458b927d1aa228d45858c9927960f5c308904504e206a4ad9403597c60fc46068c530e4e0d1cae18c5b0eb6023c88e8c1f12064a3c58c8b1f162e40241878d5115ba3734013827113c62ad417584ff19624a8c0a9870b006a44d468587a30f96080a047cc5b17c60fc43328b591d8e402458c8b1f1646354456e8975004e09c43308bf900f61f2455b83b480f710f49dd407580ca010c5e58be303ee54ec4814065800222ec021801900ca1c9c33686710cb2240c58f8b1712e229c456e8c9918a62fe45ac8c1f017a1f2427d853f16ee00444d58537049a16cc2d890d080cb0004021801918a62f2c5f18c3d00ca2ec4b9a8309087203845ac858116ed01960008bcb17c60fc461e853f16ee1f2c1f78467163e2c5c3658add00ca307c95a95c318b6571c11b8c8b0a021c0c44d90d080cb2f2c3e583ef164625d459089b7163e2b7461e834707e218f432f95c30cb62d640768c5b17f210f455b838c808702c400c8c53179601d40218c6119061f0c58c80171a52354452b905700f6205c0538c0d0d76183c88992c3004e29dc1f4898301be2ec41848aeb190a01943af80f5011e16dca9540df80024e6c02e92c0814f01ec6298c61190600f40538b77012a2ec41848659183e185407c40958002) (ReplayFast.packedGroup 6 0x312462d8c1f17622ddc59b93b902c216340e086aa817b00045dd8088809738dc0008013204224941f496170095008e011863a809f38dc2328013204200e424289250d5e0fa4093865f009612344808b19159a00d40448c4917f22ddc62d8b5917622cdc9dc8755061212e42c684bd14b218ec994805d009e35f2044c001091a0e5cb1a939b0376017404493b917da2dac6eb8b4c81132fc45a88dd716dd00d68108485124a049c5e18bbf0eaa4f2401a404b800200e400e801300320eac3f782f704ba06ec4818b19159a31245fc8fd918b501265da87d5177d004e0098039309a240458c8d51009602f45e540138092012cae1881700720414246890116322c7c58b8d51146a37345e58be318922fe460f846707e24f2c30a885f06de004c3ab84bd09e620c434884ae80271b0435f8e4f0112004a024c04b2b8600e40248105091a2f2c5f18ad51819012600c804b2b86205c01c81072e6a04a4246890116322c5c5918d51146a32644ba8be3179631245bb8bb127960fc442f8049061241144ff83d725a607cc1344129800222943f786591bc647ac7948a0103723db4b208247047e0d02083c04b2b8600e400c96bf091a240458c8d510cb22f2c5f1944b1879012e08380390252012cc268901163234a409ec11b2b8504a600081070072012cc26890116323544ae1812918c2604449283e92c2e06d2094c001009600e40948815309a00644808b191aa20e5c550968700ba02146309811124a0fa409e833c8253041c01c804b309a2404ae1816d0032041c0a3804b2b86318401e86710251051e000807f2cb21cf4b7588af005a159441e933f04da2e3c0a941078096041c20795c2820f012c037c6590079012e00095c30072041c025883f10ce3fd4672806f0316000479680be80df0004025886719ca3fd4043939b00dd012e08380192b8600e4025814703171234482816d963234a408dcc0d2efe046c60f4147914a1fbc17b94ad0b2a23b483685aa8097012c037c0390032055c246810708ca570c4808b17164232646e689b700de1c9c3388bcb17f22ddc60f8bb116b218541848eb1013a4f9400887071afa47e432e406f92022c845618b171b9a326458c8d511aee570c61e8c491f821ad41278f8f02de2f2c60f8bb110be3bdc3998309028e417a025c01902ae041c0ae8107007200640ab848d2b86240458c8b171aee354452b8dcd187a3f0435a824f18922fe460f885f209a41f40378db10096499a0aec001072e40ec452894f0ce21fdc5c896df23be5a1c136802f2c8215a441e415780021fbc46f4107ab86041c01c8c0d0c1e1aec62489a717f1039e35d80e6820f000400c95c30072041c41f807f091a053632c80211dcd041e00c8039020e123479395c3003200e4083814d02ae197c24688bb08ca2404493892316322c7c145897118922f2c5fc8b7717622d6442e830907f600444c18987142645743b681c1219229620abd5c30d6a196461e414d8002197c01c83970cb2008449383e9067e0cf402e813d837604265fc8b771bae2d62083c7ef05ee19646f188e30b2a180a05ecbe318c2501c6244007800e2f8a03ccbcb07f201661f18c6117f22ddc0a68b58807301e402c8039021101e600c8079010600e4ae18107077a240c58c8d512f1a248c41f990d097202f203cc059007201e4084c90301e32c646a881c880f300e402c807912062c646a8808faebe5e34ae140798cb619d401c807904ea620203cc08f00f2016401c801903a228444808b191aa25e34baf40c3963235440ae40798032016401c81d11422240458c8d51011e19b403c408f80b200e400c81d11422023c4804039803203c404180c3007220fc08440f1818600e441f8109000203c40a780c30072016400c807f1422196c0da40f18032016401c80c3107e29345088ee70d76062c60640c3800200e441f80590a46006406195c302ae07340d7816d029e240c8048b19163e2c5c1f48d511e3a32646e68923024e064c5c1803d0e4e2f2c60f8b7718b6318488e8c0d17620fe43ee81b30d9a0c244c0813d117a03c20c9caf3000105b60008157035e1f9c0e6883f072e12d4550852503aa3c444818b191aa224941f4939b07665a0c00d991d1495041e33081b0818700e402c80190106570c0ab40398032041c0c58903163234a46a88039181a183c35d84850c5612e4c8640398002062c083816d00b200640c981a90fce06bcc86878b09c2135c0f381df005e4aac53f968f1706030c01c956326f106a662481a9183e316c6068bb10eaa073a0d4c6610351064e0008019072e064c00c8059020e062c4818b191aa22c5c0de8acd20421214b38812703a22f2c1fc81dd18922ddc62d911d181a1f4c1888bfc83bb2dc46218c072c4a31542398bfd06de0c4492941d18fea065a0dec661007904a662487cf0369041e0b68059003204a4ae1818b020e06f41de8c6103a2643425c8b77181a1f7498141d180b228440da41bd8002016400c840f0fce1e2c0ef8b82820f000402c89031632354400c81af18c2604408341b592022c5c6e68c99163235445e58c1f189231845ac8bb10c2a3bb400b809d06123bdc32586c123f20d4482b91fa8363016401e4129800200641cb8a4d0316570c09481938fce2184c86412980b228440948c6083170164336803c82db016433d803c8253)) (q (ReplayFast.packedGroup 6 0x16443608c6117962d6442d898316ee2fe45f189e700220b841e090b080f30164004819c80b3007c00980c30031007e71b95c3003e00240e4403583b20d0a00fc0010032004c01c87e301fa00c482d802f010e48d431d84dd12062c646a8801f03be4f5487283e9107e249200fca7f2d1e134c35685d10caa059cc314009806a240c58c8d5100b220fc491978d00b2002441f8013007224941f480cb159e240459089b7162e373464c8b1f12e23c7458c8039006a007c02c8079107e248c00995c3124a0fa406580b517960fe4093872708ca316c5bb8bf9181a2ec4889929d0171032ea1a8000816b002463040a980021fa4c774079800220fc00f8035001200640098039072e0aec25a8acf2a7224042e78b191aa224941f4939b01520cf402b944f0f06570c0e681d527161ab4b4184e91a91016600080350012004c01c8019319e2b3c4808b1900f2032c60686bb1dce2f2c05a881710865b2402c80f8816b000400a803900260064c678acf12022c646a880270d763b9c961828b1a52183c58b8a5718c221649bf8a7713062ddc5fc89a11e324b0488184bb05e620e40dd80b512c5032e0008009006a00e40098019319e2b3c4808b17193201e458c8d5101d2248c49281272b86119458f8f1d17960fe46308b21136e37344b8801f0e4e2ddc5fc8c5b181a2ec4366911301730c244b48981139a141405c8b590cca44740878c1e8173004495280d5148e224c16440b5835a05f203cc001007200240098019319e2b3c4808b191aa2007c01a839700e6570c03c892512460fa4357939b067a01740dd8109015300041cb833d03be079c06c80b91a1e0ecc3c28563308101e6004967280e72c646a88d29181a01c696183e901bd01665f98c5500e2301a01ac001006a004c00f8671003200245dc805900e6085401c8acf0032241458c8d51107e249477386bf0d822c5c6e68c99163e3c743c9881718c219645e5829b16ee2d6460f8bb107f24f9430a83091c9e485c05a407380020e5c81d886f042900d602c82150002005403c8013003e19c400c803900122ee45678905164226dc58b8c991632354402c87270c42119401a8ee7124a1b0435f83e90c6e4e6c5e583f9130625a45bb8bf916b22ec44d089cd00220c24282807280f30004009801f003200e40048bb9159e2414b3980350002139425c8b1f12e219c431b8ce718c206ec5bb8bf916b209cc4619030806b000466887890f1e43a4a65863b2c8213b419c833b0ad200d202cc001001200e4009801917722b3c02c883f1dce240458c8d51124a007c33887270c4201e202cc001003e1b5c3388013003200e40048bb9159e240458c8d5101521c9c3108873020a032c0748cd11dce2494272802f04ee0162082c0010c761e1467440e98012570cb3940cb80021b5cb208185290613b419c833b0ace00d633b91ee803f00f4004c01300720064088800900172ddc3f08bf8801300640098031042a00044808b191aa2004c01c80190fc600d4ade8111003e00c40048ee7124a1abc1f481f70016032c0748686819704443f1870f0a32041c08b86ad14fe2212005c105025100264808b191a5200d400c8039002600c43f1883f0f1212e4b5481172c12000400587e30f125aa4ade81111bc62bd428c80cb2172002410b871b0d59002e00087e301fa0e5c00580010fc61e24b5495bd02ca05b40c0939b00ae1ab42e88723030f059c525418180021f8c3c48ce51c3e136ca5288ab030e334a0b6c001072e378c2b9824882cb00041cb87e301b2378c34041178fc61e2407e894f16521c4c0c78101239600ba088c0010fc663ba01ac0190072004c01a80c38062085201ac00120b633943f180fd005e021c9ea8bb9030248d431d833f09ba0eb453f86892d1e378c3298af480631f8c07e86792246045a009c013007200c4c268901163235440e48031002600d401c8110817300041cb80d91ee6609438886ad2be60cfa027c001072e0d946a4865708ae5eb201ac04f0c4200c40098039309a047c4808b19159a3544232803507f2408477380b90e4e0f8c2c686e4817300c401e404ba0422b346a889251ede012c1f88bcd17ae2f3c3aa8e4480972efc3aa80b88093030c48040318062004c8108039009601240b083f1201105865e687d517ad012e5e58031002640844808b191aa25932018c04b002600e4018848d12022c64566812481d300044a783ad00b6065417782f5162a125401f81650e2603a44fc80812e2504a600083970fee27e4389871122210496bbf8b36820f253c28c84d30bfe166c3a8818f25f10416000870f129e0e5c3fb8751031e334c0828249036e158c9ba4105aafa2b02018c0010096004c810803900320eac3f782f7020a02fc08380312cb2089c00e41078002253c00c87ef075600e40ec8128820b000400c87ef0756012c009902100720584481900916320fa46a88197090a0414357816d129e0d640928663003a041a0b0c00105ee00643f783ab0096004c810803901560414481900916320fa46a8848502c205b6b0087d517d5041600080190fde0eac0258013204200e44808b191aa224941f4810502c3253c094c3592e5e198c00e818f020f4924c954105a04207dc773404f80260852025c04f009600e424680132042241458c8acd1aa211948048ee7006a0fa409383f9017a) (ReplayFast.packedGroup 6 0x15f46298bcb16ee307c5fc8c0d0d76016c2d1874d19a21e3c13681bb00da0b4c46b85a718b61d6c03b80df07d20cec13f809100ea321c42882611416270a03bca911a520d2c50240758eb613ec04896cf190e491434b849d153e07e40fa83110a421172036c0010ce230340ca87f7129e027cbb196550676223ca82827f18b602444608f2b190d016e27d87510df65bfc4da8a9f0972295c04685a880b3048c4088c53183e31245fc8c0d02364af409640498cf60032019c027000e0adc013800d000e0dac020803180021fdc4a781952b7e00c43a886d90b9e339417a805a80631c440bc4027800e009c1bf80010062009c176803f029e314c5e58bb1183e31245fc8309069100c6013800706fe0004013803f001a253c003836b029e19c492183590842339436c85ff13f21bec38984632ae63fd46298bcb1762307c5fc911d1556316a013c00105da0bdc01f800d000e0304013803118a62f2c60f8c490f7a00cc01ccaad181900ce0008b5918a60bb462487bd0c2a1d4c3fb872711760dac81d96eb0cda15f45fc84fb006658b46e48f2f101e2b7c25e870706220c3c6868a0b12be3c2454480cd0bde14da019c00118a613ec5ac82ed18921ef430a82f70e4e22ec1b5888f2caa3fd462d889b113a00cc5368a9f27ca232c784403389f61ef43a98acd14b21de40ac830f037619143ef82528063000401382ed001a0bdc060803f025619c41de8c5318922fe40248c0c804f0004176800d05ee030401f8c53183e312401880272efe1702013c001000e0dac0069383004e29cc2e740278002003417b82ed018205c43fb8039000e0dac013403180021ef43a9800706d6016417b894f013e1fdc36b80312dd6052c3a08bf909f600cc5658cf10f36223cb2a85a50b36071c31d4033800e0dac3de94f719d612e40dd863b04a657cc1078b310d59009e0008c5318921ef42e088ff09722c640138032807305c401c405980020bdc0ca835902961b64672403f807e00340038665008100fe0068007007e19941bf403f80020bb417b800d000e0dac32c80c1021619846298c49181a5dfc5fc87530eee2b4c699803f0c1e012635d8e2c807f000439e805f0e2e199432c8171007e1abc36c80d31e6500fe000817105ee052c01c85630d5a015ca3b939b08f6352201cd5d3000100360038039056e000401c800d05da00fc0a798bb11fe2c6458f8acd1aa22b745fc8c53179630f45d88c1f189213ec85983090ea61e7c9a5815f1d0e07fc355403f86fe001a01cc00d007200fc02480f5024623fc58b8dcd17f2314c2148c3c8093540c47f8b1916422b0c61e824f0d6a22843988c53183e31242c58753037d00fe0008039001a0bb46298c3d183e31243a9824f0c2a3a342bf81be80730004006800706d600fc6298b770f9623fc58c8039027644740fb8c0d2b86526475d403f987a00041768347001a001c1b58c5318922f2c60f87531d1a1ef458c8b17159a34a46a890b302be012401f8b59223a07dc606960906de2b5c7504049800200541118465018e04ac1ca8bf914623a1c4c0403f8d1200c600096eb0dbe0bdc40384df0c7600c419d833704a6151410596410ace12da018c0012dd61b7c26f863b16fa159c39e84b70a12292c2548633007d009e7fa82de801b001c00682b7001a001c1bf8c3d00020bb4006814f317623fc58c8d51018e009c5e590b3002a2b346a88d2918a631240fb8bb12efe30343a9815f259a18c44b6893e804f0034003865f06fd003600088bb000e0dac013800d0092032407380590062513c313821510c601b409188ff1632354449383e9273601744438c0c80db1fe47da40598002001c1b580f302860cf409183e90a910126a8188ff16320104063809b27b23032020cb5907262dda006c027001a00e403680410d1500e61f0807d163100c65b4839316950036000802701360b2ca2180b301e619a438c81ef0246195c47f84f116322c7c6a88add2b8600c4b1b88770019009e00082ed004e62ec47f8b191a52354401c8c49187a01245fc89d718190126000873d00be0bb435a8d1d090a0fa4453810d273500e600082ed004e62ec47f8077163100c675f80311929009e000873d00be0bb417b8807004e196c0738c3d009200e424240498092016202fc0011c26292a02cc5f7114e23b2024c83f00723f02013c00102820bb439e865b0e32195c05d803f0bee009c61e803100732cbc6bb9050806307b42424027914e017a00fc0010033053c1bf40138002633c03f801e800f001c058400993621c6402740078012001c4818b191aa2004c606948b2585004e00989031632354400480748027004c00c8031042a002405b8001002600e400380190fc656f401880fd001220fcc678f032d5200d44818b19162e28d464c80492e6a2f2c62d8c0d17c62ec448d83f1109e0c2474a83d900b23544013405992d245ba024c7e301fa173c8728f0316e61c4c08086ad005e136c10b403583723ef42ba40078012004c01c801900b2001c00f8acf01e2240200fc0010576633c6958581039a169400e802f041a0a8457f40078072002400380590032004c00f8acf0091007e00087e903ca3cf40438034800f01640048039000e0024a458001007201640098019107e633c567890100f219c41a38b2312ea2c7c4b88b191aa2007c0048793124e))) (q (q (ReplayFast.packedGroup 6 0x38478181230051009e0588001004e00ec5088032807700ec058403f9a523544090403b8002009c095984d0067001cb3f8c0d018e006407c86bb1c6a3122013c0b10002001c013967f018e00ec0008007004e22ecb3f80c7029e0d9ca81801f803e40ca013c0b10002001cb3f812b018e00ccc5d8481004d00ee2468033917600a600c801f812e303200cd033000d0026000802d28063a72003c0070032096400c800703ae0064003800913d500363868a2b0f9e566a004c0010032002400692cf02ee084caaf955b258a516c3db9691003e02c40008009000e0dac277984d11fe2c646a88019011e012a00fc001171e2eec100958c801b000400c8009003e00a40f2976d28e2072c02e98b30f1e12e4006866511fe2c6469484508053007c111800917963034006866500650066003801900520102015c7c32aa500a600c8007056e02c401f8029005600ec00c8009000e0dac02480d91ee600340ca804f00b2016c567807311fd016e2f987e70a22138424140598db21c442b186ac809f57cca3b827e809300fc01d8019001200343328c5317962ddc60f8c0d18c2019447f8b19163e2c5c6948d5115ba444c02480712b8501266298c5918b60accb5d875b2b6500a600085250052343a01fc019000e010400c800d0012284401d80b118923034630885311fe2ab458c95c3159a19ec092403b8032001c020801f8ce2003200cc007003e0dfc000803b0032088c09580a9009e02c400a8009309a10bc58c8acd1a52354460f8c49223a30345fc977f18c232e442993e3009100ee01d801f8162000400f800900320aec0e8842f163234a4566984d007e04f4092403f80020aec49e8124803f000400c955f08ae55e415d800d0012001c1b586590ce2051c23f94bb30525a0c336833f1f3e61341f481bb005a076a00cc007003202c41bf8009000e006401f801f3166013c47f8b19163e2c5c6948d5115ba32646e68c5317962ec460f911d181a2fe46308cb9190e4f8c88990571302029404c404f8cca0032024c97f005900fe00c803b801a001c338837e803302c4000803f0076006408c8009316623fc03980a2807f000401d801928e6107c67284212eda07940068009000e0dac332816b0e7a5a149c593bf0e2e017c89197450a3e583c330847d08f613c42e998b30ea223fc2d38b1f00e62b740f081828077006400680090cda025432c89ee805b2cac47f4019801a088c0048bcb003230340168033983e02c400a860d136623fc58c8d511a522b3458b8cb918a631246308d730ea6097c0af836f2e1100b633080b11366303447f8b19159a3cd200cc0b1000200244d996eb001a19b45e5801911fe2c6458b8dcd163e2b746a88659183e15f45ac8c5313de31245fc8c612b8658b482b8899112e05149f2898c8033000409586650ce2307c606842f16322c7c5668a7115ba314c6248bf903863182006c03d0013001c00489eb001a002415b8006801b00b4004800d000e0dac00c837f0002253c17b87ef025619c4921835919ca17fc7eb935f19a605a44fc4019800e00241bf802d003200cc3404027a042009c624403380020024016800d0222006405882f70fde01fc0ab803311da334c00090210076312462d8bf90292423436f84b9116500ee000818d010a339451b8f3102c604fc0a49234806700040428033146e180c0c892491b4900ce000859f0b3a22ca00cc00100120064003402d8012001c01682b6806322ac2fa88ec805b001c004837f00020034088812b0cbe120462481e9004f316c5fc977f21190026006800700120dac96d825880130004006800706d600244a787f7005a009c01887e301fa03ac0e2802f110a1d3447489f91156061c6694031804e0034003836b001200b4abb80b1183e010450f911d181a0d9c06c80311156046c5488a971b9a32dc092803304323a647ac836480670004003836b01b222ac3fb803301225b3c87c85170ade1bec2eb40338002036445581952aee1fdc4a7836504fe0204be485170f5a3fd42b791df0cd5009e000800d000e0dac004802d2aee19b40cc86712076123447f8b19159a35440138ff502b9009e01381e901120fa4492402d8002199432c8033026e00ec455851b0e2a139c74c871f009d00260068007001255dc0588c3d00820d9c00588ff163234a46a8802d02ca44ba016c00117760fa467289251a3a416cae181e88013003445d800706d600b401981370076139c50f80b117962ddc0208c0d072602cc04b800880671fbca8082f7015500b6abb865f0081009e08e8393034d0036003800d13d600340038259001a001c0eb8033005a088c01388bb000e0dac063867b01da62ec62988ff162e373458f8add14e21c9c60f8c4917f2447460684fb190e1d4c71e8d0b272a0b0a019c007001a009c33281d6805b001c00680270ce2075a013c007001a0964058800706d600cc0008027001a001c29f802d317619d45f1839101de2d3a016c00111fe2c646a8802d187a55845dd4027800e0dac0138033806603b460e4033801a23fc58c8d5117962f8c0fb89f0805b075c003402780020034003853f03ae000433a8bbb31760fa447f8b191aa2570c8108924801b02c40038027056e009c0038041000200343fb8033004e00fc4a7800706d6031c3388195077a56fc024812300b207144428525005a) (ReplayFast.packedGroup 6 0xc00f8009005219b432c88ff16322b346a880bd090a1abc00c803100ba008a018d021005a001c1e488ff16322b346a88485024e1afc056828700624ee46244031801a2d4460b8ba9013a03da014c003003e00248108465000e0f2447f802d16322b346a88485024e40cc7e086bf16ee312461a802786ea02b2004c00700d600343f780eb0192030c17b807f006203cc6aa894f005204d2001c01f2042002400680190006009cb76978d05f5009e01380188007006400f8ebf2042002400680070792188402d88231892015448282fb20123a7458c8b1f0d7e1b041f4840303762b345728add130601d43bb8a5f00ba2ddc6298b5918b60704ae390c90226038c001804d1afa133202dc01908ca009e00f8ebf2042001c1e488ff005a2c645668d51090a1afc360802680ab0024006882317ae241458c8acd1aa23afc8108009000e0f2417d802d02be4f2401fc127015900f60068b7716b2307c03d8bf8807344746248e9d02424d2a012c8ff1632354435d80251245002600f9021001230345568018804f02b40af8c48804b183c35d8007079223fc2a48f1716320a2c2c7803e802b1b0435f877902be02e40d281a3140a1854349882f182d00260128009004e088c00f8ebf002a00d401c40159d7e188400689972cbe3b9c58c8b17159a3544492812718924f240af87790172069450280150e4e129c0814015801a597c58c8acd1aa2265c7738ebf187a1b246248ee7124a049c310800d02be00543bc898301721a2452f80050a461332012c051004e007c75f80388013009c004865901f50026013800d004a007c75f8019189200244cb814c801300d4004403980123122012c027001a001c17b80550376007c75f80390032009474e8430804b240458c8acd1aa219643bc8024807301ac227865901dd00a67d78080804f408400fc919000d00360588027003e031c00c80390f7204740338029001a02cc3a78b191aa2055449187dd1bf100360148067023a00e400c8027003e270400686bb02f500a601c87b9020a00f400f8007005204ac085810101b202d400085a10f0e2b3c241954500b63e2c0cf410b80721ee4082803d003e001c095800102161e242708ace825719ecc26403980ce006408e8038825349f44c64105823a303400c810500ce2ab2090c1a50171041600f81051365019e003801f00cd0476338803c820b62cc082802a82370fa4016402b805604e2032c6df246a0294032802e816b116c05a4119907e00b201ec01f0079000615d8000802b00544bf41179b8a0002088d4730001043e1068000821b2bfc000410b963a0002084c9410001041e6df8000820b51c40004101a70a000207cc825000103ce46d800081e3245c00040ef89220002076c4ef000103ae1f2800081d304bc00040e5a7360002070d3d50001037e174800081b35f7400040d59a0a000202ac0550001034eb1a800081a33cf400040cfa5560002066d641000101fe03f80008197633c00040c9add60002061caed0001030677e8000817729bc00040b9802a5c2205bd76d000102d6c4b80008167621400040af9d760002056c015081502aeb588000814b208400040a3aab6000204fd55f0001026ea27800081330054a7f4095a70e0002048cd570001023e9c48000811b00544e94089802a0c4a043cf5d00010216695800081032654000407d872e000203cc087000101de00a81d280eb0d0c0004073867e0002038c419000101b620d800080d71044000406583ce000202fc1e5000101461d58000806b0e6400040298736000200fc0b1003e017c45d80c70052002c01a8019012e014201ac027000e007c02f8029001609644808b191aa230f403287e301fa00d441f8fc1206501960148bf9004e007c02f800b04b2240458c8b771176031c62980651762294c60f801927b233e2032c00118a600a45fc8c3d004e001c00f805f001609644808b171b9a2c7443b806b0cbe10a4032406b80020e6c0138259181a07dc2a483e9067e0cf402e80f3047101960008b1d17761b7c473405f80020ec4076405996ca1f2c60140298002007ca388027000e00a463b86751176031c81980d11819012e5b487cb186500a600097411639007e05880291176031c0038059091a007c338804a80b319ec025404f98923544566902118b62cdc610875506ea37ac9669252809700a40258019091a012647f8b191aa2001c61e86b50091012e01480271176031c00385231892287c5bb8a4f17c6096461e8b19163e2c840b78acd1a52354452b89711586012c819865f0d6a307c127924d0552185412d869b0b5a44fa025cc3d02de07dc60681f1249a517c9f380e51c9e25ec544846d0eea07048678f168093246424240298162006445d80c7005219c40248c4917f230343ea8096809319ec014c00100320ec445d80c70052312461e8bf90d6a1f542a4809707d2491c60640298032009c45d80c70cea00a460689eb019e25ca023c06b180100ee60080ad020500ce4818d53090900a633a866901ba303460e8015018e23fc58c8d291aa2307c62481f7223a07c465c885f24e63a8412f8983008e4eda013c0b100020eb40038411004e0cfc02e98d92cfe00a400c8033015e053c56788ff163234a4bcc4033807a00a60008027075a001cbee8411067e12b4be484db31b259fc06388bb10ee)) (q (ReplayFast.packedGroup 6 0x3182002c00f003224040018005163234a460686bb1dce37bc41f8b02801f003c00c801f001a24040018005163e25c43b380830052004c016802516b22ddc6308bf905c2372c00b93db002208ec0d0898313ba01da016c901163e25c458c8d51001a001c1e48bdb16822d845e6803517b900a6041800d000e1f8c018905b005a03f404a802f00f2038403a81bb16b22ddc5fc954703de52dc3d98cd31f1603fc7c4400f8032007c4808b191aa2119400780370052316c9da8c0c805300a46034039800e01ac006807d0122039404d84611b2900de0078465003222ec0148c0c801f001400380030152119400c801f001a240458f8971163235441e4808316b2316c5bb8bf9001e318401ac0171fba3bfc0a8803e801f316c003800f006a00dc60f4035800e02a403587e320b603f4017807900ea003c2e28c3d0f0e178a007c06b0fc603f482d802f00f2038404880a902b614640c480e9001e0302016c00d000e1f8c018905b01fa0f1404a802f00f201ca00dc0010fc6229406d919d0a761eb2002c01f000a240458f8add1e3a2c645728d51000e0f24629967318b631846348ee7304640cc654801701161b04157400592022c8c4ba8b21136e000c006801b005a1884002803b0072314c5ac8c5b183e44745f18bb1006a08c201cc03b005a003400289011632006c5918975162e373458f8add1aa2000c6298b5918b6307c5f193e719ea00f401c930f003100f6ae38abb16ee0fa4088403b8006041c40b802d000a240458c8d290c42006c45d8b171b9a2c7c56e8a7112e235440038c5317c64f9c01d8727206600f435d87f9057a37ba01dc00d16b224045918975163234a40018767187a07dcb04817f1dce163c1c39362800b00b400d8901164625d459089b7163e2b7458c8ae51aa2000c006801f18a62d6462d8be30eb64f9c0028bb12f3a4b3401a8039113634947dd85b509fa4d0c41440399316322c1388ee720121b345574035801a05cc220890d007211c2002c02d12022c646a8801b003e2f8c0068b5927ce316c629875b0c7a2c7c56e8a571a52001c1e4834720661aec30792c11dce02bc585806104e25e2c01a808d14c62ddc00281a52dee06acaa3837a80730fa402e810c805b3034016801f12022c5c6e68c99163e2b74001800d000e00c401c8c1f18a62d645bb8c5b1762571c0fd88472c3609040984039868e001c0018031005a007c00d88bb12022c7c56e8a7112e200346298b5916ee316c60f8be319ea00e461e866d17f213ec4d5824c8073240458f8add19ea571c5918975000e0f240bf8929070e00e400884fb09f226ac4c6403980721c14226812880732c845618d771f1e3a7a016c01f003624045908ac3136e2c7c56e8b191aa2000c0068007181a00c400c8659005900c602f87fb022e11dc4428079014900b632d8c5316b22ddc62d8c3d17c62fe40128042803722ec0038465003640cc014c90116323544694800707921aec30792c3012e3b9c6f790610047163c04c401b8006001c04388bb12022c5c6e68b1f15ba29c44b88c0d002a006c8198023004e30f4336803d18a5009e58b8dcd01ad008e0038003010e007c606801b206600540cc80f500462dda010c0650c75006e001801f181a22ec32c801b0041008e5fc8c3d0022240459089b715862c7c56e8b191aa213e4629804318b5008632d8c3d0006001c043890108ca2fe400a800d163e2b744b88c5316ee316c37c8bb1002207ecae38929125a13e44b089ce8037001c043801500d6034c03e80e516ee196c0dd805d014100560068b58800702c400188ff1632354400f84852f1a0062001c01b001a001c1e4801f2042006400180210046119400a903512023b9c08f8c4918b62c6436086bf0eaa02b45668d5102bd008e01080030032007c810801b001a001c1e4882312023b9c08f8b19163e2c5c36086bf159a3c746e68027080626045bb8b59183e316c6308eaf0c2a4f9445e4015801a001c035807d01a6113c6ca8f051031000e00c801f2042000c00682230042008c014899731023b9c58c8b17159a35445728c4918b61d5400a4029803e014447f80631631008e0068007006a028c04f815308b652ec066811b00e50086037801b803e008447f8b191aa21214bc6801f004223fc58c8acd024a00e400f9021001a000c01088ff16322b346a88485005a00a4393803b0d9a049c00383c9004600c401384031c9e208c00d8b771892307c62d8b37223a013c5fe93b9097206940449331009a031201cc01f004223fc58c8acd005219840924029803e00840144031803e008447f8b19159a049400f802111fe2c646a88485204200b4566822303ee1c9c01d86cd024e198401884031892316c3aa80388043007c8108023001a001c1e48049104624047738b19159a3544492812700321afc02a8021004e100c5bb8c4916b22fe460f8c5b166e18549dc84bd17fa07049948cc32899009e5b08bd7004e2f6a010c659004101563368021803e4084011800d0092208c77380210031012600f90210046000c00682230fde0064024865911fe2c6458b802d159a35445728c991b9a12140cb86c10d7e265c5f1840318922d645d88c1f002a4f943e0404980920062018c02317c50096360840528bd008e01180248053066c47f4025800e119460680252065008e003806b08ca) (q (ReplayFast.packedGroup 5 0x2540088001001a0f1405d80d4801f000c3dc800901fa5d0401781150022119400c80150cc2003c1de800d000240d400383c912062c646948d51181a1aec3158013258500560068001002240d40078005001202fc0738903107e2c646068f031a524222008c0030002002c0048005001e00e4003801b00061ee407e974106aa0254017845b01fe04d474b853d01e1003e002800900060004041800a8013000450f800280030024007800700be001406580850b4a029402e800d010e0004c408b191a525e64819400f800e017c00280cb010a1694052800d01060074087400980121b9c00140098012001400187b900be336c00380cb10ee02940998031001a015c055806d107e021c07c810701fa003cad5827b026a40cc27487ad262e02fa007c0070012021c00280cb001a0004c408b191a52017c43b80a500ba000c3dc8cdb010a12e401884d7019e08ac2284009800a000c00480110032003c00a80dd02c2011c00b86bb003d005600689972f1a00ca008c007000a4c940048c0d001a006435d800f06fe00ca004c0030012004400a8161001e005c00fc3910065005e001800d169a1f545a1401580220024002800d01ba265c007803280230064001828d0d6a19b461e400f89020012004c00502ae0022002c0b1000a000c0078011002a00ac50e805f0032183c35d80172d66003454a8d772582620402e80b6802f000c3dc800d000e406c07c83cd0149005600b80150005005e008800f000a003400c8017003e183c35d8021132e620469d8b1900ba3544843810c804300640078017003e1aec3078005001a004405b805d03ae34ea00fc003087e300a00bc019000a017c008800d000e037c00b899700ea017400f80210c1e34ea010c00f1819007e00c800f2f19005e00187b9000e01c40368092802b12946294011801e000c0028007010e006402c86bb0c1e004423283c9120634ec58c801500d234a46a88def124e004e0118922801f0014001800f0026005cc59827d0055005e0078013000a000c3dc800d000e00c441181232b32196c271866d0096240c00b80210d6a093c6c58052802f01e40ba4013800a000c3dc800d000e03440368079021a029c015919f0245003e0028003001a001c043802b024619b432d804b01ea40cc81a8903004e0052002cc1d000702c4001800d000a0dac007801301da40d401c88228027003c0028003001a075c008c36b001a026c003806b010e01cc81a809127165a0c084400f800a0dac001800d000e003c411899700be044404783e909ca04643c7400f800a000c0068007010e0102002c9011632354400f8019001e001462d8c0d276a) (ReplayFast.packedGroup 1 0xbb602c40028001008a000a002c0050002002c0014005801e000c3dc8009000a03f4ba0802f000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  intro h58 h59 h63 h64 h108 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3531,Z916,Z916⟩,⟨Z1494,Z4116,Z1494,Z1494⟩,Z2054⟩,⟨⟨Z459,Z2797,Z459,Z459⟩,⟨(R u6 Z1069 6),Z3677,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,(R u108 Z2270 108)⟩,⟨⟨Z610,(R (R (R Z3074 u58 58) u59 59) u64 64),Z610,Z610⟩,⟨(R u57 Z1220 57),Z3829,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1763,Z2386⟩,⟨⟨(R Z760 u8 8),Z3373,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1386,Z4052,Z1386,Z1386⟩,(R u6 Z1912 6),Z2579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2710,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u67 67),Z3569,(R Z950 u67 67),(R Z950 u67 67)⟩,⟨Z1519,Z4132,Z1519,Z1519⟩,Z2117⟩,⟨⟨Z487,(R Z2831 u63 63),Z487,Z487⟩,⟨(R u70 Z1103 70),Z3719,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),(R Z2301 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3178,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1277,Z3863,Z1277,Z1277⟩,(R Z1796 u67 67),(R Z2432 u127 127)⟩,⟨⟨(R u1 Z795 1),Z3415,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1407,Z4068,Z1407,Z1407⟩,(R u70 Z1947 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨Z368,Z2754,Z368,Z368⟩,⟨Z979,Z3606,Z979,Z979⟩,⟨Z1540,Z4148,Z1540,Z1540⟩,Z2185⟩,⟨⟨(R Z524 u67 67),Z2871,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1144 71),Z3761,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,Z2339⟩,⟨⟨Z686,Z3303,Z686,Z686⟩,⟨(R (R Z1319 u89 89) u122 122),Z4019,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u108 Z1830 108),(R u108 Z2468 108)⟩,⟨⟨Z849,Z3456,Z849,Z849⟩,⟨Z1423,Z4084,Z1423,Z1423⟩,Z1979,Z2651⟩⟩,⟨⟨⟨Z425,Z2776,Z425,Z425⟩,⟨Z1013,Z3641,Z1013,Z1013⟩,⟨(R Z1584 u127 127),(R (R Z4164 u63 63) u127 127),(R Z1584 u127 127),(R Z1584 u127 127)⟩,(R u108 Z2254 108)⟩,⟨⟨(R u108 Z563 108),Z2899,(R u108 Z563 108),(R u108 Z563 108)⟩,⟨Z1181,Z3792,Z1181,Z1181⟩,Z1731,Z2361⟩,⟨⟨(R u71 Z723 71),Z3320,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4035,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨Z882,Z3496,Z882,Z882⟩,⟨(R u125 Z1458 125),Z4100,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2019,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2693,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3540,Z925,Z925⟩,⟨Z1500,Z4120,Z1500,Z1500⟩,(R Z2062 u72 72)⟩,⟨⟨(R Z468 u66 66),Z2803,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1076 6),Z3690,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1625,(R u108 Z2274 108)⟩,⟨⟨Z618,(R u108 Z3095 108),Z618,Z618⟩,⟨(R u57 Z1229 57),Z3833,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1773,Z2395⟩,⟨⟨Z768,Z3380,Z768,Z768⟩,⟨Z1390,Z4056,Z1390,Z1390⟩,(R u6 Z1920 6),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2721 u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z3575,Z956,Z956⟩,⟨Z1525,Z4136,Z1525,Z1525⟩,Z2135⟩,⟨⟨(R Z496 u3 3),Z2836,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1116 7),Z3733,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1655 1),(R u125 Z2318 125)⟩,⟨⟨Z656,(R (R Z3182 u61 61) u64 64),Z656,Z656⟩,⟨Z1286,Z3873,Z1286,Z1286⟩,Z1803,Z2437⟩,⟨⟨(R u1 Z804 1),Z3424,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1411,Z4072,Z1411,Z1411⟩,Z1952,Z2630⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2758,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z984,Z3613,Z984,Z984⟩,⟨(R Z1558 u63 63),(R (R Z4152 u63 63) u127 127),(R Z1558 u63 63),(R Z1558 u63 63)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z528,Z2882,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3773,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,Z2343⟩,⟨⟨(R u7 Z695 7),Z3307,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1330,Z4023,Z1330,Z1330⟩,Z1837,Z2476⟩,⟨⟨Z858,Z3470,Z858,Z858⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,(R u71 Z1994 71),Z2655⟩⟩,⟨⟨⟨Z434,Z2783,Z434,Z434⟩,⟨(R Z1027 u5 5),Z3651,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,(R u108 Z2258 108)⟩,⟨⟨Z574,Z2906,Z574,Z574⟩,⟨Z1190,Z3806,Z1190,Z1190⟩,(R Z1742 u66 66),Z2366⟩,⟨⟨(R u71 Z732 71),Z3327,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4040,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1884,Z2545⟩,⟨⟨(R Z892 u66 66),Z3505,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1481,Z4104,Z1481,Z1481⟩,Z2028,Z2677⟩⟩⟩,⟨⟨⟨⟨Z161,Z2697,Z161,Z161⟩,⟨Z931,Z3547,Z931,Z931⟩,⟨Z1508,Z4124,Z1508,Z1508⟩,(R u57 Z2072 57)⟩,⟨⟨Z474,Z2807,Z474,Z474⟩,⟨(R u70 Z1089 70),Z3707,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,Z2278⟩,⟨⟨(R Z630 u69 69),(R u125 (R u121 Z3136 121) 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1235 57),Z3840,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1778,Z2410⟩,⟨⟨Z777,Z3386,Z777,Z777⟩,⟨Z1394,Z4060,Z1394,Z1394⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2726 u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3582,Z963,Z963⟩,⟨Z1530,Z4140,Z1530,Z1530⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z506,Z2845,Z506,Z506⟩,⟨(R u7 Z1124 7),Z3746,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨(R u70 Z668 70),(R u125 Z3187 125),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1294 u58 58),Z3877,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1820 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z814,Z3433,Z814,Z814⟩,⟨Z1415,(R (R Z4076 u63 63) u127 127),Z1415,Z1415⟩,(R u7 Z1967 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2762,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z992,Z3617,Z992,Z992⟩,⟨Z1562,Z4156,Z1562,Z1562⟩,(R u108 Z2203 108)⟩,⟨⟨(R Z550 u44 44),Z2887,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1158,Z3780,Z1158,Z1158⟩,(R Z1718 u2 2),Z2351⟩,⟨⟨(R u7 Z703 7),(R Z3311 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1345 u59 59),Z4027,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1852,Z2485⟩,⟨⟨(R Z868 u2 2),Z3477,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1434,Z4092,Z1434,Z1434⟩,(R u71 Z2002 71),Z2659⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2787,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1054 u69 69),Z3656,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1610 u64 64),(R u108 Z2262 108)⟩,⟨⟨Z593,Z2910,Z593,Z593⟩,⟨Z1200,Z3820,Z1200,Z1200⟩,Z1746,Z2371⟩,⟨⟨Z743,Z3335,Z743,Z743⟩,⟨Z1378,Z4044,Z1378,Z1378⟩,Z1892,Z2553⟩,⟨⟨Z899,Z3512,Z899,Z899⟩,⟨Z1485,Z4108,Z1485,Z1485⟩,Z2038,Z2681⟩⟩⟩,⟨⟨⟨⟨Z187,Z2701,Z187,Z187⟩,⟨Z939,Z3563,Z939,Z939⟩,⟨Z1512,Z4128,Z1512,Z1512⟩,(R u57 Z2080 57)⟩,⟨⟨Z480,Z2813,Z480,Z480⟩,⟨(R u70 Z1097 70),Z3713,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,Z2294⟩,⟨⟨(R u6 Z641 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1271,Z3859,Z1271,Z1271⟩,Z1786,Z2419⟩,⟨⟨(R Z787 u72 72),Z3403,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1403,Z4064,Z1403,Z1403⟩,(R u70 Z1940 70),Z2613⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u125 Z2734 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z975,Z3596,Z975,Z975⟩,⟨Z1535,Z4144,Z1535,Z1535⟩,Z2161⟩,⟨⟨Z516,(R Z2858 u127 127),Z516,Z516⟩,⟨(R u7 Z1130 7),Z3756,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,Z2334⟩,⟨⟨(R u70 Z676 70),Z3199,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1309,Z4015,Z1309,Z1309⟩,(R Z1825 u44 44),(R u108 Z2462 108)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3439,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1419,Z4080,Z1419,Z1419⟩,(R u7 Z1974 7),Z2647⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2767,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1001,Z3627,Z1001,Z1001⟩,⟨Z1571,Z4160,Z1571,Z1571⟩,(R u108 Z2250 108)⟩,⟨⟨Z554,Z2894,Z554,Z554⟩,⟨Z1172,Z3786,Z1172,Z1172⟩,Z1724,Z2357⟩,⟨⟨(R u71 Z714 71),(R Z3315 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1353,(R (R Z4031 u63 63) u127 127),Z1353,Z1353⟩,Z1869,(R u57 Z2497 57)⟩,⟨⟨Z875,Z3488,Z875,Z875⟩,⟨(R Z1451 u61 61),Z4096,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2011,Z2663⟩⟩,⟨⟨⟨Z451,Z2792,Z451,Z451⟩,⟨(R u6 Z1060 6),Z3663,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1615,(R u108 Z2266 108)⟩,⟨⟨(R Z602 u5 5),(R u57 Z2928 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1210 u72 72),Z3825,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1752,Z2381⟩,⟨⟨Z751,Z3351,Z751,Z751⟩,⟨Z1382,Z4048,Z1382,Z1382⟩,(R Z1902 u69 69),(R Z2563 u58 58)⟩,⟨⟨Z905,Z3519,Z905,Z905⟩,⟨Z1490,(R (R Z4112 u63 63) u127 127),Z1490,Z1490⟩,Z2045,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u3 3),Z3533,(R Z919 u3 3),(R Z919 u3 3)⟩,⟨Z1496,Z4117,Z1496,Z1496⟩,(R Z2059 u72 72)⟩,⟨⟨Z460,Z2800,Z460,Z460⟩,⟨(R u6 Z1071 6),Z3682,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1620,(R u108 Z2271 108)⟩,⟨⟨Z612,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z612,Z612⟩,⟨(R u57 Z1223 57),Z3830,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1768 u3 3),Z2387⟩,⟨⟨(R Z761 u8 8),Z3375,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1387,Z4053,Z1387,Z1387⟩,(R u6 Z1914 6),Z2580⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2712,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3570,Z951,Z951⟩,⟨Z1520,Z4133,Z1520,Z1520⟩,Z2122⟩,⟨⟨Z490,(R Z2832 u63 63),Z490,Z490⟩,⟨Z1105,Z3721,Z1105,Z1105⟩,(R u1 Z1649 1),(R Z2302 u61 61)⟩,⟨⟨(R u6 Z650 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1280,Z3864,Z1280,Z1280⟩,Z1799,(R Z2433 u127 127)⟩,⟨⟨(R u1 Z798 1),Z3417,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1408,Z4069,Z1408,Z1408⟩,(R u70 Z1949 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2755,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z980,Z3608,Z980,Z980⟩,⟨Z1545,Z4149,Z1545,Z1545⟩,Z2188⟩,⟨⟨(R Z525 u67 67),Z2875,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1146 71),Z3762,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,Z2340⟩,⟨⟨(R u7 Z688 7),Z3304,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4020,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u108 Z1833 108),(R u108 Z2472 108)⟩,⟨⟨Z850,Z3465,Z850,Z850⟩,⟨Z1425,Z4085,Z1425,Z1425⟩,(R u71 Z1988 71),Z2652⟩⟩,⟨⟨⟨Z428,Z2780,Z428,Z428⟩,⟨Z1019,Z3642,Z1019,Z1019⟩,⟨(R Z1586 u127 127),Z4165,(R Z1586 u127 127),(R Z1586 u127 127)⟩,(R u108 Z2255 108)⟩,⟨⟨(R u108 Z566 108),Z2900,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨(R Z1184 u8 8),Z3801,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1733,Z2362⟩,⟨⟨(R u71 Z726 71),Z3321,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4036,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨Z884,Z3498,Z884,Z884⟩,⟨(R u125 Z1469 125),(R (R Z4101 u63 63) u127 127),(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2022,Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3542,Z926,Z926⟩,⟨Z1502,Z4121,Z1502,Z1502⟩,(R Z2063 u72 72)⟩,⟨⟨(R Z469 u66 66),Z2804,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1077 6),Z3691,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,(R u108 Z2275 108)⟩,⟨⟨Z619,(R u108 Z3097 108),Z619,Z619⟩,⟨(R u57 Z1231 57),Z3835,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1774,(R Z2406 u63 63)⟩,⟨⟨Z769,Z3382,Z769,Z769⟩,⟨Z1391,Z4057,Z1391,Z1391⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2722 u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3577,Z957,Z957⟩,⟨Z1526,Z4137,Z1526,Z1526⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R Z500 u3 3),Z2838,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1118 7),Z3735,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1656 1),(R u125 Z2322 125)⟩,⟨⟨(R u70 Z661 70),(R (R Z3183 u58 58) u61 61),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1291 u58 58),Z3874,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1806,Z2439⟩,⟨⟨(R u1 Z806 1),Z3425,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1412,Z4073,Z1412,Z1412⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2759,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z986,Z3614,Z986,Z986⟩,⟨(R Z1559 u63 63),Z4153,(R Z1559 u63 63),(R Z1559 u63 63)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z529,(R Z2883 u64 64),Z529,Z529⟩,⟨(R u71 Z1153 71),Z3775,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,Z2345⟩,⟨⟨(R u7 Z697 7),Z3308,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1336,Z4024,Z1336,Z1336⟩,(R u108 Z1839 108),(R u108 Z2478 108)⟩,⟨⟨Z860,Z3471,Z860,Z860⟩,⟨Z1430,(R (R Z4089 u63 63) u127 127),Z1430,Z1430⟩,(R u71 Z1997 71),Z2656⟩⟩,⟨⟨⟨Z437,Z2784,Z437,Z437⟩,⟨(R Z1029 u5 5),Z3652,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1598,(R u108 Z2259 108)⟩,⟨⟨Z580,Z2907,Z580,Z580⟩,⟨Z1194,Z3816,Z1194,Z1194⟩,(R Z1743 u66 66),Z2367⟩,⟨⟨Z735,Z3328,Z735,Z735⟩,⟨Z1375,Z4041,Z1375,Z1375⟩,Z1886,Z2547⟩,⟨⟨(R Z894 u66 66),Z3508,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1482,Z4105,Z1482,Z1482⟩,(R Z2033 u8 8),Z2678⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2698,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z933,Z3550,Z933,Z933⟩,⟨Z1509,Z4125,Z1509,Z1509⟩,(R u57 Z2074 57)⟩,⟨⟨Z475,Z2809,Z475,Z475⟩,⟨(R u70 Z1091 70),Z3708,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,Z2281⟩,⟨⟨(R Z631 u69 69),(R u125 (R u121 Z3137 121) 125),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1237,Z3841,Z1237,Z1237⟩,Z1780,Z2412⟩,⟨⟨Z781,Z3388,Z781,Z781⟩,⟨Z1395,Z4061,Z1395,Z1395⟩,Z1926,Z2594⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z2728 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z964,Z3589,Z964,Z964⟩,⟨Z1531,Z4141,Z1531,Z1531⟩,(R u108 Z2154 108)⟩,⟨⟨Z510,(R Z2853 u127 127),Z510,Z510⟩,⟨(R u7 Z1126 7),Z3749,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨(R u70 Z670 70),(R u125 Z3193 125),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1295 u58 58),Z3878,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1821 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3434,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1416,Z4077,Z1416,Z1416⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z391,Z2764,Z391,Z391⟩,⟨Z998,Z3618,Z998,Z998⟩,⟨Z1563,(R (R Z4157 u63 63) u127 127),Z1563,Z1563⟩,(R u108 Z2205 108)⟩,⟨⟨(R Z551 u44 44),Z2888,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1163,Z3782,Z1163,Z1163⟩,Z1720,Z2353⟩,⟨⟨(R u7 Z704 7),(R Z3312 u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1346 u59 59),Z4028,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1857,(R u57 Z2490 57)⟩,⟨⟨(R Z870 u2 2),Z3479,(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1439,Z4093,Z1439,Z1439⟩,(R u71 Z2003 71),Z2660⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2788,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R Z1055 u69 69),Z3658,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1612 u64 64),(R u108 Z2263 108)⟩,⟨⟨Z596,Z2911,Z596,Z596⟩,⟨Z1202,Z3821,Z1202,Z1202⟩,Z1748,Z2372⟩,⟨⟨Z745,Z3337,Z745,Z745⟩,⟨Z1379,Z4045,Z1379,Z1379⟩,Z1895,Z2557⟩,⟨⟨Z900,Z3514,Z900,Z900⟩,⟨Z1486,Z4109,Z1486,Z1486⟩,Z2039,Z2682⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2703,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z942,Z3564,Z942,Z942⟩,⟨Z1513,Z4129,Z1513,Z1513⟩,(R u57 Z2081 57)⟩,⟨⟨Z481,Z2818,Z481,Z481⟩,⟨(R u70 Z1099 70),Z3715,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,(R Z2297 u61 61)⟩,⟨⟨(R u6 Z642 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1272,Z3860,Z1272,Z1272⟩,Z1789,Z2421⟩,⟨⟨(R Z789 u72 72),Z3408,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1404,Z4065,Z1404,Z1404⟩,(R u70 Z1941 70),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u125 Z2735 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z976,Z3601,Z976,Z976⟩,⟨Z1536,Z4145,Z1536,Z1536⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z519,Z2859,Z519,Z519⟩,⟨Z1132,Z3758,Z1132,Z1132⟩,Z1695,Z2335⟩,⟨⟨(R u70 Z677 70),(R Z3210 u122 122),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1312,Z4016,Z1312,Z1312⟩,Z1826,Z2465⟩,⟨⟨Z845,Z3441,Z845,Z845⟩,⟨Z1420,Z4081,Z1420,Z1420⟩,(R u7 Z1976 7),Z2648⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2768,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1002,Z3629,Z1002,Z1002⟩,⟨Z1572,(R (R Z4161 u63 63) u127 127),Z1572,Z1572⟩,(R u108 Z2251 108)⟩,⟨⟨(R u108 Z557 108),Z2895,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1174,Z3787,Z1174,Z1174⟩,Z1725,Z2358⟩,⟨⟨(R u71 Z717 71),Z3317,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1354,Z4032,Z1354,Z1354⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z876,Z3489,Z876,Z876⟩,⟨(R Z1452 u61 61),Z4097,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2013,Z2664⟩⟩,⟨⟨⟨Z453,Z2793,Z453,Z453⟩,⟨(R u6 Z1063 6),Z3666,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1616,(R u108 Z2267 108)⟩,⟨⟨(R Z604 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1212 u72 72),Z3826,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1754,Z2382⟩,⟨⟨Z752,Z3352,Z752,Z752⟩,⟨Z1383,Z4049,Z1383,Z1383⟩,(R Z1904 u69 69),(R Z2565 u58 58)⟩,⟨⟨Z907,Z3521,Z907,Z907⟩,⟨Z1491,Z4113,Z1491,Z1491⟩,Z2048,Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z921 u3 3),Z3534,(R Z921 u3 3),(R Z921 u3 3)⟩,⟨Z1497,Z4118,Z1497,Z1497⟩,(R Z2060 u72 72)⟩,⟨⟨Z463,Z2801,Z463,Z463⟩,⟨(R u6 Z1073 6),Z3684,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1621,(R u108 Z2272 108)⟩,⟨⟨Z613,(R (R (R Z3076 u44 44) u58 58) u59 59),Z613,Z613⟩,⟨(R u57 Z1225 57),Z3831,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1769 u3 3),Z2389⟩,⟨⟨(R Z763 u8 8),Z3376,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1388,Z4054,Z1388,Z1388⟩,(R u6 Z1915 6),Z2583⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2713,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3572,Z952,Z952⟩,⟨Z1522,Z4134,Z1522,Z1522⟩,Z2124⟩,⟨⟨Z493,Z2833,Z493,Z493⟩,⟨Z1110,Z3722,Z1110,Z1110⟩,(R u1 Z1650 1),(R u125 Z2305 125)⟩,⟨⟨(R u6 Z651 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1281,Z3866,Z1281,Z1281⟩,Z1800,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z800 1),Z3420,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1409,Z4070,Z1409,Z1409⟩,(R u70 Z1950 70),Z2626⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z981,Z3610,Z981,Z981⟩,⟨Z1546,Z4150,Z1546,Z1546⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R Z526 u67 67),(R Z2880 u64 64),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1148 71),Z3763,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,Z2341⟩,⟨⟨(R u7 Z691 7),Z3305,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1321 u122 122),Z4021,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u108 Z1834 108),(R u108 Z2473 108)⟩,⟨⟨Z854,Z3467,Z854,Z854⟩,⟨Z1426,Z4086,Z1426,Z1426⟩,(R u71 Z1991 71),Z2653⟩⟩,⟨⟨⟨Z431,Z2781,Z431,Z431⟩,⟨Z1022,Z3644,Z1022,Z1022⟩,⟨Z1587,(R (R Z4166 u63 63) u127 127),Z1587,Z1587⟩,(R u108 Z2256 108)⟩,⟨⟨(R u108 Z569 108),Z2901,(R u108 Z569 108),(R u108 Z569 108)⟩,⟨(R Z1186 u8 8),Z3803,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1736,Z2363⟩,⟨⟨(R u71 Z729 71),Z3323,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4037,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1881,Z2511⟩,⟨⟨Z886,Z3500,Z886,Z886⟩,⟨(R u125 Z1470 125),Z4102,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2023,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2695,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3545,Z928,Z928⟩,⟨Z1505,(R (R Z4122 u63 63) u127 127),Z1505,Z1505⟩,(R u57 Z2067 57)⟩,⟨⟨(R Z472 u66 66),Z2805,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1079,Z3696,Z1079,Z1079⟩,Z1628,Z2276⟩,⟨⟨(R Z627 u69 69),(R u108 Z3098 108),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1232 57),Z3837,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1775,(R Z2408 u63 63)⟩,⟨⟨Z771,Z3384,Z771,Z771⟩,⟨Z1392,Z4058,Z1392,Z1392⟩,(R u6 Z1923 6),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2724 u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z961,Z3578,Z961,Z961⟩,⟨Z1528,Z4138,Z1528,Z1528⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z501,Z2839,Z501,Z501⟩,⟨(R u7 Z1120 7),Z3737,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1659 1),(R Z2324 u105 105)⟩,⟨⟨(R u70 Z664 70),(R (R Z3184 u58 58) u64 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1292 u58 58),Z3875,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1809,Z2444⟩,⟨⟨(R u1 Z808 1),Z3427,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1413,Z4074,Z1413,Z1413⟩,(R u7 Z1962 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2760,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z988,Z3615,Z988,Z988⟩,⟨(R Z1560 u63 63),Z4154,(R Z1560 u63 63),(R Z1560 u63 63)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z535,(R Z2884 u64 64),Z535,Z535⟩,⟨(R u71 Z1155 71),Z3776,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u2 2),Z2346⟩,⟨⟨(R u7 Z700 7),Z3309,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1339,Z4025,Z1339,Z1339⟩,(R u108 Z1842 108),(R u108 Z2479 108)⟩,⟨⟨Z863,Z3472,Z863,Z863⟩,⟨Z1431,Z4090,Z1431,Z1431⟩,(R u71 Z1999 71),Z2657⟩⟩,⟨⟨⟨Z440,Z2785,Z440,Z440⟩,⟨(R Z1051 u69 69),Z3653,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1601,(R u108 Z2260 108)⟩,⟨⟨Z590,Z2908,Z590,Z590⟩,⟨Z1196,Z3817,Z1196,Z1196⟩,(R Z1744 u66 66),Z2368⟩,⟨⟨Z739,Z3331,Z739,Z739⟩,⟨Z1376,Z4042,Z1376,Z1376⟩,Z1889,Z2548⟩,⟨⟨(R Z896 u66 66),Z3509,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1483,Z4106,Z1483,Z1483⟩,(R Z2034 u8 8),Z2679⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2699,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z935,Z3553,Z935,Z935⟩,⟨Z1510,Z4126,Z1510,Z1510⟩,(R u57 Z2076 57)⟩,⟨⟨Z477,Z2810,Z477,Z477⟩,⟨(R u70 Z1093 70),Z3710,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,Z2283⟩,⟨⟨Z633,(R u125 (R u121 Z3138 121) 125),Z633,Z633⟩,⟨Z1269,Z3854,Z1269,Z1269⟩,Z1783,Z2413⟩,⟨⟨Z784,Z3390,Z784,Z784⟩,⟨Z1396,(R (R Z4062 u63 63) u127 127),Z1396,Z1396⟩,(R u70 Z1935 70),Z2597⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2729,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z972,Z3591,Z972,Z972⟩,⟨Z1532,Z4142,Z1532,Z1532⟩,(R u108 Z2156 108)⟩,⟨⟨Z512,(R Z2854 u127 127),Z512,Z512⟩,⟨(R u7 Z1127 7),Z3750,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1679 65),Z2332⟩,⟨⟨(R u70 Z673 70),(R u125 Z3194 125),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1306,Z3879,Z1306,Z1306⟩,(R Z1823 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3436,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1417,Z4078,Z1417,Z1417⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2765,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z3619,Z999,Z999⟩,⟨Z1565,Z4158,Z1565,Z1565⟩,Z2214⟩,⟨⟨(R Z552 u44 44),Z2889,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1168,Z3783,Z1168,Z1168⟩,Z1721,Z2354⟩,⟨⟨(R u7 Z706 7),(R Z3313 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1347 u59 59),Z4029,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1860,(R u57 Z2493 57)⟩,⟨⟨Z872,Z3483,Z872,Z872⟩,⟨Z1440,Z4094,Z1440,Z1440⟩,(R u71 Z2004 71),Z2661⟩⟩,⟨⟨⟨Z448,Z2790,Z448,Z448⟩,⟨(R Z1056 u69 69),Z3660,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1613 u64 64),(R u108 Z2264 108)⟩,⟨⟨Z599,(R u57 Z2926 57),Z599,Z599⟩,⟨Z1204,Z3823,Z1204,Z1204⟩,Z1749,Z2374⟩,⟨⟨Z746,Z3339,Z746,Z746⟩,⟨Z1380,Z4046,Z1380,Z1380⟩,(R Z1900 u69 69),Z2560⟩,⟨⟨Z902,Z3515,Z902,Z902⟩,⟨Z1487,Z4110,Z1487,Z1487⟩,Z2040,Z2683⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2706,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z945 u67 67),Z3566,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1514,Z4130,Z1514,Z1514⟩,(R u57 Z2083 57)⟩,⟨⟨Z484,Z2819,Z484,Z484⟩,⟨(R u70 Z1100 70),Z3716,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,(R Z2299 u61 61)⟩,⟨⟨(R u6 Z644 6),(R (R u125 Z3155 125) u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1274,Z3861,Z1274,Z1274⟩,(R Z1794 u67 67),(R Z2429 u127 127)⟩,⟨⟨(R Z791 u72 72),Z3410,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1405,Z4066,Z1405,Z1405⟩,(R u70 Z1944 70),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2749 u113 113),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z977,Z3602,Z977,Z977⟩,⟨Z1537,(R (R Z4146 u63 63) u127 127),Z1537,Z1537⟩,Z2170⟩,⟨⟨(R Z521 u67 67),Z2862,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1139 71),Z3759,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,Z2336⟩,⟨⟨(R u70 Z679 70),Z3301,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4017,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u108 Z1827 108),(R u108 Z2466 108)⟩,⟨⟨Z846,Z3445,Z846,Z846⟩,⟨Z1421,Z4082,Z1421,Z1421⟩,(R u7 Z1977 7),Z2649⟩⟩,⟨⟨⟨Z421,Z2770,Z421,Z421⟩,⟨Z1003,Z3632,Z1003,Z1003⟩,⟨(R Z1582 u127 127),Z4162,(R Z1582 u127 127),(R Z1582 u127 127)⟩,(R u108 Z2252 108)⟩,⟨⟨(R u108 Z560 108),Z2896,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1176,Z3789,Z1176,Z1176⟩,Z1727,Z2359⟩,⟨⟨(R u71 Z720 71),Z3318,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1356,Z4033,Z1356,Z1356⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z878,Z3491,Z878,Z878⟩,⟨(R Z1453 u61 61),Z4098,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2016,Z2665⟩⟩,⟨⟨⟨Z454,Z2794,Z454,Z454⟩,⟨(R u6 Z1065 6),Z3670,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1617,(R u108 Z2268 108)⟩,⟨⟨Z607,Z3052,Z607,Z607⟩,⟨(R Z1213 u72 72),Z3827,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1758,Z2383⟩,⟨⟨Z755,Z3353,Z755,Z755⟩,⟨Z1384,Z4050,Z1384,Z1384⟩,Z1905,(R Z2566 u58 58)⟩,⟨⟨Z911,Z3522,Z911,Z911⟩,⟨Z1492,Z4114,Z1492,Z1492⟩,Z2049,Z2687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2692,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z924 u3 3),Z3539,(R Z924 u3 3),(R Z924 u3 3)⟩,⟨Z1499,Z4119,Z1499,Z1499⟩,(R Z2061 u72 72)⟩,⟨⟨Z466,Z2802,Z466,Z466⟩,⟨(R u6 Z1074 6),Z3689,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1624,(R u108 Z2273 108)⟩,⟨⟨Z616,(R (R (R Z3078 u44 44) u58 58) u64 64),Z616,Z616⟩,⟨(R u57 Z1226 57),Z3832,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1772 u3 3),Z2393⟩,⟨⟨Z766,Z3378,Z766,Z766⟩,⟨Z1389,Z4055,Z1389,Z1389⟩,(R u6 Z1918 6),Z2586⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2719,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z955,Z3574,Z955,Z955⟩,⟨Z1523,Z4135,Z1523,Z1523⟩,Z2126⟩,⟨⟨(R Z495 u3 3),Z2835,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1113 7),Z3724,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),(R u125 Z2312 125)⟩,⟨⟨(R u6 Z653 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1283,Z3868,Z1283,Z1283⟩,Z1802,Z2435⟩,⟨⟨(R u1 Z802 1),Z3422,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1410,Z4071,Z1410,Z1410⟩,(R u70 Z1951 70),Z2627⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2757,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z982,Z3611,Z982,Z982⟩,⟨(R Z1557 u63 63),Z4151,(R Z1557 u63 63),(R Z1557 u63 63)⟩,(R Z2192 u44 44)⟩,⟨⟨Z527,(R Z2881 u64 64),Z527,Z527⟩,⟨(R u71 Z1150 71),Z3764,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,Z2342⟩,⟨⟨(R u7 Z694 7),Z3306,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1322,Z4022,Z1322,Z1322⟩,(R u108 Z1836 108),(R u108 Z2474 108)⟩,⟨⟨Z856,Z3469,Z856,Z856⟩,⟨Z1427,Z4087,Z1427,Z1427⟩,(R u71 Z1993 71),Z2654⟩⟩,⟨⟨⟨Z433,Z2782,Z433,Z433⟩,⟨(R Z1025 u5 5),Z3645,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1589,(R (R Z4167 u63 63) u127 127),Z1589,Z1589⟩,(R u108 Z2257 108)⟩,⟨⟨(R u108 Z572 108),Z2904,(R u108 Z572 108),(R u108 Z572 108)⟩,⟨(R Z1187 u8 8),Z3805,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1741 u66 66),Z2365⟩,⟨⟨(R u71 Z730 71),Z3325,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1373 u123 123),Z4038,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1883,Z2541⟩,⟨⟨Z889,Z3501,Z889,Z889⟩,⟨(R Z1475 u89 89),Z4103,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2025,Z2676⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2696,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z929,Z3546,Z929,Z929⟩,⟨Z1507,Z4123,Z1507,Z1507⟩,(R u57 Z2070 57)⟩,⟨⟨(R Z473 u66 66),Z2806,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1086 70),Z3706,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2277⟩,⟨⟨(R Z628 u69 69),(R (R Z3100 u122 122) u123 123),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1234 57),Z3839,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1777,Z2409⟩,⟨⟨Z775,Z3385,Z775,Z775⟩,⟨Z1393,Z4059,Z1393,Z1393⟩,(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2725 u61 61),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z962,Z3579,Z962,Z962⟩,⟨Z1529,(R (R Z4139 u63 63) u127 127),Z1529,Z1529⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z503,Z2844,Z503,Z503⟩,⟨(R u7 Z1122 7),Z3739,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1661,Z2329⟩,⟨⟨(R u70 Z667 70),(R u125 Z3186 125),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1293 u58 58),Z3876,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1812,Z2450⟩,⟨⟨(R u1 Z811 1),Z3432,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1414,Z4075,Z1414,Z1414⟩,(R u7 Z1965 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2761,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z990,Z3616,Z990,Z990⟩,⟨Z1561,Z4155,Z1561,Z1561⟩,(R u108 Z2201 108)⟩,⟨⟨Z538,(R Z2885 u64 64),Z538,Z538⟩,⟨(R u71 Z1156 71),Z3778,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u2 2),Z2348⟩,⟨⟨(R u7 Z701 7),Z3310,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1344 u59 59),Z4026,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1848,(R u108 Z2480 108)⟩,⟨⟨(R Z866 u2 2),Z3473,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1433,Z4091,Z1433,Z1433⟩,(R u71 Z2000 71),Z2658⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2786,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1053 u69 69),Z3654,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1609 u64 64),(R u108 Z2261 108)⟩,⟨⟨Z592,Z2909,Z592,Z592⟩,⟨Z1198,Z3818,Z1198,Z1198⟩,(R Z1745 u66 66),Z2369⟩,⟨⟨Z742,Z3333,Z742,Z742⟩,⟨Z1377,Z4043,Z1377,Z1377⟩,Z1890,Z2551⟩,⟨⟨Z898,Z3510,Z898,Z898⟩,⟨Z1484,Z4107,Z1484,Z1484⟩,(R Z2035 u8 8),Z2680⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2700,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z937,Z3557,Z937,Z937⟩,⟨Z1511,Z4127,Z1511,Z1511⟩,(R u57 Z2078 57)⟩,⟨⟨Z478,Z2812,Z478,Z478⟩,⟨(R u70 Z1095 70),Z3712,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,Z2289⟩,⟨⟨(R u6 Z638 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1270,Z3858,Z1270,Z1270⟩,Z1784,Z2415⟩,⟨⟨(R Z786 u72 72),Z3401,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1402,Z4063,Z1402,Z1402⟩,(R u70 Z1938 70),Z2606⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2730,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z973,Z3593,Z973,Z973⟩,⟨Z1534,Z4143,Z1534,Z1534⟩,(R u108 Z2158 108)⟩,⟨⟨Z513,(R Z2856 u127 127),Z513,Z513⟩,⟨(R u7 Z1129 7),Z3754,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1687 u105 105) u113 113),Z2333⟩,⟨⟨(R u70 Z674 70),Z3198,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1307,Z3881,Z1307,Z1307⟩,(R Z1824 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3437,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1418,Z4079,Z1418,Z1418⟩,(R u7 Z1973 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2766,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z3620,Z1000,Z1000⟩,⟨Z1566,Z4159,Z1566,Z1566⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z553 u44 44),Z2892,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z3784,Z1170,Z1170⟩,Z1722,Z2356⟩,⟨⟨Z709,(R Z3314 u127 127),Z709,Z709⟩,⟨(R Z1348 u59 59),Z4030,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1866,(R u57 Z2496 57)⟩,⟨⟨Z873,Z3486,Z873,Z873⟩,⟨(R Z1450 u61 61),Z4095,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2005,Z2662⟩⟩,⟨⟨⟨Z450,Z2791,Z450,Z450⟩,⟨Z1057,Z3661,Z1057,Z1057⟩,Z1614,(R u108 Z2265 108)⟩,⟨⟨(R Z601 u5 5),(R u57 Z2927 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z3824,Z1207,Z1207⟩,Z1751,Z2377⟩,⟨⟨Z749,Z3341,Z749,Z749⟩,⟨Z1381,(R (R Z4047 u63 63) u127 127),Z1381,Z1381⟩,(R Z1901 u69 69),(R Z2562 u58 58)⟩,⟨⟨Z903,Z3517,Z903,Z903⟩,⟨Z1488,Z4111,Z1488,Z1488⟩,Z2043,Z2684⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2707,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z947 u67 67),Z3568,(R Z947 u67 67),(R Z947 u67 67)⟩,⟨Z1518,(R (R Z4131 u63 63) u127 127),Z1518,Z1518⟩,Z2086⟩,⟨⟨Z486,(R Z2830 u63 63),Z486,Z486⟩,⟨(R u70 Z1102 70),Z3718,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),(R Z2300 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3158,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1275,Z3862,Z1275,Z1275⟩,(R Z1795 u67 67),(R Z2431 u127 127)⟩,⟨⟨Z792,Z3412,Z792,Z792⟩,⟨Z1406,Z4067,Z1406,Z1406⟩,(R u70 Z1946 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2753,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z978,Z3603,Z978,Z978⟩,⟨Z1539,Z4147,Z1539,Z1539⟩,Z2183⟩,⟨⟨(R Z522 u67 67),Z2865,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1142 71),Z3760,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,Z2337⟩,⟨⟨Z682,Z3302,Z682,Z682⟩,⟨(R (R Z1318 u89 89) u122 122),Z4018,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1828,(R u108 Z2467 108)⟩,⟨⟨Z847,Z3446,Z847,Z847⟩,⟨Z1422,Z4083,Z1422,Z1422⟩,(R u7 Z1978 7),Z2650⟩⟩,⟨⟨⟨Z424,Z2771,Z424,Z424⟩,⟨Z1004,Z3635,Z1004,Z1004⟩,⟨(R Z1583 u127 127),Z4163,(R Z1583 u127 127),(R Z1583 u127 127)⟩,(R u108 Z2253 108)⟩,⟨⟨(R u108 Z562 108),Z2898,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨Z1178,Z3791,Z1178,Z1178⟩,Z1730,Z2360⟩,⟨⟨(R u71 Z721 71),Z3319,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1365,Z4034,Z1365,Z1365⟩,(R Z1876 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z880,Z3495,Z880,Z880⟩,⟨(R Z1454 u61 61),Z4099,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2017,Z2666⟩⟩,⟨⟨⟨Z457,Z2796,Z457,Z457⟩,⟨(R u6 Z1067 6),Z3674,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,(R u108 Z2269 108)⟩,⟨⟨Z609,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z609,Z609⟩,⟨(R Z1214 u72 72),Z3828,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1760,Z2384⟩,⟨⟨Z758,Z3372,Z758,Z758⟩,⟨Z1385,Z4051,Z1385,Z1385⟩,(R u6 Z1909 6),(R Z2567 u58 58)⟩,⟨⟨Z913,Z3524,Z913,Z913⟩,⟨Z1493,Z4115,Z1493,Z1493⟩,Z2051,Z2688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
